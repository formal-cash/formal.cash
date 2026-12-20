import SwiftUI
import Darwin
import UIKit

struct BenchRow: Identifiable {
    let id = UUID()
    let name: String
    let proveAvgMs: Double
    let proveMinMs: Double
    let verifyWhirMs: Double
    let verifyFullMs: Double
    let whirKb: Double
    let bundleKb: Double
    let securityBits: Double
    let peakFootprintMb: Double
    let ok: Bool
}

enum DeviceMetrics {
    /// Exact iOS physical memory footprint (`task_vm_info.phys_footprint`, matches Jetsam).
    static func physFootprintMB() -> Double {
        var info = task_vm_info_data_t()
        var count = mach_msg_type_number_t(MemoryLayout<task_vm_info_data_t>.size) / 4
        let kr: kern_return_t = withUnsafeMutablePointer(to: &info) { ptr in
            ptr.withMemoryRebound(to: integer_t.self, capacity: Int(count)) { intPtr in
                task_info(mach_task_self_, task_flavor_t(TASK_VM_INFO), intPtr, &count)
            }
        }
        guard kr == KERN_SUCCESS else { return 0.0 }
        return Double(info.phys_footprint) / (1024.0 * 1024.0)
    }

    static func hardwareModel() -> String {
        var size = 0
        sysctlbyname("hw.machine", nil, &size, nil, 0)
        var machine = [CChar](repeating: 0, count: max(size, 1))
        sysctlbyname("hw.machine", &machine, &size, nil, 0)
        return String(cString: machine)
    }
}

@MainActor
final class BenchRunner: ObservableObject {
    @Published var rows: [BenchRow] = []
    @Published var isRunning = false
    @Published var statusText = "Ready — tap Run All to benchmark 120-bit WHIR on-device"
    @Published var copiedToast = false

    let deviceInfo: String = {
        let model = DeviceMetrics.hardwareModel()
        let cores = ProcessInfo.processInfo.processorCount
        let os = UIDevice.current.systemVersion
        return "\(model) • \(cores) cores • iOS \(os)"
    }()

    private let suite: [(name: String, kind: UInt32, iters: UInt32)] = [
        ("MintAir (512×99)", UInt32(FC_BENCH_MINT), 3),
        ("TransferAir (512×156)", UInt32(FC_BENCH_TRANSFER), 3),
        ("PolicyAir (1024×362)", UInt32(FC_BENCH_POLICY), 3),
        ("FoldAir Linear 2-hop", UInt32(FC_BENCH_FOLD_LINEAR_2), 2),
        ("FoldAir Merged 8-hop DAG", UInt32(FC_BENCH_FOLD_DAG_8), 1),
        ("In-Circuit 1-child Transfer (PQ100)", UInt32(FC_BENCH_IN_CIRCUIT_1_PQ100), 1),
        ("In-Circuit 2-child Mint+Transfer (PQ120)", UInt32(FC_BENCH_IN_CIRCUIT_2_PQ120), 1),
    ]

    private let inCircuitSuite: [(name: String, kind: UInt32, iters: UInt32)] = [
        ("In-Circuit 1-child Transfer (PQ100)", UInt32(FC_BENCH_IN_CIRCUIT_1_PQ100), 1),
        ("In-Circuit 2-child Mint+Transfer (PQ120)", UInt32(FC_BENCH_IN_CIRCUIT_2_PQ120), 1),
    ]

    func runAll() {
        runSuite(self.suite)
    }

    func runInCircuitOnly() {
        runSuite(self.inCircuitSuite)
    }

    private func runSuite(_ items: [(name: String, kind: UInt32, iters: UInt32)]) {
        guard !isRunning else { return }
        isRunning = true
        rows.removeAll()
        copiedToast = false

        Task.detached(priority: .userInitiated) {
            for item in items {
                await MainActor.run {
                    self.statusText = "Running \(item.name)..."
                }
                let row = Self.executeOne(name: item.name, kind: item.kind, iters: item.iters)
                await MainActor.run {
                    self.rows.append(row)
                }
            }
            await MainActor.run {
                self.statusText = "Complete (\(self.rows.count) circuits verified)"
                self.isRunning = false
            }
        }
    }

    private nonisolated static func executeOne(name: String, kind: UInt32, iters: UInt32) -> BenchRow {
        var result = FcMobileBenchResult()
        let beforeMb = DeviceMetrics.physFootprintMB()
        let rc = fc_bench_mobile(kind, iters, &result)
        let afterMb = DeviceMetrics.physFootprintMB()
        let peakMb = max(beforeMb, afterMb)

        return BenchRow(
            name: name,
            proveAvgMs: result.prove_ms_avg,
            proveMinMs: result.prove_ms_min,
            verifyWhirMs: result.verify_whir_ms_avg,
            verifyFullMs: result.verify_full_ms_avg,
            whirKb: Double(result.whir_proof_bytes) / 1024.0,
            bundleKb: Double(result.total_bundle_bytes) / 1024.0,
            securityBits: result.proven_security_bits,
            peakFootprintMb: peakMb,
            ok: rc == FC_FFI_OK && result.verified_ok == 1
        )
    }

    func markdownSummary() -> String {
        var lines = [
            "Device: \(deviceInfo)",
            "| Circuit | Prove Avg (Min) | Verify WHIR (Full) | Proof Size | Footprint | Status |",
            "| --- | --- | --- | --- | --- | --- |",
        ]
        for r in rows {
            let status = r.ok ? String(format: "OK (%.1fb)", r.securityBits) : "FAIL"
            lines.append(String(
                format: "| %@ | %.1f ms (%.1f ms) | %.2f ms (%.2f ms) | %.1f KB (%.1f KB) | %.1f MB | %@ |",
                r.name, r.proveAvgMs, r.proveMinMs, r.verifyWhirMs, r.verifyFullMs,
                r.whirKb, r.bundleKb, r.peakFootprintMb, status
            ))
        }
        return lines.joined(separator: "\n")
    }
}

struct ContentView: View {
    @StateObject private var runner = BenchRunner()

    var body: some View {
        NavigationView {
            VStack(spacing: 12) {
                Text(runner.deviceInfo)
                    .font(.caption.monospaced())
                    .foregroundColor(.secondary)

                Text(runner.statusText)
                    .font(.subheadline)
                    .multilineTextAlignment(.center)
                    .padding(.horizontal)

                HStack(spacing: 8) {
                    Button(action: { runner.runInCircuitOnly() }) {
                        HStack {
                            if runner.isRunning {
                                ProgressView().tint(.white)
                            }
                            Text(runner.isRunning ? "Running..." : "In-Circuit Exp")
                                .fontWeight(.semibold)
                        }
                        .frame(maxWidth: .infinity)
                        .padding(.vertical, 10)
                    }
                    .buttonStyle(.borderedProminent)
                    .disabled(runner.isRunning)

                    Button("Run All") {
                        runner.runAll()
                    }
                    .buttonStyle(.bordered)
                    .disabled(runner.isRunning)

                    if !runner.rows.isEmpty && !runner.isRunning {
                        Button(runner.copiedToast ? "Copied!" : "Copy") {
                            UIPasteboard.general.string = runner.markdownSummary()
                            runner.copiedToast = true
                        }
                        .buttonStyle(.bordered)
                    }
                }
                .padding(.horizontal)

                List(runner.rows) { row in
                    VStack(alignment: .leading, spacing: 4) {
                        HStack {
                            Text(row.name).font(.headline)
                            Spacer()
                            Text(row.ok ? String(format: "✓ %.1fb", row.securityBits) : "✗ FAIL")
                                .font(.caption.bold())
                                .foregroundColor(row.ok ? .green : .red)
                        }
                        Text(String(
                            format: "Prove: %.1f ms avg (%.1f ms min)",
                            row.proveAvgMs, row.proveMinMs
                        ))
                        .font(.caption.monospaced())
                        Text(String(
                            format: "Verify: %.2f ms WHIR / %.2f ms full",
                            row.verifyWhirMs, row.verifyFullMs
                        ))
                        .font(.caption.monospaced())
                        Text(String(
                            format: "Size: %.1f KB WHIR (%.1f KB bundle) • RAM: %.1f MB",
                            row.whirKb, row.bundleKb, row.peakFootprintMb
                        ))
                        .font(.caption.monospaced())
                        .foregroundColor(.secondary)
                    }
                    .padding(.vertical, 4)
                }
                .listStyle(.insetGrouped)
            }
            .navigationTitle("formal_cash iOS Bench")
        }
    }
}

@main
struct FormalCashBenchApp: App {
    var body: some Scene {
        WindowGroup {
            ContentView()
        }
    }
}
