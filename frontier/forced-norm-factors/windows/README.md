# Reproduce the conductor windows

The two endpoint certificates use the project's Lean 4.37.0-rc1 toolchain. Each of the 1,024 block declarations checks 4,194,304 progression positions. Lean's kernel checks every materialized residue table against the union of square-root positions and checks each block intersection. The table elaborator supplies candidate integers. The equality proofs verify those integers. [Certificate construction](../../../Exp7Lean/Exp7Lean/Arithmetic/ConductorWindow/Certificates.lean)

On Precision 7670 with the pinned toolchain on PATH and the project's dependencies already built, run the following from the repository root. The runner starts one user systemd scope, sets a 1.5 GiB memory reclaim threshold and a 2 GiB ceiling for the command and all descendants, and disables swap for that scope. A fixed scope name prevents overlapping runs. It checks for 6 GiB of available host memory before starting. It reports cgroup peaks in bytes on exit.

```sh
cd Exp7Lean
run=../frontier/forced-norm-factors/windows/precision-run
for target in Arithmetic.ConductorWindow Arithmetic.ConductorWindow.Certificates \
              Arithmetic.ConductorWindow.Lower Arithmetic.ConductorWindow.Upper \
              Arithmetic.FirstRow.Windows; do
  "$run" lake build "Exp7Lean.$target" || exit
done
"$run" lake env leanchecker -v Exp7Lean.Arithmetic.ConductorWindow
"$run" lake env leanchecker -v Exp7Lean.Arithmetic.FirstRow.Windows
"$run" lake env lean ../frontier/forced-norm-factors/windows/Audit.lean
cd ..
frontier/forced-norm-factors/windows/precision-run python3 frontier/forced-norm-factors/windows/replay.py
```

The first leanchecker call replays the four modules with the conductor-window prefix. The second replays the class-group endpoint module.

The independent Python check constructs residue tables using Euler's criterion and tests the norm gap with integer square roots. For a composite progression entry, a zero residue modulo a listed prime can also remove its bit. For a prime conductor larger than all listed primes, a removed bit gives a nonzero quadratic residue at a split prime.

While the runner is active, its current usage is visible with the following command.

```sh
systemctl --user show exp7-conductor-window-worker.scope -p MemoryCurrent -p MemoryPeak -p MemorySwapCurrent
```
