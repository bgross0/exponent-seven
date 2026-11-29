import Exp7Lean.Arithmetic.ConductorWindow.Certificates

/-! Checked prime tables and consecutive progression blocks for the upper endpoint. -/

set_option Elab.async false
set_option maxRecDepth 65536

namespace Exp7.ConductorWindow.Upper

abbrev first : ℕ := 10 ^ 32 - 2 ^ 34
abbrev last : ℕ := 10 ^ 32

window_rows rows (first, last) [
  30593, 30631, 30637, 30643, 30649, 30661, 30671, 30677, 30689, 30697,
  30703, 30707, 30713, 30727, 30757, 30763, 30773, 30781, 30803, 30809,
  30817, 30829, 30839, 30841, 30851, 30853, 30859, 30869, 30871, 30881,
  30893, 30911, 30931, 30937]

window_blocks clear rows (4194304, 512)

end Exp7.ConductorWindow.Upper
