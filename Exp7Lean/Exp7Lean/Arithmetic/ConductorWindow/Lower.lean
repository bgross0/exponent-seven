import Exp7Lean.Arithmetic.ConductorWindow.Certificates

/-! Checked prime tables and consecutive progression blocks for the lower endpoint. -/

set_option Elab.async false
set_option maxRecDepth 65536

namespace Exp7.ConductorWindow.Lower

abbrev first : ℕ := 39 * 10 ^ 29
abbrev last : ℕ := first + 2 ^ 34

window_rows rows (first, last) [
  19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381,
  19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441,
  19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507,
  19531]

window_blocks clear rows (4194304, 512)

end Exp7.ConductorWindow.Lower
