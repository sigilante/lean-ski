import Ski.FinBTBase
import Ski.FinBTK.Ccols0
/-! Generated.  Kernel check `homRow`, rows 0..225. -/
namespace MD
theorem homB_0 : homB 0 19 = true := by decide +kernel
theorem homB_19 : homB 19 19 = true := by decide +kernel
theorem homB_38 : homB 38 19 = true := by decide +kernel
theorem homB_57 : homB 57 19 = true := by decide +kernel
theorem homB_76 : homB 76 19 = true := by decide +kernel
theorem homB_95 : homB 95 19 = true := by decide +kernel
theorem homB_114 : homB 114 19 = true := by decide +kernel
theorem homB_133 : homB 133 19 = true := by decide +kernel
theorem homB_152 : homB 152 19 = true := by decide +kernel
theorem homB_171 : homB 171 19 = true := by decide +kernel
theorem homB_190 : homB 190 19 = true := by decide +kernel
theorem homB_209 : homB 209 17 = true := by decide +kernel
theorem homG_0 (a : Nat) (h1 : 0 ≤ a) (h2 : a < 226) : homRow a = true := by
  if h0 : a < 19 then exact chunk_get homB_0 (by omega) (by omega) else
  if h19 : a < 38 then exact chunk_get homB_19 (by omega) (by omega) else
  if h38 : a < 57 then exact chunk_get homB_38 (by omega) (by omega) else
  if h57 : a < 76 then exact chunk_get homB_57 (by omega) (by omega) else
  if h76 : a < 95 then exact chunk_get homB_76 (by omega) (by omega) else
  if h95 : a < 114 then exact chunk_get homB_95 (by omega) (by omega) else
  if h114 : a < 133 then exact chunk_get homB_114 (by omega) (by omega) else
  if h133 : a < 152 then exact chunk_get homB_133 (by omega) (by omega) else
  if h152 : a < 171 then exact chunk_get homB_152 (by omega) (by omega) else
  if h171 : a < 190 then exact chunk_get homB_171 (by omega) (by omega) else
  if h190 : a < 209 then exact chunk_get homB_190 (by omega) (by omega) else
  if h209 : a < 226 then exact chunk_get homB_209 (by omega) (by omega) else
  omega
theorem homRow_all (a : Nat) (h : a < 226) : homRow a = true := by
  if h0 : a < 226 then exact homG_0 a (by omega) h0 else
  omega
end MD
