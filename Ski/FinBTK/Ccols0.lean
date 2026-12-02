import Ski.FinBTBase
import Ski.FinBTK.Cclosed0
/-! Generated.  Kernel check `colsRow`, rows 0..225. -/
namespace MD
theorem colsB_0 : colsB 0 57 = true := by decide +kernel
theorem colsB_57 : colsB 57 57 = true := by decide +kernel
theorem colsB_114 : colsB 114 57 = true := by decide +kernel
theorem colsB_171 : colsB 171 55 = true := by decide +kernel
theorem colsG_0 (a : Nat) (h1 : 0 ≤ a) (h2 : a < 226) : colsRow a = true := by
  if h0 : a < 57 then exact chunk_get colsB_0 (by omega) (by omega) else
  if h57 : a < 114 then exact chunk_get colsB_57 (by omega) (by omega) else
  if h114 : a < 171 then exact chunk_get colsB_114 (by omega) (by omega) else
  if h171 : a < 226 then exact chunk_get colsB_171 (by omega) (by omega) else
  omega
theorem colsRow_all (a : Nat) (h : a < 226) : colsRow a = true := by
  if h0 : a < 226 then exact colsG_0 a (by omega) h0 else
  omega
end MD
