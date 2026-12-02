import Ski.FinBTBase
/-! Generated.  Kernel check `closedRow`, rows 0..225. -/
namespace MD
theorem closedB_0 : closedB 0 57 = true := by decide +kernel
theorem closedB_57 : closedB 57 57 = true := by decide +kernel
theorem closedB_114 : closedB 114 57 = true := by decide +kernel
theorem closedB_171 : closedB 171 55 = true := by decide +kernel
theorem closedG_0 (a : Nat) (h1 : 0 ≤ a) (h2 : a < 226) : closedRow a = true := by
  if h0 : a < 57 then exact chunk_get closedB_0 (by omega) (by omega) else
  if h57 : a < 114 then exact chunk_get closedB_57 (by omega) (by omega) else
  if h114 : a < 171 then exact chunk_get closedB_114 (by omega) (by omega) else
  if h171 : a < 226 then exact chunk_get closedB_171 (by omega) (by omega) else
  omega
theorem closedRow_all (a : Nat) (h : a < 226) : closedRow a = true := by
  if h0 : a < 226 then exact closedG_0 a (by omega) h0 else
  omega
end MD
