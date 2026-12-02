import Ski.FinBTBase
import Ski.FinBTK.Chom0
/-! Generated.  Kernel check `acc2Row`, rows 0..225. -/
namespace MD
theorem acc2B_0 : acc2B 0 57 = true := by decide +kernel
theorem acc2B_57 : acc2B 57 57 = true := by decide +kernel
theorem acc2B_114 : acc2B 114 57 = true := by decide +kernel
theorem acc2B_171 : acc2B 171 55 = true := by decide +kernel
theorem acc2G_0 (a : Nat) (h1 : 0 ≤ a) (h2 : a < 226) : acc2Row a = true := by
  if h0 : a < 57 then exact chunk_get acc2B_0 (by omega) (by omega) else
  if h57 : a < 114 then exact chunk_get acc2B_57 (by omega) (by omega) else
  if h114 : a < 171 then exact chunk_get acc2B_114 (by omega) (by omega) else
  if h171 : a < 226 then exact chunk_get acc2B_171 (by omega) (by omega) else
  omega
theorem acc2Row_all (a : Nat) (h : a < 226) : acc2Row a = true := by
  if h0 : a < 226 then exact acc2G_0 a (by omega) h0 else
  omega
end MD
