module
public import GridCounts.LongGrid
import Mathlib.Tactic

/-! # Tiling one interval with equal grid windows

For oracle/notes/ratio-one-general.md, §2. Round the width once.
The uncovered part at the left costs at most one grid spacing,
and the part at the right at most one window. Empty families are allowed.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem long_grid_tiles {h d : ℝ} (hh : 0 < h) (hd : 0 < d)
    (hs : d ∈ latticeSites 0 h) (a l r : ℝ) :
    ∃ (k : ℕ) (L : Fin k → ℝ),
      (∀ i, L i ∈ latticeSites a h ∧ L i+d ∈ latticeSites a h ∧ l ≤ L i ∧ L i+d ≤ r) ∧
      (∀ i j, i < j → L i+d ≤ L j) ∧
      Icc (l+h) (r-d) ⊆ ⋃ i, Icc (L i) (L i+d) := by
  obtain ⟨y,hy,hl,hr⟩ := long_grid_right a l hh
  have hsites (j : ℕ) : y+j*d ∈ latticeSites a h := by
    obtain ⟨m,hm⟩ := hy
    obtain ⟨b,hb⟩ := hs
    refine ⟨m+j*b,?_⟩
    rw [← hm,← hb]
    push_cast
    ring
  let k := ⌊(r-y)/d⌋₊
  refine ⟨k,fun i => y+i.val*d,?_,?_,?_⟩
  · intro i
    have he := hsites (i.val+1)
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc] at he
    have hb : (i.val:ℝ)+1 ≤ (r-y)/d := by
      simpa using (Nat.le_floor_iff' (Nat.add_one_ne_zero _)).mp
        (show i.val+1 ≤ k from i.isLt)
    exact ⟨hsites i,he,hl.trans (le_add_of_nonneg_right (by positivity)),
      by linarith only [(le_div_iff₀ hd).mp hb]⟩
  · intro i j hij
    have hle : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    linarith only [mul_le_mul_of_nonneg_right hle hd.le]
  · intro t ht
    let i := ⌊(t-y)/d⌋₊
    have hi := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg
      (sub_nonneg.mpr (hr.trans ht.1)) hd.le))
    have hlt : i+1 ≤ k := by
      refine Nat.le_floor ((le_div_iff₀ hd).mpr ?_)
      push_cast
      unfold i
      linarith only [hi,ht.2]
    refine mem_iUnion.mpr ⟨⟨i,hlt⟩,?_⟩
    change t ∈ Icc (y+(i:ℝ)*d) (y+(i:ℝ)*d+d)
    have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((t-y)/d))
    unfold i
    exact ⟨by linarith only [hi],by linarith only [hu]⟩

end OracleCount.GridCone
