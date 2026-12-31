import Greedy.Coverage

/-!
# An eighth-order displacement tail from the single start

For a site and a threshold u, use exactly one deterministic word in the
one-root tree, at nominal width between u/4 and u/2. Its accepted cut
suffices regardless of the other roots or the other sites.
-/

open MeasureTheory GreedyLimits GreedyGeometry GreedyDisplacement GreedyRounding GreedyStarts
noncomputable section
namespace GreedyCoverage

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n k : ℕ} {js : List ℕ} {F : Forest Ω} {p : Params} {a : Ω → ℕ → Site} {C B : ℝ}

def gapBound (C B : ℝ) : ℝ := 2048^8 + B + 2*C*4^8

theorem gapBound_nonneg (hc : 0 ≤ C) (hb : 0 ≤ B) : 0 ≤ gapBound C B := by
  unfold gapBound
  positivity

private theorem containing_cell {x T : ℝ} {m : ℕ}
    (hx : 0 ≤ x) (ht : x < T) (hm : 0 < m) :
    ∃ j < m, |x - ((j:ℝ) + 1/2) * (T/m)| ≤ (T/m)/2 := by
  let l : ℝ := T / m
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hl : 0 < l := div_pos (hx.trans_lt ht) hm'
  have hxl : 0 ≤ x/l := div_nonneg hx hl.le
  have he : (m:ℝ) * l = T := mul_div_cancel₀ T hm'.ne'
  refine ⟨⌊x/l⌋₊,(Nat.floor_lt hxl).mpr ((div_lt_iff₀ hl).mpr (he.symm ▸ ht)),?_⟩
  have hlo := (le_div_iff₀ hl).mp (Nat.floor_le hxl)
  have hhi := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (x/l))
  change |x - ((⌊x/l⌋₊:ℝ) + 1/2)*l| ≤ l/2
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi]

/-- A single start j suffices for displacements up to four times the width of its bins. The place x
and the distance e need not come from a grid. -/
theorem start_tail {j : ℕ} (hj : j ∈ js) (hj0 : 0 < j) (hc : 0 ≤ C)
    (hm : WindowMoments μ F.rule F.bad 8 C 512) (hg : Grows n js F) {x : ℝ} {e : Ω → ℝ}
    (hx : 0 ≤ x) (hx' : x < scale n) (hd : ∀ ω, ∀ t ∈ F.pool ω, e ω ≤ |t-x| + 1)
    {u : ℝ} (hu : 2048 ≤ u) (hs : u/4 * j ≤ scale n) :
    μ.real {ω | u < e ω} ≤ μ.real F.bad + 2*C/(u/4)^8 := by
  let L := u/4
  have hL : 512 ≤ L := by unfold L; linarith
  have hpos : 0 < L := by linarith
  have hj' : 0 < j ∧ L * (j:ℝ) ≤ scale n := ⟨hj0,hs⟩
  let m := bandCount (band n L) j
  let l := scale n / m
  have hmpos : 0 < m := by
    have hband := (bandCount_spec hj'.1 (band_spec hpos hj').2).2
    unfold m
    omega
  obtain ⟨i,hi,hnear⟩ := containing_cell hx hx' hmpos
  obtain ⟨hlo,hhi⟩ := widths hpos hj'
  obtain ⟨root,word,hroot,_,hprob⟩ := cell_probability hm (by decide) hc hj'.1
    (band_spec hpos hj').2 hi (scale n) (hL.trans hlo)
    (F.left j) (F.right j) (hg.roots j hj)
  refine le_trans ?_ (hprob.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hpos 8) (pow_le_pow_left₀ hpos.le hlo 8))))
  refine measureReal_mono ?_
  rintro ω (hmiss : u < e ω) ⟨c,hc',hvalid,hct⟩
  have herr := hd ω c.t (hg.keeps j hj root hroot word ω c hc' hvalid)
  rw [abs_sub_comm] at herr
  have htri := abs_sub_le x (((i:ℝ)+1/2)*l) c.t
  have hl : 1 ≤ l := le_trans (by linarith : (1:ℝ) ≤ L) hlo
  have h64 : 64 / √(√l) ≤ 64 :=
    div_le_self (by norm_num) (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hl))
  have hct' : |((i:ℝ)+1/2)*l - c.t| ≤ 64 := by
    rw [abs_sub_comm]
    exact hct.trans h64
  have hshort : l < 2*(u/4) := hhi
  change |x - ((i:ℝ)+1/2)*l| ≤ l/2 at hnear
  linarith only [herr,htri,hnear,hct',hshort,hu,hmiss]

/-- The start with one bin gives a tail bound at every place and for every distance. -/
theorem one_tail (h1 : 1 ∈ js) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hm : WindowMoments μ F.rule F.bad 8 C 512)
    (hbad : μ.real F.bad ≤ B/(scale n)^8) (hg : Grows n js F) {x : ℝ} {e : Ω → ℝ}
    (hx : 0 ≤ x) (hx' : x < scale n) (he : ∀ ω, e ω ≤ scale n)
    (hd : ∀ ω, ∀ t ∈ F.pool ω, e ω ≤ |t-x| + 1) (u : ℝ) (hu : 512 ≤ u) :
    μ.real {ω | u < e ω} ≤ gapBound C B / u^8 := by
  have hu' : 0 < u := by linarith
  rcases le_total u 2048 with hs | hs
  · apply measureReal_le_one.trans
    apply (le_div_iff₀ (pow_pos hu' 8)).mpr
    rw [one_mul]
    exact (pow_le_pow_left₀ hu'.le hs 8).trans
      ((le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right (by positivity)))
  rcases lt_or_ge u (scale n) with ht | ht
  case inr =>
    have hzero : {ω | u < e ω} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω => not_lt.mpr ((he ω).trans ht)
    rw [hzero, measureReal_empty]
    exact div_nonneg (gapBound_nonneg hc hb) (pow_nonneg hu'.le _)
  refine (start_tail h1 one_pos hc hm hg hx hx' hd hs
    (by rw [Nat.cast_one,mul_one]; linarith)).trans ?_
  have h₁ := hbad.trans (div_le_div_of_nonneg_left hb (pow_pos hu' 8)
    (pow_le_pow_left₀ hu'.le ht.le 8))
  have h₃ : 2*C/(u/4)^8 = 2*C*4^8/u^8 := by
    rw [div_pow]
    field_simp
  rw [h₃]
  apply (add_le_add h₁ le_rfl).trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hu'.le _)
  exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl

/-- The moment exponent is 32 in the deterministic window assumption.
The exceptional probability is charged only once. -/
theorem gap_tail (hn : 0 < n) (h1 : 1 ∈ js) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hm : WindowMoments μ F.rule F.bad 8 C 512)
    (hbad : μ.real F.bad ≤ B/(scale n)^8) (hg : Grows n js F)
    (ha : Approximates n k p F a) (hr : p.r < 1) {i : ℕ} (hi : i < cells n k)
    (he : ∀ ω, (a ω i).e ≤ scale n) (u : ℝ) (hu : 512 ≤ u) :
    μ.real {ω | u < (a ω i).e} ≤ gapBound C B / u^8 := by
  refine one_tail (x := (i:ℝ)*scale n/cells n k) h1 hc hb hm hbad hg
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (scale_pos hn).le) (Nat.cast_nonneg _)) ?_ he ?_ u hu
  · apply (div_lt_iff₀ (show (0:ℝ) < cells n k by exact_mod_cast cells_pos hn k)).mpr
    rw [mul_comm (scale n)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) (scale_pos hn)
  · intro ω t ht
    obtain ⟨hgrid,hdist⟩ := ha ω i hi
    rw [← hgrid]
    linarith only [hdist t ht,hr]

#print axioms gapBound_nonneg
#print axioms gap_tail

end GreedyCoverage
