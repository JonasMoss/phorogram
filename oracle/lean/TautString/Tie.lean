module

public import TautString.Basic
public import PhiFinite.OneSide
public import PhiFinite.LongMax

/-! # Two maxima of a normal walk are rarely close

`tie_prob`: the maximum of a walk with drift over indices up to a and the maximum over indices from
b > a on differ by at most t with probability at most (2t+1)/√(b-a). The increments between a and b
are independent of the rest and have a bounded density. `stay_low`: a walk with drift rarely stays
below a small height from the start on. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (sig sig_le sig_sum sig_forall sig_indep neg_prob comp_prob)

/-- The unit intervals that cover an interval of length 2t. -/
theorem tie_prob {a b : ℕ} (hab : a < b) (d : ℕ → ℝ) {I J : Finset ℕ} (hI : I.Nonempty)
    (hJ : J.Nonempty) (hIa : ∀ i ∈ I, i ≤ a) (hJb : ∀ j ∈ J, b ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    gaussLaw.real {g | |J.sup' hJ (fun j => psum g j + d j) -
      I.sup' hI (fun i => psum g i + d i)| ≤ t} ≤ (2*t+2)/√((b:ℝ)-a) := by
  let S : Set ℕ := {l | l ∉ Finset.Ico a b}
  let φ (g : ℕ → ℝ) : ℝ := J.sup' hJ (fun j => psum g j - psum g b + d j) -
      I.sup' hI (fun i => psum g i - psum g a + d i)
  have hS (l : ℕ) (h : l < a ∨ b ≤ l) : l ∈ S := fun h' => by
    rw [Finset.mem_Ico] at h'; omega
  have hφ : Measurable[sig S] φ := by
    have h1 : Measurable[sig S] fun g : ℕ → ℝ => J.sup' hJ fun j => psum g j - psum g b + d j := by
      have := @Finset.measurable_sup' ℝ _ (ℕ → ℝ) (sig S) _ _ _ _ hJ
        (fun j (g : ℕ → ℝ) => psum g j - psum g b + d j) fun j hj =>
          (measurable_add_const (d j)).comp
            (walk_sig (S := S) (hJb j hj) fun l hl _ => hS l (.inr hl))
      convert this using 1
      ext g; rw [Finset.sup'_apply]
    have h2 : Measurable[sig S] fun g : ℕ → ℝ => I.sup' hI fun i => psum g i - psum g a + d i := by
      have := @Finset.measurable_sup' ℝ _ (ℕ → ℝ) (sig S) _ _ _ _ hI
        (fun i (g : ℕ → ℝ) => psum g i - psum g a + d i) fun i hi => by
          have h3 := walk_sig (S := S) (hIa i hi) fun l _ hl => hS l (.inl hl)
          have h4 := (measurable_add_const (d i)).comp (measurable_neg.comp h3)
          convert h4 using 1
          ext g; simp [Function.comp]
      convert this using 1
      ext g; rw [Finset.sup'_apply]
    exact h1.sub h2
  have key (g : ℕ → ℝ) : J.sup' hJ (fun j => psum g j + d j) - I.sup' hI (fun i => psum g i + d i)
      = φ g + ∑ l ∈ Finset.Ico a b, g l := by
    have h1 : J.sup' hJ (fun j => psum g j + d j) =
        J.sup' hJ (fun j => psum g j - psum g b + d j) + psum g b := by
      rw [Finset.sup'_add]; congr 1; ext j; ring
    have h2 : I.sup' hI (fun i => psum g i + d i) =
        I.sup' hI (fun i => psum g i - psum g a + d i) + psum g a := by
      rw [Finset.sup'_add]; congr 1; ext j; ring
    rw [h1, h2, ← psum_sub g hab.le]; simp only [φ]; ring
  let N := ⌈2*t⌉₊
  have hsub : {g | |J.sup' hJ (fun j => psum g j + d j) -
      I.sup' hI (fun i => psum g i + d i)| ≤ t} ⊆ ⋃ p ∈ Finset.range (N+1),
        {g : ℕ → ℝ | g ∈ univ ∧ φ g + ∑ l ∈ Finset.Ico a b, g l ∈ Icc (-t+p) (-t+p+1)} := by
    intro g hg
    change |_| ≤ t at hg
    rw [key, abs_le] at hg
    set y := φ g + ∑ l ∈ Finset.Ico a b, g l
    simp only [mem_iUnion]
    refine ⟨⌊y+t⌋₊, ?_, trivial, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Nat.floor_le_floor (by linarith)).trans (Nat.floor_le_ceil _)
    · linarith [Nat.floor_le (show 0 ≤ y+t by linarith)]
    · linarith [(Nat.lt_floor_add_one (y+t)).le]
  have hc : ((Finset.Ico a b).card : ℝ) = b - a := by
    rw [Nat.card_Ico, Nat.cast_sub hab.le]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun (p : ℕ) _ => unit_prob (S := S) (s := Finset.Ico a b)
    (fun l hl h => h hl) (by rw [Nat.card_Ico]; omega) MeasurableSet.univ hφ (-t+p)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, probReal_univ, one_mul, hc, mul_one_div]
  have h3 : (N:ℝ) ≤ 2*t+1 := (Nat.ceil_lt_add_one (by linarith)).le
  gcongr
  push_cast; linarith

/-- After the index b the walk stays below a small height for J steps. -/
theorem stay_low : ∃ C : ℝ, 0 < C ∧ ∀ (b J : ℕ) (μ y : ℝ), 1 ≤ J → |μ| * √J ≤ 1 → 0 ≤ y →
    gaussLaw.real {g | ∀ j ∈ Finset.Icc 1 J, psum g (b+j) - psum g b ≤ y + μ*j} ≤
      C * (1 + y) / √J := by
  obtain ⟨C, hC, h⟩ := stay_side
  refine ⟨C, hC, fun b J μ y hJ hμ hy => ?_⟩
  refine le_of_eq_of_le ?_ (h J μ y hJ hμ hy)
  have hm := Up_meas μ y J
  change _ = gaussLaw.real (Up μ y J)
  have hm' : MeasurableSet {g : ℕ → ℝ | (fun l => -g l) ∈ Up μ y J} :=
    hm.preimage (by fun_prop : Measurable fun (g : ℕ → ℝ) l => -g l)
  rw [← neg_prob hm, ← comp_prob (σ := fun l => b + l) (add_right_injective b) hm']
  congr 1
  ext g
  refine forall₂_congr fun j _ => ?_
  have h1 : psum g (b+j) - psum g b = ∑ l ∈ Finset.range j, g (b+l) := by
    rw [psum_sub g (Nat.le_add_right b j), Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have h2 : psum (fun l => -g (b+l)) j = -∑ l ∈ Finset.range j, g (b+l) := by simp [psum]
  rw [h1, drift, h2]
  constructor <;> intro h <;> linarith

/-- Shifted form of `walk_max`. -/
theorem walk_max_from {t : ℝ} (ht : 0 ≤ t) (b N : ℕ) :
    gaussLaw.real {g | ∃ d ≤ N, t < |psum g (b+d) - psum g b|} ≤ 4 * Real.exp (-t^2/(2*N)) := by
  refine le_of_eq_of_le ?_ (walk_max ht N)
  have hm : MeasurableSet {g : ℕ → ℝ | ∃ d ≤ N, t < |psum g d|} := by
    have e : {g : ℕ → ℝ | ∃ d ≤ N, t < |psum g d|} = ⋃ d, ⋃ _ : d ≤ N, {g | t < |psum g d|} := by
      ext g; simp
    rw [e]
    exact MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (psum_measurable d))
  rw [← comp_prob (σ := fun l => b + l) (add_right_injective b) hm]
  congr 1
  ext g
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [psum_sub g (Nat.le_add_right b j), Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]; rfl

end OracleCount.TautString
