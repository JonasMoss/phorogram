module

public import RegularSecond.Aggregate.PhaseCurvature
public import RegularSecond.Aggregate.PhaseFew
public import RegularSecond.LineSpline.LowRate

/-! # Polynomial separation of exceptional counts from the central minimum -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline

variable {f v f' : ℝ → ℝ} {C : ℝ}

/-- Polynomial control of the outer probability of failure. -/
def PolyLikely (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ P n X} ≤ ENNReal.ofReal ((n:ℝ)^(-α))

variable {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop}

theorem PolyLikely.mono (h : PolyLikely f P)
    (hsub : ∀ᶠ n : ℕ in atTop, ∀ X, P n X → Q n X) : PolyLikely f Q := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [h,hsub] with n hn hs
  refine (measure_mono ?_).trans hn
  exact fun X hX hP => hX (hs X hP)

theorem PolyLikely.and (h : PolyLikely f P) (g : PolyLikely f Q) :
    PolyLikely f fun n X => P n X ∧ Q n X := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  have hd : 0 < min a b := by positivity
  refine ⟨_,half_pos hd,?_⟩
  filter_upwards [h,g,LineH1.absorb_power 2 hd,eventually_ge_atTop 1] with n hp hq ht hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add hp hq).trans ?_))
  · intro X hX
    by_cases hx : P n X
    · exact .inr fun hy => hX ⟨hx,hy⟩
    · exact .inl hx
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ ht
    rw [two_mul]
    exact add_le_add (rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_left _ _)))
      (rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_right _ _)))

theorem poly_finset {ι : Type} (s : Finset ι) (P : ι → ∀ n : ℕ, (Fin n → ℝ) → Prop)
    (h : ∀ i ∈ s, PolyLikely f (P i)) : PolyLikely f fun n X => ∀ i ∈ s, P i n X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,.of_forall fun n => by simp⟩
  | @insert i s hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).and
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))).mono ?_
    exact .of_forall fun n X hx j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hx.1
      · exact hx.2 _ hj

/-- A phase-zero witness in the paper window beats all eight phases of every
flagged count, even if a different phase detected the count. -/
def separated (f v : ℝ → ℝ) (J : ℕ → Prop) (n : ℕ) (X : Fin n → ℝ) : Prop :=
  ∃ k ∈ window (LineSpline.pr v) (1/100) n, k ∈ menu n ∧ ∀ m, J m → ∀ p : Fin 8,
    lossAt f k X + 1/100 * lineScale f v n < loss f (1/m) (edge m p) X

theorem separation_of_noise (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f') (J : ℕ → ℕ → Prop)
    (hw : ∀ᶠ n : ℕ in atTop, ∀ m, J n m → m ∈ window (LineSpline.pr v) (1/20) n)
    (h : PolyLikely f fun n X => ∀ m, J n m → ∀ p : Fin 8,
      risk f n (1/m) (edge m p) - 96/100 * lineScale f f' n ≤ loss f (1/m) (edge m p) X) :
    PolyLikely f fun n X => separated f v (J n) n X := by
  have hl := low_rate domain hf (U := univ) (by simpa using D) hv (by simp)
  refine (PolyLikely.and hl h).mono ?_
  filter_upwards [hw,near_menu D.energy_pos, window_near D.energy_pos (by norm_num : (1/100:ℝ) < 1/4),
    near_risk hf hs D hv (by norm_num : (0:ℝ) < 1/100),
    window_near D.energy_pos (by norm_num : (1/20:ℝ) < 1/4),line_pos D,eventually_gt_atTop 0]
    with n hw hmenu hnear hr hn hg h0 X hx
  obtain ⟨⟨k,hk,hkw,hkl⟩,hb⟩ := hx
  refine ⟨k,hkw,hmenu k (hnear k hkw),?_⟩
  intro m hm p
  have hc := hn m (hw m hm)
  have hp : (0:ℝ) < m := by exact_mod_cast CloseTo.pos D.energy_pos h0 hc
  have hgap := gap_nonneg D.energy_pos h0 hp
  unfold gap at hgap
  have hlow := (abs_le.mp (hr m hc (edge m p))).1
  have hnoise := hb m hm p
  rw [← scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv] at hkl hnoise
  linarith

/-- Section 3 for any deterministic short list. In particular the list can be
chosen by a Fourier estimate external to the probability argument. -/
theorem short_list_rate (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f') (S : ℕ → Finset ℕ)
    (hw : ∀ᶠ n : ℕ in atTop, S n ⊆ window (LineSpline.pr v) (1/20) n)
    (hc : ∀ᶠ n : ℕ in atTop, ((S n).card : ℝ) ≤ bestCount (LineSpline.pr v) n ^ (13/20 : ℝ)) :
    PolyLikely f fun n X => separated f v (fun m => m ∈ S n) n X := by
  refine separation_of_noise hf hs D hv _ (hw.mono fun _ hn _ hm => hn hm) ?_
  let P (p : Fin 8) (n : ℕ) (X : Fin n → ℝ) := ∀ m ∈ S n,
    risk f n (1/m) (edge m p) - 96/100 * lineScale f f' n ≤ loss f (1/m) (edge m p) X
  refine (poly_finset Finset.univ P ?_).mono (.of_forall fun n X h m hm p =>
    h p (Finset.mem_univ p) m hm)
  intro p _
  obtain ⟨a,ha,h⟩ := Moving.list_rate (fun m => edge m p) hf D hv
  refine ⟨a,ha,?_⟩
  filter_upwards [hw,hc,h] with n hn hc h
  exact h _ hn hc

/-- Union over the frozen pilot multipliers and every detecting phase. -/
def exceptional (v : ℝ → ℝ) (C : ℝ) (n m : ℕ) : Prop :=
  ∃ a ∈ lineMultipliers, ∃ q : Fin 8, m ∈ Moving.bad (fun k => edge k q) v C a⁻¹ n

theorem exceptional_rate (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f') :
    PolyLikely f fun n X => separated f v (exceptional v C n) n X := by
  refine separation_of_noise hf hs D hv _ (.of_forall ?_) ?_
  · rintro n m ⟨a,_,q,hm⟩
    exact ((Moving.mem_bad _).mp hm).1
  let P (a : ℝ) (q p : Fin 8) (n : ℕ) (X : Fin n → ℝ) :=
    ∀ m ∈ Moving.bad (fun k => edge k q) v C a⁻¹ n,
      risk f n (1/m) (edge m p) - 96/100 * lineScale f f' n ≤ loss f (1/m) (edge m p) X
  have hall : PolyLikely f fun n X => ∀ a ∈ lineMultipliers, ∀ q ∈ (Finset.univ : Finset (Fin 8)),
      ∀ p ∈ (Finset.univ : Finset (Fin 8)), P a q p n X := by
    apply poly_finset lineMultipliers
    intro a ha
    have hp : 0 < a := by
      simp only [lineMultipliers, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num
    apply poly_finset Finset.univ
    intro q _
    refine poly_finset Finset.univ (P a q) fun p _ => ?_
    exact Moving.bad_rate (fun k => edge k p) (fun k => edge k q) hf (inv_pos.mpr hp) D hv
  refine hall.mono (.of_forall ?_)
  rintro n X h m ⟨a,ha,q,hm⟩ p
  exact h a ha q (Finset.mem_univ _) p (Finset.mem_univ _) m hm

/-- Equation (3) for deterministic count lists in the paper window. The
comparison with every central grid avoids a convention for empty minima. -/
theorem exceptional_probability (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (J : ℕ → Finset ℕ)
    (hw : ∀ᶠ n : ℕ in atTop, ∀ m ∈ J n,
      |(m:ℝ) - lineCount f' n| ≤ lineCount f' n ^ (3/4 + 1/100 : ℝ))
    (hc : ∀ᶠ n : ℕ in atTop, ((J n).card : ℝ) ≤ lineCount f' n ^ (13/20 : ℝ)) :
    ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      sampleLaw f n {X | ∃ m ∈ J n, ∃ p : Fin 8, ∀ k ∈ menu n,
        |(k:ℝ) - lineCount f' n| ≤ lineCount f' n ^ (3/4 + 1/100 : ℝ) → ∀ q : Fin 8,
        loss f (1/m) (edge m p) X ≤ loss f (1/k) (edge k q) X + 1/100 * lineScale f f' n} ≤
      ENNReal.ofReal ((n:ℝ)^(-α)) := by
  obtain ⟨v,C,D,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  have eq (n : ℕ) : bestCount (LineSpline.pr v) n = lineCount f' n :=
    (pr_count v n).trans (LineSpline.count_congr hv n)
  have hwin : ∀ᶠ n : ℕ in atTop, J n ⊆ window (LineSpline.pr v) (1/20) n := by
    filter_upwards [hw,(tendsto_bestCount D.energy_pos).eventually_ge_atTop 1] with n hn h1
    intro m hm
    rw [mem_window,eq]
    rw [eq] at h1
    exact (hn m hm).trans (rpow_le_rpow_of_exponent_le h1 (by norm_num))
  obtain ⟨α,hα,h⟩ := short_list_rate hf hs D hv J hwin (by simpa only [eq] using hc)
  refine ⟨α,hα,?_⟩
  filter_upwards [h] with n hn
  refine (measure_mono ?_).trans hn
  rintro X ⟨m,hm,p,hp⟩ ⟨k,hk,hkm,hl⟩
  rw [mem_window,eq] at hk
  have ht := hp k hkm hk 0
  rw [show edge k 0 = 0 by simp [edge],
    ← scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv] at ht
  exact (hl m hm p).not_ge ht

end OracleCount.RegularSecond.Aggregate.Phases
