import Mathlib

/-! # Spline spaces and fits

The words for the folder `SplineRule`, which goes with splines/learning.md.

A spline space is a space of functions on the line, not of classes of functions: the cells are half-open and a
fit needs the values at the observations. The second half of the file proves `exists_represents` and
`FitSpace.pieces`, `FitSpace.smooth`: the fits and the projections exist. -/

open MeasureTheory Set Polynomial
open scoped Finset
noncomputable section
namespace SplineRule
variable {n s : ℕ}

/-! ## Definitions -/

/-- The space of functions on the line. -/
abbrev Fun := ℝ → ℝ

/-- The mean of `v` over the sample. -/
def mean (X : Fin n → ℝ) (v : Fun) : ℝ := (∑ i, v (X i)) / n

/-- ∫ u v over [0,1]. -/
def pair (u v : Fun) : ℝ := ∫ x in (0:ℝ)..1, u x * v x

/-- The loss of `h` as an estimate of `f`, ∫ (h - f)² over [0,1]. -/
def loss (f h : Fun) : ℝ := ∫ x in (0:ℝ)..1, (h x - f x) ^ 2

/-- Separate pieces of order `s` with cuts `Z`. Between two cuts the function is a polynomial of degree below
`s`. The piece at `x` is numbered by the cuts up to `x`, so the cells are [z,z'). -/
def pieces (s : ℕ) (Z : Finset ℝ) : Submodule ℝ Fun where
  carrier := {v | ∃ p : ℕ → ℝ[X], (∀ k, p k ∈ degreeLT ℝ s) ∧ ∀ x, v x = (p #{z ∈ Z | z ≤ x}).eval x}
  add_mem' := by
    rintro u v ⟨p, hp, hu⟩ ⟨q, hq, hv⟩
    exact ⟨fun k => p k + q k, fun k => add_mem (hp k) (hq k), fun x => by simp [hu, hv]⟩
  zero_mem' := ⟨fun _ => 0, fun _ => zero_mem _, fun x => by simp⟩
  smul_mem' := by
    rintro c v ⟨p, hp, hv⟩
    exact ⟨fun k => c • p k, fun k => Submodule.smul_mem _ c (hp k), fun x => by simp [hv]⟩

/-- Smooth splines of order `s` with knots `Z`: separate pieces with `s - 2` continuous derivatives. For
`s = 1` there is no condition, and for `s = 2` these are the continuous lines. -/
def smooth (s : ℕ) (Z : Finset ℝ) : Submodule ℝ Fun where
  carrier := {v | v ∈ pieces s Z ∧ ∀ k : ℕ, k + 2 ≤ s → ContDiff ℝ k v}
  add_mem' hu hv := ⟨add_mem hu.1 hv.1, fun k hk => (hu.2 k hk).add (hv.2 k hk)⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => contDiff_const⟩
  smul_mem' c _ hv := ⟨Submodule.smul_mem _ c hv.1, fun k hk => contDiff_const.smul (hv.2 k hk)⟩

/-- `g` lies in `V` and ∫ g v = ℓ(v) for all `v` in `V`. -/
structure Represents (V : Submodule ℝ Fun) (ℓ : Fun → ℝ) (g : Fun) : Prop where
  mem : g ∈ V
  eq : ∀ v ∈ V, pair g v = ℓ v

/-- `g` is the least squares fit in `V` to the sample: ∫ g v is the mean of `v` over the sample. -/
abbrev IsFit (V : Submodule ℝ Fun) (X : Fin n → ℝ) (g : Fun) : Prop := Represents V (mean X) g

/-- `g` is the projection of `f` on `V`. -/
abbrev IsProj (V : Submodule ℝ Fun) (f g : Fun) : Prop := Represents V (pair f) g

/-- Square integrable on [0,1]. -/
abbrev Square (f : Fun) : Prop := MemLp f 2 (volume.restrict (Icc 0 1))

/-- What we ask of a space: finite dimension, square integrable members, and a member that is zero almost
everywhere on [0,1] is zero on [0,1). -/
structure FitSpace (V : Submodule ℝ Fun) : Prop where
  finite : FiniteDimensional ℝ V
  square : ∀ v ∈ V, Square v
  definite : ∀ v ∈ V, v =ᵐ[volume.restrict (Icc 0 1)] 0 → ∀ x ∈ Ico (0:ℝ) 1, v x = 0

/-! ## Integrals -/

theorem unit_eq : volume.restrict (Icc (0:ℝ) 1) = volume.restrict (Ioc 0 1) :=
  restrict_Ioc_eq_restrict_Icc.symm

theorem Square.mul {u v : Fun} (hu : Square u) (hv : Square v) :
    IntervalIntegrable (fun x => u x * v x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn, ← unit_eq]
  exact hu.integrable_mul hv

theorem Square.int {u : Fun} (hu : Square u) : IntervalIntegrable u volume 0 1 := by
  simpa using hu.mul (v := fun _ => 1) (memLp_const 1)

theorem _root_.ContinuousOn.square {u : Fun} (h : ContinuousOn u (Icc 0 1)) : Square u := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hC))

theorem pair_comm (u v : Fun) : pair u v = pair v u := by simp only [pair, mul_comm]

theorem pair_add_left {u v w : Fun} (hu : Square u) (hv : Square v) (hw : Square w) :
    pair (u + v) w = pair u w + pair v w := by
  simp only [pair, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add (hu.mul hw) (hv.mul hw)

theorem pair_sub_left {u v w : Fun} (hu : Square u) (hv : Square v) (hw : Square w) :
    pair (u - v) w = pair u w - pair v w := by
  simp only [pair, Pi.sub_apply, sub_mul]
  exact intervalIntegral.integral_sub (hu.mul hw) (hv.mul hw)

theorem pair_smul_left (c : ℝ) (u v : Fun) : pair (c • u) v = c * pair u v := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact intervalIntegral.integral_const_mul _ _

theorem loss_pair (f h : Fun) : loss f h = pair (h - f) (h - f) := by
  simp only [loss, pair, sq, Pi.sub_apply]

theorem loss_nonneg (f h : Fun) : 0 ≤ loss f h :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _

theorem loss_comm (f h : Fun) : loss f h = loss h f := by
  simp only [loss]; exact intervalIntegral.integral_congr fun x _ => by ring

/-- A part of ∫ e² is at most the whole. -/
theorem square_part {e : Fun} (he : Square e) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    ∫ x in l..r, e x ^ 2 ≤ ∫ x in (0:ℝ)..1, e x ^ 2 := by
  have h1 : IntervalIntegrable (fun x => e x ^ 2) volume 0 1 := by simpa only [sq] using he.mul he
  exact intervalIntegral.integral_mono_interval hl hlr hr (.of_forall fun _ => sq_nonneg _) h1

/-- The square of a sum. -/
theorem loss_expand {f h : Fun} (hf : Square f) (hh : Square h) :
    loss f h = pair h h - 2 * pair h f + pair f f := by
  rw [loss_pair, pair_sub_left hh hf (hh.sub hf), pair_comm h, pair_comm f,
    pair_sub_left hh hf hh, pair_sub_left hh hf hf, pair_comm f h]
  ring

/-- The pairing is the inner product of L²[0,1]. -/
theorem inner_toLp {u v : Fun} (hu : Square u) (hv : Square v) :
    inner ℝ (hu.toLp u) (hv.toLp v) = pair u v := by
  rw [L2.inner_def, pair, intervalIntegral.integral_of_le zero_le_one, ← unit_eq]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
  rw [h1, h2]; simp [mul_comm]

/-- The square root of the loss is the distance in L²[0,1]. -/
theorem sqrt_loss {f h : Fun} (hf : Square f) (hh : Square h) :
    √(loss f h) = dist (hh.toLp h) (hf.toLp f) := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, loss_pair, ← inner_toLp (hh.sub hf) (hh.sub hf),
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem toLp_zero {u : Fun} (hu : Square u) (h : hu.toLp u = 0) : u =ᵐ[volume.restrict (Icc 0 1)] 0 :=
  hu.coeFn_toLp.symm.trans (h ▸ Lp.coeFn_zero _ _ _)

/-! ## Fits exist -/

theorem FitSpace.mono {V W : Submodule ℝ Fun} (h : FitSpace V) (hW : W ≤ V) : FitSpace W where
  finite := have := h.finite; Submodule.finiteDimensional_of_le hW
  square v hv := h.square v (hW hv)
  definite v hv := h.definite v (hW hv)

/-- **Fits exist.** A functional is represented if it is linear on `V` and vanishes at each member that is
zero on [0,1). -/
theorem FitSpace.exists_represents {V : Submodule ℝ Fun} (hV : FitSpace V) {ℓ : Fun → ℝ}
    (hadd : ∀ u ∈ V, ∀ v ∈ V, ℓ (u + v) = ℓ u + ℓ v) (hsmul : ∀ (c : ℝ), ∀ v ∈ V, ℓ (c • v) = c * ℓ v)
    (hℓ : ∀ v ∈ V, (∀ x ∈ Ico (0:ℝ) 1, v x = 0) → ℓ v = 0) : ∃ g, Represents V ℓ g := by
  have := hV.finite
  let B : V →ₗ[ℝ] Module.Dual ℝ V := LinearMap.mk₂ ℝ (fun u v => pair u v)
    (fun u v w => pair_add_left (hV.square _ u.2) (hV.square _ v.2) (hV.square _ w.2))
    (fun c u v => pair_smul_left c _ _)
    (fun u v w => by
      rw [pair_comm, pair_comm (u : Fun) v, pair_comm (u : Fun) w]
      exact pair_add_left (hV.square _ v.2) (hV.square _ w.2) (hV.square _ u.2))
    (fun c u v => by
      rw [pair_comm, pair_comm (u : Fun) v]; exact pair_smul_left c _ _)
  let L : Module.Dual ℝ V :=
    { toFun := fun v => ℓ v
      map_add' := fun u v => hadd u u.2 v v.2
      map_smul' := fun c v => hsmul c v v.2 }
  have h1 : L ∈ LinearMap.range B.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro v hv
    refine hℓ v v.2 (hV.definite v v.2 ?_)
    have h2 : pair v v = 0 := by
      have := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) v
      simpa [B] using this
    have h3 := hV.square v v.2
    rw [← inner_toLp h3 h3, inner_self_eq_zero] at h2
    exact toLp_zero h3 h2
  obtain ⟨φ, hφ⟩ := h1
  obtain ⟨g, rfl⟩ := (Module.evalEquiv ℝ V).surjective φ
  refine ⟨g, g.2, fun v hv => ?_⟩
  have := LinearMap.congr_fun hφ ⟨v, hv⟩
  rw [pair_comm]
  simpa [B, L] using this

theorem mean_add (X : Fin n → ℝ) (u v : Fun) : mean X (u + v) = mean X u + mean X v := by
  simp [mean, Finset.sum_add_distrib, add_div]

theorem mean_smul (X : Fin n → ℝ) (c : ℝ) (v : Fun) : mean X (c • v) = c * mean X v := by
  simp [mean, ← Finset.mul_sum, mul_div_assoc]

theorem FitSpace.exists_fit {V : Submodule ℝ Fun} (hV : FitSpace V) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) : ∃ g, IsFit V X g :=
  hV.exists_represents (fun _ _ _ _ => mean_add X _ _) (fun _ _ _ => mean_smul X _ _) fun v _ h => by
    simp [mean, h _ (hX _)]

theorem FitSpace.exists_proj {V : Submodule ℝ Fun} (hV : FitSpace V) {f : Fun} (hf : Square f) :
    ∃ g, IsProj V f g := by
  refine hV.exists_represents (fun u hu v hv => ?_) (fun c v hv => ?_) fun v hv h => ?_
  · rw [pair_comm f, pair_comm f, pair_comm f]
    exact pair_add_left (hV.square _ hu) (hV.square _ hv) hf
  · rw [pair_comm f, pair_comm f]; exact pair_smul_left c v f
  · rw [pair, intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) zero_le_one fun x hx => by
      simp [h x ⟨hx.1.le, hx.2⟩]]
    simp

/-- The least squares fit in `V` to the sample. It exists if `V` is a fit space and the observations are in
[0,1), see `isFit_fit`. It is unique on [0,1). -/
def fit (V : Submodule ℝ Fun) (X : Fin n → ℝ) : Fun :=
  open Classical in if h : ∃ g, IsFit V X g then h.choose else 0

/-- The projection of `f` on `V`, see `isProj_proj`. -/
def proj (V : Submodule ℝ Fun) (f : Fun) : Fun :=
  open Classical in if h : ∃ g, IsProj V f g then h.choose else 0

theorem isFit_fit {V : Submodule ℝ Fun} (hV : FitSpace V) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) : IsFit V X (fit V X) := by
  have h := hV.exists_fit hX
  rw [fit, dite_eq_left h]; exact h.choose_spec

theorem isProj_proj {V : Submodule ℝ Fun} (hV : FitSpace V) {f : Fun} (hf : Square f) :
    IsProj V f (proj V f) := by
  have h := hV.exists_proj hf
  rw [proj, dite_eq_left h]; exact h.choose_spec

theorem fit_mem (V : Submodule ℝ Fun) (X : Fin n → ℝ) : fit V X ∈ V := by
  rw [fit]; split_ifs with h
  · exact h.choose_spec.mem
  · exact zero_mem _

/-- A represented functional has one representing function on [0,1). -/
theorem Represents.unique {V : Submodule ℝ Fun} (hV : FitSpace V) {ℓ : Fun → ℝ} {g h : Fun}
    (hg : Represents V ℓ g) (hh : Represents V ℓ h) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : g x = h x := by
  have hm := sub_mem hg.mem hh.mem
  have h3 := hV.square _ hm
  have h2 : pair (g - h) (g - h) = 0 := by
    rw [pair_sub_left (hV.square _ hg.mem) (hV.square _ hh.mem) h3, hg.eq _ hm, hh.eq _ hm, sub_self]
  rw [← inner_toLp h3 h3, inner_self_eq_zero] at h2
  exact sub_eq_zero.mp (hV.definite _ hm (toLp_zero h3 h2) x hx)

/-! ## Spline spaces are fit spaces -/

theorem count_mono (Z : Finset ℝ) : Monotone fun x : ℝ => #{z ∈ Z | z ≤ x} := fun x y h =>
  Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩

theorem count_lt {Z : Finset ℝ} {z x : ℝ} (hz : z ∈ Z) :
    #{t ∈ Z | t ≤ x} < #{t ∈ Z | t ≤ z} ↔ x < z := by
  refine ⟨fun h => lt_of_not_ge fun h1 => h.not_ge (count_mono Z h1), fun h => ?_⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨z, by simp [hz], by simp [h]⟩)
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, ht.2.trans h.le⟩

theorem pieces_finite (s : ℕ) (Z : Finset ℝ) : FiniteDimensional ℝ (pieces s Z) := by
  have : Module.Finite ℝ (degreeLT ℝ s) := Module.Finite.equiv (degreeLTEquiv ℝ s).symm
  let T : (Fin (#Z + 1) → degreeLT ℝ s) →ₗ[ℝ] Fun :=
    { toFun := fun p x => (p ⟨#{z ∈ Z | z ≤ x}, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩ : ℝ[X]).eval x
      map_add' := fun p q => by funext x; simp
      map_smul' := fun c p => by funext x; simp }
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range T) ?_
  rintro v ⟨p, hp, hv⟩
  exact ⟨fun k => ⟨p k, hp k⟩, funext fun x => (hv x).symm⟩

theorem pieces_square {Z : Finset ℝ} {v : Fun} (hv : v ∈ pieces s Z) : Square v := by
  obtain ⟨p, -, hv⟩ := hv
  have hm : Measurable v := by
    have h1 : Measurable fun y : ℕ × ℝ => (p y.1).eval y.2 :=
      measurable_from_prod_countable_right fun k => (p k).continuous.measurable
    rw [show v = fun x => (p #{z ∈ Z | z ≤ x}).eval x from funext hv]
    exact h1.comp ((count_mono Z).measurable.prodMk measurable_id)
  have hc : Continuous fun x => ∑ k ∈ Finset.range (#Z + 1), |(p k).eval x| :=
    continuous_finsetSum _ fun k _ => (p k).continuous.abs
  refine MemLp.mono hc.continuousOn.square hm.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [hv x, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  exact Finset.single_le_sum (f := fun k => |(p k).eval x|) (fun k _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)))

/-- To the right of each point there is a stretch without cuts. -/
theorem exists_stretch (Z : Finset ℝ) {x : ℝ} (hx : x < 1) :
    ∃ b, x < b ∧ b ≤ 1 ∧ ∀ y ∈ Ico x b, #{z ∈ Z | z ≤ y} = #{z ∈ Z | z ≤ x} := by
  let W := insert 1 {z ∈ Z | x < z}
  have hW : W.Nonempty := ⟨1, by simp [W]⟩
  refine ⟨W.min' hW, ?_, W.min'_le 1 (by simp [W]), fun y hy => ?_⟩
  · refine (Finset.lt_min'_iff _ _).mpr fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · exact (Finset.mem_filter.mp hz).2
  · congr 1
    refine Finset.filter_congr fun z hz => ⟨fun h => ?_, fun h => h.trans hy.1⟩
    by_contra! h1
    exact (hy.2.trans_le (W.min'_le z (by simp [W, hz, h1]))).not_ge h

/-- **Separate pieces.** -/
theorem FitSpace.pieces (s : ℕ) (Z : Finset ℝ) : FitSpace (pieces s Z) where
  finite := pieces_finite s Z
  square _ hv := pieces_square hv
  definite := by
    rintro v ⟨p, -, hv⟩ h0 x hx
    obtain ⟨b, hxb, hb, h1⟩ := exists_stretch Z hx.2
    set q := p #{z ∈ Z | z ≤ x}
    have h2 : (fun y => q.eval y) =ᵐ[volume.restrict (Ioo x b)] fun _ => 0 := by
      have h3 := ae_restrict_of_ae_restrict_of_subset
        (show Ioo x b ⊆ Icc 0 1 from fun y hy => ⟨hx.1.trans hy.1.le, hy.2.le.trans hb⟩) h0
      filter_upwards [h3, ae_restrict_mem measurableSet_Ioo] with y h4 hy
      rwa [hv y, h1 y ⟨hy.1.le, hy.2⟩] at h4
    have h5 := Measure.eqOn_open_of_ae_eq h2 isOpen_Ioo q.continuous.continuousOn continuousOn_const
    have h6 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot _ ((Ioo_infinite hxb).mono h5)
    rw [hv x]
    change q.eval x = 0
    rw [h6, eval_zero]

/-- **Smooth splines.** -/
theorem FitSpace.smooth (s : ℕ) (Z : Finset ℝ) : FitSpace (smooth s Z) :=
  (FitSpace.pieces s Z).mono fun _ h => h.1

end SplineRule
