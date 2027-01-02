module
public import Penalised.FastEventCoeff
public import Penalised.FastRawTransfer
import Mathlib.Tactic

/-! Frozen tile weights for the two probability comparisons. Uniform
continuity is needed only on the closed slope, so no regularity across
the boundary of a slope is imposed. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawBracket
open Real Set ScanBlocks EventCoeff

def plus (v : ℝ → ℝ) (ξ y : ℝ) := v y + ξ

def minus (v : ℝ → ℝ) (ξ y : ℝ) := max 0 (v y - ξ)

def a₁ (r : ℝ → ℝ) (η y : ℝ) := kappa (r y) - 6*cStar*η

def a₂ (r : ℝ → ℝ) (η y : ℝ) := kappa (r y) + 6*cStar*η

variable {v r : ℝ → ℝ} {p q M R x y ε ξ δ η : ℝ}

theorem kappa_nonneg (hx : 0 ≤ x) : 0 ≤ kappa x :=
  div_nonneg hx (by positivity)

theorem kappa_mono (h : x ≤ y) : kappa x ≤ kappa y :=
  div_le_div_of_nonneg_right h (by positivity)

theorem a₁_nonneg (hη : 0 ≤ η) (h : 10*η ≤ r y) : 0 ≤ a₁ r η y := by
  rw [a₁,kappa_eq]
  linarith only [mul_le_mul_of_nonneg_left h star_pos.le,mul_nonneg star_pos.le hη]

theorem coefficients (hr : r y ≤ R) (hη : η ∈ Icc (0:ℝ) 1) (h : 10*η ≤ r y) :
    a₁ r η y ∈ Icc 0 (kappa R + 6*cStar) ∧
      a₂ r η y ∈ Icc 0 (kappa R + 6*cStar) := by
  have ha := a₁_nonneg hη.1 h
  have hle : a₁ r η y ≤ a₂ r η y := by
    unfold a₁ a₂
    linarith only [mul_nonneg star_pos.le hη.1]
  have hb : a₂ r η y ≤ kappa R + 6*cStar :=
    add_le_add (kappa_mono hr) (mul_le_of_le_one_right
      (mul_nonneg (by norm_num) star_pos.le) hη.2)
  exact ⟨⟨ha,hle.trans hb⟩,ha.trans hle,hb⟩

/-- Both inequalities for a single point x charged to a tile at y. -/
structure Bounds (v r : ℝ → ℝ) (M ε ξ η x y : ℝ) : Prop where
  plus_mem : plus v ξ y ∈ Icc 0 (M+1)
  minus_mem : minus v ξ y ∈ Icc 0 (M+1)
  le_plus : v x ≤ plus v ξ y
  minus_le : minus v ξ y ≤ v x
  upper : plus v ξ y * a₂ r η y ≤ v x * kappa (r x) + ε
  lower : 0 ≤ a₁ r η y →
    max 0 (v x * kappa (r x) - ε) ≤ minus v ξ y * a₁ r η y

theorem Bounds.lower_of_spacing (h : Bounds v r M ε ξ η x y)
    (hη : 0 ≤ η) (hr : 10*η ≤ r y) :
    max 0 (v x * kappa (r x) - ε) ≤ minus v ξ y * a₁ r η y :=
  h.lower (a₁_nonneg hη hr)

/-- The padding is uniform over slope pieces with the same two bounds.
The absolute values keep this expression positive even on an empty slope. -/
def factor (M R : ℝ) := 1 + |kappa R| + (|M|+1)*(6*cStar)
def padding (M R ε : ℝ) := min 1 (ε/2 / factor M R)

theorem factor_pos (M R : ℝ) : 0 < factor M R := by
  have := star_pos
  unfold factor
  positivity

theorem padding_mem (M R : ℝ) (he : 0 < ε) : padding M R ε ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min zero_lt_one (div_pos (half_pos he) (factor_pos M R)),min_le_left ..⟩

private theorem error {u t : ℝ} (hξ : 0 ≤ ξ) (hpad : ξ ≤ padding M R ε)
    (hη : η ≤ ξ) (hu : u ∈ Icc 0 (M+1)) (ht : t ≤ ξ) (hr : r y ∈ Icc 0 R) :
    t*kappa (r y) + u*(6*cStar*η) ≤ ε/2 := by
  have hs := star_pos
  have hx := (le_div_iff₀ (factor_pos M R)).mp (hpad.trans (min_le_right ..))
  calc
    _ ≤ ξ*|kappa R| + (|M|+1)*(6*cStar*ξ) := by
      refine add_le_add (mul_le_mul ht ((kappa_mono hr.2).trans (le_abs_self _))
        (kappa_nonneg hr.1) hξ) ?_
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη (by positivity)) hu.1).trans
        (mul_le_mul_of_nonneg_right (hu.2.trans (add_le_add_left (le_abs_self _) _)) (by positivity))
    _ ≤ ξ*factor M R := by unfold factor; linarith only [hξ]
    _ ≤ _ := hx

theorem point (hx : 0 ≤ v x) (hy : v y ∈ Icc 0 M) (hr : r y ∈ Icc 0 R)
    (hξ : 0 ≤ ξ) (hpad : ξ ≤ padding M R ε) (hη : η ≤ ξ)
    (hv : |v x-v y| ≤ ξ) (hp : |v x*kappa (r x)-v y*kappa (r y)| ≤ ε/2) :
    Bounds v r M ε ξ η x y := by
  have up : plus v ξ y ∈ Icc 0 (M+1) :=
    ⟨add_nonneg hy.1 hξ,add_le_add hy.2 (hpad.trans (min_le_left ..))⟩
  have lo : minus v ξ y ∈ Icc 0 (M+1) :=
    ⟨le_max_left ..,max_le (up.1.trans up.2) ((sub_le_self _ hξ).trans
      ((le_add_of_nonneg_right hξ).trans up.2))⟩
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  refine ⟨up,lo,by unfold plus; linarith only [hv₂],max_le hx (by linarith only [hv₁]),?_,?_⟩
  · have hu := error hξ hpad hη up le_rfl hr
    unfold plus a₂ at *
    linarith only [hu,hp₁]
  intro ha
  refine max_le (mul_nonneg lo.1 ha) ?_
  have hm : v y - minus v ξ y ≤ ξ := by
    linarith only [show v y-ξ ≤ minus v ξ y from le_max_right ..]
  have hl := error hξ hpad hη lo hm hr
  unfold a₁
  linarith only [hl,hp₂]

/-- The same radius works for all η up to the chosen padding. -/
theorem uniform (hv : ContinuousOn v (Icc p q)) (hr : ContinuousOn r (Icc p q))
    (hm : ∀ t ∈ Icc p q, v t ∈ Icc 0 M) (hR : ∀ t ∈ Icc p q, r t ∈ Icc 0 R)
    (he : 0 < ε) :
    ∃ ξ ∈ Ioc (0:ℝ) 1, ∃ δ > (0:ℝ), ∃ η₀ ∈ Ioc (0:ℝ) 1,
      ∀ η ∈ Icc 0 η₀, ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |x-y| ≤ δ →
        Bounds v r M ε ξ η x y := by
  have hk : ContinuousOn (fun x => v x*kappa (r x)) (Icc p q) :=
    hv.mul (hr.div_const _)
  have hξ := padding_mem M R he
  obtain ⟨a,ha,ha'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) _ hξ.1
  obtain ⟨b,hb,hb'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hk) _ (half_pos he)
  refine ⟨_,hξ,min a b/2,half_pos (lt_min ha hb),_,hξ,fun η hη x hx y hy hxy => ?_⟩
  rw [← Real.dist_eq] at hxy
  have hd := hxy.trans_lt (half_lt_self (lt_min ha hb))
  refine point (hm x hx).1 (hm y hy) (hR y hy) hξ.1.le le_rfl hη.2 ?_ ?_
  · exact (Real.dist_eq ..) ▸ (ha' x hx y hy (lt_min_iff.mp hd).1).le
  exact (Real.dist_eq ..) ▸ (hb' x hx y hy (lt_min_iff.mp hd).2).le

open RawLattice EventPhase

theorem tile {h τ s B : ℝ} {k : ℤ} {I : Set ℝ}
    (hb : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |x-y| ≤ δ → Bounds v r M ε ξ η x y)
    (hh : 0 < h) (ht : 0 < τ) (hB : 0 ≤ B) (hd : h*τ ≤ δ)
    (hk : k ∈ eligible h τ s p q B) (hi : I ⊆ Ioo 0 τ)
    (hx : (x-origin h τ s k)/h ∈ I) : Bounds v r M ε ξ η x (origin h τ s k) := by
  have hin := (mem_eligible.mp hk).2.tile hh hB
  obtain ⟨hl,hu⟩ := EventPhase.inside hh hi hx
  refine hb x (hin ⟨hl.le,hu.le⟩) _ (hin (left_mem_Icc.mpr
    (le_add_of_nonneg_right (mul_nonneg hh.le ht.le)))) ?_
  rw [abs_of_pos (sub_pos.mpr hl)]
  linarith only [hu,hd]

/-- Use a slope-supported weight without needing its extension to be continuous. -/
theorem weight (hv : ContinuousOn v (Icc p q)) (hM : 0 ≤ M)
    (hm : ∀ x ∈ Icc p q, v x ∈ Icc 0 M) :
    RawTransfer.Weight p q M ((Icc p q).indicator v) := by
  classical
  constructor
  · convert hv.measurable_piecewise (g := fun _ => 0) continuousOn_const measurableSet_Icc using 1
    ext x
    by_cases hx : x ∈ Icc p q <;> simp [hx]
  · intro x _
    by_cases hx : x ∈ Icc p q
    · rw [indicator_of_mem hx,abs_of_nonneg (hm _ hx).1]
      exact (hm _ hx).2
    simpa [hx] using hM
  · intro x _
    by_cases hx : x ∈ Icc p q
    · rw [indicator_of_mem hx]
      exact (hm _ hx).1
    simp [hx]
  exact fun _ h => of_not_not fun hn => h (indicator_of_notMem hn _)

/-- A common bound for both weighted interface counts and the padded tile weights. -/
def cap (M R : ℝ) := M+1 + M*kappa R

theorem weights (hv : ContinuousOn v (Icc p q)) (hr : ContinuousOn r (Icc p q))
    (hm : ∀ t ∈ Icc p q, v t ∈ Icc 0 M) (hR : ∀ t ∈ Icc p q, r t ∈ Icc 0 R)
    (hM : 0 ≤ M) (h₀ : 0 ≤ R) (he : ε ∈ Icc (0:ℝ) 1) :
    M+1 ≤ cap M R ∧
    RawTransfer.Weight p q (cap M R) ((Icc p q).indicator v) ∧
    RawTransfer.Weight p q (cap M R)
      ((Icc p q).indicator fun x => max 0 (v x*kappa (r x)-ε)) ∧
    RawTransfer.Weight p q (cap M R)
      ((Icc p q).indicator fun x => v x*kappa (r x)+ε) := by
  have hk : ContinuousOn (fun x => v x*kappa (r x)) (Icc p q) := hv.mul (hr.div_const _)
  have hu : M+1 ≤ cap M R := le_add_of_nonneg_right (mul_nonneg hM (kappa_nonneg h₀))
  have hc : 0 ≤ cap M R := (by positivity : 0 ≤ M+1).trans hu
  have hmul (x) (hx : x ∈ Icc p q) : v x*kappa (r x) ≤ M*kappa R :=
    mul_le_mul (hm _ hx).2 (kappa_mono (hR _ hx).2) (kappa_nonneg (hR _ hx).1) hM
  refine ⟨hu,weight hv hc (fun x hx => ⟨(hm _ hx).1, (hm _ hx).2.trans
      ((le_add_of_nonneg_right zero_le_one).trans hu)⟩),
    weight (continuousOn_const.sup (hk.sub continuousOn_const)) hc ?_,
    weight (hk.add continuousOn_const) hc ?_⟩
  · intro x hx
    refine ⟨le_max_left ..,max_le hc ?_⟩
    unfold cap
    linarith only [hmul x hx,hM,he.1]
  intro x hx
  refine ⟨add_nonneg (mul_nonneg (hm _ hx).1 (kappa_nonneg (hR _ hx).1)) he.1,?_⟩
  unfold cap
  linarith only [hmul x hx,hM,he.2]

/-- Supply the final two hypotheses of `RawTransfer.transfer` for the same
three weights as in `weights`. Only eligible origins need the lower bound. -/
theorem pairs {h τ B N : ℝ}
    (hb : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |x-y| ≤ δ → Bounds v r M ε ξ η x y)
    (hh : 0 < h) (ht : 0 < τ) (hB : 0 ≤ B) (hd : h*τ ≤ δ) (hc : M+1 ≤ N)
    (ha : ∀ s, ∀ k ∈ eligible h τ s p q B, 0 ≤ a₁ r η (origin h τ s k)) :
    (∀ s, ∀ k ∈ eligible h τ s p q B,
      minus v ξ (origin h τ s k) ∈ Icc 0 N ∧ plus v ξ (origin h τ s k) ∈ Icc 0 N) ∧
    (∀ s, ∀ k ∈ eligible h τ s p q B, ∀ t, (t-origin h τ s k)/h ∈ Ioo 0 τ →
      (minus v ξ (origin h τ s k) ≤ (Icc p q).indicator v t ∧
        (Icc p q).indicator (fun x => max 0 (v x*kappa (r x)-ε)) t ≤
          minus v ξ (origin h τ s k) * a₁ r η (origin h τ s k)) ∧
      ((Icc p q).indicator v t ≤ plus v ξ (origin h τ s k) ∧
        plus v ξ (origin h τ s k) * a₂ r η (origin h τ s k) ≤
          (Icc p q).indicator (fun x => v x*kappa (r x)+ε) t)) := by
  constructor
  · intro s k hk
    have hy := (mem_eligible.mp hk).2.tile hh hB (left_mem_Icc.mpr
      (le_add_of_nonneg_right (mul_nonneg hh.le ht.le)))
    have he := hb _ hy _ hy (by simpa using (mul_pos hh ht).le.trans hd)
    exact ⟨Icc_subset_Icc_right hc he.minus_mem,Icc_subset_Icc_right hc he.plus_mem⟩
  intro s k hk t ht'
  have hx := (mem_eligible.mp hk).2.tile hh hB
    (Ioo_subset_Icc_self (EventPhase.inside hh (Subset.refl _) ht'))
  have he := tile hb hh ht hB hd hk (Subset.refl _) ht'
  simp only [indicator_of_mem hx]
  exact ⟨⟨he.minus_le,he.lower (ha _ _ hk)⟩,he.le_plus,he.upper⟩

end OracleCount.Penalised.Extreme.Fast.RawBracket
