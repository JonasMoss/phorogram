module

public import RegularSecond.Aggregate.WeightedRisk

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

def excess (f : ℝ → ℝ) (d : Draw) (m k : ℕ) (t : ℝ) :=
  t * ((1-t)*lossAt f m d.X - (1+t)*lossAt f k d.X)

/-- Young's inequality applied to a pair of histogram fits. -/
theorem compare_distance (hf : UnitH1 f f') {g : ℝ → ℝ} (hg : MemLp g 2 unitVol)
    {d : Draw} (hx : Inside d.X) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    excess f d m k t ≤ t * (distance m d.X g - distance k d.X g) + 2 * sqDist g f := by
  let H := fun j : ℕ => hist (1 / j) 0 d.X
  have hF : MemLp f 2 unitVol := hf.memLp.restrict _
  have hI (j : ℕ) (hj : 0 < j) (u : ℝ → ℝ) (hu : MemLp u 2 unitVol) :
      Integrable (fun x => (H j x - u x)^2) unitVol := ((hist_memLp hj d.X).sub hu).integrable_sq
  have i1 := (hI m hm f hF).const_mul (1-t)
  have i2 := (hI k hk f hF).const_mul (1+t)
  have i3 := (hI m hm g hg).sub (hI k hk g hg)
  have i4 : Integrable (fun x => (g x - f x)^2) unitVol := (hg.sub hF).integrable_sq
  have hb (x y a b : ℝ) : t * ((1-t)*(x-a)^2 - (1+t)*(y-a)^2) ≤
      t * ((x-b)^2 - (y-b)^2) + 2*(b-a)^2 := by
    linarith only [sq_nonneg (t*(x-a) - (b-a)), sq_nonneg (t*(y-a) + (b-a))]
  have h := integral_mono ((i1.sub i2).const_mul t) ((i3.const_mul t).add (i4.const_mul 2))
    (fun x => hb (H m x) (H k x) (f x) (g x))
  erw [integral_add (i3.const_mul t) (i4.const_mul 2), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub i1 i2, integral_sub (hI m hm g hg) (hI k hk g hg),
    integral_const_mul, integral_const_mul] at h
  rw [excess, lossAt_unit hf hm hx, lossAt_unit hf hk hx, distance, distance, sqDist,
    ii_eq, ii_eq, ii_eq]
  exact h

/-- A lower bound r on the mass allows arbitrary zero-weight screened terms. -/
def Comparison (f : ℝ → ℝ) (Q : Term) (r : Draw → ℝ) : Prop :=
  ∃ Y, Budget f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X →
    let d := Draw.mk n X
    ∃ a : ℝ, 0 ≤ a ∧ r d ≤ a ∧ ∀ m k : ℕ, 0 < m → 0 < k → ∀ t : ℝ,
      a * excess f d m k t ≤ t * (Q d m - Q d k) + (W d + a)*Y d

theorem Comparison.add {P Q : Term} {r s : Draw → ℝ}
    (hp : Comparison f P r) (hq : Comparison f Q s) :
    Comparison f (fun d m => P d m + Q d m) (fun d => r d + s d) := by
  obtain ⟨Y, hy, h1⟩ := hp
  obtain ⟨Z, hz, h2⟩ := hq
  refine ⟨_, hy.add hz, ?_⟩
  filter_upwards [h1,h2] with n h1 h2 X hx
  obtain ⟨a, ha, hla, hA⟩ := h1 X hx
  obtain ⟨b, hb, hlb, hB⟩ := h2 X hx
  refine ⟨a+b, add_nonneg ha hb, add_le_add hla hlb, fun m k hm hk t => ?_⟩
  linarith only [hA m k hm hk t, hB m k hm hk t, mul_nonneg ha (hz.1 ⟨n,X⟩),
    mul_nonneg hb (hy.1 ⟨n,X⟩)]

theorem comparison_sum {ι : Type} (s : Finset ι) (Q : ι → Term) (r : ι → Draw → ℝ)
    (h : ∀ i ∈ s, Comparison f (Q i) (r i)) :
    Comparison f (fun d m => ∑ i ∈ s, Q i d m) (fun d => ∑ i ∈ s, r i d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_, Budget.zero, .of_forall fun n X _ => ⟨0, le_rfl, by simp, ?_⟩⟩
    intros; simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem feature_comparison (hf : UnitDensity f f') {h : ℝ → ℝ} (hh : Feature h)
    {w : Draw → ℝ} (hw : Admissible h w) : Comparison f (component h w) (fun _ => 0) := by
  obtain ⟨Y, hy, he⟩ := feature_budget hf hh hw
  refine ⟨_, hy.scale (by norm_num : (0:ℝ) ≤ 2), ?_⟩
  filter_upwards [he] with n h1 X hx
  let d := Draw.mk n X
  refine ⟨w d, hw.pos d, hw.pos d, fun m k hm hk t => ?_⟩
  have hc := compare_distance (d := d) hf.toUnitH1 (model_mem hh (emp d h)) hx hm hk t
  unfold component
  linarith only [mul_le_mul_of_nonneg_left hc (hw.pos d), h1 X hx]

theorem spline_comparison (hf : UnitDensity f f') {c : ℝ} (hc : 0 < c) :
    Comparison f (fun d m => globalWeight d.n d.X c * splineCrit (cells d.n c) m d.X)
      (fun d => globalWeight d.n d.X c) := by
  have hy := spline_budget hf hc
  refine ⟨_, hy.scale (by norm_num : (0:ℝ) ≤ 2), .of_forall fun n X hx => ?_⟩
  have hw : 0 ≤ globalWeight n X c := by unfold globalWeight; dsimp; positivity
  refine ⟨_, hw, le_rfl, fun m k hm hk t => ?_⟩
  have hg : MemLp (splinePilot (cells n c) X) 2 unitVol := by
    rw [pilot_eq]; exact hatSum_memLp _ _
  have h := compare_distance (d := ⟨n,X⟩) hf.toUnitH1 hg hx hm hk t
  unfold splineError splineCrit
  unfold distance at h
  have h0 := mul_nonneg (wpos ⟨n,X⟩).le (sqDist_nonneg (splinePilot (cells n c) X) f)
  linarith only [mul_le_mul_of_nonneg_left h hw, h0]

end OracleCount.RegularSecond.Aggregate
