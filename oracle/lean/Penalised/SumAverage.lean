module
public import Penalised.SumProfile
import Mathlib.Tactic

/-! The deterministic sum of expected optimal values converges to
the integrated finite-horizon profile for every H¹ density. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {f : ℝ → ℝ} {a b c p q : ℝ} {w : ℕ → ℝ} {J : ℕ}
  {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ}

theorem meanStep_integral {m : ℕ} {s : Fin m → ℝ} {u : ℝ}
    (hd : DisjointIntervals a b s (fun i => s i+u*J)) (hJ : 0 < J)
    (f : ℝ → ℝ) (n : ℕ) (p q : ℝ) :
    IntegrableOn (meanStep f n s u p q J) (Ioc a b) ∧
    (∫ y in Ioc a b, meanStep f n s u p q J y) = blockMeans f n s u p q J := by
  obtain ⟨hi,he⟩ := piece_integral hd
    (fun i _ => f (s i) * (mean (blockSlope f n (s i) u J) p q J / J))
    (fun _ => intervalIntegrable_const)
  refine ⟨hi,he.trans ?_⟩
  unfold blockMeans sumMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const,smul_eq_mul]
  simp only [Function.comp_apply]
  field_simp
  ring

theorem blockMeans_limit (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0<c) (hp : 0≤p) (hq : |q|≤1/2) (hJ : 0<J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hx : CoversPatch a b w J x) :
    Tendsto (fun n => blockMeans f n (x n) (w n) p q J) atTop
      (𝓝 (patchMean f a b c p q J)) := by
  obtain ⟨K,hK,hbnd⟩ := weighted_mean_bound hf hc hp hq hw
  let t := fun n i => x n i+w n*J
  let E := fun n => piece (x n) (t n)
    (fun i y => K*(deriv f y - cellAverage (deriv f) (x n i) (t n i))^2)
  let B := fun y => K*(1+(deriv f y)^2)
  have hd := hx.disjoint hc hJ hw
  have hd' : ∀ᶠ n in atTop, DisjointIntervals 0 1 (x n) (t n) := by
    filter_upwards [hd] with n h
    exact ⟨fun i => ha.trans (h.left i),h.lt,fun i => (h.right i).trans hb,h.sep⟩
  have he : ∀ᶠ n in atTop, IntegrableOn (E n) (Ioc a b) ∧
      (∫ y in Ioc a b, E n y) = K * ∑ i, cellBias (deriv f) (x n i) (t n i) := by
    filter_upwards [hd,hd'] with n h h'
    obtain ⟨hi,he⟩ := piece_integral h
      (fun i y => K*(deriv f y - cellAverage (deriv f) (x n i) (t n i))^2)
      (fun i => (patch_sq_int hf (h'.left i) (h'.right i) (h'.lt i).le _).const_mul _)
    refine ⟨hi,he.trans ?_⟩
    simp only [cellBias,intervalIntegral.integral_const_mul,Finset.mul_sum,t]
  have herr : Tendsto (fun n => ∫ y in Ioc a b, E n y) atTop (𝓝 0) := by
    have hm : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, t n i - x n i < δ := by
      intro δ hδ
      filter_upwards [width_window hc (by positivity : 0 < δ/2/J) hw] with n h i
      have := (le_div_iff₀ (by positivity : 0 < (J:ℝ))).mp h.2.2.1
      unfold t
      linarith
    have hv := (derivative_average_tendsto hf hd' hm).const_mul K
    rw [mul_zero] at hv
    exact hv.congr' (he.mono fun _ h => h.2.symm)
  have hB : IntegrableOn B (Ioc a b) := by
    have hi : IntegrableOn (fun y => deriv f y ^ 2) (Ioc a b) :=
      hf.sq.1.mono_set (Ioc_subset_Ioc ha hb)
    exact ((integrable_const (1:ℝ)).add hi).const_mul _
  have hgoal := integral_limit_error (E := E)
    ((finiteProfile_int hf c hp hq J).mono_set (Ioc_subset_Ioc ha hb)) hB
    (fun y => by unfold B; positivity) (meanStep_ae hf ha hb hc hp hq hJ hw hx)
  refine Tendsto.congr' (hd.mono fun n h => (meanStep_integral h hJ f n p q).2)
    (hgoal ?_ herr)
  filter_upwards [hd,hd',he,hbnd] with n h h' hE hbound
  refine ⟨(meanStep_integral h hJ f n p q).1,hE.1,fun y => ?_⟩
  unfold E meanStep B
  by_cases hy : ∃ i, y ∈ Ioc (x n i) (t n i)
  · obtain ⟨i,hi⟩ := hy
    rw [piece_eq h _ hi,piece_eq h _ hi]
    exact ⟨by positivity,hbound J _ ⟨h'.left i,(h'.lt i).le.trans (h'.right i)⟩ y⟩
  rw [piece_zero _ hy,piece_zero _ hy,abs_zero]
  exact ⟨le_rfl,by positivity⟩

end OracleCount.Penalised.Local
