module
public import GridCounts.LLNWindow
public import GridCounts.CostSlope
public import GridCounts.LocalFixed
public import GridCounts.LocalSingle
import Mathlib.Tactic

/-! # Slope conditions for the window law of large numbers

For oracle/notes/ratio-one-general.md, §5, Step 4. Lemma 4 applies to
the records of any two separated windows and their scores. The uniform
slope estimate and cutoff error give a bound independent of the separation.
-/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

structure LLNSlopes (f : ℝ → ℝ) (n : ℕ) (R ζ D e : ℝ) {ι : Type*} {Λ : ℝ}
    (w : ι → CountWindow (cubeTime n) Λ R) (S : ι → (Fin n → ℝ) → ℝ) : Prop where
  meas : ∀ i, Measurable (S i)
  small : ∀ i, ∃ E, MeasurableSet E ∧ (iidLaw (densLaw f) n).real E ≤ 8/(n:ℝ) ∧
    ∀ X ∉ E, |S i X| ≤ D
  pair : ∀ i j, ζ ≤ |(w i).x - (w j).x| →
    idealGap (densLaw f) n (Ico (w i).l (w i).r) (Ico (w j).l (w j).r)
      (fun X => (S i X,S j X)) e

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {ζ R D e : ℝ} {b : ℕ → ℝ}

private theorem lln_separated {T Λ : ℝ} {u v : CountWindow T Λ R}
    (hz : 0 < ζ) (hu : u.x ∈ Icc ζ (1-ζ)) (hv : v.x ∈ Icc ζ (1-ζ))
    (huv : ζ ≤ |u.x-v.x|) :
    SeparatedWindows ζ (R/T) u.x v.x (Ico u.l u.r) (Ico v.l v.r) := by
  have h := half_le_self hz.le
  have hstrip : Icc ζ (1-ζ) ⊆ Icc (ζ/2) (1-ζ/2) :=
    Icc_subset_Icc h (sub_le_sub_left h _)
  exact ⟨hstrip hu,hstrip hv,h.trans huv,measurableSet_Ico,measurableSet_Ico,u.near,v.near⟩

theorem lln_fixed_slopes (hf : ContinuousOn f (Icc 0 1)) (hR : 0 < R)
    (hz : 0 < ζ) (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ {ι : Type*} {Λ : ℝ} (w : ι → CountWindow (cubeTime n) Λ R),
      (∀ i, (w i).x ∈ Icc ζ (1-ζ)) → ∀ s : ι → ℝ, (∀ i, |s i| ≤ D) →
        LLNSlopes f n R ζ D e w (fun i _ => s i) := by
  filter_upwards [fixed_local_windows hf hz hR.le he] with n hpair
  intro ι Λ w hx s hs
  refine ⟨fun _ => measurable_const,fun i => ⟨∅,MeasurableSet.empty,?_,fun _ _ => hs i⟩,?_⟩
  · rw [measureReal_empty]
    positivity
  exact fun i j hij => hpair (lln_separated hz (hx i) (hx j) hij) (s i,s j)

theorem lln_reflected_slopes (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hlog : Tendsto (fun n => b n * log (n:ℝ)) atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop)
    (hR : 0 < R) :
    ∃ D ≥ (0:ℝ), ∀ ζ e : ℝ, 0 < ζ → 0 < e →
      ∀ᶠ n in atTop, ∀ {ι : Type*} {Λ : ℝ} (w : ι → CountWindow (cubeTime n) Λ R),
        (∀ i, (w i).x ∈ Icc ζ (1-ζ)) → ∀ χ : ι → ℝ → ℝ,
        (∀ i, LocalCutoff ζ (w i).x (χ i)) →
        LLNSlopes f n R ζ D e w (fun i => cutSlope (χ i) (b n) (w i).x) := by
  obtain ⟨M,hM,hs⟩ := kernel_uniform_slope hf (fun x hx => (hp x hx).le) hb hnb
  refine ⟨M+1,by positivity,?_⟩
  intro ζ e hz he
  filter_upwards [gaussian_local_windows hf.continuousOn hp hb (local_bandwidth hnb) hz hR.le he,
    hs hz zero_lt_one,reflected_cutoff_error hz hb hlog hnb,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with n hpair hbound hcut hn
  intro ι Λ w hx χ hc
  obtain ⟨U,hu,hpu,hU⟩ := hbound
  obtain ⟨Z,hm,hpz,hZ⟩ := step_support f n
  refine ⟨fun i => measurable_cutSlope (hc i).meas _ _ _,fun i => ⟨U ∪ Z,hu.union hm,?_,?_⟩,
    fun i j hij => hpair (lln_separated hz (hx i) (hx j) hij) (hc i) (hc j)⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [hpz,add_zero]
    exact hpu.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  intro X hX
  have htr := hcut (hx i) (hc i) X (hZ X (fun h => hX (.inr h)))
  have hstrip : Icc ζ (1-ζ) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hz.le (sub_le_self _ hz.le)
  have hder := (hU X (fun h => hX (.inl h))).1 _ (hstrip (hx i))
  have hle : 1/(n:ℝ)^10 ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le (one_le_pow₀ hn))).mpr (one_le_pow₀ hn)
  rw [abs_sub_comm] at htr
  linarith only [hder,htr,hle,abs_sub_abs_le_abs_sub (cutSlope (χ i) (b n) (w i).x X)
    (deriv (kernelPilot (b n) X) (w i).x)]

end OracleCount.GridCone
