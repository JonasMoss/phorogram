module

public import PseudoRegular.StartPlace
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk AlmostSure

open Budget
variable {f : ℝ → ℝ} {t : ℝ}

theorem start_integral (h : H1Density f) {t' : ℝ} (ht' : 0 ≤ t') (ht : 0 ≤ t) (u v : ℝ) :
    ∫ x, runD (ext f) (runSlope f) (placePrice u v t' t x) x ∂unitVol = runG f t +
      ((∫ x in Ico u v, runD (ext f) (runSlope f) t' x ∂unitVol) -
        ∫ x in Ico u v, runD (ext f) (runSlope f) t x ∂unitVol) := by
  have hi' : Integrable (fun x => runD (ext f) (runSlope f) t' x) unitVol :=
    runD_integrable h.dens ht'
  have hi : Integrable (fun x => runD (ext f) (runSlope f) t x) unitVol :=
    runD_integrable h.dens ht
  have hs : Integrable ((Ico u v).indicator fun x => runD (ext f) (runSlope f) t' x -
      runD (ext f) (runSlope f) t x) unitVol := (hi'.sub hi).indicator measurableSet_Ico
  have h1 : (fun x => runD (ext f) (runSlope f) (placePrice u v t' t x) x) = fun x =>
      runD (ext f) (runSlope f) t x + (Ico u v).indicator (fun x =>
        runD (ext f) (runSlope f) t' x - runD (ext f) (runSlope f) t x) x := by
    funext x
    by_cases hx : x ∈ Ico u v
    · rw [placePrice_in hx, indicator_of_mem hx]; ring
    · rw [placePrice_out hx, indicator_of_notMem hx, add_zero]
  rw [h1, integral_add hi hs,
    integral_indicator measurableSet_Ico, integral_sub hi'.restrict hi.restrict, runG_unit]



/-- On exceptional samples the target itself suffices as error. -/
theorem local_patch {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → ι → ℝ} {D : Ω → ℝ} {E : Set Ω} {G ε ζ : ℝ}
    (hv : ∀ X b, 0 ≤ V X b) (hi : Integrable D P) (hd : ∀ X, 0 ≤ D X)
    (hm : (∫ X, D X ∂P) ≤ 23*ζ) (he : 0 < ε) (hz : 0 < ζ) (hc : 3*ε*|G| ≤ ζ)
    (hE : MeasurableSet E) (hp : P.real Eᶜ * |G| ≤ ζ)
    (hb : ∀ᵐ X ∂P, X ∈ E → ∀ b, G - 2*ζ ≤ (1+3*ε)*V X b + D X) :
    ∃ R : Ω → ℝ, Integrable R P ∧ (∀ X, 0 ≤ R X) ∧ (∫ X, R X ∂P) ≤ 27*ζ ∧
      ∀ X b, G ≤ V X b + R X := by
  classical
  let F := {X | X ∈ E → ∀ b, G - 2*ζ ≤ (1+3*ε)*V X b + D X}
  let A := fun X => D X + 3*ζ + Eᶜ.indicator (fun _ => |G|) X
  let R := fun X => if X ∈ F then A X else |G|
  have hA : Integrable A P := (hi.add (integrable_const _)).add
    ((integrable_const _).indicator hE.compl)
  have ha : A =ᵐ[P] R := hb.mono fun X h => (ite_eq_left (show X ∈ F from h)).symm
  have hn (X) : 0 ≤ Eᶜ.indicator (fun _ => |G|) X := indicator_nonneg (fun _ _ => abs_nonneg _) _
  refine ⟨R,hA.congr ha,fun X => ?_,?_,fun X b => ?_⟩
  · unfold R A
    split
    · exact add_nonneg (add_nonneg (hd X) (by positivity)) (hn X)
    · exact abs_nonneg _
  · rw [← integral_congr_ae ha]
    unfold A
    rw [integral_add (f := fun X => D X + 3*ζ) (hi.add (integrable_const _)) ((integrable_const _).indicator hE.compl),
      integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,
      integral_indicator hE.compl,setIntegral_const,smul_eq_mul]
    linarith
  · unfold R A
    split
    next h =>
      by_cases hx : X ∈ E
      · have hh := h hx b
        rcases le_total (V X b) |G| with hle | hle
        · linarith [mul_le_mul_of_nonneg_left hle he.le,hn X]
        · linarith [le_abs_self G,hd X,hn X]
      · rw [indicator_of_mem (mem_compl hx)]
        linarith [le_abs_self G,hd X,hv X b]
    next => linarith [le_abs_self G,hv X b]


theorem local_parameters (g : ℝ → ℝ) {t δ ε ς : ℝ} (M : ℝ) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hε : 0 < ε) (hς : 0 < ς) :
    ∃ T : ℕ, ∃ η : ℝ, 5 ≤ T ∧ 3/T ≤ δ ∧ 0 < η ∧ η ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      (blocks T n * (T*ς) +
        blocks T n * (16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n))) +
        2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) + t*(6*blocks T n)) / scale n ≤ 23*ς := by
  have hγ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨T, _, η, hT, _, hη, hη1, _, hTδ, _, e2, e3⟩ :=
    params (S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2) (M := M) hγ hε hς
      (lt_min hδ (show 0 < ς/(2*t+1) by positivity))
  have e4 : 2*t*3/T ≤ ς := by
    have h1 : 3/(T:ℝ) ≤ ς/(2*t+1) := hTδ.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*t)
    have h3 : 2*t*(ς/(2*t+1)) ≤ ς := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    rw [mul_div_assoc]; exact h2.trans h3
  replace hTδ := hTδ.trans (min_le_left _ _)
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  refine ⟨T,η,hT,hTδ,hη,hη1,?_⟩
  have hlim := ((blocks_ratio T).const_mul (2*t*3)).add
    (errors_tendsto hT0 1 1 (T*ς) (16*√M) (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T)
    (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2))
  have hlt : 2*t*3*(1/T) +
        (1 * (1 * (T*ς)) / T +
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T) / T +
        (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2) < 23*ς := by
    have h2 : 1 * (1 * (T*ς)) / T = ς := by field_simp
    have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 =
        2*η*(∫ x in (0:ℝ)..1, g x ^ 2)*T + 18*ς := by field_simp
    rw [h2, h3, mul_one_div]
    linarith
  filter_upwards [hlim.eventually_lt_const hlt,eventually_gt_atTop 0] with n h1 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT0 hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  refine le_trans ?_ h1.le
  rw [← mul_div_assoc (2*t*3), ← add_div]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2)*n/(blocks T n:ℝ)^2 =
      2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by field_simp; ring
  rw [h3]
  have hex : 0 ≤ (blocks T n:ℝ)*((blocks T n:ℝ)*T/n) := by positivity
  linarith

end OracleCount.PseudoRegular
