module
public import Penalised.EdgeAdd
public import Penalised.EdgePath
public import Penalised.EdgeRare
public import Penalised.EdgeNoise
public import Penalised.EdgeMass
import Mathlib.Tactic

/-! Expected loss on a fixed interval is controlled by its derivative energy and mass. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {c p δ : ℝ} {f : ℝ → ℝ} {w : ℕ → ℝ}

theorem edge_bound (hf : H1Density f) (hc : 0<c) (hp : 0≤p) (hd : 0<δ)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    ∃ A : ℝ, 0≤A ∧ ∀ a b : ℝ, 0≤a → a<b → b≤1 → ∀ ε : ℝ, 0<ε →
      ∀ᶠ n in atTop, edgeMean f w p δ a b n ≤
        64*c^2 * edgeEnergy f a b + A * (∫ x in a..b, f x) + ε := by
  obtain ⟨K,hK,hN⟩ := edge_noise
  obtain ⟨M,hM,hB⟩ := estimator_rate hf hc hp hd hw
  refine ⟨8*K/c + 8*p/c,by positivity,?_⟩
  intro a b ha hab hb ε he
  obtain ⟨η,hη,hrare⟩ := edge_rare hM (half_pos he)
  let ρ := ε*c/24
  have hρ : 0<ρ := by unfold ρ; positivity
  filter_upwards [hB,edge_repair hf ha hab hb hc hp δ hw hρ hη,
    width_window hc zero_lt_one hw] with n hbound hrep hn
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  have hn' : 0<n := by omega
  have hw' := hn.2.1
  obtain ⟨Y,hY,hi,hm,hY'⟩ := hN hf ha hab hb hw' hn'
  obtain ⟨hi',hm'⟩ := edge_mass hf ha hab.le hb hn'
  obtain ⟨hcode,hfit⟩ := estimator_spec n hw' hn.2.2.1 hp hd
  let r := (n:ℝ)^(2/3:ℝ)
  have hr : 0≤r := by unfold r; positivity
  let F := fun X => 64*c^2 * edgeEnergy f a b + 4*r*Y X +
      (8*p/c)*sampleMass X a b + 12*ρ/c
  have i₁ := hi.const_mul (4*r)
  have i₂ := hi'.const_mul (8*p/c)
  have i₃ : Integrable (fun X => 64*c^2 * edgeEnergy f a b + 4*r*Y X)
      (iidLaw (densLaw f) n) := (integrable_const _).add i₁
  have i₄ : Integrable F (iidLaw (densLaw f) n) := (i₃.add i₂).add (integrable_const _)
  have i₅ : ∀ X, 0 ≤ F X := by
    intro X
    have hu : 0 ≤ edgeEnergy f a b :=
      intervalIntegral.integral_nonneg_of_forall hab.le fun _ => sq_nonneg _
    have hv := (mass_bounds X a b).1
    have hy := hY X
    unfold F
    positivity
  have hmz := (Local.patch_measurable hcode hf ha hab.le hb).const_mul r
  refine le_trans (hrare hbound hmz (fun X => edge_dom hf ha hab.le hb (hfit X).valid.1 hr X)
    i₄ i₅ hrep ?_) ?_
  · filter_upwards [hY'] with X hx hok
    exact edge_path hf ha hab hb hw' hp hn' hr hc hn.2.2.2.2.1 hn.2.2.2.2.2 (hfit X)
      (not_not.mp hok) hρ.le hx
  · unfold F
    erw [integral_add (i₃.add i₂) (integrable_const _),integral_add i₃ i₂,
      integral_add (integrable_const _) i₁, integral_const_mul, integral_const_mul, integral_const_mul,
      hm',integral_const,integral_const,probReal_univ,one_smul,one_smul]
    have ht : 0 ≤ ∫ x in a..b, f x := intervalIntegral.integral_nonneg hab.le
      (fun x hx => hf.nonneg x (Icc_subset_Icc ha hb hx))
    have hy : 4*r*(∫ X, Y X ∂iidLaw (densLaw f) n) ≤ 8*K/c*(∫ x in a..b, f x) := by
      apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*r)).trans
      calc
        _ = (r/(n*w n))*(4*K*(∫ x in a..b, f x)) := by ring
        _ ≤ (2/c)*(4*K*(∫ x in a..b, f x)) :=
          mul_le_mul_of_nonneg_right hn.2.2.2.2.2 (by positivity)
        _ = _ := by ring
    have heq : 12*ρ/c = ε/2 := by unfold ρ; field_simp; ring
    linarith

end OracleCount.Penalised
