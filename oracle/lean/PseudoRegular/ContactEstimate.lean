module

public import PseudoRegular.ContactAggregate
public import PseudoRegular.ContactError
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {r upper : Bool} {N x η ε δ : ℝ} {X v : Path}
variable {τ : ℝ} {K k : ℕ} {W : ℝ → ℝ} {B : Bins} {Z : Set ℝ}

open AlmostSure PriceLimit
variable {r' : Bool} {A s : ℝ} {Y : ℕ → Path}

theorem contact_cut_control (r : Bool) (hN : 0 < N) (hA : 1 ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (ht : 0 < τ) (hτ : √τ ≤ δ^2) (he' : ε ≤ 1)
    (hs : 0 ≤ s) (hb : PartOn 0 (K*τ) B) (hc : pathPay r' s W B ≤ 5*(K*τ))
    (hW : ContinuousOn W (Icc 0 (K*τ)))
    (hY : ∀ k : ℕ, ∀ u : I, Y k u = (√τ)⁻¹ * (W (k*τ+τ*u.val) - W (k*τ)))
    (hv : ScoreControl visitScore A δ τ ε K W Y (mergeCurve B W)) :
    let Z := pathContact W B (K*τ)
    |thinCost r ((τ/N)^3) Z / (τ/N)^(5/2:ℝ) -
      ∑ k ∈ Finset.range K, thinCost r ((τ/N)^3) (thinTile Z 0 τ k) / (τ/N)^(5/2:ℝ)| ≤
      (700*A/√N)*(K*τ) := by
  let V := fun k => thinVisit (thinTile (pathContact W B (K*τ)) 0 τ k)
  have hm := moveBad_card hb ht hδ ((mergeEnergy_le_pay _ hs W hb).trans hc)
  have hx : (∑ k ∈ Finset.range K, √τ*V k) ≤ 100*A*(K*τ) := by
    refine hv.visits hA he' hδ hδ' ht hτ hm
      (fun _ => ⟨thinVisit_nonneg _,thinVisit_le_one _⟩) (fun k hk hno x hx => ?_)
    exact contactTile_visit ht hδ hδ' hk (hY k) hx fun t ht => le_of_not_gt
      fun he => hno (mem_moveBad.mpr ⟨hk,t,ht,he⟩)
  rw [← Finset.mul_sum] at hx
  refine (pathContact_tile_sum r hN ht K hW B).trans ?_
  rw [mul_assoc (7/√N)]
  exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ 7/√N by positivity)).trans_eq (by ring)

theorem contactError_bound (r : Bool) (hN : 0 < N) (hA : 1 ≤ A) (hδ : 0 < δ)
    (he : 0 < ε) (τ : ℝ) :
    700*A/√N + 810*thinEnvCap N*√τ/δ^2 +
      (ε + 100*A*(ε+thinGamma r*δ) + 5*thinGamma r*√τ/δ^2) ≤ contactError r N A δ τ ε := by
  have ha : 0 ≤ A := zero_le_one.trans hA
  have hg := thinGamma_nonneg r
  have hc := (thinEnvCap_pos hN).le
  have h1 : 0 ≤ A*(√N)⁻¹ := by positivity
  have h2 : 0 ≤ A*thinGamma r*δ := by positivity
  have h3 : 0 ≤ thinEnvCap N*√τ*(δ^2)⁻¹ := by positivity
  have h4 : 0 ≤ thinGamma r*√τ*(δ^2)⁻¹ := by positivity
  have h5 : 0 ≤ √τ*(δ^2)⁻¹ := by positivity
  have h6 := mul_le_mul_of_nonneg_right hA he.le
  simp only [contactError,div_eq_mul_inv]
  linarith only [h1,h2,h3,h4,h5,h6,he]

private theorem transfer_compose {C T D V a b c e : ℝ}
    (hu : |C - D| ≤ a) (hv : if upper then D ≤ V+b else V ≤ D+b)
    (hw : |V - T| ≤ c) (he : (a+b+c) ≤ e) :
    if upper then C ≤ T + e else T ≤ C + e := by
  rw [abs_le] at hu hw
  split at hv <;> split <;> first | contradiction | linarith

/-- Deterministic comparison of the normalized contact cost with the
discrete weighted contact time. The only probabilistic input is encoded
in the two score controls and the mean approximation. -/
theorem contact_transfer (r upper : Bool) (hN : 0 < N) (hA : 1 ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (ht : 0 < τ) (hτ : √τ ≤ δ^2) (hL : 1/τ ≤ K*τ)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : 0 ≤ s) (hb : PartOn 0 (K*τ) B)
    (hc : pathPay r' s W B ≤ 5*(K*τ))
    (hm : r = true → upper = true → MergeStable s W B)
    (hW : ContinuousOn W (Icc 0 (K*τ)))
    (hY : ∀ k : ℕ, ∀ u : I, Y k u = (√τ)⁻¹ * (W (k*τ+τ*u.val) - W (k*τ)))
    (hv : ScoreControl visitScore A δ τ ε K W Y (mergeCurve B W))
    (hen : ScoreControl (envScore r upper N (4*δ)) A δ τ ε K W Y (mergeCurve B W))
    (hme : ∀ x, |scoreMean (envScore r upper N (4*δ)) x - thinGamma r * hat x| ≤
      ε*exp (-|x|)) :
    let C := thinCost r ((τ/N)^3) (pathContact W B (K*τ)) / (τ/N)^(5/2:ℝ)
    let T := thinGamma r * startTime τ K W (mergeCurve B W)
    let E := contactError r N A δ τ ε * (K*τ)
    if upper then C ≤ T + E else T ≤ C + E := by
  obtain ⟨G,y,hG,hg,hy,hdev⟩ := hen.mean he.le hδ hδ' ht (thinGamma_nonneg r) hme
  have hcut := contact_cut_control r hN hA hδ hδ' ht hτ he' hs hb hc hW hY hv
  have hbad := contactBad_card hδ hδ' ht hτ hL hs hb hc hm
  have hsum := contactTile_aggregate r upper hN hδ ht hW hY hbad hG hg hy
  refine transfer_compose hcut hsum hdev ?_
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (contactError_bound r hN hA hδ he τ) (by positivity)

end OracleCount.PseudoRegular
