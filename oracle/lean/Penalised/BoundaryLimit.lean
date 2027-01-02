module
public import Penalised.BoundaryInsert
public import Penalised.BoundarySmall
public import Penalised.BoundaryTail
public import Penalised.BoundaryCap
public import Penalised.BoundaryRandom
public import Penalised.Scaling
import Mathlib.Tactic

/-! Sparse deterministic cuts cost little at critical width. The good event
controls every possible input partition, including sample-dependent ones. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {c p ε η : ℝ} {w : ℕ → ℝ}

def InsertOK (X : Fin n → ℝ) (w p : ℝ) (Z : Finset ℝ) (ε : ℝ) : Prop :=
  ∀ B, Valid w B → ∃ D, Valid w D ∧ HasCuts Z D ∧
    w * (lsScore X p B - lsScore X p D + (n:ℝ)/2 * fitDistSq X D B) ≤ ε

theorem InsertOK.near {w δ : ℝ} {B : Bins} {Z : Finset ℝ} (h : InsertOK X w p Z ε)
    (hw : 0 < w) (hb : NearMax w δ (lsScore X p) B) :
    ∃ D, Valid w D ∧ HasCuts Z D ∧
      ∀ A, Valid w A → w*(lsScore X p A - lsScore X p D) + n*w/2*fitDistSq X D B ≤
        w*δ + ε := by
  obtain ⟨D,hd,ht,he⟩ := h B hb.valid
  refine ⟨D,hd,ht,fun A ha => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (hb.bound A ha) hw.le]

theorem InsertOK.tilt {w δ q : ℝ} {B : Bins} {Z : Finset ℝ} (h : InsertOK X w p Z ε)
    (hw : 0 < w) (hf : ContinuousOn f (Icc 0 1)) (hq : |q| ≤ 1/4)
    (hb : NearMax w δ (fun C => lsScore X p C - q*n*histLoss f X C) B) :
    ∃ D, HasCuts Z D ∧ NearMax w (δ + ε/w + 4*q^2*n*histLoss f X B)
      (fun C => lsScore X p C - q*n*histLoss f X C) D := by
  obtain ⟨D,hd,ht,he⟩ := h B hb.valid
  exact ⟨D,ht,nearMax_tilt hf hq hb hd ((le_div_iff₀ hw).mpr (by rw [mul_comm]; exact he))⟩

theorem sparse_insertion (hf : H1Density f) (hc : 0 < c) (hp : 0 ≤ p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (he : 0 < ε) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ Z : Finset ℝ, SeparatedCuts (w n) Z →
      w n * Z.card ≤ ρ →
      (iidLaw (densLaw f) n).real {X | ¬InsertOK X (w n) p Z ε} ≤ η := by
  obtain ⟨M,hm,hcap⟩ := boundary_cap hf hc hw
  obtain ⟨K,hK,hrand⟩ := boundary_random hf
  obtain ⟨δ,hδ,hsmall⟩ := boundary_small hf
    (by positivity : 0 < ε/3/(360*(2*c)^3))
  let b := ε/180
  have hb : 0 < b := by unfold b; positivity
  let ρ := min δ (min (ε/3/(12*p*M+1)) (η/2*b/K))
  refine ⟨ρ,by unfold ρ; positivity,?_⟩
  filter_upwards [width_window hc zero_lt_one hw, hcap _ (half_pos hη),
    hw.eventually_lt_const (by linarith : c < 2*c)] with n hn hM hu Z hs hsize
  have hw' := hn.2.1
  have hn' : 0 < n := lt_of_lt_of_le (by decide) hn.1
  have hcub : (n:ℝ)*(w n)^3 ≤ (2*c)^3 := by
    have h := pow_le_pow_left₀ (by positivity) hu.le 3
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity)] at h
    norm_num at h
    exact h
  obtain ⟨hδ',hρ⟩ := le_min_iff.mp hsize
  obtain ⟨hcost,hprob⟩ := le_min_iff.mp hρ
  have h1 : 12*p*M*(w n*Z.card) ≤ ε/3 := by
    have h := (le_div_iff₀ (by positivity : 0 < 12*p*M+1)).mp hcost
    linarith [show 0 ≤ w n*Z.card by positivity]
  have h2 : 360*n*(w n)^3*(∑ z ∈ Z, boundaryEnergy f (w n) z) ≤ ε/3 := by
    have h := (le_div_iff₀ (by positivity : 0 < 360*(2*c)^3)).mp
      (hsmall _ hw' Z hs hδ')
    have hne : 0 ≤ ∑ z ∈ Z, boundaryEnergy f (w n) z :=
      Finset.sum_nonneg fun z hz => boundaryEnergy_nonneg f hw' (hs.mem hw' hz)
    unfold boundaryEnergy at *
    linarith only [h,mul_le_mul_of_nonneg_right hcub hne]
  have ht := boundary_tail (w := w n) (K := K) (Z := Z) hf hn' hb (fun z hz =>
    hrand n (w n) z hw' hn.2.2.2.1 (hs.mem hw' hz))
  have ht' : K*(w n*Z.card)/b ≤ η/2 := by
    rw [div_le_iff₀ hb,mul_comm K]
    exact (le_div_iff₀ hK).mp hprob
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  refine le_trans ?_ ((add_le_add hM (ht.trans ht')).trans_eq (add_halves η))
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro X hx
  by_contra hnots
  obtain ⟨hcap',hU⟩ := not_or.mp hnots
  simp only [mem_ofPred_eq,not_not] at hcap' hU
  obtain ⟨U,hU,h3⟩ := hU
  apply hx
  intro B hB
  obtain ⟨D,hd,htD,hbound⟩ := boundary_insert_h1 hf hw' hm hcap' hB hs hU
  refine ⟨D,hd,htD,(hbound p hp).trans ?_⟩
  unfold b at h3
  linarith only [h1,h2,h3]

end OracleCount.Penalised
