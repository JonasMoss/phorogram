module
public import GridCounts.LongComparison
public import GridCounts.MixScale
import Mathlib.Tactic

/-! # Occupied-bin comparison at the rate of Corollary 3

For oracle/notes/ratio-one-general.md, §3, Corollary 3. For N pieces
each contributing two gaps of length at most 3ζ, their total charge
is at most 8NCζ J once ζT ≥ 1. Only the coefficients of 1/R and ζ
depend on the slope threshold δ.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

theorem GuardedCover.cost_le {n k m p N : ℕ} {T G a δ ζ R K C F : ℝ} {f : ℝ → ℝ}
    (v : GuardedCover n k m p T G a δ ζ R f) (ht : 0 < T) (hg : 0 < G)
    (hz : 1 ≤ ζ*T) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hgap : (∑ i, (1 + T*(v.U i-v.L i))) ≤ (N:ℝ)*(2+6*ζ*T)) :
    let D := max K (8*N*C)
    v.cost K C F ≤ (D/R + D*ζ + F*δ^((8:ℝ)/15)) * (T*(G/T)^((1:ℝ)/5)) := by
  let D := max K (8*N*C)
  let V := (G/T)^((1:ℝ)/5)
  have hv : 0 ≤ V := by unfold V; positivity
  have hk : K/(2*R) ≤ D/R := by
    have hr := v.radius
    exact (div_le_div_of_nonneg_left hK hr (by linarith : R ≤ 2*R)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hr.le)
  have hsum := hgap.trans (mul_le_mul_of_nonneg_left (by linarith : 2+6*ζ*T ≤ 8*(ζ*T))
    (Nat.cast_nonneg N))
  have he : (∑ i, (1 + T*(v.U i-v.L i)))*(C*V) ≤ D*ζ*(T*V) := by
    calc
      _ ≤ N*(8*(ζ*T))*(C*V) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = (8*N*C)*(ζ*T)*V := by ring
      _ ≤ D*(ζ*T)*V := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hz)) hv
      _ = _ := by ring
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add_left hk (F*δ^((8:ℝ)/15))) (mul_nonneg ht.le hv)) he).trans_eq ?_
  change (D/R + F*δ^((8:ℝ)/15))*(T*V) + D*ζ*(T*V) = (D/R + D*ζ + F*δ^((8:ℝ)/15))*(T*V)
  ring

theorem sample_guarded_rate {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} {M : ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hM : 0 ≤ M) (N : ℝ → ℕ) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ζ : ℝ}, 0 < ζ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ζ/2 ∧
        ∀ {η : ℝ}, 0 < η → ∀ᶠ n in atTop, ∀ a : ℝ,
        ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ η ∧
        ∀ {k m p : ℕ} {R : ℝ} (v : GuardedCover n k m p (T n) (G n) a δ ζ R f),
        (∑ i, (1 + T n*(v.U i-v.L i))) ≤ (N δ : ℝ)*(2+6*ζ*T n) →
        ∃ err : (Fin n → ℝ) → ℝ, Integrable err (iidLaw (densLaw f) n) ∧
          (∫ z, |err z| ∂iidLaw (densLaw f) n) ≤
            (K/R + K*ζ + F*δ^((8:ℝ)/15)) * (T n*(G n/T n)^((1:ℝ)/5)) ∧
          ∀ z ∉ bad, ∀ q x j, LongPilot f q M ρ →
            BestPath (latticeSites a (1/G n)) (windowFee z (T n) (G n) q 0) x j →
            x 0 = 0 → x j = 1 → v.bracket z q (occupied z (pathBins x j)) (err z) := by
  obtain ⟨C,F,hC,hF,hw⟩ := sample_guarded_windows hf hp h hsmall hM
  refine ⟨F,hF,?_⟩
  intro δ hd hd'
  obtain ⟨K,hK,hg⟩ := hw hd hd'
  refine ⟨max K (8*N δ*C),hK.trans (le_max_left _ _),?_⟩
  intro ζ hz
  obtain ⟨ρ,hρ,hρζ,hb⟩ := hg hz
  refine ⟨ρ,hρ,hρζ,?_⟩
  intro η hη
  filter_upwards [h.root,h.size,h.margin hz 1,hb hη] with n ht hs hm hn
  intro a
  obtain ⟨bad,hme,hprob,he⟩ := hn a
  refine ⟨bad,hme,hprob,?_⟩
  intro k m p R v hgap
  obtain ⟨err,hi,hcost,hbr⟩ := he v
  exact ⟨err,hi,hcost.trans (v.cost_le ht hs hm hK hC hgap),hbr⟩

end OracleCount.GridCone
