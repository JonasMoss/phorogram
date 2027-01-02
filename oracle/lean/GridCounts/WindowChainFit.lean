module
public import GridCounts.WindowChainSample
public import GridCounts.WindowAdjacentNatural
public import GridCounts.ConeSampleCentre
import Mathlib.Tactic

/-! # A common transition test for all sample minimizers

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Use the
widest interval, at the most negative price, before testing any
chain. Only observed counts appear in the transition test.
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

namespace ChainBins

variable {α : Type} {n : ℕ} {m S T G A B D E β β₀ : ℝ} {f q : ℝ → ℝ}
  {g : ChainBins α (densLaw f) n (G/T) T m S} {w : Batch}

def Records (g : ChainBins α (densLaw f) n (G/T) T m S)
    (w : Batch) (l u : ℝ) (a : α) : Prop :=
  g.left a = l ∧ g.right a = u ∧ (g.cells a:ℝ)/(G/T) = T*(u-l) ∧ w ∈ g.hitEvent a

private def noise (n : ℕ) (w : Batch) (f : ℝ → ℝ) (u : ℝ) :=
  observedMass n w u - ∫ x in (0:ℝ)..u, f x

private theorem centred {Z : Set ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hA : 0 ≤ A) (hB : B ≤ 1) :
    CentredOn (Z ∩ Icc A B) (observedMass n w) f (noise n w f) := by
  have h (u) (hu : u ∈ Z ∩ Icc A B) : IntervalIntegrable f volume 0 u :=
    (hf.mono (Icc_subset_Icc le_rfl (hu.2.2.trans hB))).intervalIntegrable_of_Icc
      (hA.trans hu.2.1)
  intro l hl u hu _
  rw [noise,noise,sub_sub_sub_comm,intervalIntegral.integral_interval_sub_left (h u hu) (h l hl)]

private theorem chord {a : α} {l u : ℝ} (h : g.Records w l u a)
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l < u) (ht : 0 < T) (hn : T^3 = (n:ℝ)) :
    naturalChord T (noise n w f) l u = g.slope a := by
  have he := centred (Z := univ) (n := n) (w := w) hf le_rfl le_rfl
    l ⟨mem_univ _,hl,hlu.le.trans hu⟩ u ⟨mem_univ _,hl.trans hlu.le,hu⟩ hlu
  have hw : countIn (Ioc l u) w = g.hits a := by
    simpa only [hitEvent,region,h.1,h.2.1,mem_ofPred_eq] using h.2.2.2
  rw [naturalChord,he,observedMass_sub hl hlu.le,hw,slope,h.2.2.1,rate,region,
    h.1,h.2.1,NNReal.coe_mul,NNReal.coe_natCast,ENNReal.coe_toNNReal_eq_toReal,
    ← measureReal_def,densLaw_interval hf hp hl hlu.le hu,← hn]
  congr 1
  field_simp

theorem allowed_of_fit {Z : Set ℝ} {x : ℕ → ℝ} {j i k : ℕ} {a b : α} {c : ℝ}
    (hx : BestPath Z (histogramFee (observedMass n w) q (samplePrice n T G β)) x j)
    (hi : i+2 ≤ j) (ha : 0 ≤ A) (hb : B ≤ 1) (hl : A ≤ x i) (hu : x (i+2) ≤ B)
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t)
    (hE : BoundedSlope A B E f) (hD : BoundedSlope A B D q) (hβ : |β| ≤ β₀)
    (ht : 0 < T) (hg : 0 < G) (hn : T^3 = (n:ℝ))
    (h₁ : g.Records w (x i) (x (i+1)) a) (h₂ : g.Records w (x (i+1)) (x (i+2)) b)
    (hcut : max (T*(x (i+1)-x i)) (T*(x (i+2)-x (i+1))) ≤
      c*(2:ℝ)^k*(G/T)^(-(2:ℝ)/5)) :
    g.allowed c (2*D+E) (-β₀) k a b := by
  have h₀ := ha.trans hl
  have h₃ := hu.trans hb
  have hl' := hx.inc i (by omega)
  have hr' := hx.inc (i+1) hi
  have hs := hx.adjacent_natural hi hl hu (centred hf ha hb) hE hD ht hg hn
  dsimp only at hs
  rw [chord h₁ hf hp h₀ (hr'.le.trans h₃) hl' ht hn,
    chord h₂ hf hp (h₀.trans hl'.le) h₃ hr' ht hn] at hs
  refine ⟨h₁.2.1.trans h₂.1.symm,h₁.2.2.1.le.trans (le_trans (le_max_left _ _) hcut),
    h₂.2.2.1.le.trans (le_trans (le_max_right _ _) hcut),?_⟩
  change |g.slope a - g.slope b| ≤ _
  rw [h₁.2.2.1,h₂.2.2.1,← mul_add,sub_add_sub_cancel',neg_neg]
  refine hs.trans (add_le_add le_rfl (sqrt_le_sqrt ?_))
  have h₄ := sub_pos.mpr (hl'.trans hr')
  have h₅ := sub_pos.mpr hl'
  have h₆ := sub_pos.mpr hr'
  gcongr
  exact (neg_le_abs β).trans hβ

end ChainBins
end OracleCount.GridCone
