module
public import GridCounts.StableRampMatch
public import GridCounts.StableRampAdjacent
public import GridCounts.StableRampStarts
public import GridCounts.StableSlideWideRun
import Mathlib.Tactic

/-! # Transferring long bin matches from a splice

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A path on the larger window may incur much more excess than a single bin costs. Retain a portion of it on a path with small excess. Transfer the height bound and the matches in both directions to the original indices.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {r γ H A Z D b : ℝ} {W : ℝ → ℝ}
  {x y z : ℕ → ℝ} {j m l o c f i M : ℕ}

def rampFit (W : ℝ → ℝ) (H D b : ℝ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m c f : ℕ) : Prop :=
  (∀ p ∈ Icc (y c) (y f), |rampHeight W x j p - rampHeight W y m p| ≤ H) ∧
  (∀ k, c ≤ k → k < f → D ≤ y (k+1)-y k →
    ∃ v < j, |x v - y k| ≤ b ∧ |x (v+1) - y (k+1)| ≤ b) ∧
  (∀ v < j, y c ≤ x v → x (v+1) ≤ y f → D ≤ x (v+1)-x v →
    ∃ k, c ≤ k ∧ k < f ∧ |x v - y k| ≤ b ∧ |x (v+1) - y (k+1)| ≤ b)

theorem Route.rampHeight_piece (hy : Route S 0 r y m) (hz : Route S 0 r z l)
    (hcf : c ≤ f) (hf : f ≤ m) (ho : o+(f-c) ≤ l)
    (he : ∀ n ≤ f-c, z (o+n) = y (c+n)) (W : ℝ → ℝ) {p : ℝ}
    (hp : p ∈ Icc (y c) (y f)) : rampHeight W z l p = rampHeight W y m p := by
  induction f, hcf using Nat.le_induction with
  | base =>
    have h : z o = y c := he 0 (by omega)
    rw [show p = y c by exact le_antisymm hp.2 hp.1,hy.rampHeight_knot W hf,← h,
      hz.rampHeight_knot W (by omega : o ≤ l)]
  | succ f hcf ih =>
    rcases le_total p (y f) with h|h
    · exact ih (by omega) (by omega) (fun n hn => he n (by omega)) ⟨hp.1,h⟩
    have h₁ : z (o+(f-c)) = y f := by rw [he _ (by omega),Nat.add_sub_of_le hcf]
    have h₂ : z (o+(f-c)+1) = y (f+1) := by
      rw [Nat.add_assoc,he _ (by omega),← Nat.add_assoc,Nat.add_sub_of_le hcf]
    rw [hz.rampHeight_chord W (by omega : o+(f-c) < l) (by rwa [h₁]) (by rw [h₂]; exact hp.2),
      h₁,h₂,hy.rampHeight_chord W hf h hp.2]

theorem rampFit_of_piece (hs : (S ∩ Icc 0 r).Finite)
    (hx : turnNear S 0 r γ W x j) (hy : Route S 0 r y m) (hz : turnNear S 0 r γ W z l)
    (hcf : c ≤ f) (hf : f ≤ m) (ho : o+(f-c) ≤ l)
    (he : ∀ n ≤ f-c, z (o+n) = y (c+n))
    (hb : 0 < b) (hD : 4*b ≤ D) (hH : 8*H ≤ b*D) (hγ : 32*γ < b*D^2)
    (hg : ∀ p ∈ Icc (y c) (y f), |rampHeight W x j p - rampHeight W z l p| ≤ H) :
    rampFit W H D b x j y m c f := by
  refine ⟨fun p hp => by rw [← hy.rampHeight_piece hz.1 hcf hf ho he W hp]; exact hg p hp,?_,?_⟩
  · intro k hk hk' hw
    have h₁ : z (o+(k-c)) = y k := by rw [he _ (by omega),Nat.add_sub_of_le hk]
    have h₂ : z (o+(k-c)+1) = y (k+1) := by
      rw [Nat.add_assoc,he _ (by omega),← Nat.add_assoc,Nat.add_sub_of_le hk]
    rw [← h₁,← h₂]
    refine hx.ramp_match hs hz (by omega : o+(k-c) < l) hb hD (by rwa [h₁,h₂]) hH hγ ?_
    rw [h₁,h₂]
    exact fun p hp => hg p ⟨(hy.mono.monotoneOn (hcf.trans hf) (hk'.le.trans hf) hk).trans hp.1,
      hp.2.trans (hy.mono.monotoneOn (Nat.le_trans hk' hf) hf hk')⟩
  · intro v hv hl hr hw
    obtain ⟨k,hk,h₁,h₂⟩ := hz.ramp_match hs hx hv hb hD hw hH hγ fun p hp => by
      rw [abs_sub_comm]
      exact hg p ⟨hl.trans hp.1,hp.2.trans hr⟩
    have h₃ : z o = y c := he 0 (by omega)
    have h₄ : z (o+(f-c)) = y f := by rw [he _ le_rfl,Nat.add_sub_of_le hcf]
    have hk₀ : o ≤ k := by
      by_contra! h
      have hle := hz.1.mono.monotoneOn hk (by omega : o ≤ l) h
      linarith only [hle,h₃,hl,hw,hD,hb,(abs_le.mp h₂).1]
    have hk₁ : k < o+(f-c) := by
      by_contra! h
      have hle := hz.1.mono.monotoneOn ho hk.le h
      linarith only [hle,h₄,hr,hw,hD,hb,(abs_le.mp h₁).2]
    have hk₂ := he (k-o) (by omega)
    have hk₃ := he (k-o+1) (by omega)
    rw [Nat.add_sub_of_le hk₀] at hk₂
    rw [← Nat.add_assoc,Nat.add_sub_of_le hk₀,← Nat.add_assoc] at hk₃
    rw [hk₂,abs_sub_comm] at h₁
    rw [hk₃,abs_sub_comm] at h₂
    exact ⟨c+(k-o),by omega,by omega,h₁,h₂⟩

end OracleCount.GridCone
