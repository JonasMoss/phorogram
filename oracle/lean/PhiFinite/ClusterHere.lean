module

public import PhiFinite.ClusterGood
public import PhiFinite.ClusterSum

/-! # The measure of the heights with a cluster

Stage 4 of `oracle/notes/phi-law-finite.md`, section 7, for one path outside the bad event.

* `here_cases`: a cluster has negative signs, or the path -g has a cluster with negative signs.
* `good_measure`: the set of heights in [0, 1] with a cluster is small. -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ Y τ d σ κ R Λ μ θ h : ℝ} {X w n m J N M i p q j : ℕ} {b g : ℕ → ℝ}

theorem here_clu {b : ℕ → ℝ} (h : Here δ ρ d σ Y X n g (pts (finCost δ e b g) M)) :
    ∃ i p q j, Clu δ e ρ d σ Y b X n M g i p q j := by
  obtain ⟨p, q, ⟨h1, h2, -, i, j, h3, h4, h5, h6, h7⟩, h8, h9, h10, h11⟩ := h
  exact ⟨i, p, q, j, h3, h4, h1, h2, h5, h6, h7, h10 i h3, h11 j h4, h8, h9⟩

/-! ### The path -g -/

theorem psum_minus (g : ℕ → ℝ) (k : ℕ) : psum (fun l => -g l) k = -psum g k := by
  induction k with
  | zero => simp [psum_zero]
  | succ k ih => rw [psum_succ, psum_succ, ih]; ring

theorem slope_minus (g : ℕ → ℝ) (i j : ℕ) :
    MeshExcess.slope (fun l => -g l) i j = -MeshExcess.slope g i j := by
  unfold MeshExcess.slope; rw [psum_minus, psum_minus]; ring

theorem fin_minus (δ e : ℝ) (b g : ℕ → ℝ) : finCost δ e b (fun l => -g l) = finCost δ e b g := by
  funext i j
  have h (k : ℕ) : flagF (fun l => -g l) k = flagF g k := by unfold flagF; simp only [abs_neg]
  unfold finCost baseCost
  rw [h, h, psum_minus, psum_minus,
    show (-psum g j - -psum g i)^2 = (psum g j - psum g i)^2 by ring]

theorem Clu.minus (C : Clu δ e ρ d σ Y b X n M g i p q j) :
    Clu δ e ρ d σ Y b X n M (fun l => -g l) i p q j := by
  refine ⟨?_, ?_, C.hpq, C.len, C.h1, C.h2, ?_, ?_, ?_, C.hp, C.hq⟩
  · rw [fin_minus]; exact C.hip
  · rw [fin_minus]; exact C.hqj
  · rw [slope_minus, slope_minus, ← neg_sub', abs_neg]; exact C.kink
  · rw [slope_minus, abs_neg]; exact C.s1
  · rw [slope_minus, abs_neg]; exact C.s2

theorem dL_minus (δ : ℝ) (g : ℕ → ℝ) (i p y : ℕ) :
    dL δ (fun l => -g l) i p y = -dL δ g i p y := by
  unfold dL; rw [slope_minus, psum_minus, psum_minus]; ring

theorem dR_minus (δ : ℝ) (g : ℕ → ℝ) (q j z : ℕ) :
    dR δ (fun l => -g l) q j z = -dR δ g q j z := by
  unfold dR; rw [slope_minus, psum_minus, psum_minus]; ring

/-! ### The signs -/

/-- Outside the bad event both signs are the same. -/
theorem here_cases {S : Finset ℝ} {J₁ J₂ : ℝ → ℕ} (F : Frame δ e ρ Y τ d X w n m J)
    (G : GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ g) (hb : Site b) (hθ : θ ∈ Icc (-1:ℝ) 1)
    (h : Here δ ρ d σ Y X n (lift δ (X-w) w (X+3*n) θ g)
      (pts (finCost δ e b (lift δ (X-w) w (X+3*n) θ g)) M)) :
    θ ∈ Gam δ e ρ d σ Y b X w n m M g ∨ -θ ∈ Gam δ e ρ d σ Y b X w n m M (fun l => -g l) := by
  obtain ⟨i, p, q, j, C⟩ := here_clu h
  have hX := F.hX
  have hsm : Smooth δ τ X n (lift δ (X-w) w (X+3*n) θ g) := fun l h1 h2 => by
    rw [lift_off (by rw [Finset.mem_Ico]; omega) (by rw [Finset.mem_Ico]; omega)]
    exact G.smooth l h1 h2
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := cell_index F C
  have ho := G.opp k k1 k2
  rw [← lift_cell_iff F k1 k2 _ _ θ g, ← lift_cell_iff F k1 k2 _ _ θ g] at ho
  rcases left_sign F C hb hsm with hL | hL <;> rcases right_sign F C hb hsm with hR | hR
  · right
    refine ⟨⟨by linarith [hθ.2], by linarith [hθ.1]⟩, i, p, q, j, ?_⟩
    rw [lift_neg, neg_neg]
    refine ⟨C.minus, fun y a1 a2 a3 => ?_, fun z a1 a2 a3 => ?_⟩
    · rw [dL_minus]; linarith [hL y a1 a2 a3]
    · rw [dR_minus]; linarith [hR z a1 a2 a3]
  · refine absurd (clu_cell F C k1 k2 k3 k4 k5 (by simp) (by simp) (fun y a1 a2 a3 => ?_)
      fun z a1 a2 a3 => ?_) ho.2
    · linarith [hL y a1 a2 a3]
    · linarith [hR z a1 a2 a3]
  · refine absurd (clu_cell F C k1 k2 k3 k4 k5 (by simp) (by simp) (fun y a1 a2 a3 => ?_)
      fun z a1 a2 a3 => ?_) ho.1
    · linarith [hL y a1 a2 a3]
    · linarith [hR z a1 a2 a3]
  · exact .inl ⟨hθ, i, p, q, j, C, hL, hR⟩

/-- The heights with a cluster have small measure. -/
theorem good_measure {S : Finset ℝ} {J₁ J₂ : ℝ → ℕ} (F : Frame δ e ρ Y τ d X w n m J)
    (G : GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ g)
    (G' : GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ (fun l => -g l)) (hδ1 : δ ≤ 1/16) (hb : Site b)
    (hΛ : 2 ≤ Λ) (hR : 0 ≤ R) (hκ : 0 < κ) (hN : 0 < N) (hNc : 12*(2/(δ*w)) ≤ ρ^2*κ/16*N)
    (hS : ∀ h ∈ S, Scale δ ρ Y τ d σ κ R Λ m J N (J₁ h) (J₂ h) h) {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hL : ∀ G : Set ℝ, (∀ h ∈ S, Gap G (1/(N:ℝ)) h) → LinBound G r s) :
    volume {θ | θ ∈ Icc (0:ℝ) 1 ∧ lift δ (X-w) w (X+3*n) θ g ∈
      {f | Here δ ρ d σ Y X n f (pts (finCost δ e b f) M)}} ≤ ENNReal.ofReal (2*(r+s)) := by
  have h1 := hL _ (good_gap F G hδ1 hb hΛ hR hκ hN hNc hS (b := b) (σ := σ)) 0 1 zero_le_one
  have h2 := hL _ (good_gap F G' hδ1 hb hΛ hR hκ hN hNc hS (b := b) (σ := σ)) (-1) 0 (by norm_num)
  have h3 := Measure.measure_preimage_neg (volume : Measure ℝ)
    (Gam δ e ρ d σ Y b X w n m M (fun l => -g l) ∩ Icc (-1) 0)
  calc _ ≤ volume ((Gam δ e ρ d σ Y b X w n m M g ∩ Icc 0 1) ∪
        Neg.neg ⁻¹' (Gam δ e ρ d σ Y b X w n m M (fun l => -g l) ∩ Icc (-1) 0)) := by
        refine measure_mono fun θ hθ => ?_
        have hθ1 := hθ.1.1
        have hθ2 := hθ.1.2
        rcases here_cases F G hb ⟨by linarith, hθ2⟩ hθ.2 with h4 | h4
        · exact .inl ⟨h4, hθ.1⟩
        · exact .inr ⟨h4, by change -1 ≤ -θ; linarith, by change -θ ≤ 0; linarith⟩
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (r*(1-0)+s) + ENNReal.ofReal (r*(0- -1)+s) := by rw [h3]; gcongr
    _ = _ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

end OracleCount.PhiFinite
