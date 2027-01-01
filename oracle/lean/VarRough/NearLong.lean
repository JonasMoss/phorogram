module

public import VarRough.BentForce
public import CountClt.BlockCut
import Mathlib.Tactic

/-! # No long bin across a block where the density is only nearly linear

`CountClt.BlockCut` compares a long bin with J equal parts of it and needs a Lipschitz bound on all
of [0,1]. Here the bin is split at a point p of the block (`Ready.no_long_near`). If both ends are
within a distance h of p, the line near p gives the gain. If one end is farther away, the bin is cut
into four parts, two of which have length h/4 and lie next to p. Their gain is of order T³ and the
noise is at most of order T². Nothing is asked of f beyond the distance h. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open GeneralPilot OracleCount.AlmostSure SharpRisk OracleCount.CLT

/-- Seen from the points of [c,d], f is close to lines of slope a up to the distance h. -/
def NearLine (f : ℝ → ℝ) (a h η T c d : ℝ) : Prop :=
  ∀ y ∈ Icc c d, ∀ z ∈ Icc (0:ℝ) 1, |z-y| ≤ h → |f z - f y - a*(z-y)| ≤ η*(|z-y| + 1/T)

/-- The constants for a long bin. C is the constant of the increments of the path. -/
structure Wide (Λ a C m h η T : ℝ) : Prop where
  one : 1 ≤ m
  posh : 0 < h
  eta : 16*η ≤ |a|
  big : 8*C < Λ*|a| *m
  size : 2 ≤ h*T
  top : 65536*C^2 < (Λ*a)^2*h^3*T

variable {f g : ℝ → ℝ} {Λ B K e T a b c d x z p m h η κ : ℝ} {n : ℕ} {w : Batch} {σ : ℝ → Bool}
  {P : Bins}

/-- A bin of an optimal partition costs no more than any partition of it. -/
theorem Ready.part_le (hR : Ready f Λ B K e g n T c d x w)
    (hP : WinMin f n a b w σ P) {l r : ℝ} (he : (l,r) ∈ P) {N : Bins} (pN : PartOn l r N) :
    markBin f n w σ (l,r) ≤ ∑ e ∈ N, markBin f n w σ e := by
  obtain ⟨h3, h4, h5⟩ := hP.part.proper _ he
  simp only at h3 h4 h5
  have hs3 (φ : ℝ × ℝ → ℝ) := hP.part.sum_three he φ
  have pA := hP.part.left_of he
  have pB := hP.part.right_of he
  simp only at hs3 pA pB
  have pNB := pN.union pB h4.le h5
  have h6 := hP.le_marked hR.cont hR.posn (h3.trans_lt (h4.trans_le h5))
    (pA.union pNB h3 (h4.le.trans h5)) hP.left hP.right
  change ∑ e ∈ P, markBin f n w σ e ≤ ∑ e ∈ _, markBin f n w σ e at h6
  rw [hs3, Finset.sum_union (pA.disjoint pNB), Finset.sum_union (pN.disjoint pB)] at h6
  linarith

/-- The marked cost of a bin in local units. -/
theorem Ready.units (hR : Ready f Λ B K e g n T c d x w) {l r : ℝ} (h0 : 0 ≤ l) (h1 : l < r)
    (h2 : r ≤ 1) : Λ^2*markBin f n w σ (l,r) =
      (height (lawTime (densLaw f)) Λ n T w x σ r - height (lawTime (densLaw f)) Λ n T w x σ l)^2 /
        (T*(r-l)) + T^3*Λ^2*bias f l r := by
  rw [bin_step (w := w) (σ := σ) hR.cont hR.dens hR.posT hR.size h0 h1 h2
    (unit_bias hR.cont hR.posΛ hR.posT x h1), CountClt.step, unit_bias hR.cont hR.posΛ hR.posT x h1]
  simp only
  rw [← mul_sub, sub_sub_sub_cancel_right]

/-- The noise of two parts against the noise of the bin. -/
theorem noise_gain {A D C m d e : ℝ} (hA : 1 ≤ A) (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hd : |d| ≤ C*(1+A)) (he : |e| ≤ C*(1+D)) (hm : m ≤ A) (hm' : m ≤ D) {κ : ℝ} (hκ : 0 < κ)
    (hb : 8*C < κ*m) : d^2/A + e^2/D < (d+e)^2/(A+D) + κ^2*(A*D*(A+D))/16 := by
  have hA0 : 0 < A := by linarith
  have hD0 : 0 < D := by linarith
  have h3 : d^2/A + e^2/D - (d+e)^2/(A+D) = (D*d - A*e)^2/(A*D*(A+D)) := by
    field_simp; ring
  have h4 : |D*d - A*e| ≤ C*(A+D+2*(A*D)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hA0, abs_of_pos hD0]
    have := mul_le_mul_of_nonneg_left hd hD0.le
    have := mul_le_mul_of_nonneg_left he hA0.le
    linarith
  have h5 : A + D ≤ 2*(A*D) := by nlinarith
  have h7 : 0 < A*D := by positivity
  have h6 : C*(A+D+2*(A*D)) < κ*(A*D*(A+D))/4 := by
    have h8 : C*(A+D+2*(A*D)) ≤ C*(4*(A*D)) := mul_le_mul_of_nonneg_left (by linarith) hC
    have h9 : 8*C*(A*D) < κ*m*(A*D) := mul_lt_mul_of_pos_right hb h7
    have h10 : κ*(2*m)*(A*D) ≤ κ*(A+D)*(A*D) := by gcongr; linarith
    linarith
  have h8 : (D*d - A*e)^2 < (κ*(A*D*(A+D))/4)^2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ (h4.trans_lt h6) (abs_nonneg _) two_ne_zero
  have h9 : (D*d - A*e)^2/(A*D*(A+D)) < κ^2*(A*D*(A+D))/16 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

theorem rough_nonneg (hR : Ready f Λ B K e g n T c d x w) : 0 ≤ rough Λ B K e := by
  have := hR.posK; have := hR.posΛ; have := hR.posB; have := hR.pose; unfold rough; positivity

/-- f is close to a line on a short interval around p. -/
theorem NearLine.on (hN : NearLine f κ h η T c d) (hp : p ∈ Icc c d) (hη : 0 ≤ η) {l r E : ℝ}
    (h0 : 0 ≤ l) (h1 : r ≤ 1) (hl : p - E ≤ l) (hr : r ≤ p + E) (hE : E ≤ h) :
    ∀ y ∈ Icc l r, |f y - (κ*y + (f p - κ*p))| ≤ η*(E + 1/T) := fun y hy => by
  have h2 : |y-p| ≤ E := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h3 := hN p hp y ⟨h0.trans hy.1, hy.2.trans h1⟩ (h2.trans hE)
  rw [show f y - (κ*y + (f p - κ*p)) = f y - f p - κ*(y-p) by ring]
  exact h3.trans (by gcongr)

/-- **A bin cannot contain two long stretches next to p**, if T is large. -/
theorem Ready.no_far (hR : Ready f Λ B K e g n T c d x w) (hab : Around a b c d)
    (hP : WinMin f n a b w σ P) (hp : p ∈ Ioo c d) (hN : NearLine f κ h η T c d)
    (hη : 0 ≤ η) (hW : Wide Λ κ (rough Λ B K e) m h η T) {l r q : ℝ} (he : (l,r) ∈ P)
    (h1 : 1 ≤ T*(q-l)) (h2 : 1 ≤ T*(r-(q+h/2))) (h3 : p - h/2 ≤ q) (h4 : q ≤ p) : False := by
  have hT := hR.posT
  have hh := hW.posh
  have hC := rough_nonneg hR
  obtain ⟨h5, h6, h7⟩ := hP.part.proper _ he
  simp only at h5 h6 h7
  have hl0 := hab.a0.trans h5
  have hr1 := h7.trans hab.b1
  have hlq : l < q := by by_contra! h; nlinarith
  have hqr : q + h/2 < r := by by_contra! h; nlinarith
  have q1 : q < q + h/4 := by linarith
  have q2 : q + h/4 < q + h/2 := by linarith
  have p1 := PartOn.single hlq
  have p2 := PartOn.single q1
  have p3 := PartOn.single q2
  have p4 := PartOn.single hqr
  have p34 := p3.union p4 q2.le hqr.le
  have p234 := p2.union p34 q1.le (q2.trans hqr).le
  have main := Ready.part_le hR hP he (p1.union p234 hlq.le (q1.trans (q2.trans hqr)).le)
  rw [Finset.sum_union (p1.disjoint p234), Finset.sum_union (p2.disjoint p34),
    Finset.sum_union (p3.disjoint p4)] at main
  simp only [Finset.sum_singleton] at main
  have m2 := mul_le_mul_of_nonneg_left main (sq_nonneg Λ)
  rw [mul_add, mul_add, mul_add, Ready.units hR hl0 h6 hr1,
    Ready.units hR hl0 hlq (by linarith), Ready.units hR (by linarith) q1 (by linarith),
    Ready.units hR (by linarith) q2 (by linarith), Ready.units hR (by linarith) hqr hr1] at m2
  set H := height (lawTime (densLaw f)) Λ n T w x σ
  set C := rough Λ B K e
  -- the noise
  have hH (y : ℝ) (y0 : l ≤ y) (y1 : y ≤ r) : |H y - H p| ≤ 2*C*T := by
    refine (hR.height_le (σ := σ) hp (hl0.trans y0) (y1.trans hr1) fun hσ =>
      (y1.trans hr1).lt_of_ne fun h10 => ?_).trans ?_
    · have : y = b := le_antisymm (y1.trans h7) (h10 ▸ hab.b1)
      rw [this, hP.right] at hσ
      exact Bool.false_ne_true hσ
    · have b2 : T*|y-p| ≤ T*1 := by
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hT.le <;> linarith
      have := hR.oneT
      calc C*(1+T*|y-p|) ≤ C*(2*T) := mul_le_mul_of_nonneg_left (by linarith) hC
        _ = _ := by ring
  have hpart (u v : ℝ) (u0 : l ≤ u) (v1 : v ≤ r) (huv : u < v) (hlen : 1/2 ≤ T*(v-u)) :
      (H v - H u)^2/(T*(v-u)) ≤ 32*C^2*T^2 := by
    rw [div_le_iff₀ (by linarith)]
    have a1 := abs_le.mp (hH v (by linarith) v1)
    have a2 := abs_le.mp (hH u u0 (by linarith))
    have a3 : (H v - H u)^2 ≤ (4*C*T)^2 :=
      sq_le_sq' (by linarith [a1.1, a2.2]) (by linarith [a1.2, a2.1])
    nlinarith [mul_le_mul_of_nonneg_left hlen (show 0 ≤ 32*C^2*T^2 by positivity)]
  have hq : 1/2 ≤ T*(h/4) := by linarith [hW.size]
  have n1 := hpart l q le_rfl (by linarith) hlq (by linarith)
  have n2 := hpart q (q+h/4) hlq.le (by linarith) q1 (by rwa [add_sub_cancel_left])
  have n3 := hpart (q+h/4) (q+h/2) (by linarith) hqr.le q2
    (by rwa [show q+h/2-(q+h/4) = h/4 by ring])
  have n4 := hpart (q+h/2) r (by linarith) le_rfl hqr (by linarith)
  have n0 : 0 ≤ (H r - H l)^2/(T*(r-l)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hT.le (by linarith))
  -- the bias
  have hline := hN.on (Ioo_subset_Icc_self hp) hη (l := q) (r := q+h/2) (E := h/2) (by linarith)
    (by linarith) h3 (by linarith) (by linarith)
  have hTi : 1/T ≤ h/2 := by rw [div_le_iff₀ hT]; linarith [hW.size]
  have b1 := gap_line hR.cont q1 q2 hline (by
    have : η*(h/2+1/T) ≤ η*h := by gcongr; linarith
    have := mul_le_mul_of_nonneg_right hW.eta hh.le
    linarith)
  have b2 := bias_parts hR.cont hlq.le (q1.trans (q2.trans hqr)).le
  have b3 := bias_parts hR.cont (q1.trans q2).le hqr.le
  have b4 := mul_le_mul_of_nonneg_left (show bias f l q + (bias f q (q+h/4) +
    bias f (q+h/4) (q+h/2) + bias f (q+h/2) r) + κ^2*h^3/512 ≤ bias f l r by linarith)
    (show 0 ≤ T^3*Λ^2 by positivity)
  have b5 := mul_lt_mul_of_pos_right hW.top (show 0 < T^2 by positivity)
  have b6 : 0 ≤ C^2*T^2 := by positivity
  linarith

/-- **No long bin across the block.** f need not be Lipschitz. -/
theorem Ready.no_long_near (hR : Ready f Λ B K e g n T c d x w) (hab : Around a b c d)
    (hP : WinMin f n a b w σ P) (hp : p ∈ Ioo c d) (hN : NearLine f κ h η T c d)
    (hη : 0 ≤ η) (hκ : κ ≠ 0) (hW : Wide Λ κ (rough Λ B K e) m h η T) {l r : ℝ}
    (he : (l,r) ∈ P) (h1 : m ≤ T*(p-l)) (h2 : m ≤ T*(r-p)) : False := by
  have hT := hR.posT
  have hh := hW.posh
  have hm := hW.one
  have hhT := hW.size
  rcases lt_or_ge h (r-p) with hr | hr
  · refine Ready.no_far hR hab hP hp hN hη hW (q := p) he (by linarith) ?_ (by linarith) le_rfl
    have : T*(h/2) ≤ T*(r-(p+h/2)) := by gcongr; linarith
    linarith
  rcases lt_or_ge h (p-l) with hl | hl
  · refine Ready.no_far hR hab hP hp hN hη hW (q := p-h/2) he ?_ ?_ le_rfl (by linarith)
    · have : T*(h/2) ≤ T*(p-h/2-l) := by gcongr; linarith
      linarith
    · rw [sub_add_cancel]; linarith
  have hC := rough_nonneg hR
  obtain ⟨h5, h6, h7⟩ := hP.part.proper _ he
  simp only at h5 h6 h7
  have hl0 := hab.a0.trans h5
  have hr1 := h7.trans hab.b1
  have hlp : l < p := by by_contra! h; nlinarith
  have hpr : p < r := by by_contra! h; nlinarith
  have p1 := PartOn.single hlp
  have p2 := PartOn.single hpr
  have main := Ready.part_le hR hP he (p1.union p2 hlp.le hpr.le)
  rw [Finset.sum_union (p1.disjoint p2)] at main
  simp only [Finset.sum_singleton] at main
  have m2 := mul_le_mul_of_nonneg_left main (sq_nonneg Λ)
  rw [mul_add, Ready.units hR hl0 h6 hr1, Ready.units hR hl0 hlp (by linarith),
    Ready.units hR (by linarith) hpr hr1] at m2
  have k1 := hR.height_le (σ := σ) hp hl0 (by linarith) fun _ => by linarith
  have k2 := hR.height_le (σ := σ) hp (by linarith) hr1 fun hσ => hr1.lt_of_ne fun h10 => by
    have : r = b := le_antisymm h7 (h10 ▸ hab.b1)
    rw [this, hP.right] at hσ
    exact Bool.false_ne_true hσ
  set H := height (lawTime (densLaw f)) Λ n T w x σ
  set C := rough Λ B K e
  rw [abs_sub_comm l p, abs_of_pos (sub_pos.mpr hlp), abs_sub_comm] at k1
  rw [abs_of_pos (sub_pos.mpr hpr)] at k2
  have g1 := noise_gain (hm.trans h1) (hm.trans h2) hC k1 k2 h1 h2
    (mul_pos hR.posΛ (abs_pos.mpr hκ)) hW.big
  rw [show H p - H l + (H r - H p) = H r - H l by ring,
    show T*(p-l) + T*(r-p) = T*(r-l) by ring, mul_pow, sq_abs] at g1
  -- the line
  obtain ⟨E, hE⟩ : ∃ E, E = max (p-l) (r-p) := ⟨_, rfl⟩
  have e1 : p-l ≤ E := hE ▸ le_max_left _ _
  have e2 : r-p ≤ E := hE ▸ le_max_right _ _
  have hline := hN.on (Ioo_subset_Icc_self hp) hη (l := l) (r := r) (E := E) hl0 hr1
    (by linarith) (by linarith) (hE ▸ max_le hl hr)
  have e3 : E + 1/T ≤ r - l := by
    have a1 : 1/T ≤ p-l := by rw [div_le_iff₀ hT]; linarith
    have a2 : 1/T ≤ r-p := by rw [div_le_iff₀ hT]; linarith
    rcases max_choice (p-l) (r-p) with h3 | h3 <;> rw [hE, h3] <;> linarith
  have b1 := gap_line hR.cont hlp hpr hline (by
    have a1 : η*(E+1/T) ≤ η*(r-l) := by gcongr
    have a2 := mul_le_mul_of_nonneg_right hW.eta (show 0 ≤ r-l by linarith)
    have a3 : 0 ≤ η*(r-l) := mul_nonneg hη (by linarith)
    linarith)
  have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ T^3*Λ^2 by positivity)
  linarith

end OracleCount.VarRough
