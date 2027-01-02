module

public import HaarRisk.KnotFreeSite
import Mathlib.Tactic

/-! # Gain from one free cut

See oracle/notes/knot-stein.md, "Small probability of missing the improvement".
Only the two signed increment tests at a deterministic site are used. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
variable {a δ L p A ε : ℝ} {B : Bins} {Y : ℝ → ℝ}

private theorem slope_bound (hd : 0 < δ) (hs : Success Y a δ A) {l r : ℝ}
    (hl : a ≤ l) (hr : r ≤ a+26*δ) (hw : δ ≤ r-l) :
    |(flat Y a r-flat Y a l)/(r-l)| ≤ 2*(A+1)/δ := by
  have h1 := abs_le.mp (hs.bound l hl (by linarith))
  have h2 := abs_le.mp (hs.bound r (by linarith) hr)
  rw [abs_div,abs_of_pos (hd.trans_le hw)]
  exact div_le_div₀ (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩) hd hw

private theorem signed_gain {D σ V t u R T M : ℝ}
    (h1 : Real.sqrt ε ≤ |D|) (hε : 0 < ε)
    (hs : σ = 1 ∨ σ = -1) (hD : D = |D| * σ)
    (ht : 0 ≤ t) (ht' : t ≤ T) (hR : |R| ≤ 2*M) (hu : 0 ≤ u)
    (hz : Real.sqrt ε/2 < σ*V-(T+M)*u) :
    ε ≤ 2*D*(V+u*t) - u*D*R := by
  have b : Real.sqrt ε ≤ σ*(2*(V+u*t)-u*R) := by
    obtain ⟨hr,hr'⟩ := abs_le.mp hR
    rcases hs with rfl|rfl
    · linarith only [hz, mul_nonneg hu ht, mul_nonneg hu (ht.trans ht'),
        mul_le_mul_of_nonneg_left hr' hu]
    · linarith only [hz, mul_le_mul_of_nonneg_left ht' hu, mul_le_mul_of_nonneg_left hr hu]
  have h := mul_le_mul h1 b (Real.sqrt_nonneg _) (abs_nonneg _)
  rw [← sq, Real.sq_sqrt hε.le] at h
  rw [hD]
  linarith only [h]

private theorem tangent (s : Site a δ) (hd : 0 < δ) (p : ℝ) (Y : ℝ → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ δ/20) :
    let Z := flat Y a
    let ml := (Z s.x-Z s.l)/(s.x-s.l)
    let mr := (Z s.r-Z s.x)/(s.r-s.x)
    2*jump Y s*(Z (s.x+u)-Z s.x) - u*jump Y s*(ml+mr) ≤
      score Z p (pair s.l (s.x+u) s.r) - score Z p (pair s.l s.x s.r) := by
  intro Z ml mr
  have hl : s.l < s.x := by linarith [s.hl]
  have hr : s.x < s.r := by linarith [s.hr]
  have hl' : s.l < s.x+u := by linarith
  have hr' : s.x+u < s.r := by linarith [s.hr]
  rw [pair_score hl' hr',pair_score hl hr,energy_eq Z hl,energy_eq Z hr]
  change 2*(ml-mr)*_ - u*(ml-mr)*_ ≤ _
  dsimp only [ml,mr]
  linarith only [energy_tangent Z ((Z s.x-Z s.l)/(s.x-s.l)) hl',
    energy_tangent Z ((Z s.r-Z s.x)/(s.r-s.x)) hr']

theorem move (s : Site a δ) (hd : 0 < δ) (hB : Valid δ L B)
    (he : (s.l,s.x) ∈ B) (hf : (s.x,s.r) ∈ B) (hs : Success Y a δ A)
    (hε : 0 < ε) (hgood : ¬ Missing Y s A ε) (p : ℝ) : Improves Y p δ L a ε B := by
  unfold Missing at hgood
  push Not at hgood
  obtain ⟨h1,h2⟩ := hgood
  obtain ⟨σ,hσ,hD⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ jump Y s = |jump Y s| * σ := by
    rcases le_total 0 (jump Y s) with h|h
    · exact ⟨1,Or.inl rfl,by rw [abs_of_nonneg h,mul_one]⟩
    · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨u,hu,hu',hz⟩ := h2 σ hσ
  have hl : s.l < s.x := by linarith [s.hl]
  have hr : s.x < s.r := by linarith [s.hr]
  have hl' : s.l < s.x+u := by linarith
  have hr' : s.x+u < s.r := by linarith [s.hr]
  let Z := flat Y a
  let ml := (Z s.x-Z s.l)/(s.x-s.l)
  let mr := (Z s.r-Z s.x)/(s.r-s.x)
  have hR : |ml+mr| ≤ 2*(2*(A+1)/δ) := by
    rw [two_mul (2*(A+1)/δ)]
    exact (abs_add_le _ _).trans (add_le_add (slope_bound hd hs s.ha (hr.le.trans s.hb) s.hl)
      (slope_bound hd hs (s.ha.trans hl.le) s.hb (by linarith [s.hr])))
  have hgain := signed_gain (t := s.x+u/2-a) h1 hε hσ hD (by linarith [s.ha])
    (by linarith [s.hb]) hR hu hz
  rw [show Y (s.x+u) - Y s.x - ((s.x+u)^2-s.x^2)/2 + u*(s.x+u/2-a) =
    Z (s.x+u)-Z s.x by unfold Z flat; ring] at hgain
  have hsc := hgain.trans (tangent s hd p Y hu hu')
  have hsub : pair s.l s.x s.r ⊆ B := Finset.union_subset
    (Finset.singleton_subset_iff.mpr he) (Finset.singleton_subset_iff.mpr hf)
  obtain ⟨C,hC,hchange,hout,_⟩ := change hB hsub (pair_piece hl hr) (pair_piece hl' hr')
    (pair_width (by linarith [s.hl]) (by linarith [s.hr])) (hB.1.proper _ he).1
    (hB.1.proper _ hf).2.2 (hl.trans hr) Y p
  rw [score_flat (pair_piece hl' hr') (hl.trans hr).le Y p a,
    score_flat (pair_piece hl hr) (hl.trans hr).le Y p a] at hchange
  refine ⟨C,hC,by linarith only [hchange,hsc],?_⟩
  intro t ht
  exact hout _ (ht.imp (fun h => h.trans s.ha) (fun h => s.hb.trans h))

end OracleCount.Knot.Free
