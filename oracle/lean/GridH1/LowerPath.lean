module

public import GridH1.ActiveReward
public import GridH1.ChargeBound
public import GridH1.LevelTail
public import GridH1.SafeSlope
public import GridH1.Scale

/-! # The lower bound on one sample

Many observations have small drift. They lie in cells with a rewarded point, up to an error. The
rewarded points are paid for by the number of bins and the sum of the levels. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {lam hi : ℝ}

theorem lower_path {d : Walker} {X : Fin d.n → ℝ} {B : Bins} {m k₀ K : ℕ} {t : ℕ → ℕ}
    {T M α ν c₁ A₂ D₀ Z : ℝ} {Kc V : ℕ → ℝ} {p : ℕ → Prop} {N : ℕ → ℕ → Prop}
    (hf : PosDens f g lam) (sp : Spot f lam hi 0 1) (hi1 : 1 ≤ hi) (hM : 2*M ≤ hi)
    (w : Scale d.n d.G d.Q T ν M α) (hd : d.Good lam hi) (hτ : d.τ = gridTime f d.G)
    (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ)) (hA₂ : 0 < A₂)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hB : GridFit f X d.G B) (s : GridSeq B d.G m t)
    (hstrip : c₁*(√((d.n:ℝ)/d.G)*√(d.Q:ℝ)/4)*T^2 ≤ ((Finset.univ.filter fun i : Fin d.n =>
      p ⌊X i*d.G⌋₊ ∧ |drift X B (X i)| ≤ √((d.n:ℝ)/d.G)*√(d.Q:ℝ)/4).card:ℝ))
    (hN : ∀ i < m, ∀ e, p e → t i+d.Q ≤ e → e+d.Q ≤ t (i+1) → N (t i) (t (i+1)))
    (hKc : CellSup f X d.G hi Kc) (hKc0 : ∀ e, 0 ≤ Kc e) (hloss : (d.n:ℝ)*lossOf f X B ≤ D₀)
    (hch : ∀ dir, (rewarded d N X (times f X) m t dir:ℝ) ≤ Z + A₂*d.Q*
      (m + (∑ j ∈ Finset.range (m-1), lev g lam 1 d.n d.G (t j) (t (j+2)) : ℕ)))
    (hV : ((∑ j ∈ Finset.range (m-1), lev g lam 1 d.n d.G (t j) (t (j+2)) : ℕ):ℝ) ≤
      k₀*(2*m+1) + ∑ k ∈ Finset.Ico k₀ K, (2*V k + 1)) :
    c₁/(8*hi)*√(T*d.G/d.Q) ≤ 64*hi*(∑ e ∈ Finset.range d.G, Kc e)/d.Q^2 + 64*D₀/d.Q^2 +
      2*Z/d.Q + 2*D₀ + 4*A₂*∑ k ∈ Finset.Ico k₀ K, V k + 2*A₂*K +
      (2*A₂+6+4*A₂*k₀)*(m+1) := by
  have hG := hd.clock.gpos
  have hn := hd.clock.npos
  have hQ0 := hd.qpos
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hG
  have hn' : (0:ℝ) < d.n := by exact_mod_cast hn
  have hQ : (0:ℝ) < d.Q := by exact_mod_cast hQ0
  have hhi : 0 < hi := by linarith
  have h1 := active_count (p := p) hf sp hi1 hB.1 hn hG hQ0
    (w.size.trans (mul_le_mul_of_nonneg_right hM (by positivity))) hKc hKc0 hX
  have h2 := active_rewarded hf hd hτ hda hX s hB.1 hN
  rw [hda] at h2
  set Ac := ((activeAt p X B d.G (√((d.n:ℝ)/d.G)*√(d.Q:ℝ))).card:ℝ)
  set R := √(T*d.G/d.Q)
  set SK := ∑ e ∈ Finset.range d.G, Kc e
  set lv := ((∑ j ∈ Finset.range (m-1), lev g lam 1 d.n d.G (t j) (t (j+2)) : ℕ):ℝ)
  set Vs := ∑ k ∈ Finset.Ico k₀ K, V k
  have h3 : c₁/(8*hi)*(d.Q*R) ≤ 64*hi*SK/d.Q + 64*(d.n*lossOf f X B)/d.Q + Ac := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*hi*((d.n:ℝ)/d.G))
    calc 2*hi*((d.n:ℝ)/d.G)*(c₁/(8*hi)*(d.Q*R)) = c₁/4*((d.n:ℝ)/d.G*(d.Q*R)) := by
          field_simp; ring
      _ = c₁*(√((d.n:ℝ)/d.G)*√(d.Q:ℝ)/4)*T^2 := by rw [← w.balance]; ring
      _ ≤ _ := hstrip.trans h1
  have hlv : lv ≤ 2*k₀*(m+1) + 2*Vs + K := by
    refine hV.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h4 : (∑ k ∈ Finset.Ico k₀ K, (1:ℝ)) ≤ K := by
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.sub_le _ _
    have h5 : (0:ℝ) ≤ k₀ := Nat.cast_nonneg _
    linarith
  have h4 : (rewarded d N X (times f X) m t true:ℝ) + rewarded d N X (times f X) m t false ≤
      2*Z + 2*A₂*d.Q*(m+lv) := by linarith [hch true, hch false]
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have h5 : c₁/(8*hi)*(d.Q*R) ≤ 64*hi*SK/d.Q + 64*D₀/d.Q + 2*Z + 2*A₂*d.Q*(m+lv) +
      6*d.Q*m + 2*(d.Q*D₀) := by
    have e1 : 64*(d.n*lossOf f X B)/d.Q ≤ 64*D₀/d.Q := by gcongr
    have e2 : 2*(d.Q*(d.n*lossOf f X B)) ≤ 2*(d.Q*D₀) := by gcongr
    linarith
  have h6 : c₁/(8*hi)*R ≤ 64*hi*SK/d.Q^2 + 64*D₀/d.Q^2 + 2*Z/d.Q + 2*A₂*(m+lv) + 6*m + 2*D₀ := by
    refine le_of_mul_le_mul_left ?_ hQ
    calc d.Q*(c₁/(8*hi)*R) = c₁/(8*hi)*(d.Q*R) := by ring
      _ ≤ _ := h5
      _ = _ := by field_simp
  have h7 : 2*A₂*(m+lv) ≤ 2*A₂*(m+(2*k₀*(m+1) + 2*Vs + K)) := by gcongr
  have h8 : 0 ≤ A₂ := hA₂.le
  refine h6.trans ?_
  linarith

/-- A lower bound that fails only on a bad event or when Φ is large. -/
theorem dens_markov (hD : Dens f g) {n G : ℕ} {E : Set (Fin n → ℝ)} {Φ : (Fin n → ℝ) → ℝ}
    {δ b x : ℝ} (hE : (iidLaw (densLaw f) n).real Eᶜ ≤ δ/2)
    (hΦ : Integrable Φ (iidLaw (densLaw f) n)) (hΦ0 : ∀ X, 0 ≤ Φ X) (hb : 0 < b)
    (hm : ∫ X, Φ X ∂iidLaw (densLaw f) n ≤ δ/2*b)
    (h : ∀ᵐ X ∂iidLaw (densLaw f) n, X ∈ E → Φ X < b → x ≤ gridMinOf f G X) :
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < x} ≤ δ := by
  have := hD.prob
  let P := iidLaw (densLaw f) n
  have h1 : P.real {X | gridMinOf f G X < x} ≤ P.real (Eᶜ ∪ {X | b ≤ Φ X}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h] with X hX hlt
    by_contra hnot
    obtain ⟨h2, h3⟩ := not_or.mp hnot
    exact absurd (hX (not_not.mp h2) (not_le.mp h3)) (not_le.mpr hlt)
  have h2 : b*P.real {X | b ≤ Φ X} ≤ ∫ X, Φ X ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hΦ0) hΦ b
  have h3 : P.real {X | b ≤ Φ X} ≤ δ/2 := by
    refine le_of_mul_le_mul_left ?_ hb
    linarith [h2.trans hm]
  linarith [h1.trans (measureReal_union_le _ _)]

end OracleCount.GridH1
