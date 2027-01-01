module
public import WidthPower.Robust
import Mathlib.Tactic

/-! On an interval of positive density, a near-maximiser for the power a with the cuts of a fine
mesh agrees with a near-maximiser of least squares. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised
open Penalised.Extreme.Fast (criterion)

variable {f : ℝ → ℝ} {n k : ℕ} {X : Fin n → ℝ} {D E B : Bins} {z : ℕ → ℝ}
  {a p w Δ Δ₁ r A K y U₀ κ κ₀ κ₁ lam ρ ε m s t : ℝ}

theorem NoiseBound.nonneg {T : Set ℕ} (hy : NoiseBound f w T X y) (hE : Valid w E) (hw : 0 < w) :
    0 ≤ y := by
  obtain ⟨C,hC,hs,-⟩ := exists_fine hE hw
  simpa using hy C hC hs ∅ (Finset.empty_subset _) (by simp) (fun e => e.1) (fun e => e.1) (by simp)

theorem burden_le (hw : 0 < w) (hE : Valid w E) (hp : 0 ≤ p) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hsq : r*w^2 ≤ A) (hnw : n*w ≤ A*r) (hst : s ≤ t)
    (hK : r*(∫ x in s..t, (ext f x-histogram X E x)^2) ≤ K)
    (hy : NoiseBound f w univ X y) (hyK : r*y ≤ K) :
    w*burden f X E p w y U₀ s t ≤ A*(14*K+4*A*h1Energy f)+p*U₀ := by
  have hy0 := hy.nonneg hE hw
  have hE0 : 0 ≤ h1Energy f := energy_nonneg _
  have hI := intervalIntegral.integral_nonneg_of_forall (μ := volume) hst
    (fun x => sq_nonneg (ext f x-histogram X E x))
  set J := ∫ x in s..t, (ext f x-histogram X E x)^2
  have e : w*burden f X E p w y U₀ s t = n*w*(2*J+4*w^2*h1Energy f+12*y)+p*U₀ := by
    unfold burden; field_simp; rfl
  rw [e]
  have h1 := mul_le_mul_of_nonneg_right hnw (by positivity : 0 ≤ 2*J+4*w^2*h1Energy f+12*y)
  have h2 := mul_le_mul_of_nonneg_right hsq hE0
  have h3 : r*(2*J+4*w^2*h1Energy f+12*y) ≤ 14*K+4*A*h1Energy f := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hA
  linarith

/-- Heights of the bins inside one mesh cell lie in the band of that cell. -/
theorem heights_band (hf : H1Density f) (hw : 0 < w) (hE : Valid w E) (ho : Osc f ε E)
    (hX : Flat f X w ε) (hερ : 8*ε ≤ ρ) {l u : ℝ} (hlu : ∀ x ∈ Icc l u, |ext f x-ext f l| ≤ ρ/4)
    {e : ℝ × ℝ} (he : e ∈ children E (l,u)) :
    sampleHeight X e.1 e.2 ∈ Icc (ext f l-ρ) (ext f l+ρ) := by
  obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp he
  obtain ⟨h4,h5,h6⟩ := hE.1.proper e h1
  have h7 := abs_le.mp (hX.near (x := e.1) hf hw h4 h6 (hE.2 e h1)
    fun x hx => ho e h1 x hx e.1 ⟨le_rfl,h5.le⟩)
  have h8 := hlu e.1 ⟨h2,h5.le.trans h3⟩
  have h9 := abs_le.mp h8
  have h10 := (abs_nonneg _).trans h8
  exact ⟨by linarith,by linarith⟩

theorem mesh_transfer (hf : H1Density f) (hn : 0 < n) (hw : 0 < w) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hA : 0 ≤ A) (hsq : r*w^2 ≤ A) (hnw : n*w ≤ A*r) (hm : Mesh z k) (hk : 0 < k)
    (hlam : 0 < lam) (hU₀ : 0 ≤ U₀) (hκ : 0 ≤ κ) (hκ₀ : 0 < κ₀)
    (hb : ∀ i < k, Band a (ext f (z i)) κ (ext f (z i)-ρ) (ext f (z i)+ρ) ∧
      ext f (z i)+ρ ≤ U₀ ∧ lam ≤ ext f (z i)^(a-1))
    (hz : ∀ i < k, ∀ x ∈ Icc (z i) (z (i+1)), |ext f x-ext f (z i)| ≤ ρ/4)
    (hX : Flat f X w ε) (hερ : 8*ε ≤ ρ)
    (hD : State f a p w ε X Δ D) (hE : State f 1 p w ε X Δ₁ E) (hΔ : 0 ≤ Δ)
    (hDz : ∀ i ≤ k, HasCuts {z i} D) (hEz : ∀ i ≤ k, HasCuts {z i} E)
    (hw₀ : w*Δ ≤ κ₁) (hw₁ : w*Δ₁ ≤ κ₁)
    (hKD : r*(∫ x in z 0..z k, (ext f x-histogram X D x)^2) ≤ K)
    (hKE : r*(∫ x in z 0..z k, (ext f x-histogram X E x)^2) ≤ K)
    (hy : NoiseBound f w univ X y) (hyK : r*y ≤ K)
    (hfin : κ₁+(k*κ₁+κ*(2*(A*(14*K+4*A*h1Energy f)+p*U₀)))/lam ≤ κ₀) :
    ∃ F, NearMax w (κ₀/w) (lsScore X p) F ∧
      ∀ x ∈ Ico (z 0) (z k), histogram X F x = histogram X D x := by
  have hzz : z 0 ≤ z k := hm.mono (Nat.zero_le _) le_rfl
  have hbf : ∀ i < k, ∀ x ∈ Icc (z i) (z (i+1)), ext f x ∈ Icc (ext f (z i)-ρ) (ext f (z i)+ρ) := by
    intro i hi x hx
    have h1 := hz i hi x hx
    have h2 := abs_le.mp h1
    have h3 := (abs_nonneg _).trans h1
    exact ⟨by linarith,by linarith⟩
  obtain ⟨F,hF,hFh⟩ := splice (v := fun i => ext f (z i)) (L := fun i => ext f (z i)-ρ)
    (U := fun i => ext f (z i)+ρ) hm hk hlam hU₀ hb hκ hf hn hw hp hΔ hD.max hE.max hDz hEz hbf
    (fun i hi e he => heights_band hf hw hD.max.valid hD.osc hX hερ (hz i hi) he)
    (fun i hi e he => heights_band hf hw hE.max.valid hE.osc hX hερ (hz i hi) he) hy
  refine ⟨F,nearMax_one.mp ⟨hF.valid,fun C hC => (hF.bound C hC).trans (add_le_add_right ?_ _)⟩,hFh⟩
  rw [le_div_iff₀ hw]
  have b1 := burden_le (U₀ := U₀) hw hD.max.valid hp hr hA hsq hnw hzz hKD hy hyK
  have b2 := burden_le (U₀ := U₀) hw hE.max.valid hp hr hA hsq hnw hzz hKE hy hyK
  set b₁ := burden f X D p w y U₀ (z 0) (z k)
  set b₂ := burden f X E p w y U₀ (z 0) (z k)
  have e : (Δ₁+(k*Δ+κ*(b₂+b₁))/lam)*w = w*Δ₁+(k*(w*Δ)+κ*(w*b₂+w*b₁))/lam := by field_simp
  rw [e]
  refine le_trans ?_ hfin
  have h1 : κ*(w*b₂+w*b₁) ≤ κ*(2*(A*(14*K+4*A*h1Energy f)+p*U₀)) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ
  have h2 : (k:ℝ)*(w*Δ) ≤ k*κ₁ := by gcongr
  gcongr

end OracleCount.WidthPower
