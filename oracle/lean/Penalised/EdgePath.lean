module
public import Penalised.EdgeBase
import Mathlib.Tactic

/-! A repaired near fit admits a local risk bound on the interval between
its two prescribed cuts. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

private theorem edge_triangle {a b : ℝ} {f : ℝ → ℝ} {n : ℕ} (X : Fin n → ℝ)
    {B D : Bins} (hf : H1Density f) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hB : FreePartition B) (hD : FreePartition D) :
    (∫ t in a..b, (f t - histogram X B t)^2) ≤
      2 * (∫ t in a..b, (f t - histogram X D t)^2) + 2 * fitDistSq X D B := by
  have sub : uIcc a b ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb
  have hi := (Local.glue_patch_int hf hB X).mono_set sub
  have hj := (Local.glue_patch_int hf hD X).mono_set sub
  have hu := boundary_dist_int hD hB X
  have hz := hu.mono_set sub
  have ht := intervalIntegral.integral_mono_on hab.le hi ((hj.const_mul 2).add (hz.const_mul 2))
    (fun t _ => by
      linarith only [sq_nonneg (f t - 2*histogram X D t + histogram X B t)])
  rw [intervalIntegral.integral_add (hj.const_mul _) (hz.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval ha hab.le hb
      (ae_of_all _ fun _ => sq_nonneg _) hu) (by norm_num)))

theorem edge_path {a b c w p δ ρ r Y : ℝ} {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}
    (hf : H1Density f) (ha : 0≤a) (hab : a<b) (hb : b≤1) (hw : 0<w)
    (hp : 0≤p) (hn : 0<n) (hr : 0≤r) (hc : 0<c) (h1 : r*w^2 ≤ (2*c)^2)
    (h2 : r/(n*w) ≤ 2/c) (hB : NearMax w δ (lsScore X p) B)
    (h : EdgeOK X a b w p δ ρ) (hρ : 0≤ρ)
    (hY : ∀ C : Bins, Valid w C → (∀ e ∈ C, e.2-e.1 ≤ 2*w) →
      (∑ e ∈ children C (a,b), massErr (ext f) X e.1 e.2 ^ 2 / (e.2-e.1)) ≤ Y) :
    edgeLoss f a b r X B ≤ 64*c^2 * edgeEnergy f a b + 4*r*Y +
      (8*p/c)*sampleMass X a b + 12*ρ/c := by
  obtain ⟨D,hD,hz,hdis⟩ := h B hB
  obtain ⟨C,hC,hs,hR⟩ := exists_fine hD.valid hw
  have hz' : HasCuts {a,b} C := by
    intro z hz' e he
    obtain ⟨d,hd,hl,hu⟩ := hR e he
    exact (hz z hz' d hd).imp (fun H => hu.trans H) (fun H => H.trans hl)
  have hv := edge_comparison ha hab hb hD hz hw hp hn hf.dens.cont hC hR
  have hg := (fine_risk_children hf.dens hC hz' ha hab.le hb hw hs X).trans
    (add_le_add le_rfl (hY C hC hs))
  have heq : (∑ e ∈ children D (a,b), binLossOf (ext f) X e.1 e.2) =
      ∫ t in a..b, (f t - histogram X D t)^2 := by
    rw [← sum_children_loss hD.valid.1 hz ha hab.le hb hf X]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hl,hm,hu⟩ := hD.valid.1.proper e (Finset.mem_filter.mp he).1
    unfold binLossOf
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hm.le] at ht
    simp only [ext_eq (Icc_subset_Icc hl hu ht)]
  rw [heq] at hv
  have ht := edge_triangle X hf ha hab hb hB.valid.1 hD.valid.1
  have hE : 0 ≤ edgeEnergy f a b :=
    intervalIntegral.integral_nonneg_of_forall hab.le fun _ => sq_nonneg _
  have he : r * ((2*w)^2 * edgeEnergy f a b) ≤ 16*c^2 * edgeEnergy f a b := by
    linarith only [mul_le_mul_of_nonneg_right h1 hE]
  have hd : r * fitDistSq X D B ≤ 2*ρ/c := by
    calc
      _ = r/(n*w) * (n*w*fitDistSq X D B) := by field_simp
      _ ≤ r/(n*w)*ρ := mul_le_mul_of_nonneg_left hdis (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right h2 hρ).trans_eq (by field_simp [hc.ne'])
  have hm := (mass_bounds X a b).1
  have hpen : r*((p * sampleMass X a b / w + ρ/w)/n) ≤
      (2/c)*(p * sampleMass X a b + ρ) := by
    rw [← add_div,div_div, mul_div_assoc',mul_comm w (n:ℝ),← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  unfold edgeEnergy at he ⊢
  unfold edgeLoss
  linear_combination 4 * he + 2 * hd + 4 * hpen + (mul_le_mul_of_nonneg_left ht hr) +
    2 * (mul_le_mul_of_nonneg_left hv hr) + 4 * (mul_le_mul_of_nonneg_left hg hr)

end OracleCount.Penalised
