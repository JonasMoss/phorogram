module
public import Penalised.BlockScale
public import Penalised.BlockStability
import Mathlib.Tactic

/-! Positive reference-height blocks. Compare the empirical infimum, including
the random penalty, with the Brownian minimum without assuming empirical attainment. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {n J : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ}
  {x₀ w F θ A δ p q s t : ℝ} {W : Path} {l : List Bin}

def empiricalBlockCost (f : ℝ → ℝ) (X : Fin n → ℝ) (x₀ w F p q : ℝ) (e : Bin) :=
  let a := x₀ + w*e.1
  let b := x₀ + w*e.2
  let g := sampleHeight X a b
  n * (-(b-a)*(g-F)^2 + q * (∫ x in a..b, (f x - g)^2)) +
    p * g * (1 - sampleMass X a b)

def empiricalBlockValue (f : ℝ → ℝ) (X : Fin n → ℝ) (x₀ w F p q : ℝ) (J : ℕ) :=
  ⨅ l : {k // Tiles 0 J k}, total (empiricalBlockCost f X x₀ w F p q) l.val

def penaltyError (n : ℕ) (w F p M : ℝ) :=
  let d := √(F/(n*w)) * (2*M)
  |p| * (d + w * (F+d)^2)

private theorem bin_penalty_bound (hn : 0 < n) (hw : 0 < w) (hF : 0 < F)
    (hs : 0 ≤ s) (h : s+1 ≤ t) {M : ℝ}
    (hY : ∀ x ∈ Icc s t, |empiricalPath X x₀ w F x| ≤ M) (f : ℝ → ℝ) (p q : ℝ) :
    |empiricalBlockCost f X x₀ w F p q (s,t) -
      F * blockCost (empiricalPath X x₀ w F) (truePath f n x₀ w F) p q (s,t)| ≤
    (t-s) * penaltyError n w F p M := by
  have hst : s < t := by linarith
  have hlen : 1 ≤ t-s := by linarith
  have hM := (abs_nonneg _).trans (hY t (right_mem_Icc.mpr hst.le))
  let d := √(F/(n*w)) * (2*M)
  let g := sampleHeight X (x₀+w*s) (x₀+w*t)
  have hd : 0 ≤ d := by unfold d; positivity
  have hg : |g-F| ≤ d := by
    unfold g
    rw [sampleHeight_eq_local X x₀ hn hw hF hs hst,add_sub_cancel_left,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [localHeight,abs_div,abs_of_pos (sub_pos.mpr hst)]
    apply (div_le_self (abs_nonneg _) hlen).trans
    apply (abs_sub _ _).trans
    rw [two_mul]
    exact add_le_add (hY t (right_mem_Icc.mpr hst.le)) (hY s (left_mem_Icc.mpr hst.le))
  have hg' : g^2 ≤ (F+d)^2 := by
    rw [← sq_abs g]
    apply pow_le_pow_left₀ (abs_nonneg g)
    have ht := abs_add_le (g-F) F
    rw [sub_add_cancel,abs_of_pos hF] at ht
    linarith
  have he : empiricalBlockCost f X x₀ w F p q (s,t) -
      F * blockCost (empiricalPath X x₀ w F) (truePath f n x₀ w F) p q (s,t) =
      p * ((g-F) - (t-s)*w*g^2) := by
    have hl := local_loss f X x₀ hn hw hF hs hst
    unfold localHeight at hl
    simp only [empiricalBlockCost,blockCost]
    rw [← height_mass X (show x₀+w*s < x₀+w*t by gcongr)]
    unfold g
    linear_combination q * hl - local_score X x₀ hn hw hF hs hst
  rw [he,abs_mul]
  change _ ≤ (t-s) * (|p| * (d + w*(F+d)^2))
  rw [mul_left_comm (t-s)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_of_nonneg (show 0 ≤ (t-s)*w*g^2 by have := sub_pos.mpr hst; positivity),
    mul_add,← mul_assoc (t-s) w]
  exact add_le_add (hg.trans (le_mul_of_one_le_left hd hlen))
    (mul_le_mul_of_nonneg_left hg' (mul_nonneg (sub_nonneg.mpr hst.le) hw.le))

theorem Tiles.penalty_bound (h : Tiles s t l) (hn : 0 < n) (hw : 0 < w) (hF : 0 < F)
    (hs : 0 ≤ s) {M : ℝ} (hY : ∀ x ∈ Icc s t, |empiricalPath X x₀ w F x| ≤ M)
    (f : ℝ → ℝ) (p q : ℝ) :
    |total (empiricalBlockCost f X x₀ w F p q) l -
      F * total (blockCost (empiricalPath X x₀ w F) (truePath f n x₀ w F) p q) l| ≤
    (t-s) * penaltyError n w F p M := by
  induction h with
  | nil => simp [total]
  | @cons s r t l hsr hrt ih =>
    have hu := bin_penalty_bound hn hw hF hs hsr
      (fun x hx => hY x (Icc_subset_Icc le_rfl hrt.ordered hx)) f p q
    have hv := ih (by linarith) (fun x hx => hY x (Icc_subset_Icc (by linarith) le_rfl hx))
    simp only [total,List.map_cons,List.sum_cons] at hv ⊢
    rw [mul_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))

variable (hn : 0 < n) (hw : 0 < w) (hF : 0 < F)
  (hA : 0 ≤ A) (hd : 0 ≤ δ) (hq : |q| ≤ 1/2)
  (ha : ContinuousOn (truePath f n x₀ w F) (Icc (0:ℝ) J))
  (hY : ∀ x ∈ Icc (0:ℝ) J, |empiricalPath X x₀ w F x - observation W θ x| ≤ δ)
  (ha' : ∀ x ∈ Icc (0:ℝ) J, |truePath f n x₀ w F x - θ*x| ≤ δ)
  (hZ : ∀ x ∈ Icc (0:ℝ) J, |observation W θ x| ≤ A)
  (hb : ∀ x ∈ Icc (0:ℝ) J, |θ*x| ≤ A)

include hn hw hF hA hd hq ha hY ha' hZ hb

theorem Tiles.empiricalBlockCost_bound (h : Tiles 0 J l) :
    |total (empiricalBlockCost f X x₀ w F p q) l -
      F * (total (cost W θ p q) l - baseline W θ 0 J)| ≤
    J * (penaltyError n w F p (A+δ) + 18*F*δ*(A+δ)) := by
  have hM (x : ℝ) (hx : x ∈ Icc (0:ℝ) J) : |empiricalPath X x₀ w F x| ≤ A+δ := by
    have ht := abs_add_le (empiricalPath X x₀ w F x - observation W θ x) (observation W θ x)
    rw [sub_add_cancel] at ht
    linarith [hY x hx,hZ x hx]
  have h₁ := h.penalty_bound hn hw hF le_rfl hM f p q
  have h₂ := h.blockCost_bound hA hd hq ha
    (show ContinuousOn (fun x => θ*x) _ by fun_prop) hY ha' hZ hb p
  rw [sub_zero, h.blockCost_eq] at h₂
  rw [sub_zero] at h₁
  have h₃ := mul_le_mul_of_nonneg_left h₂ hF.le
  rw [← abs_of_pos hF, ← abs_mul, mul_sub, abs_of_pos hF] at h₃
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))

theorem empiricalBlockValue_bound :
    |empiricalBlockValue f X x₀ w F p q J -
      F * (value θ p q J W - baseline W θ 0 J)| ≤
    J * (penaltyError n w F p (A+δ) + 18*F*δ*(A+δ)) := by
  obtain ⟨k,hk,he⟩ := attained θ p q J W
  let T := {l // Tiles 0 J l}
  let G := fun l : T => total (empiricalBlockCost f X x₀ w F p q) l.val
  let _ : Nonempty T := ⟨⟨k,hk⟩⟩
  let B := F * (value θ p q J W - baseline W θ 0 J)
  let E := J * (penaltyError n w F p (A+δ) + 18*F*δ*(A+δ))
  have ht (l : T) : |G l - F * (total (cost W θ p q) l.val - baseline W θ 0 J)| ≤ E :=
    l.property.empiricalBlockCost_bound hn hw hF hA hd hq ha hY ha' hZ hb
  have hlow (l : T) : B-E ≤ G l := by
    unfold B
    linarith [(abs_le.mp (ht l)).1,mul_le_mul_of_nonneg_left
      (value_le θ p q W l.property) hF.le]
  have hbd : BddBelow (range G) := ⟨B-E,by rintro _ ⟨l,rfl⟩; exact hlow l⟩
  change |(⨅ l, G l) - B| ≤ E
  apply abs_le.mpr
  constructor
  · linarith [le_ciInf hlow]
  · have hu := (abs_le.mp (ht ⟨k,hk⟩)).2
    change G ⟨k,hk⟩ - F * (total (cost W θ p q) k - baseline W θ 0 J) ≤ E at hu
    unfold B
    linarith [ciInf_le hbd ⟨k,hk⟩,congrArg (fun z => F*z) he]

end OracleCount.Penalised.Local
