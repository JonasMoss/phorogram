module
public import Penalised.BrownianPeak
import Mathlib.Tactic

/-! Uniform approximation on a block with minimum bin width one. The
observed path may jump. Only the deterministic signals must be continuous. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def blockCost (Y a : ℝ → ℝ) (p q : ℝ) (e : Bin) :=
  -(Y e.2 - Y e.1)^2/(e.2-e.1) + p +
    q * (∫ x in e.1..e.2, ((Y e.2 - Y e.1)/(e.2-e.1) - a x)^2)

def blockValue (Y a : ℝ → ℝ) (p q : ℝ) (n : ℕ) :=
  ⨅ l : {k // Tiles 0 n k}, total (blockCost Y a p q) l.val

variable {Y Z a b : ℝ → ℝ} {p q θ A δ s t : ℝ} {n : ℕ} {l : List Bin} {W : Path}

private theorem square_gap {u v d B : ℝ} (hd : |u-v| ≤ d) (hv : |v| ≤ B) :
    |u^2-v^2| ≤ (d+2*B)*d := by
  rw [sq_sub_sq, abs_mul]
  refine mul_le_mul ?_ hd (abs_nonneg _) (by linarith [abs_nonneg v, abs_nonneg (u-v)])
  have hu : |u| ≤ d+B := by
    calc
      _ = |u-v+v| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hd hv)
  linarith [abs_add_le u v]

private theorem bin_gap (h : s+1 ≤ t) (hA : 0 ≤ A) (hd : 0 ≤ δ) (hq : |q| ≤ 1/2)
    (ha : ContinuousOn a (Icc s t)) (hb : ContinuousOn b (Icc s t))
    (hY : ∀ x ∈ Icc s t, |Y x - Z x| ≤ δ) (ha' : ∀ x ∈ Icc s t, |a x - b x| ≤ δ)
    (hZ : ∀ x ∈ Icc s t, |Z x| ≤ A) (hb' : ∀ x ∈ Icc s t, |b x| ≤ A) (p : ℝ) :
    |blockCost Y a p q (s,t) - blockCost Z b p q (s,t)| ≤ 18*(t-s)*δ*(A+δ) := by
  have hst : s ≤ t := by linarith
  have hpos : 0 < t-s := by linarith
  have hw : 1 ≤ t-s := by linarith
  let u := Y t - Y s
  let v := Z t - Z s
  have hv : |v| ≤ 2*A := (abs_sub _ _).trans (by
    linarith [hZ s (left_mem_Icc.mpr hst),hZ t (right_mem_Icc.mpr hst)])
  have hu : |u-v| ≤ 2*δ := by
    rw [show u-v = (Y t-Z t)-(Y s-Z s) by unfold u v; ring]
    exact (abs_sub _ _).trans (by
      linarith [hY s (left_mem_Icc.mpr hst),hY t (right_mem_Icc.mpr hst)])
  have hs : |-(u^2)/(t-s) - -(v^2)/(t-s)| ≤ 8*δ*(A+δ)*(t-s) := by
    rw [← sub_div, show -(u^2) - -(v^2) = -(u^2-v^2) by ring, abs_div, abs_neg, abs_of_pos hpos]
    apply le_trans (div_le_self (abs_nonneg _) hw)
    apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ 8*δ*(A+δ)) hw)
    nlinarith [square_gap hu hv]
  let f := fun x => (u/(t-s) - a x)^2
  let g := fun x => (v/(t-s) - b x)^2
  have hfg (x : ℝ) (hx : x ∈ Icc s t) : |f x - g x| ≤ 18*δ*(A+δ) := by
    have he : |v/(t-s) - b x| ≤ 3*A := by
      apply (abs_sub _ _).trans
      rw [abs_div, abs_of_pos hpos]
      linarith [div_le_self (abs_nonneg v) hw, hb' x hx]
    have hf : |(u/(t-s) - a x) - (v/(t-s) - b x)| ≤ 3*δ := by
      rw [sub_sub_sub_comm, ← sub_div]
      apply (abs_sub _ _).trans
      rw [abs_div, abs_of_pos hpos]
      linarith [div_le_self (abs_nonneg (u-v)) hw, ha' x hx]
    exact (square_gap hf he).trans (by nlinarith)
  have hf : IntervalIntegrable f volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact (continuousOn_const.sub ha).pow 2
  have hg : IntervalIntegrable g volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact (continuousOn_const.sub hb).pow 2
  have hi : |(∫ x in s..t, f x) - (∫ x in s..t, g x)| ≤ 18*δ*(A+δ)*(t-s) := by
    rw [← intervalIntegral.integral_sub hf hg, ← Real.norm_eq_abs,
      ← abs_of_pos hpos]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hst] at hx
    exact (Real.norm_eq_abs _).trans_le (hfg x (Ioc_subset_Icc_self hx))
  change |(-(u^2)/(t-s)+p + q * (∫ x in s..t, f x)) -
    (-(v^2)/(t-s)+p + q * (∫ x in s..t, g x))| ≤ _
  rw [add_sub_add_comm, add_sub_add_right_eq_sub, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have ht := mul_le_mul hq hi (abs_nonneg _) (by norm_num)
  linarith [show 0 ≤ δ*(A+δ)*(t-s) by positivity]

theorem Tiles.blockCost_bound (h : Tiles s t l) (hA : 0 ≤ A) (hd : 0 ≤ δ) (hq : |q| ≤ 1/2)
    (ha : ContinuousOn a (Icc s t)) (hb : ContinuousOn b (Icc s t))
    (hY : ∀ x ∈ Icc s t, |Y x - Z x| ≤ δ) (ha' : ∀ x ∈ Icc s t, |a x - b x| ≤ δ)
    (hZ : ∀ x ∈ Icc s t, |Z x| ≤ A) (hb' : ∀ x ∈ Icc s t, |b x| ≤ A) (p : ℝ) :
    |total (blockCost Y a p q) l - total (blockCost Z b p q) l| ≤
      18*(t-s)*δ*(A+δ) := by
  induction h with
  | nil => simp [total]
  | @cons s r t l hsr hrt ih =>
    have hs : Icc s r ⊆ Icc s t := Icc_subset_Icc le_rfl hrt.ordered
    have ht : Icc r t ⊆ Icc s t := Icc_subset_Icc (by linarith) le_rfl
    have hu := bin_gap hsr hA hd hq (ha.mono hs) (hb.mono hs)
      (fun x hx => hY x (hs hx)) (fun x hx => ha' x (hs hx))
      (fun x hx => hZ x (hs hx)) (fun x hx => hb' x (hs hx)) p
    have hv := ih (ha.mono ht) (hb.mono ht)
      (fun x hx => hY x (ht hx)) (fun x hx => ha' x (ht hx))
      (fun x hx => hZ x (ht hx)) (fun x hx => hb' x (ht hx))
    simp only [total,List.map_cons,List.sum_cons] at hv ⊢
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))

theorem Tiles.blockCost_eq (h : Tiles s t l) (W : Path) (θ p q : ℝ) :
    total (blockCost (observation W θ) (fun x => θ*x) p q) l =
      total (cost W θ p q) l - baseline W θ s t := by
  have hi : total (blockCost (observation W θ) (fun x => θ*x) p q) l =
      -(total (score W θ p) l) + q * total (integratedLoss W θ) l := by
    clear h
    induction l with
    | nil => simp [total]
    | cons e l ih =>
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      unfold blockCost score integratedLoss fitted
      ring
  rw [hi, h.integratedLoss_eq, total_tilt]
  linarith [h.cost_score W θ p]

theorem blockValue_bound (hA : 0 ≤ A) (hd : 0 ≤ δ) (hq : |q| ≤ 1/2)
    (ha : ContinuousOn a (Icc (0:ℝ) n))
    (hY : ∀ x ∈ Icc (0:ℝ) n, |Y x - observation W θ x| ≤ δ)
    (ha' : ∀ x ∈ Icc (0:ℝ) n, |a x - θ*x| ≤ δ)
    (hZ : ∀ x ∈ Icc (0:ℝ) n, |observation W θ x| ≤ A)
    (hb : ∀ x ∈ Icc (0:ℝ) n, |θ*x| ≤ A) :
    |blockValue Y a p q n - (value θ p q n W - baseline W θ 0 n)| ≤
      18*n*δ*(A+δ) := by
  obtain ⟨k,hk,he⟩ := attained θ p q n W
  let T := {l // Tiles 0 n l}
  let F := fun l : T => total (blockCost Y a p q) l.val
  let _ : Nonempty T := ⟨⟨k,hk⟩⟩
  let B := value θ p q n W - baseline W θ 0 n
  let E := 18*(n:ℝ)*δ*(A+δ)
  have ht (l : T) : |F l - (total (cost W θ p q) l.val - baseline W θ 0 n)| ≤ E := by
    have ht' := l.property.blockCost_bound hA hd hq ha
      (show ContinuousOn (fun x => θ*x) _ by fun_prop) hY ha' hZ hb p
    rw [sub_zero,l.property.blockCost_eq] at ht'
    exact ht'
  have hlow (l : T) : B-E ≤ F l := by
    unfold B
    linarith [(abs_le.mp (ht l)).1,value_le θ p q W l.property]
  have hbd : BddBelow (range F) := ⟨B-E,by rintro _ ⟨l,rfl⟩; exact hlow l⟩
  change |(⨅ l, F l) - B| ≤ E
  apply abs_le.mpr
  constructor
  · linarith [le_ciInf hlow]
  · have hu := (abs_le.mp (ht ⟨k,hk⟩)).2
    change F ⟨k,hk⟩ - (total (cost W θ p q) k - baseline W θ 0 n) ≤ E at hu
    unfold B
    linarith [ciInf_le hbd ⟨k,hk⟩]

end OracleCount.Penalised.Local
