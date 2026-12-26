module

public import PseudoRegular.SixGrid
import Mathlib.Tactic

/-! # Reduction to counting groups where a single merged bin loses -/
open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

theorem merge_grid {δ : ℝ} (hd : 0 < δ) (g : ℕ → ℝ) (i : ℕ) {w q : ℕ}
    (hw : 0 < w) (hq : 0 < q) :
    modelCost 1 1 δ g i (i+q*w) ≤ stretch (modelCost 1 1 δ g) i w q +
      ((q:ℝ)*w*δ)^3/12 := by
  let Y (k : ℕ) := ∑ l ∈ Finset.Ico (i+k*w) (i+(k+1)*w), g l
  have hy (r : ℕ) : ∑ k ∈ Finset.range r, Y k = ∑ l ∈ Finset.Ico i (i+r*w), g l := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ,ih]
      exact Finset.sum_Ico_consecutive g (Nat.le_add_right _ _) (by rw [Nat.succ_mul]; omega)
  have hh := sq_sum_le_card_mul_sum_sq (s := Finset.range q) (f := Y)
  rw [Finset.card_range,hy] at hh
  have hb : (∑ k ∈ Finset.range q, Y k ^ 2) / (w:ℝ) ≤
      stretch (modelCost 1 1 δ g) i w q := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold Y modelCost
    rw [show (↑(i+(k+1)*w) : ℝ) - ↑(i+k*w) = w by push_cast; ring, one_mul]
    exact le_add_of_nonneg_left (by positivity)
  rw [modelCost]
  rw [show (↑(i+q*w) : ℝ) - ↑i = (q:ℝ)*w by push_cast; ring,one_pow,one_mul,one_mul,add_comm]
  refine add_le_add (le_trans ?_ hb) le_rfl
  rw [mul_comm (q:ℝ), ← div_div,div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀' (by positivity)).mpr hh) (by positivity)

private theorem retain (c : ℕ → ℕ → ℝ) (s : ℝ) (i w q : ℕ) (hw : 0 < w) :
    opt (fun a b => c a b + s) (i+q*w) ≤ opt (fun a b => c a b + s) i +
      stretch c i w q + q*s := by
  unfold stretch
  induction q with
  | zero => simp
  | succ q ih =>
    have hh := opt_le (fun a b => c a b + s)
      (show i+q*w < i+(q+1)*w by rw [Nat.succ_mul]; omega)
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith


/-- An exceptional group cannot pay for the merge at price 64h³,
where h is the packet width. This predicate is independent of the run price. -/
def RareGroup (g : ℕ → ℝ) (δ : ℝ) (i w d : ℕ) : Prop :=
  stretch (modelCost 1 1 δ g) i w (6*d) <
    modelCost 1 1 δ g i (i+6*d*w) + 64*((d:ℝ)*w*δ)^3

theorem packet_of_count {g : ℕ → ℝ} {δ s : ℝ} {m : ℕ} {M : ℕ → ℝ}
    (hd : 0 < δ) (hs : 0 < s) (hm : Monotone M)
    (hc : ∀ i w d, 0 < w → 0 < d → i+6*d*w ≤ m → RareGroup g δ i w d →
      M i + 1 ≤ M (i+6*d*w)) :
    PacketBounds (modelCost 1 1 δ g) s (fun j => 6*s*M j) m := by
  intro w hw
  have hex : ∃ d : ℕ, s ≤ 64*((d:ℝ)*w*δ)^3 := by
    obtain ⟨d,hd'⟩ := exists_nat_gt (max 1 s / ((w:ℝ)*δ))
    rw [div_lt_iff₀ (by positivity),← mul_assoc] at hd'
    have h1 := (le_max_left _ _).trans hd'.le
    exact ⟨d,by linarith [(le_max_right _ _).trans hd'.le,le_self_pow₀ h1 (by decide : 3 ≠ 0)]⟩
  let d := Nat.find hex
  have hds : s ≤ 64*((d:ℝ)*w*δ)^3 := Nat.find_spec hex
  have hp : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz] at hds; norm_num at hds; linarith)
  refine ⟨d,hp,fun i q hq hj => ?_⟩
  let c := modelCost 1 1 δ g
  have h0 := mul_le_mul_of_nonneg_left (hm (Nat.le_add_right i (q*w))) (show 0 ≤ 6*s by positivity)
  have bound : opt (fun a b => c a b + s) (i+q*w) ≤ opt (fun a b => c a b + s) i +
      stretch c i w q + (if q = 6*d then 6*s else 5*s) := by
    by_cases h1 : d = 1
    · refine (retain c s i w q hw).trans (add_le_add le_rfl ?_)
      split <;> apply mul_le_mul_of_nonneg_right _ hs.le <;> exact_mod_cast (by omega)
    by_cases hz : q = 0
    · simp [hz,stretch, hp.ne', hs.le]
    have hq' := Nat.pos_of_ne_zero hz
    have hmin : 64*((↑(d-1) : ℝ)*w*δ)^3 < s := lt_of_not_ge
      (Nat.find_min hex (show d-1 < d by omega))
    have hlen : (q:ℝ)*w*δ ≤ 12*(↑(d-1) : ℝ)*w*δ := by
      gcongr
      exact_mod_cast (show q ≤ 12*(d-1) by omega)
    have hcub := pow_le_pow_left₀ (by positivity) hlen 3
    have hmerge := merge_grid hd g i hw hq'
    have ho := opt_le (fun a b => c a b + s)
      (show i < i+q*w from Nat.lt_add_of_pos_right (Nat.mul_pos hq' hw))
    change c _ _ ≤ stretch c _ _ _ + _ at hmerge
    split <;> linarith
  change opt (fun a b => c a b + s) _ ≤ opt (fun a b => c a b + s) _ + stretch c _ _ _ + _ + _
  by_cases he : q = 6*d
  · subst q
    rw [ite_eq_left rfl] at bound ⊢
    by_cases hr : RareGroup g δ i w d
    · have hh := mul_le_mul_of_nonneg_left (hc i w d hw hp hj hr) (show 0 ≤ 6*s by positivity)
      linarith
    · have ho := opt_le (fun a b => c a b + s)
        (show i < i+6*d*w from Nat.lt_add_of_pos_right (by positivity))
      have hn : c i (i+6*d*w) + 64*((d:ℝ)*w*δ)^3 ≤ stretch c i w (6*d) := le_of_not_gt hr
      linarith
  · rw [ite_eq_right he] at bound ⊢
    linarith


/-- A simultaneous counting estimate, uniform over all grid spacings.
M can be the maximum disjoint count up to each prefix. -/
def RareCount : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, 1 ≤ m*δ →
    ∃ Z : (ℕ → ℝ) → ℝ, Integrable Z gaussLaw ∧ (∫ g, Z g ∂gaussLaw) ≤ A*(m*δ) ∧
      ∀ᵐ g ∂gaussLaw, ∃ M : ℕ → ℝ, Monotone M ∧ M m - M 0 ≤ Z g ∧
        ∀ i w d, 0 < w → 0 < d → i+6*d*w ≤ m → RareGroup g δ i w d →
          M i + 1 ≤ M (i+6*d*w)

theorem six_of_rare_count (hr : RareCount) : SixComparison := by
  apply six_of_packets
  obtain ⟨A,ha,h⟩ := hr
  refine ⟨6*A,by positivity,fun s hs _ δ hd m hm => ?_⟩
  obtain ⟨Z,hz,hb,hg⟩ := h δ hd m hm
  refine ⟨fun g => 6*s*Z g,hz.const_mul _,?_,?_⟩
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ 6*s by positivity)).trans_eq (by ring)
  · filter_upwards [hg] with g hM
    obtain ⟨M,hmo,hz',hc⟩ := hM
    refine ⟨_,packet_of_count hd hs hmo hc,?_⟩
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hz' (by positivity)

end OracleCount.PseudoRegular
