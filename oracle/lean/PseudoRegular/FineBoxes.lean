module

public import PseudoRegular.WindowNear
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

private theorem fine_partition {L : ℝ} {Q p : ℕ}
    (hl : 0 < L) (hq : 0 < Q) (hp : 0 < p) :
    ∃ f : ℝ → Fin (2*Q*p+1), ∀ x y : ℝ, 0 ≤ x → x ≤ 2*L →
      0 ≤ y → y ≤ 2*L → f x = f y → |x-y| ≤ L/(Q*p:ℝ) := by
  let d := L/(Q*p:ℝ)
  have hd : 0 < d := by unfold d; positivity
  let f := fun x : ℝ => (⟨min ⌊x/d⌋₊ (2*Q*p), Nat.lt_succ_of_le (min_le_right _ _)⟩ :
    Fin (2*Q*p+1))
  have hf (x : ℝ) (hx : x ≤ 2*L) : (f x).val = ⌊x/d⌋₊ := by
    apply min_eq_left
    apply Nat.floor_le_of_le
    push_cast
    rw [div_le_iff₀ hd]
    unfold d
    field_simp
    linarith
  refine ⟨f,?_⟩
  intro x y hx hx' hy hy' he
  have h := congrArg Fin.val he
  rw [hf x hx',hf y hy'] at h
  have h1 := Nat.floor_le (div_nonneg hx hd.le)
  have h2 := Nat.lt_floor_add_one (x/d)
  rw [h] at h1 h2
  change |x-y| ≤ d
  rw [← div_le_one hd,← abs_of_pos hd,← abs_div,sub_div,abs_le]
  constructor <;> linarith [Nat.floor_le (div_nonneg hy hd.le), Nat.lt_floor_add_one (y/d)]

/-- An endpoint cover through a fixed grid point. Members of each box have
the same count, and all corresponding bin endpoints differ by at most
twice the resolution L/(Qp). -/
theorem fine_boxes {L δ : ℝ} {Q p : ℕ} (hl : 0 < L) (hq : 0 < Q) (hp : 0 < p)
    (hd : 0 < δ) (m j : ℕ) :
    ∃ f : ScanRun m j → Fin ((Q+1)*(2*Q*p+1)^2),
      ∀ r s : ScanRun m j, r.q ≤ Q → s.q ≤ Q → r.len δ ≤ 2*L → s.len δ ≤ 2*L →
        f r = f s → r.q = s.q ∧ |(r.i:ℝ)-s.i| *δ ≤ L/(Q*p:ℝ) ∧
          |(r.w:ℝ)-s.w| *r.q*δ ≤ L/(Q*p:ℝ) := by
  obtain ⟨f,hf⟩ := fine_partition hl hq hp
  let E := Fintype.equivFinOfCardEq (α := Fin (Q+1) × Fin (2*Q*p+1) × Fin (2*Q*p+1))
    (n := (Q+1)*(2*Q*p+1)^2) (by simp [sq])
  let a := fun r : ScanRun m j => ((j:ℝ)-r.i)*δ
  have ha (r : ScanRun m j) : 0 ≤ a r ∧ a r ≤ r.len δ := by
    have h1 : (r.i:ℝ) ≤ j := by exact_mod_cast r.left
    have h2 : (j:ℝ) < r.i + ↑(r.q*r.w) := by exact_mod_cast r.right
    exact ⟨mul_nonneg (sub_nonneg.mpr h1) hd.le, mul_le_mul_of_nonneg_right (by linarith) hd.le⟩
  refine ⟨fun r => E (⟨min r.q Q, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    f (a r), f (r.len δ)),?_⟩
  intro r s hr hs hr' hs' he
  have h := E.injective he
  simp only [Prod.mk.injEq,Fin.mk.injEq,min_eq_left hr,min_eq_left hs] at h
  obtain ⟨hq',hi,hw⟩ := h
  refine ⟨hq',?_,?_⟩
  · have hu := hf _ _ (ha r).1 ((ha r).2.trans hr') (ha s).1 ((ha s).2.trans hs') hi
    rw [show a r - a s = ((s.i:ℝ)-r.i)*δ by unfold a; ring,
      abs_mul,abs_of_pos hd,abs_sub_comm] at hu
    exact hu
  · have hu := hf _ _ (hd.trans_le (r.bounds hd).1).le hr'
      (hd.trans_le (s.bounds hd).1).le hs' hw
    rw [show r.len δ - s.len δ = ((r.w:ℝ)-s.w)*r.q*δ by
      unfold ScanRun.len; rw [hq']; push_cast; ring,
      abs_mul,abs_mul,abs_of_pos hd,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.q)] at hu
    exact hu

end OracleCount.PseudoRegular
