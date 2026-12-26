module
public import Penalised.FastPenalty
public import Penalised.BoundaryFamily
import Mathlib.Tactic

/-! Deterministic lower bound for the long-bin price, allowing exceptional cuts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open MeasureTheory Set
open scoped Classical

abbrev Cell := ℝ × ℝ
def Inside (e : Cell) := 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1

variable {D : Bins} {Z : Finset ℝ} {F v : Cell → ℝ} {d t V C u ε : ℝ}

theorem insert_cuts (hD : FreePartition D) (Z : Finset ℝ) (a : Cell → ℝ)
    {P : ℝ} (hp : 0 ≤ P)
    (hs : ∀ l x r, Inside (l,r) → l < x → x < r → a (l,x) + a (x,r) ≤ a (l,r) + P) :
    ∃ B, FreePartition B ∧ HasCuts Z B ∧ total B a ≤ total D a + Z.card * P := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨D,hD,by simp [HasCuts],by simp⟩
  | @insert x Z hx ih =>
    obtain ⟨B,hb,hz,ha⟩ := ih
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    by_cases h : ∃ e ∈ B, e.1 < x ∧ x < e.2
    · obtain ⟨⟨l,r⟩,he,hl,hr⟩ := h
      change l < x at hl
      change x < r at hr
      refine ⟨_,hb.split he hl hr trivial,?_,?_⟩
      · intro y hy e hm
        simp only [splitBin, Finset.mem_insert] at hm
        rcases Finset.mem_insert.mp hy with rfl|hy
        · rcases hm with rfl|rfl|hm
          · exact .inl le_rfl
          · exact .inr le_rfl
          rcases (hb.sep e (Finset.mem_erase.mp hm).2 _ he).resolve_left
              (Finset.mem_erase.mp hm).1 with h|h
          · exact .inl (h.trans hl.le)
          · exact .inr (hr.le.trans h)
        have hy' := hz y hy _ he
        rcases hm with rfl|rfl|hm
        · exact hy'.imp_left (hr.le.trans ·)
        · exact hy'.imp_right (·.trans hl.le)
        exact hz y hy _ (Finset.mem_erase.mp hm).2
      have h₁ : (l,x) ∉ B := by
        intro hm
        have := hb.sep _ hm _ he
        simp only [Prod.mk.injEq] at this
        grind
      have h₂ : (x,r) ∉ B := by
        intro hm
        have := hb.sep _ hm _ he
        simp only [Prod.mk.injEq] at this
        grind
      have hn : (l,x) ∉ insert (x,r) (B.erase (l,r)) := by simp [h₁, hl.ne]
      have hm : (x,r) ∉ B.erase (l,r) := by simp [h₂]
      unfold total at *
      rw [← Finset.add_sum_erase B _ he] at ha
      rw [splitBin, Finset.sum_insert hn, Finset.sum_insert hm]
      linarith only [ha, hs l x r (hb.proper _ he) hl hr]
    refine ⟨B,hb,?_,by linarith⟩
    intro y hy e he
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact or_iff_not_imp_left.mpr fun h' => le_of_not_gt fun h'' =>
        h ⟨e,he,h'',lt_of_not_ge h'⟩
    exact hz y hy e he

theorem cubic_tangent {s b w : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hw : 0 < w)
    (hs : 0 ≤ s) (hc : s^3 ≤ 12*w^2*b) :
    3*t^2*s ≤ 12*d^2*b + 2*t^3/d*w := by
  field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hw)
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ d^3 by positivity),
    mul_nonneg (sq_nonneg (d*s-t*w)) (show 0 ≤ d*s+2*t*w by positivity)]

variable {m : ℝ → ℝ}

structure Certificate (Z : Finset ℝ) (F v : Cell → ℝ) (m : ℝ → ℝ) (V C : ℝ) : Prop where
  weights : ∀ e, Inside e → 0 < v e ∧ v e ≤ V
  nonneg : ∀ e, Inside e → 0 ≤ F e
  split : ∀ l x r, Inside (l,r) → l < x → x < r → F (l,x) + F (x,r) ≤ F (l,r)
  integrable : IntervalIntegrable m volume 0 1
  mass : ∀ e : Cell, Inside e → (∀ z ∈ Z, e.2 ≤ z ∨ z ≤ e.1) →
    let s := ∫ x in e.1..e.2, m x
    0 ≤ s ∧ s ≤ C*(e.2-e.1) ∧ s^3 ≤ 12*(v e)^2*F e

private def charge (F v : Cell → ℝ) (d t C u : ℝ) (e : Cell) :=
  12*d^2*F e + 2*t^3/d*(if ¬ e.2-e.1 ≤ u then v e else 0) + 3*t^2*C*u

theorem tangent (h : Certificate Z F v m V C) (hD : FreePartition D)
    (hd : 0 < d) (ht : 0 ≤ t) (hu : 0 ≤ u) (hC : 0 ≤ C) (hV : 0 ≤ V) :
    3*t^2*((∫ x in (0:ℝ)..1, m x) - C*u*(D.card + (Z.card:ℝ))) ≤
      12*d^2*total D F + 2*t^3*((total (longs D u) v + 2*V*Z.card)/d) := by
  have hw (e) (he : Inside e) :
      0 ≤ (if ¬ e.2-e.1 ≤ u then v e else 0) ∧
      (if ¬ e.2-e.1 ≤ u then v e else 0) ≤ V := by
    split
    · exact ⟨(h.weights _ he).1.le,(h.weights _ he).2⟩
    exact ⟨le_rfl,hV⟩
  have hk : 0 ≤ 2*t^3/d := by positivity
  obtain ⟨B,hb,hz,ha⟩ := insert_cuts hD Z (charge F v d t C u)
    (P := 4*t^3/d*V+3*t^2*C*u) (by positivity) (by
      intro l x r he hl hr
      have h₁ := hw (l,x) ⟨he.1,hl,hr.le.trans he.2.2⟩
      have h₂ := hw (x,r) ⟨he.1.trans hl.le,hr,he.2.2⟩
      unfold charge
      rw [show 4*t^3/d = 2*(2*t^3/d) by ring]
      linarith only [mul_le_mul_of_nonneg_left (h.split l x r he hl hr)
        (show 0 ≤ 12*d^2 by positivity),mul_le_mul_of_nonneg_left (hw _ he).1 hk,
        mul_le_mul_of_nonneg_left h₁.2 hk, mul_le_mul_of_nonneg_left h₂.2 hk])
  have hl : 3*t^2*(∫ x in (0:ℝ)..1, m x) ≤ total B (charge F v d t C u) := by
    rw [← sum_integral_eq hb h.integrable,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨hs,hb',hc⟩ := h.mass e (hb.proper _ he) (fun z hz' => hz z hz' _ he)
    unfold charge
    split
    · exact le_add_of_le_of_nonneg (cubic_tangent hd ht (h.weights _ (hb.proper _ he)).1 hs hc)
        (by positivity)
    · rename_i hshort
      have ha' := hb'.trans (mul_le_mul_of_nonneg_left (not_not.mp hshort) hC)
      linarith only [mul_le_mul_of_nonneg_left ha' (show 0 ≤ 3*t^2 by positivity),
        mul_nonneg (sq_nonneg d) (h.nonneg e (hb.proper _ he))]
  have bound := hl.trans ha
  unfold total charge at bound
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at bound
  unfold total longs
  simp only [div_eq_mul_inv] at bound ⊢
  linarith only [bound]

theorem lower (h : Certificate Z F v m V C) (hD : FreePartition D)
    (hd : 0 < d) (hu : 0 ≤ u) (hC : 0 ≤ C) (hV : 0 ≤ V)
    {M U : ℝ} (hm : 0 ≤ M) (hU : 0 < U)
    (hM : M ≤ (∫ x in (0:ℝ)..1, m x) - C*u*(D.card + (Z.card:ℝ)))
    (hc : (total (longs D u) v + 2*V*Z.card)/d ≤ U) :
    M^3/(12*U^2) ≤ d^2*total D F := by
  have ht : 0 ≤ M/U := by positivity
  have ha := (mul_le_mul_of_nonneg_left hM (show 0 ≤ 3*(M/U)^2 by positivity)).trans
    ((tangent h hD hd ht hu hC hV).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*(M/U)^3 by positivity)) _))
  field_simp at ha ⊢
  linarith only [ha]

/-- Use the target mass even if the certified profile approximates it from below. -/
theorem lower_error (h : Certificate Z F v m V C) (hD : FreePartition D)
    (hd : 0 < d) (hu : 0 ≤ u) (hC : 0 ≤ C) (hV : 0 ≤ V)
    {M U : ℝ} (hm : 0 ≤ M) (hU : 0 < U)
    (hM : M ≤ (∫ x in (0:ℝ)..1, m x) + ε)
    (hc : total (longs D u) v / d ≤ U) :
    M^3/(12*U^2) - ((M/U)^2*(ε + C*u*(D.card + (Z.card:ℝ)))/4 +
      (M/U)^3*(V*Z.card/d)/3) ≤ d^2*total D F := by
  have ht : 0 ≤ M/U := by positivity
  have ha := tangent h hD hd ht hu hC hV
  have eq : M^3/(12*U^2) = (3*(M/U)^2*M-2*(M/U)^3*U)/12 := by
    field_simp
    ring
  rw [eq]
  have hb := mul_le_mul_of_nonneg_left hc (show 0 ≤ (M/U)^3 by positivity)
  have hx := mul_le_mul_of_nonneg_left hM (sq_nonneg (M/U))
  simp only [div_eq_mul_inv] at ha hb hx ⊢
  linarith only [ha,hb,hx]

/-- A bounded bias and positive remaining mass force long bins, even
before division by the weighted count has been justified. -/
theorem count_floor (h : Certificate Z F v m V C) (hD : FreePartition D)
    (hd : 0 < d) (hu : 0 ≤ u) (hC : 0 ≤ C) (hV : 0 ≤ V)
    {M : ℝ} (ht : 0 < t)
    (hM : M ≤ (∫ x in (0:ℝ)..1, m x) - C*u*(D.card + (Z.card:ℝ)))
    (hb : 12*d^2*total D F ≤ t^2*M) :
    M/t ≤ (total (longs D u) v + 2*V*Z.card)/d := by
  have ha := (mul_le_mul_of_nonneg_left hM (show 0 ≤ 3*t^2 by positivity)).trans
    (tangent h hD hd ht.le hu hC hV)
  rw [div_le_iff₀ ht]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  linarith only [ha,hb]

end OracleCount.Penalised.Extreme.Fast.Bias
