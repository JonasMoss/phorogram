import OneFraction.Nodes
import Mathlib.Tactic

/-! # The blocks of width about τ, and the best trees inside them

`total τ G k l r` adds G over the first bins of width at most τ in the hierarchy. -/
open MeasureTheory Set
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree TwoNormal

def total (F : ℝ → ℝ → ℝ) (τ : ℝ) (G : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, l, r => G l r
  | k+1, l, r => if r-l ≤ τ then G l r else total F τ G k l (cut F l r) + total F τ G k (cut F l r) r

variable {F : ℝ → ℝ → ℝ} {η τ l r v : ℝ} {t : CutTree} {G H : ℝ → ℝ → ℝ} {k J : ℕ}

/-- The fractions stay away from 0 and 1. -/
structure Away (F : ℝ → ℝ → ℝ) (η : ℝ) : Prop where
  pos : 0 < η
  low : ∀ l r, η ≤ F l r
  high : ∀ l r, F l r ≤ 1-η

theorem Away.proper (h : Away F η) : Proper F :=
  ⟨fun l r => h.pos.trans_le (h.low l r), fun l r => by linarith [h.high l r, h.pos]⟩

theorem Away.one (h : Away F η) (e : ℝ × ℝ) : one F e ⊆ Icc η (1-η) := by
  rintro _ rfl; exact ⟨h.low _ _, h.high _ _⟩

theorem Away.lt_one (h : Away F η) : η < 1 := by linarith [h.low 0 0, h.high 0 0, h.pos]

/-- The two halves of a wide bin are not narrow, and they are narrower by the factor 1-η. -/
theorem Away.halves (h : Away F η) (hlr : l < r) :
    l < cut F l r ∧ cut F l r < r ∧ η*(r-l) ≤ cut F l r - l ∧ η*(r-l) ≤ r - cut F l r ∧
      cut F l r - l ≤ (1-η)*(r-l) ∧ r - cut F l r ≤ (1-η)*(r-l) := by
  have hw := sub_pos.2 hlr
  obtain ⟨h1, h2⟩ := h.proper.mem hlr
  have a := mul_le_mul_of_nonneg_right (h.low l r) hw.le
  have b := mul_le_mul_of_nonneg_right (h.high l r) hw.le
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩ <;> unfold cut <;> nlinarith

theorem total_mono (h : Away F η) (hlr : l < r) (hG : ∀ x y, l ≤ x → x < y → y ≤ r → G x y ≤ H x y)
    (k : ℕ) : total F τ G k l r ≤ total F τ H k l r := by
  induction k generalizing l r with
  | zero => exact hG _ _ le_rfl hlr le_rfl
  | succ k ih =>
    unfold total; split_ifs
    · exact hG _ _ le_rfl hlr le_rfl
    · obtain ⟨h1, h2, -⟩ := h.halves hlr
      exact add_le_add (ih h1 fun x y a b c => hG x y a b (c.trans h2.le))
        (ih h2 fun x y a b c => hG x y (h1.le.trans a) b c)

/-- There are at most 1/(ητ) blocks per unit of length. -/
theorem total_le (h : Away F η) (hτ : 0 < τ) (hlr : l < r) (h0 : η*τ ≤ r-l) {g : ℝ} (hg : 0 ≤ g)
    (hG : ∀ x y, l ≤ x → x < y → y ≤ r → G x y ≤ g) (k : ℕ) : total F τ G k l r ≤ g*((r-l)/(η*τ)) := by
  have p := mul_pos h.pos hτ
  have base (l r : ℝ) (h0 : η*τ ≤ r-l) (h : G l r ≤ g) : G l r ≤ g*((r-l)/(η*τ)) :=
    h.trans (le_mul_of_one_le_right hg ((one_le_div p).2 h0))
  induction k generalizing l r with
  | zero => exact base _ _ h0 (hG _ _ le_rfl hlr le_rfl)
  | succ k ih =>
    unfold total; split_ifs with hc
    · exact base _ _ h0 (hG _ _ le_rfl hlr le_rfl)
    · obtain ⟨h1, h2, h3, h4, -⟩ := h.halves hlr
      have k0 := mul_le_mul_of_nonneg_left (not_le.1 hc).le h.pos.le
      refine (add_le_add (ih h1 (k0.trans h3) fun x y a b c => hG x y a b (c.trans h2.le))
        (ih h2 (k0.trans h4) fun x y a b c => hG x y (h1.le.trans a) b c)).trans (le_of_eq ?_)
      field_simp; ring

/-- 1 if x lies inside (l,r). -/
def hit (x l r : ℝ) : ℝ := if l < x ∧ x < r then 1 else 0

theorem hit_nonneg (x l r : ℝ) : 0 ≤ hit x l r := by unfold hit; split_ifs <;> norm_num

theorem hit_split {x l c r : ℝ} (h1 : l < c) (h2 : c < r) : hit x l c + hit x c r ≤ hit x l r := by
  unfold hit
  rcases lt_or_ge x c with h | h
  · simp only [not_lt.2 h.le, ite_false, add_zero, h, and_true, h.trans h2]; exact le_rfl
  · simp only [not_lt.2 h, and_false, ite_false, zero_add]
    split_ifs with a b b
    · exact le_rfl
    · exact absurd ⟨h1.trans a.1, a.2⟩ b
    · exact zero_le_one
    · exact le_rfl

/-- The blocks inside [x₁,x₂] have total width almost x₂-x₁. -/
theorem total_ge (h : Away F η) (hτ : 0 < τ) {x₁ x₂ g : ℝ} (hg : 0 ≤ g) (hlr : l < r)
    (h0 : η*τ ≤ r-l) (hk : (1-η)^k*(r-l) ≤ τ) (hG : ∀ x y, l ≤ x → x < y → y ≤ r → y-x ≤ τ → 0 ≤ G x y)
    (hG' : ∀ x y, l ≤ x → x < y → y ≤ r → η*τ ≤ y-x → y-x ≤ τ → x₁ ≤ x → y ≤ x₂ → g ≤ G x y) :
    g*max 0 (min r x₂ - max l x₁) ≤ τ*(total F τ G k l r + g*(hit x₁ l r + hit x₂ l r)) := by
  have base (l r : ℝ) (hlr : l < r) (hc : r-l ≤ τ) (a : 0 ≤ G l r) (b : x₁ ≤ l → r ≤ x₂ → g ≤ G l r) :
      g*max 0 (min r x₂ - max l x₁) ≤ τ*(G l r + g*(hit x₁ l r + hit x₂ l r)) := by
    have i1 := hit_nonneg x₁ l r
    have i2 := hit_nonneg x₂ l r
    have m1 := min_le_left r x₂; have m2 := min_le_right r x₂
    have m3 := le_max_left l x₁; have m4 := le_max_right l x₁
    have full (s : ℝ) (hs : g ≤ s) : g*max 0 (min r x₂ - max l x₁) ≤ τ*s :=
      (mul_le_mul_of_nonneg_left (max_le hτ.le (show min r x₂ - max l x₁ ≤ τ by linarith)) hg).trans
        (by nlinarith)
    have none (hh : min r x₂ ≤ max l x₁) (s : ℝ) (hs : 0 ≤ s) : g*max 0 (min r x₂ - max l x₁) ≤ τ*s := by
      rw [max_eq_left (by linarith), mul_zero]; positivity
    by_cases c1 : l < x₁ ∧ x₁ < r
    · refine full _ ?_
      have : hit x₁ l r = 1 := by simp [hit, c1]
      rw [this]; nlinarith [mul_nonneg hg i2]
    by_cases c2 : l < x₂ ∧ x₂ < r
    · refine full _ ?_
      have : hit x₂ l r = 1 := by simp [hit, c2]
      rw [this]; nlinarith [mul_nonneg hg i1]
    have e : G l r ≤ G l r + g*(hit x₁ l r + hit x₂ l r) := by linarith [mul_nonneg hg (add_nonneg i1 i2)]
    by_cases d1 : x₁ ≤ l
    · by_cases d2 : r ≤ x₂
      · exact full _ ((b d1 d2).trans e)
      · exact none (m2.trans ((not_lt.1 fun h => c2 ⟨h, not_le.1 d2⟩).trans m3)) _ (a.trans e)
    · exact none (m1.trans ((not_lt.1 fun h => c1 ⟨not_le.1 d1, h⟩).trans m4)) _ (a.trans e)
  induction k generalizing l r with
  | zero =>
    have hc : r-l ≤ τ := by simpa using hk
    exact base l r hlr hc (hG _ _ le_rfl hlr le_rfl hc) (hG' _ _ le_rfl hlr le_rfl h0 hc)
  | succ k ih =>
    unfold total; split_ifs with hc
    · exact base l r hlr hc (hG _ _ le_rfl hlr le_rfl hc) (hG' _ _ le_rfl hlr le_rfl h0 hc)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.halves hlr
      have k0 := mul_le_mul_of_nonneg_left (not_le.1 hc).le h.pos.le
      have q0 : 0 ≤ (1-η)^k := pow_nonneg (by linarith [h.lt_one]) k
      have e : (1-η)^k*((1-η)*(r-l)) ≤ τ := by rw [← mul_assoc, ← pow_succ]; exact hk
      have a := ih h1 (k0.trans h3) ((mul_le_mul_of_nonneg_left h5 q0).trans e)
        (fun x y a b c => hG x y a b (c.trans h2.le)) (fun x y a b c => hG' x y a b (c.trans h2.le))
      have b := ih h2 (k0.trans h4) ((mul_le_mul_of_nonneg_left h6 q0).trans e)
        (fun x y a b c => hG x y (h1.le.trans a) b c) (fun x y a b c => hG' x y (h1.le.trans a) b c)
      have s1 := hit_split (x := x₁) h1 h2
      have s2 := hit_split (x := x₂) h1 h2
      set c := cut F l r
      have ov : max 0 (min r x₂ - max l x₁) ≤ max 0 (min c x₂ - max l x₁) + max 0 (min r x₂ - max c x₁) := by
        have n1 := le_max_left 0 (min c x₂ - max l x₁); have n2 := le_max_right 0 (min c x₂ - max l x₁)
        have n3 := le_max_left 0 (min r x₂ - max c x₁); have n4 := le_max_right 0 (min r x₂ - max c x₁)
        refine max_le (by linarith) ?_
        rcases le_total c x₂ with p | p <;> rcases le_total c x₁ with p' | p'
        · linarith [le_max_right l x₁, max_eq_right p']
        · linarith [min_eq_left p, max_eq_left p']
        · linarith [le_max_right l x₁, max_eq_right p']
        · linarith [min_eq_right p, min_eq_right (p.trans h2.le)]
      have o := mul_le_mul_of_nonneg_left ov hg
      have o1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add s1 s2) hg) hτ.le
      linarith

/-- Induction for the best tree in one block. -/
theorem nodeSum_best {n : ℕ} (X : Fin n → ℝ) (h : Away F η) (E : ℝ → ℝ → ℕ → ℕ → ℝ) (ht : t.Uses (one F) l r)
    (hlr : l < r) (hJ : depth t ≤ J) :
    nodeSum (fun x c y => E x y (num X (Ico x c)) (num X (Ico c y)) - v) t l r ≤ best F E v J l r (seen F X J l r) := by
  induction J generalizing t l r with
  | zero =>
    cases t with
    | leaf => exact le_rfl
    | node p t u => simp [depth] at hJ
  | succ J ih =>
    cases t with
    | leaf => exact best_nonneg _ _ _ _
    | node p t u =>
      have hp : p = F l r := ht.1
      subst hp
      obtain ⟨h1, h2, -⟩ := h.halves hlr
      simp only [depth, Nat.add_le_add_iff_right, max_le_iff] at hJ
      refine le_max_of_le_right ?_
      rw [tot_seen h.proper X J h1, tot_seen h.proper X J h2]
      have a := ih ht.2.1 h1 hJ.1
      have b := ih ht.2.2 h2 hJ.2
      simp only [nodeSum]
      unfold cut at *
      linarith

theorem exists_best {n : ℕ} (X : Fin n → ℝ) (h : Away F η) (E : ℝ → ℝ → ℕ → ℕ → ℝ) (v : ℝ) (J : ℕ) (hlr : l < r) :
    ∃ t : CutTree, t.Uses (one F) l r ∧ (∀ e ∈ t.bins l r, η^J*(r-l) ≤ e.2-e.1) ∧
      nodeSum (fun x c y => E x y (num X (Ico x c)) (num X (Ico c y)) - v) t l r = best F E v J l r (seen F X J l r) := by
  have η1 := h.lt_one.le
  have stop (J : ℕ) {l r : ℝ} (hlr : l < r) : ∀ e ∈ leaf.bins l r, η^J*(r-l) ≤ e.2-e.1 := by
    intro e he
    rw [Finset.mem_singleton.1 he]
    exact mul_le_of_le_one_left (sub_pos.2 hlr).le (pow_le_one₀ h.pos.le η1)
  induction J generalizing l r with
  | zero => exact ⟨leaf, trivial, stop 0 hlr, rfl⟩
  | succ J ih =>
    obtain ⟨h1, h2, h3, h4, -⟩ := h.halves hlr
    obtain ⟨t, a1, a2, a3⟩ := ih h1
    obtain ⟨u, b1, b2, b3⟩ := ih h2
    have q0 : 0 ≤ η^J := pow_nonneg h.pos.le J
    rcases le_total (E l r (num X (Ico l (cut F l r))) (num X (Ico (cut F l r) r)) - v +
      best F E v J l (cut F l r) (seen F X J l (cut F l r)) +
      best F E v J (cut F l r) r (seen F X J (cut F l r) r)) 0 with hc | hc
    · refine ⟨leaf, trivial, stop _ hlr, ?_⟩
      simp only [best, seen]
      rw [tot_seen h.proper X J h1, tot_seen h.proper X J h2, max_eq_left hc]; rfl
    · refine ⟨node (F l r) t u, ⟨rfl, a1, b1⟩, fun e he => ?_, ?_⟩
      · rw [pow_succ, mul_assoc]
        rcases Finset.mem_union.1 he with he | he
        · exact (mul_le_mul_of_nonneg_left h3 q0).trans (a2 e he)
        · exact (mul_le_mul_of_nonneg_left h4 q0).trans (b2 e he)
      · simp only [best, seen]
        rw [tot_seen h.proper X J h1, tot_seen h.proper X J h2, max_eq_right hc, ← a3, ← b3]
        simp only [nodeSum, cut]; ring

/-- The cuts of bins of width at most τ gain at most the best gains of the blocks. -/
theorem lowSum_total {n : ℕ} (X : Fin n → ℝ) (h : Away F η) (E : ℝ → ℝ → ℕ → ℕ → ℝ) (ht : t.Uses (one F) l r)
    (hlr : l < r) (hJ : depth t ≤ J) (hk : (1-η)^k*(r-l) ≤ τ) :
    lowSum τ (fun x c y => E x y (num X (Ico x c)) (num X (Ico c y)) - v) t l r ≤
      total F τ (fun x y => best F E v J x y (seen F X J x y)) k l r := by
  have nn (k : ℕ) (l r : ℝ) : 0 ≤ total F τ (fun x y => best F E v J x y (seen F X J x y)) k l r := by
    induction k generalizing l r with
    | zero => exact best_nonneg _ _ _ _
    | succ k ih =>
      unfold total; split_ifs
      · exact best_nonneg _ _ _ _
      · exact add_nonneg (ih _ _) (ih _ _)
  induction k generalizing t l r with
  | zero =>
    have hc : r-l ≤ τ := by simpa using hk
    cases t with
    | leaf => exact best_nonneg _ _ _ _
    | node p t u =>
      simp only [lowSum, hc, ite_true]
      exact nodeSum_best X h E ht hlr hJ
  | succ k ih =>
    cases t with
    | leaf => exact nn _ _ _
    | node p t u =>
      unfold lowSum total
      split_ifs with hc
      · exact nodeSum_best X h E ht hlr hJ
      · have hp : p = F l r := ht.1
        subst hp
        obtain ⟨h1, h2, -, -, h5, h6⟩ := h.halves hlr
        have q0 : 0 ≤ (1-η)^k := pow_nonneg (by linarith [h.lt_one]) k
        have e : (1-η)^k*((1-η)*(r-l)) ≤ τ := by rw [← mul_assoc, ← pow_succ]; exact hk
        simp only [depth] at hJ
        have := le_max_left (depth t) (depth u)
        have := le_max_right (depth t) (depth u)
        exact add_le_add (ih ht.2.1 h1 (by omega) ((mul_le_mul_of_nonneg_left h5 q0).trans e))
          (ih ht.2.2 h2 (by omega) ((mul_le_mul_of_nonneg_left h6 q0).trans e))

/-- Put a tree into every block. -/
theorem exists_blocks (h : Away F η) (φ : ℝ → ℝ → ℝ → ℝ) (J : ℕ) (hG : ∀ x y, l ≤ x → x < y → y ≤ r → y-x ≤ τ →
      ∃ t : CutTree, t.Uses (one F) x y ∧ (∀ e ∈ t.bins x y, η^J*(y-x) ≤ e.2-e.1) ∧ nodeSum φ t x y = G x y)
    (hlr : l < r) (h0 : η*τ ≤ r-l) (hk : (1-η)^k*(r-l) ≤ τ) :
    ∃ t : CutTree, t.Uses (one F) l r ∧ (∀ e ∈ t.bins l r, η^J*(η*τ) ≤ e.2-e.1) ∧
      (∀ e ∈ (trim τ t l r).bins l r, η*τ ≤ e.2-e.1 ∧ e.2-e.1 ≤ τ) ∧ lowSum τ φ t l r = total F τ G k l r := by
  have q (J : ℕ) : 0 ≤ η^J := pow_nonneg h.pos.le J
  have block (l r : ℝ) (hc : r-l ≤ τ) (h0 : η*τ ≤ r-l) (g : ∃ t : CutTree, t.Uses (one F) l r ∧
      (∀ e ∈ t.bins l r, η^J*(r-l) ≤ e.2-e.1) ∧ nodeSum φ t l r = G l r) :
      ∃ t : CutTree, t.Uses (one F) l r ∧ (∀ e ∈ t.bins l r, η^J*(η*τ) ≤ e.2-e.1) ∧
      (∀ e ∈ (trim τ t l r).bins l r, η*τ ≤ e.2-e.1 ∧ e.2-e.1 ≤ τ) ∧ lowSum τ φ t l r = G l r := by
    obtain ⟨t, a, b, c⟩ := g
    have tr : trim τ t l r = leaf := by cases t <;> simp [trim, hc]
    refine ⟨t, a, fun e he => (mul_le_mul_of_nonneg_left h0 (q J)).trans (b e he), ?_, ?_⟩
    · rw [tr]; intro e he; rw [Finset.mem_singleton.1 he]; exact ⟨h0, hc⟩
    · rw [← c]; cases t <;> simp [lowSum, nodeSum, hc]
  induction k generalizing l r with
  | zero =>
    have hc : r-l ≤ τ := by simpa using hk
    exact block l r hc h0 (hG _ _ le_rfl hlr le_rfl hc)
  | succ k ih =>
    by_cases hc : r-l ≤ τ
    · simp only [total, hc, ite_true]; exact block l r hc h0 (hG _ _ le_rfl hlr le_rfl hc)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.halves hlr
      have q0 : 0 ≤ (1-η)^k := pow_nonneg (by linarith [h.lt_one]) k
      have e : (1-η)^k*((1-η)*(r-l)) ≤ τ := by rw [← mul_assoc, ← pow_succ]; exact hk
      have k0 := mul_le_mul_of_nonneg_left (not_le.1 hc).le h.pos.le
      obtain ⟨t, a1, a2, a3, a4⟩ := ih (fun x y a b c => hG x y a b (c.trans h2.le)) h1 (k0.trans h3)
        ((mul_le_mul_of_nonneg_left h5 q0).trans e)
      obtain ⟨u, b1, b2, b3, b4⟩ := ih (fun x y a b c => hG x y (h1.le.trans a) b c) h2 (k0.trans h4)
        ((mul_le_mul_of_nonneg_left h6 q0).trans e)
      refine ⟨node (F l r) t u, ⟨rfl, a1, b1⟩, fun e he => ?_, ?_, ?_⟩
      · rcases Finset.mem_union.1 he with he | he
        · exact a2 e he
        · exact b2 e he
      · simp only [trim, hc, ite_false]
        intro e he
        rcases Finset.mem_union.1 he with he | he
        · exact a3 e he
        · exact b3 e he
      · simp only [total, lowSum, hc, ite_false]
        rw [← a4, ← b4]; rfl
end OracleCount.OneFraction
