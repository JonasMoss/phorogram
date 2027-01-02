module
public import BestWidth.Charge
public import Penalised.Tube
import Mathlib.Tactic

/-! A fixed shape: two tents of height 3/2 at 6 and 30, and a tent of height 1 at 18. Between the two
outer peaks its best energy falls when the least width rises above 1. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {v s t a b : ℝ} {l : List Bin}

def mid (x : ℝ) : ℝ := max (1-|x-18|) 0

def shape (x : ℝ) : ℝ := tent 6 x+mid x+tent 30 x

theorem mid_left {x : ℝ} (h : x ≤ 17) : mid x = 0 := by unfold mid; grind
theorem mid_right {x : ℝ} (h : 19 ≤ x) : mid x = 0 := by unfold mid; grind
theorem tent_left {c x : ℝ} (h : x ≤ c-3/2) : tent c x = 0 := by unfold tent; grind
theorem tent_right {c x : ℝ} (h : c+3/2 ≤ x) : tent c x = 0 := by unfold tent; grind

theorem shape_range (x : ℝ) : 0 ≤ shape x ∧ shape x ≤ 3/2 := by unfold shape mid tent; grind

/-- An upper bound for the energy of the middle tent to the right of a point. -/
def pot (v x : ℝ) : ℝ :=
  if x ≤ 17 then 2/v else if x < 18 then
    ((x-17)^2+2*max (max (2-v-(x-17)) 0*(max (2-v-(x-17)) 0-(x-17))) 0)/v
  else (max (19-x) 0)^2/v

theorem pot_nonneg (hv : 1 ≤ v) (x : ℝ) : 0 ≤ pot v x := by
  unfold pot; split_ifs <;> positivity

theorem pot_step (hv : 1 ≤ v) (hv2 : v ≤ 2) (hab : a+v ≤ b) : Local.energy mid (a,b)+pot v b ≤ pot v a := by
  have hv0 : 0 < v := by linarith
  have hL : 0 < b-a := by linarith
  have hE : Local.energy mid (a,b) ≤ (mid b-mid a)^2/v := by
    unfold Local.energy; exact div_le_div_of_nonneg_left (sq_nonneg _) hv0 (by linarith)
  refine (add_le_add_left hE _).trans ?_
  rcases le_or_gt a 17 with ha|ha
  · rw [mid_left ha,sub_zero]
    unfold pot
    rw [ite_eq_left ha]
    split_ifs with h1 h2
    · rw [mid_left h1]; simp
    · have hm : mid b = b-17 := by unfold mid; grind
      rw [hm,← add_div]
      refine div_le_div_of_nonneg_right ?_ hv0.le
      set r := b-17
      have h0 : 0 < r := by grind
      have h3 : r < 1 := by grind
      have : max (max (2-v-r) 0*(max (2-v-r) 0-r)) 0 ≤ 1-r^2 := by
        refine max_le ?_ (by nlinarith)
        rcases le_total (2-v-r) 0 with g|g
        · rw [max_eq_right g]; nlinarith
        · rw [max_eq_left g]; nlinarith [mul_nonneg g h0.le]
      linarith
    · have hm : mid b = max (19-b) 0 := by unfold mid; grind
      rw [hm,← add_div]
      refine div_le_div_of_nonneg_right ?_ hv0.le
      have : 0 ≤ max (19-b) 0 := le_max_right _ _
      have : max (19-b) 0 ≤ 1 := by grind
      nlinarith
  rcases lt_or_ge a 18 with ha2|ha2
  · have hb : 18 ≤ b := by linarith
    have hm : mid b = max (19-b) 0 := by unfold mid; grind
    have hm2 : mid a = a-17 := by unfold mid; grind
    unfold pot
    rw [ite_eq_right (by linarith),ite_eq_right (by linarith),ite_eq_right (by linarith),ite_eq_left ha2,hm,hm2,← add_div]
    refine div_le_div_of_nonneg_right ?_ hv0.le
    set r := a-17
    have h0 : 0 < r := by grind
    set m := max (2-v-r) 0
    set y := max (19-b) 0
    have hy0 : 0 ≤ y := le_max_right _ _
    have hym : y ≤ m := max_le_max (by grind) le_rfl
    have : y*(y-r) ≤ max (m*(m-r)) 0 := by
      rcases le_total y r with g|g
      · exact (mul_nonpos_of_nonneg_of_nonpos hy0 (by linarith)).trans (le_max_right _ _)
      · exact (mul_le_mul hym (by linarith) (by linarith) (by linarith)).trans (le_max_left _ _)
    nlinarith
  · have hb : 19 ≤ b := by linarith
    have hm2 : mid a = max (19-a) 0 := by unfold mid; grind
    unfold pot
    rw [ite_eq_right (by linarith),ite_eq_right (by linarith),ite_eq_right (by linarith),ite_eq_right (by linarith),mid_right hb,hm2,
      max_eq_right (by linarith : 19-b ≤ 0)]
    simp

theorem mid_total (hv : 1 ≤ v) (hv2 : v ≤ 2) (h : Wide v a b l) : total (Local.energy mid) l ≤ pot v a := by
  induction h with
  | nil => simpa [total] using pot_nonneg hv _
  | @cons a b c l hab _ ih =>
    change Local.energy mid (a,b)+total (Local.energy mid) l ≤ _
    linarith [pot_step hv hv2 hab]

private theorem sq_div_self {x L : ℝ} (h0 : 0 ≤ x) (h : x ≤ L) : x^2/L ≤ x := by
  rcases h0.eq_or_lt with h1|h1
  · rw [← h1]; simp
  · rw [div_le_iff₀ (by linarith)]; nlinarith

private theorem drop {c : ℝ} (ha : c-1/32 ≤ a) (hab : a+1 ≤ b) : 0 ≤ tent c a-tent c b ∧
    tent c a-tent c b ≤ max (c+3/2-a) 0-max (c+3/2-b) 0 ∧ max (c+3/2-a) 0-max (c+3/2-b) 0 ≤ b-a := by
  have h1 : tent c b = max (c+3/2-b) 0 := by
    unfold tent; rw [abs_of_nonneg (by linarith)]; congr 1; ring
  have h2 : tent c a ≤ max (c+3/2-a) 0 := max_le_max (by linarith [le_abs_self (a-c)]) le_rfl
  refine ⟨?_,by linarith,?_⟩
  · rw [h1,sub_nonneg]
    refine max_le ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    linarith [show |a-c| ≤ b-c from abs_le.mpr ⟨by linarith,by linarith⟩]
  · have := max_le_iff.mpr ⟨show c+3/2-a ≤ max (c+3/2-b) 0+(b-a) by linarith [le_max_left (c+3/2-b) 0],
      show 0 ≤ max (c+3/2-b) 0+(b-a) by linarith [le_max_right (c+3/2-b) 0]⟩
    linarith

private theorem rise {c : ℝ} (hb : b ≤ c+1/32) (hab : a+1 ≤ b) : 0 ≤ tent c b-tent c a ∧
    tent c b-tent c a ≤ max (b-(c-3/2)) 0-max (a-(c-3/2)) 0 ∧ max (b-(c-3/2)) 0-max (a-(c-3/2)) 0 ≤ b-a := by
  have h := drop (c := -c) (a := -b) (b := -a) (by linarith) (by linarith)
  have e (x : ℝ) : tent (-c) (-x) = tent c x := by
    unfold tent; rw [show -x- -c = -(x-c) by ring,abs_neg]
  rw [e,e,show -c+3/2- -b = b-(c-3/2) by ring,show -c+3/2- -a = a-(c-3/2) by ring,
    show -a- -b = b-a by ring] at h
  exact h

/-- One bin of the shape, right of the first peak and left of the last one. -/
theorem shape_step (ha : 191/32 ≤ a) (hab : a+1 ≤ b) (hb : b ≤ 961/32) : Local.energy shape (a,b) ≤
    (max (15/2-a) 0-max (15/2-b) 0)+Local.energy mid (a,b)+(max (b-57/2) 0-max (a-57/2) 0) := by
  have hL : 0 < b-a := by linarith
  have hmn : 0 ≤ mid a ∧ 0 ≤ mid b := ⟨le_max_right _ _,le_max_right _ _⟩
  unfold Local.energy shape
  simp only
  rcases le_or_gt b 12 with h1|h1
  · rw [mid_left (x := a) (by linarith),mid_left (x := b) (by linarith),tent_left (c := 30) (x := a) (by linarith),
      tent_left (c := 30) (x := b) (by linarith),max_eq_right (by linarith : b-57/2 ≤ 0),
      max_eq_right (by linarith : a-57/2 ≤ 0)]
    set w := tent 6 a-tent 6 b
    obtain ⟨g1,g2,g3⟩ := drop (c := 6) (a := a) (b := b) (by linarith) hab
    rw [show (6:ℝ)+3/2 = 15/2 by norm_num] at g2 g3
    have e : (tent 6 b+0+0-(tent 6 a+0+0))^2 = w^2 := by unfold w; ring
    rw [e]
    have := sq_div_self g1 (g2.trans g3)
    simp only [sub_self,add_zero]
    have e2 : ((0:ℝ)-0)^2/(b-a) = 0 := by simp
    linarith
  rcases le_or_gt 24 a with h2|h2
  · rw [mid_right (x := a) (by linarith),mid_right (x := b) (by linarith),tent_right (c := 6) (x := a) (by linarith),
      tent_right (c := 6) (x := b) (by linarith),max_eq_right (by linarith : 15/2-b ≤ 0),
      max_eq_right (by linarith : 15/2-a ≤ 0)]
    set w := tent 30 b-tent 30 a
    obtain ⟨g1,g2,g3⟩ := rise (c := 30) (a := a) (b := b) (by linarith) hab
    rw [show (30:ℝ)-3/2 = 57/2 by norm_num] at g2 g3
    have e : (0+0+tent 30 b-(0+0+tent 30 a))^2 = w^2 := by unfold w; ring
    rw [e]
    have := sq_div_self g1 (g2.trans g3)
    have e2 : ((0:ℝ)-0)^2/(b-a) = 0 := by simp
    linarith
  -- the outer tents are far from the middle
  have pL : tent 6 a^2/(b-a) ≤ max (15/2-a) 0-max (15/2-b) 0 := by
    rw [max_eq_right (by linarith : 15/2-b ≤ 0),sub_zero]
    have g1 : 0 ≤ tent 6 a := le_max_right _ _
    have g2 : tent 6 a ≤ max (15/2-a) 0 :=
      max_le_max (by linarith [le_abs_self (a-6)]) le_rfl
    have g3 : max (15/2-a) 0 ≤ b-a := max_le (by linarith) hL.le
    exact (sq_div_self g1 (g2.trans g3)).trans g2
  have pR : tent 30 b^2/(b-a) ≤ max (b-57/2) 0-max (a-57/2) 0 := by
    rw [max_eq_right (by linarith : a-57/2 ≤ 0),sub_zero]
    have g1 : 0 ≤ tent 30 b := le_max_right _ _
    have g2 : tent 30 b ≤ max (b-57/2) 0 :=
      max_le_max (by linarith [neg_abs_le (b-30)]) le_rfl
    have g3 : max (b-57/2) 0 ≤ b-a := max_le (by linarith) hL.le
    exact (sq_div_self g1 (g2.trans g3)).trans g2
  have tL : 0 ≤ tent 6 a := le_max_right _ _
  have tR : 0 ≤ tent 30 b := le_max_right _ _
  rw [tent_right (c := 6) (x := b) (by linarith),tent_left (c := 30) (x := a) (by linarith)]
  have key : (0+mid b+tent 30 b-(tent 6 a+mid a+0))^2 ≤ tent 6 a^2+(mid b-mid a)^2+tent 30 b^2 := by
    -- at most one tent is seen at each end
    have z1 : tent 6 a = 0 ∨ mid a = 0 := by
      rcases le_or_gt a 17 with h|h
      · exact .inr (mid_left h)
      · exact .inl (tent_right (by linarith))
    have z2 : tent 30 b = 0 ∨ mid b = 0 := by
      rcases le_or_gt b 19 with h|h
      · exact .inl (tent_left (by linarith))
      · exact .inr (mid_right h.le)
    rcases z1 with h|h <;> rcases z2 with h'|h' <;> rw [h,h'] <;>
      nlinarith [mul_nonneg tL tR,mul_nonneg tL hmn.2,mul_nonneg tR hmn.1,hmn.1,hmn.2]
  have := div_le_div_of_nonneg_right key hL.le
  rw [add_div,add_div] at this
  linarith

theorem shape_sum (hv : 1 ≤ v) (h : Wide v a t l) (ha : 191/32 ≤ a) (ht2 : t ≤ 961/32) :
    total (Local.energy shape) l ≤ (max (15/2-a) 0-max (15/2-t) 0)+total (Local.energy mid) l+
      (max (t-57/2) 0-max (a-57/2) 0) := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab h' ih =>
    have h1 := ih (by linarith) ht2
    have h2 := shape_step ha (by linarith : a+1 ≤ b) ((h'.le (by linarith)).trans ht2)
    change Local.energy shape (a,b)+total (Local.energy shape) l ≤
      _+(Local.energy mid (a,b)+total (Local.energy mid) l)+_
    linarith

/-- The best energy of the shape between the peaks, at least width v. -/
theorem shape_upper (hv : 1 ≤ v) (hv2 : v ≤ 2) (h : Wide v s t l) (hs : 191/32 ≤ s) (hs2 : s ≤ 193/32)
    (ht : 959/32 ≤ t) (ht2 : t ≤ 961/32) :
    total (Local.energy shape) l ≤ (15/2-s)+(t-57/2)+2/v := by
  have h1 := shape_sum hv h hs ht2
  have h2 := mid_total hv hv2 h
  rw [pot,ite_eq_left (by linarith)] at h2
  rw [max_eq_left (by linarith : 0 ≤ 15/2-s),max_eq_right (by linarith : 15/2-t ≤ 0),
    max_eq_left (by linarith : 0 ≤ t-57/2),max_eq_right (by linarith : s-57/2 ≤ 0)] at h1
  linarith

/-- A good choice of cuts at least width one. -/
theorem shape_lower {σ : ℝ} (hσ : σ ≤ 1/32) (hs : |s-6| ≤ σ) (ht : |t-30| ≤ σ) :
    ∃ l, Wide 1 s t l ∧ l.length = 6 ∧ 5-8*σ ≤ total (Local.energy shape) l := by
  obtain ⟨s1,s2⟩ := abs_le.mp hs
  obtain ⟨t1,t2⟩ := abs_le.mp ht
  have h0 : 0 ≤ σ := (abs_nonneg _).trans hs
  refine ⟨[(s,15/2),(15/2,17),(17,18),(18,19),(19,57/2),(57/2,t)],
    .cons (by linarith) (.cons (by norm_num) (.cons (by norm_num) (.cons (by norm_num) (.cons (by norm_num)
      (.cons (by linarith) (.nil _)))))),rfl,?_⟩
  have e1 : shape (15/2) = 0 := by unfold shape mid tent; grind
  have e2 : shape 17 = 0 := by unfold shape mid tent; grind
  have e3 : shape 18 = 1 := by unfold shape mid tent; grind
  have e4 : shape 19 = 0 := by unfold shape mid tent; grind
  have e5 : shape (57/2) = 0 := by unfold shape mid tent; grind
  have e6 : 3/2-σ ≤ shape s := by unfold shape mid tent; grind
  have e7 : 3/2-σ ≤ shape t := by unfold shape mid tent; grind
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Local.energy,e1,e2,e3,e4,e5]
  have g (x L : ℝ) (hx : 3/2-σ ≤ x) (hL : 0 < L) (hL2 : L ≤ 3/2+σ) : 3/2-4*σ ≤ x^2/L := by
    rw [le_div_iff₀ hL]
    have h1 : (3/2-σ)^2 ≤ x^2 := pow_le_pow_left₀ (by linarith) hx 2
    have h2 : (3/2-4*σ)*L ≤ (3/2-4*σ)*(3/2+σ) := by gcongr; linarith
    nlinarith
  have g1 := g _ (15/2-s) e6 (by linarith) (by linarith)
  have g2 := g _ (t-57/2) e7 (by linarith) (by linarith)
  have e8 : (0-shape s)^2/(15/2-s) = shape s^2/(15/2-s) := by ring
  have e9 : (shape t-0)^2/(t-57/2) = shape t^2/(t-57/2) := by ring
  rw [e8,e9]
  norm_num
  linarith

/-- Close functions have close energies, for all tilings at once. -/
theorem energy_close {y z : ℝ → ℝ} {η : ℝ} (hη : 0 ≤ η) (h : Wide v s t l) (hv : 1 ≤ v)
    (hy : ∀ x, s ≤ x → x ≤ t → |y x| ≤ 2) (hz : ∀ x, s ≤ x → x ≤ t → |z x| ≤ 2)
    (hyz : ∀ x, s ≤ x → x ≤ t → |y x-z x| ≤ η) :
    |total (Local.energy y) l-total (Local.energy z) l| ≤ 16*η*(t-s) := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab h' ih =>
    have hbc := h'.le (by linarith)
    have h1 := ih (fun x h1 h2 => hy x (by linarith) h2) (fun x h1 h2 => hz x (by linarith) h2)
      (fun x h1 h2 => hyz x (by linarith) h2)
    have ya := abs_le.mp (hy a le_rfl (by linarith))
    have yb := abs_le.mp (hy b (by linarith) hbc)
    have za := abs_le.mp (hz a le_rfl (by linarith))
    have zb := abs_le.mp (hz b (by linarith) hbc)
    have da := abs_le.mp (hyz a le_rfl (by linarith))
    have db := abs_le.mp (hyz b (by linarith) hbc)
    have hL : 0 < b-a := by linarith
    have h2 : |Local.energy y (a,b)-Local.energy z (a,b)| ≤ 16*η := by
      have g1 : |(y b-y a)+(z b-z a)| ≤ 8 := abs_le.mpr ⟨by linarith,by linarith⟩
      have g2 : |(y b-y a)-(z b-z a)| ≤ 2*η := abs_le.mpr ⟨by linarith,by linarith⟩
      simp only [Local.energy]
      rw [← sub_div,abs_div,abs_of_pos hL,div_le_iff₀ hL,sq_sub_sq,abs_mul]
      refine (mul_le_mul g1 g2 (abs_nonneg _) (by norm_num)).trans ?_
      nlinarith
    change |Local.energy y (a,b)+total (Local.energy y) l-(Local.energy z (a,b)+total (Local.energy z) l)| ≤ _
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans ?_)
    nlinarith

end OracleCount.BestWidth
