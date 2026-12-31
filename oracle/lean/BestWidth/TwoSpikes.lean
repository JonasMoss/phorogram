module
public import BestWidth.Reach
public import BestWidth.Spike
public import BestWidth.Telescope
import Mathlib.Tactic

/-! An upward spike of height 1000 at 18 and a downward one of depth z at 18.5 cannot both be cuts. Energies of
the tilings that use one or the other. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {a b s t z K c κ : ℝ} {l m : List Bin} {y : ℝ → ℝ}

theorem spike_le (c x : ℝ) : 0 ≤ spike c x ∧ spike c x ≤ 1 := by
  unfold spike; exact ⟨le_max_right _ _,max_le (by linarith [abs_nonneg (x-c)]) (by norm_num)⟩

theorem spike_off {c x : ℝ} (h : 1/4 ≤ |x-c|) : spike c x = 0 := by unfold spike; exact max_eq_right (by linarith)

theorem spike_self (c : ℝ) : spike c c = 1 := by simp [spike]

/-- The path between the peaks. -/
structure Spiky (y : ℝ → ℝ) (s t z : ℝ) : Prop where
  hs : 5 ≤ s ∧ s ≤ 7
  ht : 29 ≤ t ∧ t ≤ 31
  hz : 0 ≤ z ∧ z ≤ 2000
  close : ∀ x, s ≤ x → x ≤ t → |y x-1000*spike 18 x+z*spike (37/2) x| ≤ 3

theorem tiles_mem (h : Tiles a b l) : ∀ e ∈ l, a ≤ e.1 ∧ e.1+1 ≤ e.2 ∧ e.2 ≤ b := by
  induction h with
  | nil => simp
  | @cons a c b l hab ht ih =>
    have := ht.ordered
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨le_rfl,hab,this⟩
    · obtain ⟨h1,h2,h3⟩ := ih e he; exact ⟨by linarith,h2,h3⟩

/-- A bound for each bin gives one for the tiling. -/
theorem tiles_sum (h : Tiles a b l) {F : Bin → ℝ} (hF : ∀ e ∈ l, F e ≤ c*(e.2-e.1)) : total F l ≤ c*(b-a) := by
  induction h with
  | nil => simp [total]
  | cons hab _ ih =>
    have h1 := hF _ List.mem_cons_self
    have h2 := ih fun e he => hF e (List.mem_cons_of_mem _ he)
    simp only [total,List.map_cons,List.sum_cons] at h2 ⊢
    simp only at h1
    linarith

/-- Either no cut lies in S, or one does and the tiling splits there. -/
theorem tiles_cut (h : Tiles a b l) (S : Set ℝ) (ha : a ∉ S) (hb : b ∉ S) :
    (∀ e ∈ l, e.1 ∉ S ∧ e.2 ∉ S) ∨ ∃ l' a' x b' r', x ∈ S ∧ Tiles a a' l' ∧ a'+1 ≤ x ∧ x+1 ≤ b' ∧ Tiles b' b r' ∧
      l = l'++(a',x)::(x,b')::r' := by
  induction h with
  | nil => simp
  | @cons a c b l hab ht ih =>
    by_cases hc : c ∈ S
    · right
      cases ht with
      | nil => exact absurd hc hb
      | @cons _ d _ r hcd ht => exact ⟨[],a,c,d,r,hc,.nil _,hab,hcd,ht,rfl⟩
    · rcases ih hc hb with h|⟨l',a',x,b',r',h1,h2,h3,h4,h5,rfl⟩
      · left
        intro e he
        rcases List.mem_cons.mp he with rfl|he
        · exact ⟨ha,hc⟩
        · exact h e he
      · exact Or.inr ⟨(a,c)::l',a',x,b',r',h1,.cons hab h2,h3,h4,h5,rfl⟩

/-- Twice the area below the interpolant. -/
def twiceArea (y : ℝ → ℝ) (e : Bin) : ℝ := (e.2-e.1)*(y e.1+y e.2)

theorem flat_energy (h : Tiles a b l) (hy : ∀ e ∈ l, |y e.1| ≤ 3 ∧ |y e.2| ≤ 3) : total (Local.energy y) l ≤ 36*(b-a) := by
  refine tiles_sum h fun e he => ?_
  have h1 := (tiles_mem h e he).2.1
  obtain ⟨h2,h3⟩ := hy e he
  have h2 := abs_le.mp h2
  have h3 := abs_le.mp h3
  unfold Local.energy
  rw [div_le_iff₀ (by linarith)]
  have : (y e.2-y e.1)^2 ≤ 36 := by nlinarith
  nlinarith

theorem area_le (h : Tiles a b l) (hy : ∀ e ∈ l, y e.1 ≤ 3 ∧ y e.2 ≤ 3) : total (twiceArea y) l ≤ 6*(b-a) := by
  refine tiles_sum h fun e he => ?_
  have h1 := (tiles_mem h e he).2.1
  obtain ⟨h2,h3⟩ := hy e he
  unfold twiceArea; nlinarith

theorem area_ge (h : Tiles a b l) (hy : ∀ e ∈ l, -3 ≤ y e.1 ∧ -3 ≤ y e.2) : -(6*(b-a)) ≤ total (twiceArea y) l := by
  have h1 : total (fun e => -twiceArea y e) l ≤ 6*(b-a) := by
    refine tiles_sum h fun e he => ?_
    have h1 := (tiles_mem h e he).2.1
    obtain ⟨h2,h3⟩ := hy e he
    unfold twiceArea; nlinarith
  have : total (fun e => -twiceArea y e) l = -total (twiceArea y) l := by
    clear * -
    induction l with
    | nil => simp [total]
    | cons e l ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring
  linarith

theorem tiles_split {l r : List Bin} (h : Tiles a b (l++r)) : ∃ c, Tiles a c l ∧ Tiles c b r := by
  induction l generalizing a with
  | nil => exact ⟨a,.nil _,h⟩
  | cons e l ih =>
    cases h with | cons hab ht =>
    obtain ⟨c,h1,h2⟩ := ih ht
    exact ⟨c,.cons hab h1,h2⟩

variable (h : Spiky y s t z)
include h

/-- Away from both spikes the path is small. -/
theorem Spiky.off {x : ℝ} (h1 : s ≤ x) (h2 : x ≤ t) (h3 : x ≤ 71/4 ∨ 75/4 ≤ x) : |y x| ≤ 3 := by
  have h4 := h.close x h1 h2
  have e1 : spike 18 x = 0 := spike_off (le_abs.mpr (by rcases h3 with h3|h3; right; linarith; left; linarith))
  have e2 : spike (37/2) x = 0 := spike_off (le_abs.mpr (by rcases h3 with h3|h3; right; linarith; left; linarith))
  rwa [e1,e2,mul_zero,mul_zero,sub_zero,add_zero] at h4

/-- Away from the upward spike the path is at most 3. -/
theorem Spiky.below {x : ℝ} (h1 : s ≤ x) (h2 : x ≤ t) (h3 : x ∉ Ioo (71/4:ℝ) (73/4)) : y x ≤ 3 := by
  have h4 := (abs_le.mp (h.close x h1 h2)).2
  have h3' : x ≤ 71/4 ∨ 73/4 ≤ x := by
    by_contra h5; push Not at h5; exact h3 h5
  have e1 : spike 18 x = 0 := spike_off (le_abs.mpr (by rcases h3' with h3|h3; right; linarith; left; linarith))
  have := mul_nonneg h.hz.1 (spike_le (37/2) x).1
  rw [e1] at h4; linarith

/-- In the upward spike. -/
theorem Spiky.up {x : ℝ} (h3 : x ∈ Ioo (71/4:ℝ) (73/4)) : -3 ≤ y x ∧ y x ≤ 1003 := by
  have h4 := abs_le.mp (h.close x (by linarith [h.hs.2,h3.1]) (by linarith [h.ht.1,h3.2]))
  have e2 : spike (37/2) x = 0 := spike_off (le_abs.mpr (by right; linarith [h3.2]))
  have := spike_le 18 x
  rw [e2] at h4
  constructor <;> linarith

/-- The energy of a tiling with a cut in the spikes, of height at most K. -/
theorem Spiky.energy_at {l' r' : List Bin} {a' x b' : ℝ} (hl : Tiles s t (l'++(a',x)::(x,b')::r')) (hK : 0 ≤ K)
    (g1 : x ∈ Ioo (71/4:ℝ) (75/4)) (hx : |y x| ≤ K) :
    total (Local.energy y) (l'++(a',x)::(x,b')::r') ≤ 2*(K+3)^2+936 := by
  have hs := h.hs
  have ht := h.ht
  obtain ⟨c,g2,g⟩ := tiles_split hl
  obtain ⟨e,g3,g⟩ := tiles_cons g
  obtain ⟨_,g4,g5⟩ := tiles_cons g
  simp only at e g3 g4 g5
  subst e
  have o1 := g2.ordered
  have o2 := g5.ordered
  have i1 := g1.1
  have i2 := g1.2
  have k1 := flat_energy (y := y) g2 fun e he => by
    have h1 := tiles_mem g2 e he
    exact ⟨h.off (by linarith) (by linarith) (Or.inl (by linarith)),h.off (by linarith) (by linarith) (Or.inl (by linarith))⟩
  have k2 := flat_energy (y := y) g5 fun e he => by
    have h1 := tiles_mem g5 e he
    exact ⟨h.off (by linarith) (by linarith) (Or.inr (by linarith)),h.off (by linarith) (by linarith) (Or.inr (by linarith))⟩
  have ha := h.off (x := a') (by linarith) (by linarith) (Or.inl (by linarith))
  have hb := h.off (x := b') (by linarith) (by linarith) (Or.inr (by linarith))
  have bin {p q u v : ℝ} (h1 : |p| ≤ K) (h2 : |q| ≤ 3) (huv : u+1 ≤ v) : (p-q)^2/(v-u) ≤ (K+3)^2 := by
    have h3 : |p-q| ≤ K+3 := (abs_sub _ _).trans (add_le_add h1 h2)
    have h4 : (p-q)^2 ≤ (K+3)^2 := sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2
    exact (div_le_self (sq_nonneg _) (by linarith)).trans h4
  have b1 := bin hx ha g3
  have b2 := bin hx hb g4
  rw [← neg_sq,neg_sub] at b2
  rw [total_append]
  simp only [total,List.map_cons,List.sum_cons,Local.energy] at k1 k2 ⊢
  linarith

/-- The energy when every cut in the spikes has height at most K. -/
theorem Spiky.energy_upper (hl : Tiles s t l) (hK : 0 ≤ K)
    (hc : ∀ e ∈ l, (e.1 ∈ Ioo (71/4:ℝ) (75/4) → |y e.1| ≤ K)) : total (Local.energy y) l ≤ 2*(K+3)^2+936 := by
  have hs := h.hs
  have ht := h.ht
  rcases tiles_cut hl (Ioo (71/4:ℝ) (75/4)) (fun h' => by linarith [h'.1]) (fun h' => by linarith [h'.2]) with
    g|⟨l',a',x,b',r',g1,_,_,_,_,rfl⟩
  · have := flat_energy (y := y) hl fun e he => by
      have h1 := tiles_mem hl e he
      obtain ⟨g1,g2⟩ := g e he
      have o {x : ℝ} (hx : x ∉ Ioo (71/4:ℝ) (75/4)) : x ≤ 71/4 ∨ 75/4 ≤ x := by
        by_contra h5; push Not at h5; exact hx h5
      exact ⟨h.off (by linarith) (by linarith) (o g1),h.off (by linarith) (by linarith) (o g2)⟩
    nlinarith [sq_nonneg (K+3)]
  · exact h.energy_at hl hK g1 (hc (x,b') (by simp) g1)

/-- A cut at the point x of a spike collects its height. -/
theorem Spiky.energy_lower {x : ℝ} (h1 : 18 ≤ x) (h2 : x ≤ 37/2) (hK : 3 ≤ K) (hx : K ≤ |y x|) :
    ∃ l, Tiles s t l ∧ l.length = 4 ∧ 2*(K-3)^2 ≤ total (Local.energy y) l ∧ (x-1,x) ∈ l ∧
      l = [(s,x-1)]++(x-1,x)::(x,x+1)::[(x+1,t)] := by
  have hs := h.hs
  have ht := h.ht
  have ha := h.off (x := x-1) (by linarith) (by linarith) (Or.inl (by linarith))
  have hb := h.off (x := x+1) (by linarith) (by linarith) (Or.inr (by linarith))
  refine ⟨[(s,x-1)]++(x-1,x)::(x,x+1)::[(x+1,t)],
    .cons (by linarith) (.cons (by linarith) (.cons le_rfl (.cons (by linarith) (.nil _)))),rfl,?_,by simp,rfl⟩
  have bin {q : ℝ} (hq : |q| ≤ 3) : (K-3)^2 ≤ (y x-q)^2 := by
    have : K-3 ≤ |y x-q| := by have := abs_sub_abs_le_abs_sub (y x) q; linarith
    rw [← sq_abs (y x-q)]
    exact pow_le_pow_left₀ (by linarith) this 2
  have b1 := bin ha
  have b2 := bin hb
  simp only [List.cons_append,List.nil_append,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Local.energy]
  rw [show x-(x-1) = 1 by ring,show x+1-x = 1 by ring,div_one,div_one,← neg_sq (y (x+1)-y x),neg_sub]
  have e1 : 0 ≤ (y (x-1)-y s)^2/(x-1-s) := div_nonneg (sq_nonneg _) (by linarith)
  have e2 : 0 ≤ (y t-y (x+1))^2/(t-(x+1)) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

omit h

/-- The slope changes the energy through the area below the interpolant. -/
theorem energy_slope (hl : Tiles s t l) (y : ℝ → ℝ) (κ : ℝ) :
    total (Local.energy fun x => y x+κ*x^2) l = total (Local.energy y) l+2*κ*(2*(t*y t-s*y s)-total (twiceArea y) l)+
      κ^2*total (fun e => (e.2-e.1)*(e.1+e.2)^2) l := by
  induction hl with
  | nil => simp [total]
  | @cons a c b l hab _ ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    have : c-a ≠ 0 := by linarith
    simp only [Local.energy,twiceArea]
    field_simp
    ring

/-- The upward spike is a cut, at height 500 or more. -/
def UpCut (y : ℝ → ℝ) (l : List Bin) : Prop := ∃ l' a' x b' r', x ∈ Ioo (71/4:ℝ) (73/4) ∧ 500 ≤ y x ∧
  l = l'++(a',x)::(x,b')::r'

/-- No cut lies in the upward spike. -/
def NoUp (l : List Bin) : Prop := ∀ e ∈ l, e.1 ∉ Ioo (71/4:ℝ) (73/4) ∧ e.2 ∉ Ioo (71/4:ℝ) (73/4)

include h

theorem Spiky.area_up (hl : Tiles s t l) (hu : UpCut y l) : 838 ≤ total (twiceArea y) l := by
  have hs := h.hs
  have ht := h.ht
  obtain ⟨l',a',x,b',r',g1,gx,rfl⟩ := hu
  obtain ⟨c,g2,g⟩ := tiles_split hl
  obtain ⟨e,g3,g⟩ := tiles_cons g
  obtain ⟨_,g4,g5⟩ := tiles_cons g
  simp only at e g3 g4 g5
  subst e
  have o1 := g2.ordered
  have o2 := g5.ordered
  have i1 := g1.1
  have i2 := g1.2
  have low {w : ℝ} (h1 : s ≤ w) (h2 : w ≤ t) (h3 : w ≤ 71/4 ∨ 75/4 ≤ w) := (abs_le.mp (h.off h1 h2 h3)).1
  have k1 := area_ge (y := y) g2 fun e he => by
    have h1 := tiles_mem g2 e he
    exact ⟨low (by linarith) (by linarith) (Or.inl (by linarith)),low (by linarith) (by linarith) (Or.inl (by linarith))⟩
  have k2 := area_ge (y := y) g5 fun e he => by
    have h1 := tiles_mem g5 e he
    exact ⟨low (by linarith) (by linarith) (Or.inr (by linarith)),low (by linarith) (by linarith) (Or.inr (by linarith))⟩
  have ha := low (w := a') (by linarith) (by linarith) (Or.inl (by linarith))
  have hb := low (w := b') (by linarith) (by linarith) (Or.inr (by linarith))
  rw [total_append]
  simp only [total,List.map_cons,List.sum_cons,twiceArea] at k1 k2 ⊢
  nlinarith

theorem Spiky.area_no (hl : Tiles s t l) (hu : NoUp l) : total (twiceArea y) l ≤ 156 := by
  have := area_le (y := y) hl fun e he => by
    have h1 := tiles_mem hl e he
    exact ⟨h.below (by linarith) (by linarith) (hu e he).1,h.below (by linarith) (by linarith) (hu e he).2⟩
  linarith [h.hs.1,h.ht.2]

end OracleCount.BestWidth
