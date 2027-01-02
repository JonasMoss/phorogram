module
public import HistogramAIC.LikelihoodLocalScore
import Mathlib.Tactic

/-! First variation for a fixed observation-cut path.
See oracle/notes/likelihood-count.md, "Consistency of the random correction", (33). -/
open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation

variable {n k K : ℕ} {X : Sample n} {l r t s : ℝ}

/-- A time-indexed map on the original coordinates. -/
abbrev Map := ℝ → ℝ → ℝ

def raw (n k : ℕ) (w : ℝ) := k*(log ((k:ℝ)/n)-log w) - k

theorem raw_eq (e : Bin X l r) :
    Trade.val X l r = raw n (binCount X l r) (r-l) := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hk : 0 < (binCount X l r:ℝ) := by exact_mod_cast (show 0 < binCount X l r from e.count)
  have hw := sub_pos.mpr e.lt
  unfold Trade.val Trade.trial Trade.ht raw
  rw [log_div (div_pos hk hn).ne' hw.ne']
  congr 1
  field_simp

def reward (X : Sample n) (φ : Map) (l r t : ℝ) :=
  raw n (binCount X l r) (φ t r-φ t l) +
    n*(cdf (φ t r)-cdf (φ t l)) -
    ∑ i, if X i ∈ Ioc l r then log (density (φ t (X i))) else 0

def slope (X : Sample n) (φ v : Map) (l r t : ℝ) :=
  -(binCount X l r:ℝ)*((v t r-v t l)/(φ t r-φ t l)) +
    n*(density (φ t r)*v t r-density (φ t l)*v t l) -
    ∑ i, if X i ∈ Ioc l r then v t (X i)/density (φ t (X i)) else 0

theorem cdf_deriv {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d t) :
    HasDerivAt (fun u => cdf (f u)) (density (f t)*d) t := by
  unfold cdf density
  convert ((hf.fun_add (hf.pow 2)).div_const 2) using 1
  norm_num; ring

theorem reward_deriv {φ v : Map} (e : Bin X l r) (hm : StrictMono (φ t))
    (hl : 0 ≤ φ t l) (hd : ∀ x ∈ Icc l r, HasDerivAt (fun u => φ u x) (v t x) t) :
    HasDerivAt (reward X φ l r) (slope X φ v l r t) t := by
  have ha := hd l ⟨le_rfl,e.lt.le⟩
  have hb := hd r ⟨e.lt.le,le_rfl⟩
  have hw := sub_pos.mpr (hm e.lt)
  have hs : HasDerivAt (fun u => ∑ i, if X i ∈ Ioc l r then
      log (density (φ u (X i))) else 0)
      (∑ i, if X i ∈ Ioc l r then v t (X i)/density (φ t (X i)) else 0) t := by
    apply HasDerivAt.fun_sum
    intro i _
    by_cases hi : X i ∈ Ioc l r
    · simp only [ite_eq_left hi]
      exact ((hd _ (Ioc_subset_Icc_self hi)).const_add (1/2:ℝ)).log
        (by dsimp; linarith [hm hi.1])
    simp only [ite_eq_right hi]
    exact hasDerivAt_const _ _
  have h := (((((hb.fun_sub ha).log hw.ne').const_sub (log ((binCount X l r:ℝ)/n))).const_mul
    (binCount X l r:ℝ)).sub_const (binCount X l r:ℝ))
  unfold reward raw slope
  convert (h.fun_add (((cdf_deriv hb).fun_sub (cdf_deriv ha)).const_mul (n:ℝ))).fun_sub hs using 1
  ring

theorem count_eq {f : ℝ → ℝ} (hm : StrictMono f) (X : Sample n) (l r : ℝ) :
    binCount (f ∘ X) (f l) (f r) = binCount X l r := by
  simp only [binCount,Function.comp_apply,mem_Ioc,hm.lt_iff_lt,hm.le_iff_le]

theorem reward_eq {φ : Map} (e : Bin X l r) (hm : StrictMono (φ t))
    (hl : 0 ≤ φ t l) (hr : φ t r ≤ 1) (hw : 1/(n:ℝ) ≤ φ t r-φ t l) :
    reward X φ l r t = gain (φ t ∘ X) (φ t l) (φ t r) := by
  have b : Bin (φ t ∘ X) (φ t l) (φ t r) := by
    obtain ⟨i,h⟩ := e.occ
    exact ⟨hw,i,hm h.1,hm.monotone h.2⟩
  have he : (∑ i, if X i ∈ Ioc l r then log (density (φ t (X i))) else 0) =
      (∑ i, if φ t (X i) ≤ φ t r then log (density (φ t (X i))) else 0) -
      (∑ i, if φ t (X i) ≤ φ t l then log (density (φ t (X i))) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mem_Ioc,hm.le_iff_le]
    have := e.lt
    split_ifs <;> grind
  rw [gain,ite_eq_left ⟨hl,hr⟩,raw_eq b,count_eq hm,reward,he]
  simp only [offset,Function.comp_apply,cdf]
  ring

/-- Store the original path once, so both perturbations use exactly its cuts. -/
inductive Chain (X : Sample n) (K : ℕ) :
    ℝ → ℝ → ℕ → ℝ → List (ℝ × ℝ) → Prop
  | single {l r : ℝ} (e : Bin X l r) (c : cap X K l r) :
      Chain X K l r 1 (gain X l r) [(l,r)]
  | cons {l u r : ℝ} {k : ℕ} {s : ℝ} {a : List (ℝ × ℝ)} (e : Bin X l u) (c : cap X K l u) (cut : Rate.obs X u)
      (tail : Chain X K u r k s a) :
      Chain X K l r (k+1) (gain X l u+s) ((l,u)::a)

theorem chain_of_seg (p : Seg X (cap X K) (gain X) l r k s) :
    ∃ a, Chain X K l r k s a := by
  induction p with
  | single e c => exact ⟨_,.single e c⟩
  | cons e c cut _ ih =>
    obtain ⟨a,h⟩ := ih
    exact ⟨_,.cons e c cut h⟩

def sumOn (a : List (ℝ × ℝ)) (F : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :=
  (a.map fun b => F b.1 b.2 t).sum

variable {a : List (ℝ × ℝ)} {φ v : Map}

theorem Chain.lt (p : Chain X K l r k s a) : l < r := by
  induction p with
  | single e _ => exact e.lt
  | cons e _ _ _ ih => exact e.lt.trans ih

theorem Chain.deriv (p : Chain X K l r k s a) (hm : StrictMono (φ t))
    (hl : 0 ≤ φ t l) (hd : ∀ x ∈ Icc l r, HasDerivAt (fun u => φ u x) (v t x) t) :
    HasDerivAt (fun u => sumOn a (reward X φ) u) (sumOn a (slope X φ v) t) t := by
  induction p with
  | single e _ =>
    simpa [sumOn] using reward_deriv e hm hl hd
  | @cons l u r k s a e c cut tail ih =>
    have h := reward_deriv (v:=v) e hm hl
      (fun x hx => hd x ⟨hx.1,hx.2.trans tail.lt.le⟩)
    have g := ih (hl.trans (hm e.lt).le) (fun x hx => hd x ⟨e.lt.le.trans hx.1,hx.2⟩)
    simpa [sumOn] using h.fun_add g

theorem Chain.zero (p : Chain X K l r k s a) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hz : ∀ x, φ 0 x = x) : sumOn a (reward X φ) 0 = s := by
  have base {b c : ℝ} (e : Bin X b c) (hb : 0 ≤ b) (hc : c ≤ 1) :
      reward X φ b c 0 = gain X b c := by
    have he : φ 0 = id := funext hz
    rw [reward_eq e (by rw [he]; exact strictMono_id) (by rwa [hz]) (by rwa [hz])
      (by rw [hz,hz]; exact e.width),he]
    rfl
  induction p with
  | single e _ => simpa [sumOn] using base e hl hr
  | cons e _ _ tail ih =>
    simp only [sumOn,List.map_cons,List.sum_cons] at *
    rw [base e hl (tail.lt.le.trans hr),ih (hl.trans e.lt.le) hr]

theorem Chain.transport (p : Chain X K l r k s a) (hm : StrictMono (φ t))
    (hl : 0 ≤ φ t l) (hr : φ t r ≤ 1)
    (hw : ∀ b ∈ a, 1/(n:ℝ) ≤ φ t b.2-φ t b.1) :
    Seg (φ t ∘ X) (cap (φ t ∘ X) K) (gain (φ t ∘ X)) (φ t l) (φ t r) k
      (sumOn a (reward X φ) t) := by
  have bin {b c : ℝ} (e : Bin X b c) (h : 1/(n:ℝ) ≤ φ t c-φ t b) :
      Bin (φ t ∘ X) (φ t b) (φ t c) := by
    obtain ⟨i,hi⟩ := e.occ
    exact ⟨h,i,hm hi.1,hm.monotone hi.2⟩
  induction p with
  | single e c =>
    have h := hw _ (List.mem_cons_self ..)
    simp only [sumOn,List.map_singleton,List.sum_singleton,reward_eq e hm hl hr h]
    exact .single (bin e h) (by unfold cap; rw [count_eq hm]; exact c)
  | cons e c cut tail ih =>
    have h := hw _ (List.mem_cons_self ..)
    have ht := (hm tail.lt).le.trans hr
    rw [sumOn,List.map_cons,List.sum_cons,reward_eq e hm hl ht h]
    obtain ⟨i,rfl⟩ := cut
    exact .cons (bin e h) (by unfold cap; rw [count_eq hm]; exact c) ⟨i,rfl⟩
      (ih (hl.trans (hm e.lt).le) hr (fun b hb => hw b (List.mem_cons_of_mem _ hb)))

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
