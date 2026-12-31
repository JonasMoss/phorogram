module
public import HistogramAIC.LikelihoodMesh
import Mathlib.Tactic

/-! Count restoration after joining histogram blocks.
See oracle/notes/likelihood-count.md, "Consistency of the random correction",
block comparison (32). -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Trade

variable {n j k : ℕ} {X : Sample n} {l r s d h H B : ℝ} {w : ℝ → ℝ → ℝ}

/-- If the mean width is above the split threshold, refine one bin.
The two empirical heights do at least as well as the old common height. -/
theorem refine_one
    (hsplit : ∀ {l r}, Edge X l r → h ≤ r-l → ∃ u, Edge X l u ∧ Edge X u r)
    (p : Path X w l r k s d) (hk : (k:ℝ)*h < r-l) :
    ∃ t a, Path X w l r (k+1) t a ∧ s ≤ t := by
  induction p with
  | nil => simp at hk
  | @cons l u r k s d e p ih =>
    by_cases he : h ≤ u-l
    · obtain ⟨z,h1,h2⟩ := hsplit e he
      refine ⟨_,_,Path.cons h1 (Path.cons h2 p),?_⟩
      have heq : val X l u = trial X l z (ht X l u) + trial X z u (ht X l u) :=
        add_trial h1.lt.le h2.lt.le _ _
      linarith [h1.opt e.pos,h2.opt e.pos]
    push_cast at hk
    obtain ⟨t,a,q,hs⟩ := ih (by linarith)
    exact ⟨_,_,Path.cons e q,add_le_add le_rfl hs⟩

/-- Charge by truncated relative width. Recompute it after every
merge to retain the same total bound, however many merges are made. -/
def widthCharge (H l r : ℝ) := min 1 (max 0 ((r-l)/H))

theorem width_budget (hH : 0 < H)
    (hmerge : ∀ {l u r}, Edge X l u → Edge X u r → r-l ≤ 2*H →
      val X l u + val X u r ≤ val X l r+B) :
    Budget X (widthCharge H) B := by
  refine ⟨fun _ _ => le_min zero_le_one (le_max_left _ _),
    fun _ _ => min_le_left _ _,?_⟩
  intro l u r e f hl hr
  have small (a b : ℝ) (ha : widthCharge H a b < 1) : b-a < H := by
    unfold widthCharge at ha
    have hlt := (min_lt_iff.mp ha).resolve_left (lt_irrefl _)
    exact (div_lt_one hH).mp (lt_of_le_of_lt (le_max_right _ _) hlt)
  exact hmerge e f (by linarith [small l u hl,small u r hr])

theorem Path.recharge (p : Path X w l r k s d) (hH : 0 < H) :
    ∃ a, Path X (widthCharge H) l r k s a ∧ a ≤ (r-l)/H := by
  induction p with
  | nil => exact ⟨0,.nil _,by simp⟩
  | @cons l u r k s d e _ ih =>
    obtain ⟨a,q,ha⟩ := ih
    refine ⟨_,.cons e q,?_⟩
    have hu : 0 ≤ (u-l)/H := div_nonneg (sub_nonneg.mpr e.lt.le) hH.le
    unfold widthCharge
    rw [max_eq_right hu,show (r-l)/H = (u-l)/H + (r-u)/H by ring]
    exact add_le_add (min_le_right _ _) ha

theorem shrink_to (hH : 0 < H) (hlong : 2/H ≤ (j:ℝ))
    (hmerge : ∀ {l u r}, Edge X l u → Edge X u r → r-l ≤ 2*H →
      val X l u + val X u r ≤ val X l r+B)
    (p : Path X w 0 1 k s d) (hk : j+1 ≤ k) :
    ∃ t a, Path X (widthCharge H) 0 1 (j+1) t a ∧
      s ≤ t + B*((k:ℝ)-((j+1:ℕ):ℝ)) := by
  induction k, hk using Nat.le_induction generalizing s d w with
  | base =>
    obtain ⟨a,q,_⟩ := p.recharge hH
    exact ⟨s,a,q,by simp⟩
  | succ k hk ih =>
    obtain ⟨a,q,ha⟩ := p.recharge hH
    have hka : 2*a+1 < ((k+1:ℕ):ℝ) := by
      have hk' : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast hk
      rw [sub_zero] at ha
      push_cast at hk' ⊢
      linarith [show 2/H = 2*(1/H) by ring]
    obtain ⟨z,b,r,hz,_⟩ := compress (width_budget hH hmerge) q hka
    obtain ⟨t,c,g,ht⟩ := ih r
    exact ⟨t,c,g,by push_cast at ht ⊢; linarith⟩

theorem grow_to (hh : 0 < h) (hshort : (j:ℝ)*h < 1)
    (hsplit : ∀ {l r}, Edge X l r → h ≤ r-l → ∃ u, Edge X l u ∧ Edge X u r)
    (p : Path X w 0 1 k s d) (hk : k ≤ j+1) :
    ∃ t a, Path X w 0 1 (j+1) t a ∧ s ≤ t := by
  have hgen (m : ℕ) (hm : k ≤ m) (hu : m ≤ j+1) :
      ∃ t a, Path X w 0 1 m t a ∧ s ≤ t := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨s,d,p,le_rfl⟩
    | succ m hm ih =>
      obtain ⟨t,a,q,ht⟩ := ih (by omega)
      have hm' : (m:ℝ) ≤ j := by exact_mod_cast (show m ≤ j by omega)
      obtain ⟨z,b,r,hz⟩ := refine_one hsplit q
        (by rw [sub_zero]; exact (mul_le_mul_of_nonneg_right hm' hh.le).trans_lt hshort)
      exact ⟨z,b,r,ht.trans hz⟩
  exact hgen _ hk le_rfl

/-- The count-k path may have an arbitrary auxiliary charge. The cost
of changing its count is at most B per deleted bin, zero per added bin. -/
theorem restore [NeZero n] (hx : ∀ i, X i ∈ Ioc (0:ℝ) 1)
    (hh : 0 < h) (hshort : (j:ℝ)*h < 1) (hH : 0 < H)
    (hlong : 2/H ≤ (j:ℝ)) (hb : 0 ≤ B)
    (hsplit : ∀ {l r}, Edge X l r → h ≤ r-l → ∃ u, Edge X l u ∧ Edge X u r)
    (hmerge : ∀ {l u r}, Edge X l u → Edge X u r → r-l ≤ 2*H →
      val X l u + val X u r ≤ val X l r+B)
    (p : Path X w 0 1 k s d) :
    s ≤ loglik (mle n j X) X - n + B*|(k:ℝ)-((j+1:ℕ):ℝ)| := by
  rcases le_total k (j+1) with hk|hk
  · obtain ⟨t,a,q,ht⟩ := grow_to hh hshort hsplit p hk
    obtain ⟨c,hc,he⟩ := realise hx q
    linarith [(exact_mle hc).2, mul_nonneg hb (abs_nonneg ((k:ℝ)-((j+1:ℕ):ℝ)))]
  obtain ⟨t,a,q,ht⟩ := shrink_to hH hlong hmerge p hk
  obtain ⟨c,hc,he⟩ := realise hx q
  linarith [(exact_mle hc).2, mul_le_mul_of_nonneg_left
    (le_abs_self ((k:ℝ)-((j+1:ℕ):ℝ))) hb]

/-- A central observation supplies an admissible cut. A second observation
in the last quarter guarantees that the right bin is occupied. -/
theorem split_dense (hh : 0 < h) (hw : 1/(n:ℝ) ≤ h/4)
    (hdense : ∀ a : ℝ, 0 ≤ a → a+h/4 ≤ 1 → ∃ i, X i ∈ Ioc a (a+h/4))
    (e : Edge X l r) (he : h ≤ r-l) :
    ∃ u, Edge X l u ∧ Edge X u r := by
  obtain ⟨i,h₁,h₂⟩ := hdense (l+h/4) (by linarith [e.lo]) (by linarith [e.hi])
  obtain ⟨m,h₃,h₄⟩ := hdense (r-h/4) (by linarith [e.lo]) (by linarith [e.hi])
  refine ⟨X i,⟨e.lo,by linarith [e.hi],e.start,.inr ⟨i,rfl⟩,by linarith,
    i,by linarith,le_rfl⟩,⟨by linarith [e.lo],e.hi,.inr ⟨i,rfl⟩,e.stop,
    by linarith,m,by linarith,by linarith⟩⟩

/-- An absolute bound on the centred reward of each short bin suffices
for the merge hypothesis. The additive baseline cancels exactly. -/
theorem merge_centered {Z : ℝ → ℝ} {C : ℝ}
    (hcent : ∀ {a b}, Edge X a b → b-a ≤ 2*H → |val X a b - (Z b-Z a)| ≤ C)
    {u : ℝ} (e : Edge X l u) (f : Edge X u r) (hlen : r-l ≤ 2*H) :
    val X l u + val X u r ≤ val X l r + 3*C := by
  linarith [(abs_le.mp (hcent e (by linarith [f.lt]))).2,
    (abs_le.mp (hcent f (by linarith [e.lt]))).2,
    (abs_le.mp (hcent (e.join f) hlen)).1]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Trade
