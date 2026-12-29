module
public import HistogramAIC.LikelihoodCellAgreement
import Mathlib.Tactic

/-! Inversion after recomputing the short rule from the moved sample.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule

variable {n m : ℕ} {X : Sample n} {g : Rule} {L R l r : ℝ} {f : ℝ → ℝ}

theorem cuts_map (X : Sample n) (hm : StrictMono f) (hl : f l = l) (hr : f r = r) :
    cuts (f ∘ X) l r = (cuts X l r).image f := by
  have mem (x : ℝ) : f x ∈ Icc l r ↔ x ∈ Icc l r := by
    simpa only [hl,hr] using
      (show f x ∈ Icc (f l) (f r) ↔ x ∈ Icc l r by simp only [mem_Icc,hm.le_iff_le])
  simp only [cuts,Finset.image_insert,hl,hr]
  congr 2
  ext y
  simp only [Finset.mem_filter,Finset.mem_image,Function.comp_apply]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,h⟩
    exact ⟨_,⟨⟨_,hi,rfl⟩,(mem _).mp h⟩,rfl⟩
  rintro ⟨x,⟨⟨i,hi,rfl⟩,h⟩,rfl⟩
  exact ⟨⟨_,hi,rfl⟩,(mem _).mpr h⟩

theorem place_map (hm : StrictMono f) (hl : f l = l) (hr : f r = r)
    (Y : Sample n) {x : ℝ} (hx : x ∈ cuts X l r) :
    place (f ∘ X) Y (f x) = place X Y x := by
  classical
  let eval (p : Fin n → Prop) (a : ℝ) := if h : ∃ i, p i then Y h.choose else a
  change eval (fun i => f (X i) = f x) (f x) = eval (fun i => X i = x) x
  rw [show (fun i => f (X i) = f x) = (fun i => X i = x) from
    funext fun _ => propext hm.injective.eq_iff]
  unfold eval
  split
  · rfl
  next h =>
    simp only [cuts,Finset.mem_insert,Finset.mem_filter,Finset.mem_image] at hx
    rcases hx with rfl|rfl|⟨⟨i,_,hi⟩,_⟩
    · exact hl
    · exact hr
    exact (h ⟨i,hi⟩).elim

theorem guard_map (g : Rule) (X Y : Sample n) (hm : StrictMono f)
    (hl : f l = l) (hr : f r = r) (ha : f L = L) (hb : f R = R) :
    g.guardAt (f ∘ X) L R l r Y = g.guardAt X L R l r Y := by
  unfold guardAt
  rw [cuts_map X hm hl hr,Finset.prod_image hm.injective.injOn]
  apply Finset.prod_congr rfl
  intro x hx
  rw [Finset.prod_image hm.injective.injOn]
  apply Finset.prod_congr rfl
  intro y hy
  have a : L < f x ↔ L < x := by simpa only [ha] using hm.lt_iff_lt (a:=L) (b:=x)
  have b : f y < R ↔ y < R := by simpa only [hb] using hm.lt_iff_lt (a:=y) (b:=R)
  simp only [place_map hm hl hr Y hx,place_map hm hl hr Y hy,a,b,hm.lt_iff_lt]

variable [NeZero n] {A B : Fin m → ℝ}

theorem transport_map (g : Rule) (X : Sample n) (h : Layout A B l r)
    (hm : StrictMono f) (hs : Stable X l r f) (hl : f l = l) (hr : f r = r)
    (ends : ∀ i, f (A i) = A i ∧ f (B i) = B i) :
    g.transport (f ∘ X) A B l r = g.transport X A B l r := by
  have he : g.total (f ∘ X) A B l r = g.total X A B l r := by
    funext s
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨a,b⟩ := h.inside i
    obtain ⟨ha,hb⟩ := ends i
    apply congrArg₂ (· * ·) (g.guard_map X _ hm hl hr ha hb)
    apply Finset.sum_congr rfl
    intro u _
    have hc := count_eq hm X (A i) (B i)
    rw [ha,hb] at hc
    have eq := g.eligible_map hm hs a b ha hb u
    split
    next hu => rw [ite_eq_left ⟨hc.symm.trans_le hu.1,eq.mp hu.2⟩,pulse_map hm hs a b ha hb]
    next hu => rw [ite_eq_right fun k => hu ⟨hc.trans_le k.1,eq.mpr k.2⟩]
  unfold transport
  congr 1
  rw [he]


theorem restart (g : Rule) (X : Sample n) (h : Layout A B l r) (t : ℝ) :
    g.transport (g.path X A B l r t ∘ X) A B l r = g.transport X A B l r := by
  obtain ⟨hl,hr,he⟩ := Layout.ends g X A B l r h t
  exact g.transport_map X h ((g.transport X A B l r).mono X t)
    (g.motion_stable X A B l r h t) hl hr he

theorem path_add (g : Rule) (X : Sample n) (h : Layout A B l r) (x s t : ℝ) :
    let φ := g.path X A B l r
    g.path (φ s ∘ X) A B l r t (φ s x) = φ (s+t) x := by
  dsimp only [path]
  rw [g.restart X h s]
  exact (g.transport X A B l r).add X x s t

open PoissonGrid
variable {j : ℕ} {i : Fin (j+1)}

def move (g : Rule) (n : ℕ) [NeZero n] (A B : Fin m → ℝ) (i : Fin (j+1))
    (t : ℝ) (w : Batch) :=
  (g.transport (decode n (record i w)) A B (start i) (stop i)).shift i t w

theorem stops (g : Rule) (X : Sample n) (h : Layout A B (start i) (stop i)) :
    (g.transport X A B (start i) (stop i)).Stops i := by
  have hr : stop i ≤ 1 := by
    unfold stop
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast i.isLt
  have hd := g.pos
  have hw : 0 < 1/(n:ℝ)+g.δ := by positivity
  intro Y
  refine ⟨?_,?_,?_⟩ <;> apply stopped <;> intro k <;> right <;>
    rintro ⟨ha,hb⟩ <;> linarith [(h.inside k).1,(h.inside k).2]

theorem move_inverse (g : Rule) (n : ℕ) [NeZero n] (h : Layout A B (start i) (stop i))
    (t : ℝ) (w : Batch) :
    g.move n A B i (-t) (g.move n A B i t w) = w := by
  let X := decode n (record i w)
  let D := g.transport X A B (start i) (stop i)
  have hs : D.Stops i := g.stops X h
  have hd : decode n (record i (D.shift i t w)) = g.path X A B (start i) (stop i) t ∘ X :=
    (D.decode_shift hs w t).trans (D.sample_eq X t).symm
  change (g.transport (decode n (record i (D.shift i t w))) A B (start i) (stop i)).shift
    i (-t) (D.shift i t w) = w
  rw [hd,g.restart X h t]
  exact D.shift_inverse hs w t

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule
