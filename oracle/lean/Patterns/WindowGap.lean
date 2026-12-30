module
public import Patterns.WindowCost
import Mathlib.Tactic

/-! # The price of a missing mark

See oracle/notes/split-patterns.md, section 7.2. Charge each target
cube at the midpoint of its cell. If an interval with marked ends
straddles a missing mark, every cell charged to it is shorter by at
least the minimum width. The surplus pays a jump at the missing mark.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open Real Set

variable {ι κ : Type*} {S : ι → Pattern} {T : κ → Pattern}
    {u : PTree T} {x y p m : ℝ}

/-- Twelve times the bias on the unit scale. -/
def cube (x y : ℝ) : ℝ := (y-x)^3

theorem cube_pos (x y : ℝ) (h : x < y) : 0 ≤ cube x y :=
  pow_nonneg (sub_pos.mpr h).le _

private theorem fold_sub (t : PTree T) (l r : ℝ) (f g : ℝ → ℝ → ℝ) :
    t.fold (fun a b => f a b - g a b) l r = t.fold f l r - t.fold g l r := by
  induction t generalizing l r with
  | leaf => rfl
  | node i c ih => simp only [PTree.fold,ih,Finset.sum_sub_distrib]

theorem total (u : PTree T) :
    u.fold cube 0 1 ≤ account u cube 1 - account u cube 0 := by
  unfold account
  rw [← fold_sub]
  apply u.fold_order
  intro e he
  obtain ⟨a,b,c⟩ := u.inside zero_lt_one he
  have h₁ : (e.1+e.2)/2 ≤ 1 := by linarith
  have h₂ : ¬ (e.1+e.2)/2 ≤ 0 := by linarith
  simp [paid,h₁,h₂]

def cap (x y z : ℝ) := min y (max x z)

theorem paid_bound (u : PTree T) {b : ℝ} (hx : x ∈ u.marks 0 1)
    (hy : y ∈ u.marks 0 1) (hxy : x ≤ y)
    (short : ∀ e ∈ u.bins 0 1, x ≤ e.1 → e.2 ≤ y → e.2-e.1 ≤ b) :
    account u cube y - account u cube x ≤ b^2 * (y-x) := by
  have a := (u.marks_in hx).1
  have z := (u.marks_in hy).2
  let F := fun t => b^2 * cap x y t
  have h₀ : F 1 - F 0 = b^2 * (y-x) := by
    simp only [F,cap,max_eq_left a,max_eq_right (hxy.trans z),min_eq_left z,
      min_eq_right hxy,mul_sub]
  rw [← h₀]
  unfold account
  rw [← fold_sub]
  apply u.charge_le F
  intro e he
  obtain ⟨_,h,_⟩ := u.inside zero_lt_one he
  have hn : 0 ≤ F e.2 - F e.1 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (min_le_min le_rfl (max_le_max le_rfl h.le)) (sq_nonneg _))
  by_cases h₁ : (e.1+e.2)/2 ≤ x
  · simpa [paid,h₁,h₁.trans hxy] using hn
  by_cases h₂ : (e.1+e.2)/2 ≤ y
  · have h₃ := (u.gap zero_lt_one he hx).resolve_right (by linarith)
    have h₄ := (u.gap zero_lt_one he hy).resolve_left (by linarith)
    have hs := short e he h₃ h₄
    simp only [paid,h₁,h₂,ite_true,ite_false,sub_zero,F,cap,max_eq_right h₃,
      max_eq_right (h₃.trans h.le),min_eq_right h₄,min_eq_right (h.le.trans h₄)]
    rw [cube,pow_succ,← mul_sub]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_pos.mpr h).le hs _) (sub_pos.mpr h).le
  · simpa [paid,h₁,h₂] using hn

/-- The extra credit is paid precisely once, on crossing p. -/
def credit (u : PTree T) (m p x : ℝ) :=
  account u cube x + if p < x then m^3 else 0

theorem credit_mono (u : PTree T) (hm : 0 < m) (p : ℝ) :
    Monotone (credit u m p) := by
  intro x y h
  exact add_le_add (account_mono u cube_pos h)
    (by split_ifs <;> first | exact le_rfl | positivity | linarith)

theorem credit_le (hm : 0 < m) (hw : ∀ e ∈ u.bins 0 1, m ≤ e.2-e.1)
    (hp : p ∈ u.marks 0 1) (hx : x ∈ u.marks 0 1) (hy : y ∈ u.marks 0 1)
    (hxy : x < y) (hne : x ≠ p) :
    credit u m p y - credit u m p x ≤ (y-x)^3 := by
  have hg := paid_bound u hx hy hxy.le
    (b := y-x) (fun e _ hl hr => sub_le_sub hr hl)
  rw [← pow_succ] at hg
  by_cases hy' : p < y
  · by_cases hx' : p < x
    · simpa [credit,hy',hx'] using hg
    have hxp := lt_of_le_of_ne (le_of_not_gt hx') hne
    have a := u.separated hw hx hp hxp
    have b := u.separated hw hp hy hy'
    have small : ∀ e ∈ u.bins 0 1, x ≤ e.1 → e.2 ≤ y → e.2-e.1 ≤ y-x-m := by
      intro e he hl hr
      rcases u.gap zero_lt_one he hp with h|h <;> linarith
    have hs := paid_bound u hx hy hxy.le small
    have hpos : 0 ≤ (y-x-m)*m*(2*(y-x)+m) :=
      mul_nonneg (mul_nonneg (by linarith) hm.le) (by linarith)
    simp only [credit,hy',hx',ite_true,ite_false,add_zero]
    linarith only [hs,hpos]
  · simpa [credit,hy',show ¬ p < x by linarith] using hg

variable {l r a c : ℝ} {t : PTree S}

theorem lower_charge (t : PTree S) (F : ℝ → ℝ) (d : ℝ → ℝ → ℝ)
    (h : ∀ e ∈ t.bins l r, F e.2 - F e.1 ≤ d e.1 e.2) :
    F r - F l ≤ t.fold d l r := by
  induction t generalizing l r with
  | leaf => exact h (l,r) (by simp [PTree.bins])
  | node i c ih =>
    rw [PTree.fold,← (S i).telescope F l r]
    exact Finset.sum_le_sum fun j _ => ih j fun e he => h e (PTree.mem_node j he)

/-- Charge only the length inside the window. -/
def localCube (x y : ℝ) := (cap 0 1 y - cap 0 1 x)^3

theorem clipped {z : ℝ} (hz : z ∈ t.marks l r) :
    cap 0 1 z ∈ clipMarks (t.marks l r) := by
  rcases le_or_gt z 0 with h|h
  · exact Or.inl (by simp [cap,max_eq_left h])
  rcases le_or_gt 1 z with h'|h'
  · exact Or.inr (Or.inl (by simp [cap,max_eq_right h.le,min_eq_left h']))
  rw [show cap 0 1 z = z by simp [cap,max_eq_right h.le,min_eq_right h'.le]]
  exact Or.inr (Or.inr ⟨⟨h.le,h'.le⟩,hz⟩)

/-- Map each clipped endpoint to a nearby target mark. Equal images
cost nothing. Between distinct images the relative error is bounded. -/
theorem projected (hm : 0 < m) (hw : ∀ e ∈ u.bins 0 1, m ≤ e.2-e.1)
    (hc : 0 < c) (hc' : c < 1) (ha : 0 < a) (ha' : a < m) (hs : 2*a ≤ (1-c)*m)
    (hl : l ≤ 0) (hr : 1 ≤ r) (hp : p ∈ u.marks 0 1)
    (miss : ∀ z ∈ clipMarks (t.marks l r), a ≤ |z-p|)
    (close : ∀ z ∈ clipMarks (t.marks l r), ∃ x ∈ u.marks 0 1, |x-z| < a) :
    c^3 * (u.fold cube 0 1 + m^3) ≤ t.fold localCube l r := by
  choose! f hf hf' using close
  have h₀ : (0:ℝ) ∈ clipMarks (t.marks l r) := Or.inl rfl
  have h₁ : (1:ℝ) ∈ clipMarks (t.marks l r) := Or.inr (Or.inl rfl)
  have hp₀ : 0 < p := by
    have h := miss 0 h₀
    rw [zero_sub,abs_neg,abs_of_nonneg (u.marks_in hp).1] at h
    exact ha.trans_le h
  have hp₁ : p < 1 := by
    have h := miss 1 h₁
    rw [abs_of_nonneg (sub_nonneg.mpr (u.marks_in hp).2)] at h
    linarith
  have hzero : f 0 = 0 := by
    by_contra h
    have hj := lt_of_le_of_ne (u.marks_in (hf 0 h₀)).1 (Ne.symm h)
    exact (u.separated hw (Or.inl rfl) (hf 0 h₀) hj).not_gt
      ((abs_lt.mp (hf' 0 h₀)).2.trans ha')
  have hone : f 1 = 1 := by
    by_contra h
    have hj := lt_of_le_of_ne (u.marks_in (hf 1 h₁)).2 h
    have hs' := u.separated hw (hf 1 h₁) (Or.inr (Or.inl rfl)) hj
    linarith [(abs_lt.mp (hf' 1 h₁)).1]
  let F := fun z => c^3 * credit u m p (f (cap 0 1 z))
  calc
    _ ≤ F r - F l := by
      have cr : cap 0 1 r = 1 := by
        simp [cap,max_eq_right (zero_le_one.trans hr),min_eq_left hr]
      have cl : cap 0 1 l = 0 := by simp [cap,max_eq_left hl]
      simp only [F,cr,cl,hzero,hone,credit,hp₁,hp₀.not_gt,ite_true,ite_false,add_zero]
      linarith only [mul_le_mul_of_nonneg_left (total u) (by positivity : 0 ≤ c^3)]
    _ ≤ _ := by
      apply lower_charge
      intro b hb
      let z := cap 0 1 b.1
      let w := cap 0 1 b.2
      have hz : z ∈ clipMarks (t.marks l r) := clipped (Or.inr (Or.inr ⟨b,hb,Or.inl rfl⟩))
      have hw' : w ∈ clipMarks (t.marks l r) := clipped (Or.inr (Or.inr ⟨b,hb,Or.inr rfl⟩))
      have hzw : z ≤ w := min_le_min le_rfl
        (max_le_max le_rfl (t.inside (by linarith) hb).2.1.le)
      change c^3 * credit u m p (f w) - c^3 * credit u m p (f z) ≤ (w-z)^3
      rw [← mul_sub]
      rcases le_or_gt (f w) (f z) with h|h
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr (credit_mono u hm p h))).trans (pow_nonneg (sub_nonneg.mpr hzw) _)
      have hne : f z ≠ p := by
        intro e
        have hh := hf' z hz
        rw [e,abs_sub_comm] at hh
        exact (miss z hz).not_gt hh
      have sep := u.separated hw (hf z hz) (hf w hw') h
      have hshort : c * (f w - f z) ≤ w-z := by
        linarith [(abs_lt.mp (hf' z hz)).1, (abs_lt.mp (hf' w hw')).2,
          mul_le_mul_of_nonneg_left sep (sub_nonneg.mpr hc'.le)]
      refine (mul_le_mul_of_nonneg_left (credit_le hm hw hp (hf z hz) (hf w hw') h hne)
        (by positivity : 0 ≤ c^3)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hc.le (sub_pos.mpr h).le) hshort _

open Filter Topology

private theorem shrink (x : ℝ) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ x < c^3 * (x + m^3) := by
  have f : Continuous (fun c : ℝ => c^3 * (x + m^3)) := by fun_prop
  have h : x < (1:ℝ)^3 * (x + m^3) := by
    simpa using (lt_add_of_pos_right x (by positivity : 0 < m^3))
  have e : ∀ᶠ c : ℝ in 𝓝[<] 1, x < c^3 * (x + m^3) :=
    (f.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have a : ∀ᶠ c : ℝ in 𝓝[<] 1, 0 < c :=
    (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have b : ∀ᶠ c : ℝ in 𝓝[<] 1, c < 1 := self_mem_nhdsWithin
  exact (a.and (b.and e)).exists

/-- A uniform alternative for every old tree on any containing interval.
Either an old cut is far from all target marks, or the bias from just
the parts of its cells in the window exceeds the target by a fixed gap. -/
theorem gap_of_mismatch (S : ι → Pattern) (u : PTree T) {σ : ℝ} (hσ : 0 < σ) :
    ∃ a > (0:ℝ), ∃ ρ > (0:ℝ), ∀ l r, l ≤ 0 → 1 ≤ r → ∀ t : PTree S,
      ¬ Match (u.marks 0 1) (clipMarks (t.marks l r)) σ →
      (∃ z ∈ clipMarks (t.marks l r), ∀ x ∈ u.marks 0 1, a ≤ |x-z|) ∨
      u.fold cube 0 1 + ρ ≤ t.fold localCube l r := by
  obtain ⟨m,hm,hw⟩ := u.min_width
  obtain ⟨c,hc,hc',hgood⟩ := shrink (u.fold cube 0 1) hm
  obtain ⟨a,ha,hs⟩ := exists_between
    (lt_min hσ (lt_min hm (half_pos (mul_pos (sub_pos.mpr hc') hm))))
  obtain ⟨haσ,ha'⟩ := lt_min_iff.mp hs
  obtain ⟨ham,hac⟩ := lt_min_iff.mp ha'
  refine ⟨a,ha,_,sub_pos.mpr hgood,?_⟩
  intro l r hl hr t fail
  by_cases close : ∀ z ∈ clipMarks (t.marks l r), ∃ x ∈ u.marks 0 1, |x-z| < a
  · have miss : ¬ ∀ p ∈ u.marks 0 1, ∃ z ∈ clipMarks (t.marks l r), |z-p| < a := by
      intro hit
      apply fail
      constructor
      · intro p hp
        obtain ⟨z,hz,hzp⟩ := hit p hp
        exact ⟨z,hz,hzp.trans haσ⟩
      · intro z hz
        obtain ⟨x,hx,hxz⟩ := close z hz
        exact ⟨x,hx,hxz.trans haσ⟩
    push Not at miss
    obtain ⟨p,hp,hmiss⟩ := miss
    right
    rw [add_sub_cancel]
    exact projected hm hw hc hc' ha ham (by linarith) hl hr hp hmiss close
  · push Not at close
    exact Or.inl close

theorem invisible_gap (h : ¬ Visible S (u.marks 0 1)) :
    ∃ a > (0:ℝ), ∃ ρ > (0:ℝ), ∀ l r, l ≤ 0 → 1 ≤ r → ∀ t : PTree S,
      (∃ z ∈ clipMarks (t.marks l r), ∀ x ∈ u.marks 0 1, a ≤ |x-z|) ∨
      u.fold cube 0 1 + ρ ≤ t.fold localCube l r := by
  unfold Visible at h
  push Not at h
  obtain ⟨σ,hσ,fail⟩ := h
  obtain ⟨a,ha,ρ,hρ,alt⟩ := gap_of_mismatch S u hσ
  exact ⟨a,ha,ρ,hρ,fun l r hl hr t => alt l r hl hr t (fail l r t hl hr)⟩

#print axioms invisible_gap

end OracleCount.Patterns.Window
