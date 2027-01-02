module
public import Patterns.WindowPath
import Mathlib.Tactic

/-! # A finite list of shifts chosen before the window

See oracle/notes/split-patterns.md, section 7.2. A window containing
the origin has left endpoint in [-1,0]. Approximate (left, length)
by a finite net and shrink each net interval to keep both ends inside
the window. This preserves increments in all untouched cells.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open Set Metric

variable {ι κ : Type*} {S : ι → Pattern} {T : κ → Pattern}
    {u : PTree T} {η δ b s a H R x : ℝ}

/-- The pair p records the left endpoint and length, relative to the block center. -/
def shift (u : PTree T) (a H : ℝ) (p : ℝ × ℝ) (x : ℝ) :=
  tent (u.marks 0 1) a H ((x-p.1)/p.2)

theorem shift_zero {p : ℝ × ℝ} (hp : 0 < p.2)
    (hx : x ≤ p.1 ∨ p.1+p.2 ≤ x) : shift u a H p x = 0 := by
  apply tent_zero
  rcases hx with h|h
  · have hh := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le
    exact Or.inl (by simp [cap,max_eq_left hh])
  · have hh : 1 ≤ (x-p.1)/p.2 := (one_le_div hp).mpr (by linarith)
    exact Or.inr (Or.inl (min_eq_left (hh.trans (le_max_right _ _))))

private theorem uniform_shift (u : PTree T) (a H : ℝ) (hη : 0 < η) (hd : 0 < δ) :
    ∃ d > (0:ℝ), ∀ p ∈ Icc ((-1,η/2) : ℝ × ℝ) (1,1), ∀ q ∈ Icc ((-1,η/2) : ℝ × ℝ) (1,1),
      dist p q < d → ∀ x ∈ Icc (-1:ℝ) 1, |shift u a H p x - shift u a H q x| < δ := by
  let K := Icc (((-1,η/2),-1) : (ℝ × ℝ) × ℝ) ((1,1),1)
  let f := fun z : (ℝ × ℝ) × ℝ => shift u a H z.1 z.2
  have hf : ContinuousOn f K := by
    apply (continuous_tent _ _ _).comp_continuousOn
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro z hz
      exact ne_of_gt (lt_of_lt_of_le (half_pos hη) hz.1.1.2)
  have hk : IsCompact K := isCompact_Icc
  obtain ⟨d,hd',hmove⟩ :=
    Metric.uniformContinuousOn_iff.mp (hk.uniformContinuousOn_of_continuous hf) δ hd
  refine ⟨d,hd',?_⟩
  intro p hp q hq h x hx
  have hpx : (p,x) ∈ K := ⟨⟨hp.1,hx.1⟩,⟨hp.2,hx.2⟩⟩
  have hqx : (q,x) ∈ K := ⟨⟨hq.1,hx.1⟩,⟨hq.2,hx.2⟩⟩
  rw [← Real.dist_eq]
  apply hmove _ hpx _ hqx
  simpa [Prod.dist_eq,hd'] using h

/-- The same finite set covers every position and width. Each chosen
shift vanishes at and beyond the two actual window endpoints. -/
theorem finite_shifts (u : PTree T) (a H : ℝ) (hη : 0 < η) (hd : 0 < δ) :
    ∃ F : Set (ℝ × ℝ), F.Finite ∧ (∀ p ∈ F, η/2 ≤ p.2 ∧ p.2 ≤ 1) ∧
      ∀ b ∈ Icc (-1:ℝ) 0, ∀ s ∈ Icc η 1, ∃ p ∈ F,
        b ≤ p.1 ∧ p.1 + p.2 ≤ b+s ∧
        ∀ x, |shift u a H p x - shift u a H (b,s) x| < δ := by
  obtain ⟨d,hd',hmove⟩ := uniform_shift u a H hη hd
  obtain ⟨e,he,hsmall⟩ := exists_between
    (lt_min (by positivity : 0 < η/6) (by positivity : 0 < d/4))
  obtain ⟨heη,hed⟩ := lt_min_iff.mp hsmall
  let D := Icc ((-1,η) : ℝ × ℝ) (0,1)
  have hk : IsCompact D := isCompact_Icc
  obtain ⟨N,hN,hf,hcov⟩ := Metric.finite_approx_of_totallyBounded hk.totallyBounded e he
  let shrink := fun q : ℝ × ℝ => (q.1+e,q.2-3*e)
  have widths (q) (hq : q ∈ N) : η/2 ≤ (shrink q).2 ∧ (shrink q).2 ≤ 1 := by
    have lo : η ≤ q.2 := (hN hq).1.2
    have hi : q.2 ≤ 1 := (hN hq).2.2
    dsimp [shrink]
    constructor <;> linarith
  refine ⟨shrink '' N,hf.image _,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact widths q hq
  intro b hb s hs
  have hin : (b,s) ∈ D := ⟨⟨hb.1,hs.1⟩,⟨hb.2,hs.2⟩⟩
  obtain ⟨q,hq,hnear⟩ := mem_iUnion₂.mp (hcov hin)
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt] at hnear
  let p := shrink q
  have lo : b ≤ p.1 := by dsimp [p,shrink]; linarith
  have hi : p.1+p.2 ≤ b+s := by dsimp [p,shrink]; linarith
  have hh : η/2 ≤ p.2 ∧ p.2 ≤ 1 := widths q hq
  have hp : 0 < p.2 := (half_pos hη).trans_le hh.1
  have hs' : 0 < s := hη.trans_le hs.1
  refine ⟨p,mem_image_of_mem shrink hq,lo,hi,?_⟩
  intro x
  by_cases hx : x ∈ Icc (-1:ℝ) 1
  · have p' : p ∈ Icc ((-1,η/2) : ℝ × ℝ) (1,1) :=
      ⟨⟨hb.1.trans lo,hh.1⟩,⟨by change p.1 ≤ 1; linarith [hb.2,hs.2],hh.2⟩⟩
    have bs : (b,s) ∈ Icc ((-1,η/2) : ℝ × ℝ) (1,1) :=
      ⟨⟨hb.1,(half_le_self hη.le).trans hs.1⟩,⟨hb.2.trans zero_le_one,hs.2⟩⟩
    apply hmove p p' (b,s) bs _ x hx
    simp only [Prod.dist_eq,p,shrink,max_lt_iff,Real.dist_eq,abs_lt]
    constructor <;> constructor <;> linarith
  · have h₀ : x ≤ b ∨ b+s ≤ x := by
      simp only [mem_Icc] at hx
      rcases not_and_or.mp hx with h|h
      · exact Or.inl ((le_of_not_ge h).trans hb.1)
      · exact Or.inr (by linarith [hb.2,hs.2])
    have h₁ := h₀.imp (fun h => h.trans lo) (fun h => hi.trans h)
    rw [shift_zero hp h₁,shift_zero (p := (b,s)) hs' h₀,sub_self,abs_zero]
    exact hd

/-- The list is fixed first. Once the window is chosen, one shift
works for every competitor and every sufficiently small base path.
The base path w is already expressed in window coordinates. -/
theorem finite_separation (h : ¬ Visible S (u.marks 0 1)) (hη : 0 < η) (hR : 0 < R) :
    ∃ a > (0:ℝ), ∃ H > (0:ℝ), ∃ ε > (0:ℝ), ∃ g > (0:ℝ),
    ∃ F : Set (ℝ × ℝ), F.Finite ∧ (∀ p ∈ F, η/2 ≤ p.2 ∧ p.2 ≤ 1) ∧
      ∀ b ∈ Icc (-1:ℝ) 0, ∀ s ∈ Icc η 1, ∃ p ∈ F,
      (∀ x, x ≤ b ∨ b+s ≤ x → shift u a H p x = 0) ∧
      ∀ (l r L U : ℝ) (t : PTree S) (w : ℝ → ℝ),
        l ≤ L → L ≤ 0 → 1 ≤ U → U ≤ r → s * (U-L) ≤ R →
        L ∈ t.marks l r → U ∈ t.marks l r → (∀ x ∈ Icc L U, |w x| ≤ ε) →
        let v := fun x => w x + shift u a H p (b+s*x)
        u.fold (cost s v) 0 1 + g ≤ t.fold (selected L U s v) l r := by
  obtain ⟨a,ha,H,hH,δ,hd,g,hg,compare⟩ := separate h hη hR
  obtain ⟨F,hf,hw,choose⟩ := finite_shifts u a H hη (half_pos hd)
  refine ⟨a,ha,H,hH,_,half_pos hd,g,hg,F,hf,hw,?_⟩
  intro b hb s hs
  have hs' := hη.trans_le hs.1
  obtain ⟨p,hp,lo,hi,approx⟩ := choose b hb s hs
  refine ⟨p,hp,?_,?_⟩
  · intro x hx
    exact shift_zero ((half_pos hη).trans_le (hw p hp).1)
      (hx.imp (fun h => h.trans lo) (fun h => hi.trans h))
  intro l r L U t w hl hL hU hr hR' h₁ h₂ base
  let v := fun x => w x + shift u a H p (b+s*x)
  apply compare s l r L U t v hs.1 hs.2 hl hL hU hr hR' h₁ h₂
  intro x hx
  have hh : shift u a H (b,s) (b+s*x) = tent (u.marks 0 1) a H x := by
    have e : (b+s*x-b)/s = x := by field_simp; ring
    exact congrArg (tent (u.marks 0 1) a H) e
  have near := approx (b+s*x)
  rw [hh] at near
  dsimp [v]
  rw [add_sub_assoc]
  exact (abs_add_le _ _).trans ((add_le_add (base x hx) near.le).trans_eq (add_halves δ))

#print axioms finite_shifts
#print axioms finite_separation

end OracleCount.Patterns.Window
