module
public import HistogramAIC.LikelihoodFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-! Locally Lipschitz continuation of the cell field with fixed observation labels.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule

namespace Lip

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}

theorem const (a : ℝ) : LocallyLipschitz (fun _ : E => a) :=
  (contDiff_const (𝕜:=ℝ) (n:=1)).locallyLipschitz

omit [NormedSpace ℝ E] in
theorem mul (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x * g x) :=
  (show ContDiff ℝ 1 (fun u : ℝ × ℝ => u.1 * u.2) by fun_prop).locallyLipschitz.comp
    (hf.prodMk hg)

theorem divConst (hf : LocallyLipschitz f) (c : ℝ) :
    LocallyLipschitz (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact mul hf (const _)

omit [NormedSpace ℝ E] in
theorem outer (hf : LocallyLipschitz f) {p : ℝ → ℝ}
    (hp : ∀ x, ContDiffAt ℝ 1 p (f x)) :
    LocallyLipschitz (fun x => p (f x)) := by
  intro x
  obtain ⟨K,s,hs,hK⟩ := hf x
  obtain ⟨J,t,ht,hJ⟩ := (hp x).exists_lipschitzOnWith
  refine ⟨J*K,s ∩ f ⁻¹' t,inter_mem hs (hf.continuous.continuousAt ht),?_⟩
  exact hJ.comp (hK.mono inter_subset_left) (fun _ h => h.2)

omit [NormedSpace ℝ E] in
theorem switch (hf : LocallyLipschitz f) : LocallyLipschitz (fun x => smoothTransition (f x)) :=
  outer hf (p:=smoothTransition) fun _ => smoothTransition.contDiffAt (n:=1)

theorem safeLog (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun x => log (max (1/2) (f x))) :=
  outer ((const _).max hf) (p:=log) fun x =>
    contDiffAt_id.log (by simp only [id]; positivity)

omit [NormedSpace ℝ E] in
theorem inv (hf : LocallyLipschitz f) (hp : ∀ x, 0 < f x) :
    LocallyLipschitz (fun x => (f x)⁻¹) :=
  outer hf (p:=fun y => y⁻¹) fun x => contDiffAt_id.inv (hp x).ne'

omit [NormedSpace ℝ E] in
theorem abs (hf : LocallyLipschitz f) : LocallyLipschitz (fun x => |f x|) := by
  simp only [abs_eq_max_neg]
  exact hf.max hf.neg

theorem sum {ι : Type} {s : Finset ι} {a : E → ι → ℝ}
    (h : ∀ i, LocallyLipschitz (fun x => a x i)) :
    LocallyLipschitz (fun x => ∑ i ∈ s, a x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (E:=E) 0)
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem prod {ι : Type} {s : Finset ι} {a : E → ι → ℝ}
    (h : ∀ i, LocallyLipschitz (fun x => a x i)) :
    LocallyLipschitz (fun x => ∏ i ∈ s, a x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (E:=E) 1)
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact mul (h i) ih

end Lip

variable {n m : ℕ} (g : Rule) (X : Sample n) (L R : ℝ)
  (A B : Fin m → ℝ)

abbrev State (n : ℕ) := Sample n × ℝ
abbrev Index (n : ℕ) := Fin n × Fin n

def rankAt (z : Index n) := (binCount X (X z.1) (X z.2) : ℝ)
def logMass (z : Index n) (Y : Sample n) :=
  log (max (1/2) (Rate.mass n (Y z.1) (Y z.2)))

def value (z : Index n) (Y : Sample n) :=
  rankAt X z * (log (rankAt X z)-logMass z Y) + Rate.mass n (Y z.1) (Y z.2) - rankAt X z

open scoped Classical in
def strength (z : Index n) (Y : Sample n) :=
  (∏ u, if u ≠ z ∧ g.eligible X L R u then
    smoothTransition ((value X z Y-value X u Y-n*g.δ)/(n*g.δ)) else 1) *
  (∏ i, if X i ∈ Icc L R then
    smoothTransition ((min (Y i-L) (R-Y i)-g.δ)/g.δ) else 1) *
  smoothTransition (value X z Y-g.threshold+1) *
  smoothTransition ((n*(Y z.1-L)-3*g.cap)/(3*g.cap)) *
  smoothTransition ((n*(R-Y z.2)-3*g.cap)/(3*g.cap)) *
  smoothTransition ((g.cap-n*(Y z.2-Y z.1))/(g.cap/2))

def tent (n : ℕ) (a b x : ℝ) :=
  max 0 (min (x-a) (2*b-a-x)) * smoothTransition (2*(2*b-a-x)/max (1/(n:ℝ)) (b-a))

def pulse (z : Index n) (s : State n) :=
  let a := s.1 z.1
  let b := s.1 z.2
  let h := 1/(n:ℝ)+g.δ
  g.strength X L R z s.1 * smoothTransition ((a-L-h)/h) *
    smoothTransition ((R-(2*b-a)-h)/h) * (logMass z s.1-log (rankAt X z)) *
    tent n a b s.2

private theorem coord (i : Fin n) : LocallyLipschitz (fun s : State n => s.1 i) :=
  (show ContDiff ℝ 1 (fun s : State n => s.1 i) by fun_prop).locallyLipschitz

private theorem mass_lip (z : Index n) :
    LocallyLipschitz (fun s : State n => Rate.mass n (s.1 z.1) (s.1 z.2)) :=
  (show ContDiff ℝ 1 (fun s : State n => Rate.mass n (s.1 z.1) (s.1 z.2)) by
    unfold Rate.mass cdf; fun_prop).locallyLipschitz

open Lip

theorem value_lip (z : Index n) : LocallyLipschitz (fun s : State n => value X z s.1) :=
  ((Lip.mul (const _) ((const _).sub (safeLog (mass_lip z)))).add (mass_lip z)).sub (const _)

theorem strength_lip (z : Index n) :
    LocallyLipschitz (fun s : State n => g.strength X L R z s.1) := by
  unfold strength
  refine Lip.mul (Lip.mul (Lip.mul (Lip.mul (Lip.mul ?_ ?_) ?_) ?_) ?_) ?_
  · apply Lip.prod
    intro u
    split
    · exact switch (divConst (((value_lip X z).sub (value_lip X u)).sub (const _)) _)
    exact const _
  · apply Lip.prod
    intro i
    split
    · exact switch (divConst ((((coord i).sub (const _)).min
        ((const _).sub (coord i))).sub (const _)) _)
    exact const _
  · exact switch (((value_lip X z).sub (const _)).add (const _))
  · exact switch (divConst ((Lip.mul (const _) ((coord z.1).sub (const _))).sub (const _)) _)
  · exact switch (divConst ((Lip.mul (const _) ((const _).sub (coord z.2))).sub (const _)) _)
  exact switch (divConst ((const _).sub (Lip.mul (const _) ((coord z.2).sub (coord z.1)))) _)

theorem tent_lip [NeZero n] (z : Index n) :
    LocallyLipschitz (fun s : State n => tent n (s.1 z.1) (s.1 z.2) s.2) := by
  have hz : LocallyLipschitz (fun s : State n => s.2) :=
    (show ContDiff ℝ 1 (fun s : State n => s.2) by fun_prop).locallyLipschitz
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have right := ((Lip.mul (const 2) (coord z.2)).sub (coord z.1)).sub hz
  unfold tent
  simp only [div_eq_mul_inv]
  exact Lip.mul ((const 0).max ((hz.sub (coord z.1)).min right))
    (switch (Lip.mul (Lip.mul (const 2) right)
      (Lip.inv ((const _).max ((coord z.2).sub (coord z.1))) (fun _ => by positivity))))

theorem pulse_lip [NeZero n] (z : Index n) : LocallyLipschitz (g.pulse X L R z) := by
  refine Lip.mul (Lip.mul (Lip.mul (Lip.mul (g.strength_lip X L R z) ?_) ?_)
    ((safeLog (mass_lip z)).sub (const _))) (tent_lip z)
  · exact switch (divConst (((coord z.1).sub (const _)).sub (const _)) _)
  exact switch (divConst (((const _).sub ((Lip.mul (const _) (coord z.2)).sub
    (coord z.1))).sub (const _)) _)

open scoped Classical in
def place (Y : Sample n) (x : ℝ) := if h : ∃ i, X i = x then Y h.choose else x

theorem place_lip (x : ℝ) : LocallyLipschitz (fun s : State n => place X s.1 x) := by
  unfold place
  split
  · exact coord _
  exact const _

variable (l r : ℝ)

def guardAt (Y : Sample n) :=
  ∏ x ∈ cuts X l r, ∏ y ∈ cuts X l r,
    if L < x ∧ x < y ∧ y < R then pairSwitch n g.δ (place X Y y-place X Y x) else 1

theorem guard_lip : LocallyLipschitz (fun s : State n => g.guardAt X L R l r s.1) := by
  unfold guardAt
  apply Lip.prod
  intro x
  apply Lip.prod
  intro y
  split
  · exact switch (divConst ((Lip.abs (((place_lip X y).sub
      (place_lip X x)).sub (const _))).sub (const _)) _)
  exact const _

open scoped Classical in
def total (s : State n) :=
  ∑ i, g.guardAt X (A i) (B i) l r s.1 *
    ∑ z : Index n, if binCount X (A i) (B i) ≤ g.limit ∧ g.eligible X (A i) (B i) z
      then g.pulse X (A i) (B i) z s else 0

theorem total_lip [NeZero n] : LocallyLipschitz (g.total X A B l r) := by
  unfold total
  apply Lip.sum
  intro i
  apply Lip.mul (g.guard_lip X (A i) (B i) l r)
  apply Lip.sum
  intro z
  split
  · exact g.pulse_lip X _ _ z
  exact const _

def transport [NeZero n] : Transport n where
  velocity s := max (-(radius g.cap/n)) (min (radius g.cap/n) (g.total X A B l r s))
  lip := (const _).max ((const _).min (g.total_lip X A B l r))
  bounded := by
    have hp := div_nonneg (radius_nonneg g.large) (Nat.cast_nonneg (α:=ℝ) n)
    refine ⟨⟨_,hp⟩,fun s => ?_⟩
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hp) (min_le_left _ _)⟩


theorem pulse_inside {z : Index n} {s : State n} (h : g.pulse X L R z s ≠ 0) :
    L + (1/(n:ℝ)+g.δ) < s.2 ∧ s.2 + (1/(n:ℝ)+g.δ) < R := by
  let w := 1/(n:ℝ)+g.δ
  have hd := g.pos
  have hw : 0 < w := by unfold w; positivity
  let a := s.1 z.1
  let b := s.1 z.2
  change g.strength X L R z s.1 * smoothTransition ((a-L-w)/w) *
    smoothTransition ((R-(2*b-a)-w)/w) * _ * tent n a b s.2 ≠ 0 at h
  have ha : L+w < a := by
    by_contra! hn
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith : a-L-w ≤ 0) hw.le)] at h
    simp at h
  have hb : 2*b-a+w < R := by
    by_contra! hn
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith : R-(2*b-a)-w ≤ 0) hw.le)] at h
    simp at h
  have ht : 0 < min (s.2-a) (2*b-a-s.2) := by
    by_contra! hn
    simp [tent,max_eq_left hn] at h
  change L+w < s.2 ∧ s.2+w < R
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  constructor <;> linarith

theorem place_eq {f : ℝ → ℝ} (hl : f l = l) (hr : f r = r) {x : ℝ}
    (hx : x ∈ cuts X l r) : place X (f ∘ X) x = f x := by
  unfold place
  split
  next h => simp [h.choose_spec]
  next h =>
    simp only [cuts,Finset.mem_insert,Finset.mem_filter,Finset.mem_image] at hx
    rcases hx with rfl|rfl|⟨⟨i,_,hi⟩,_⟩
    · exact hl.symm
    · exact hr.symm
    exact (h ⟨i,hi⟩).elim

theorem guard_eq {f : ℝ → ℝ} (hl : f l = l) (hr : f r = r)
    (ha : f L = L) (hb : f R = R) (hm : StrictMono f) :
    g.guardAt X L R l r (f ∘ X) = gate X l r L R (pairSwitch n g.δ) f := by
  apply Finset.prod_congr rfl
  intro x hx
  apply Finset.prod_congr rfl
  intro y hy
  have h₁ : L < f x ↔ L < x := by simpa only [ha] using hm.lt_iff_lt (a:=L) (b:=x)
  have h₂ : f y < R ↔ y < R := by simpa only [hb] using hm.lt_iff_lt (a:=y) (b:=R)
  simp only [place_eq X l r hl hr hx,place_eq X l r hl hr hy,h₁,h₂,hm.lt_iff_lt]

variable [NeZero n]

theorem stopped {Y : Sample n} {x : ℝ}
    (h : ∀ i, g.guardAt X (A i) (B i) l r Y = 0 ∨
      ¬(A i + (1/(n:ℝ)+g.δ) < x ∧ x + (1/(n:ℝ)+g.δ) < B i)) :
    (g.transport X A B l r).velocity (Y,x) = 0 := by
  have ht : g.total X A B l r (Y,x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases h i with hi|hi
    · exact mul_eq_zero_of_left hi _
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro z _
    split
    · exact by_contra fun hn => hi (g.pulse_inside X _ _ hn)
    rfl
  have hp := div_nonneg (radius_nonneg g.large) (Nat.cast_nonneg (α:=ℝ) n)
  change max _ (min _ (g.total X A B l r (Y,x))) = 0
  rw [ht,min_eq_right hp,max_eq_right (neg_nonpos.mpr hp)]

theorem stationary {x : ℝ} (hx : ∀ i, x ∉ Ioo (A i) (B i)) (t : ℝ) :
    (g.transport X A B l r).motion X t x = x := by
  apply Transport.fixed
  intro Y
  apply stopped
  intro i
  right
  rintro ⟨h₁,h₂⟩
  have hd := g.pos
  have hw : 0 < 1/(n:ℝ)+g.δ := by positivity
  exact hx i ⟨by linarith,by linarith⟩


structure Layout : Prop where
  inside : ∀ i, l ≤ A i ∧ B i ≤ r
  ordered : ∀ i j, i ≠ j → B i ≤ A j ∨ B j ≤ A i
  length : ∀ i, A i ≤ B i

theorem Layout.ends (h : Layout A B l r) (t : ℝ) :
    let f := (g.transport X A B l r).motion X t
    f l = l ∧ f r = r ∧ ∀ i, f (A i) = A i ∧ f (B i) = B i := by
  refine ⟨g.stationary X A B l r (fun i hi => (h.inside i).1.not_gt hi.1) t,
    g.stationary X A B l r (fun i hi => (h.inside i).2.not_gt hi.2) t,?_⟩
  intro i
  constructor <;> apply stationary <;> intro j hj <;> obtain ⟨ha,hb⟩ := hj <;>
    by_cases e : i = j
  · subst i; exact lt_irrefl _ ha
  · rcases h.ordered i j e with hl|hr <;> linarith [h.length i]
  · subst i; exact lt_irrefl _ hb
  · rcases h.ordered i j e with hl|hr <;> linarith [h.length i]

theorem motion_stable (h : Layout A B l r) (t : ℝ) :
    Stable X l r ((g.transport X A B l r).motion X t) := by
  let D := g.transport X A B l r
  refine Width.stable (τ:=|t|) (φ:=D.motion X)
    (v:=fun u x => D.velocity (D.points X u,D.motion X u x))
    g.pos ⟨neg_abs_le t,le_abs_self t⟩ (D.zero X) (fun u _ x _ => D.deriv X x u) ?_
  intro u _ x hx y hy hxy hs
  let f := D.motion X u
  have hm : StrictMono f := D.mono X u
  obtain ⟨hl,hr,he⟩ := Layout.ends g X A B l r h u
  have hlt := hm hxy
  have hle : f y-f x-1/(n:ℝ) ≤ g.δ := (abs_le.mp hs).2
  have off (z : ℝ) (hz : z ∈ Icc (f x) (f y)) : D.velocity (D.points X u,z) = 0 := by
    rw [← D.sample_eq X u]
    apply stopped
    intro i
    apply or_iff_not_imp_right.mpr
    intro hn
    obtain ⟨h₁,h₂⟩ := not_not.mp hn
    rw [g.guard_eq X _ _ l r hl hr (he i).1 (he i).2 hm]
    apply gate_zero hx hy (by linarith [hz.2]) hlt (by linarith [hz.1])
    exact smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) g.pos.le)
  exact (off _ ⟨hlt.le,le_rfl⟩).trans (off _ ⟨le_rfl,hlt.le⟩).symm

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule
