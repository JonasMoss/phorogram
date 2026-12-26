module

public import LinearZero.RampBin

/-!
# Exact conic bounds for one run

Normalize the intervals of the movable knots to the unit box. The widths
and the part of the cost without reciprocals are affine on this box.
The dual lower bound below is attained, including at constrained knots.
-/

open Set Filter Topology
noncomputable section
@[expose] public section
namespace LinearZero.Cone
open FreeCuts

/-- The project loss has already dropped the integral of the squared density. -/
theorem bin_formula {n : ℕ} (hn : 0 < n) {a b : Knot} (h0 : 0 ≤ a.1)
    (lt : a.1 < b.1) (h1 : b.1 ≤ 1) :
    let p := (b.2:ℝ)/n - (a.2:ℝ)/n
    binLoss ramp n a b = p^2/(b.1-a.1) - 2*p*(a.1+b.1) := by
  intro p
  have e : p = height n a b * (b.1-a.1) := (height_mul hn lt).symm
  rw [binLoss, integral_ramp h0 lt.le h1,e]
  have := sub_pos.mpr lt
  field_simp
  ring

variable {I J : Type} [Fintype I] [Fintype J]

def box (J : Type) : Set (J → ℝ) := Icc 0 1

def aff (b : ℝ) (c x : J → ℝ) : ℝ := b + ∑ j, c j * x j

def line (x y : J → ℝ) (t : ℝ) (j : J) := x j + t*(y j-x j)

theorem aff_line (b : ℝ) (c x y : J → ℝ) (t : ℝ) :
    aff b c (line x y t) = aff b c x + t * (aff b c y - aff b c x) := by
  unfold aff line
  simp_rw [mul_add, Finset.sum_add_distrib, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intros
  ring

omit [Fintype J] in
private theorem line_box {x y : J → ℝ} (hx : x ∈ box J) (hy : y ∈ box J)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : line x y t ∈ box J := by
  have aux (j : J) : 0 ≤ line x y t j ∧ line x y t j ≤ 1 := by
    have x0 : 0 ≤ x j := hx.1 j
    have y0 : 0 ≤ y j := hy.1 j
    have x1 : x j ≤ 1 := hx.2 j
    have y1 : y j ≤ 1 := hy.2 j
    unfold line
    constructor <;> nlinarith [ht.1,ht.2]
  exact ⟨fun j => (aux j).1, fun j => (aux j).2⟩

/-- Minimum of an affine function on a box via one auxiliary per coordinate. -/
theorem box_dual (b z : ℝ) (c : J → ℝ) :
    (∀ x ∈ box J, z ≤ aff b c x) ↔
    ∃ l : J → ℝ, (∀ j, l j ≤ 0 ∧ l j ≤ c j) ∧ z ≤ b + ∑ j, l j := by
  classical
  constructor
  · intro h
    let x : J → ℝ := fun j => if c j < 0 then 1 else 0
    have hx : x ∈ box J := by
      constructor <;> intro j <;> simp [x] <;> split <;> norm_num
    refine ⟨fun j => c j * x j, ?_, h x hx⟩
    intro j
    dsimp [x]
    split <;> constructor <;> linarith
  · rintro ⟨l,hl,h⟩ x hx
    refine h.trans (add_le_add le_rfl (Finset.sum_le_sum ?_))
    intro j _
    have x0 : 0 ≤ x j := hx.1 j
    have x1 : x j ≤ 1 := hx.2 j
    nlinarith [(hl j).1,(hl j).2]

/-- Shares, affine widths and the affine remainder of the loss. -/
structure Model (I J : Type) where
  p : I → ℝ
  b : I → ℝ
  c : I → J → ℝ
  d : ℝ
  e : J → ℝ

namespace Model
variable (M : Model I J)

def width (x : J → ℝ) (i : I) := aff (M.b i) (M.c i) x

def Fits (x : J → ℝ) := x ∈ box J ∧ ∀ i, 0 < M.width x i

def cost (x : J → ℝ) := aff M.d M.e x + ∑ i, (M.p i)^2 / M.width x i

def lower (h r : I → ℝ) (x : J → ℝ) :=
  aff M.d M.e x + ∑ i, (2*M.p i*h i - r i*M.width x i)

/-- Only linear inequalities and parabola epigraphs. -/
def Dual (z : ℝ) :=
  ∃ (h r : I → ℝ) (l : J → ℝ), (∀ i, (h i)^2 ≤ r i) ∧
    (∀ j, l j ≤ 0 ∧ l j ≤ M.e j - ∑ i, r i*M.c i j) ∧
    z ≤ (M.d + ∑ i, (2*M.p i*h i - r i*M.b i)) + ∑ j, l j

theorem lower_aff (h r : I → ℝ) (x : J → ℝ) :
    M.lower h r x = aff (M.d + ∑ i, (2*M.p i*h i - r i*M.b i))
      (fun j => M.e j - ∑ i, r i*M.c i j) x := by
  unfold lower width aff
  simp only [mul_add, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, ← mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := J))]
  ring

theorem weak {z : ℝ} (hd : M.Dual z) {x : J → ℝ} (hx : M.Fits x) :
    z ≤ M.cost x := by
  obtain ⟨h,r,l,hr,hl,hz⟩ := hd
  have bnd : z ≤ M.lower h r x := by
    rw [lower_aff]
    exact (box_dual _ _ _).mpr ⟨l,hl,hz⟩ x hx.1
  refine bnd.trans (add_le_add le_rfl (Finset.sum_le_sum ?_))
  intro i _
  rw [le_div_iff₀ (hx.2 i)]
  nlinarith [sq_nonneg (M.p i-h i*M.width x i),mul_le_mul_of_nonneg_right (hr i)
    (sq_nonneg (M.width x i))]


/-- Restrict to a closed box cut by linear lower bounds on all widths.
Every fit improving on the given starting fit survives. -/
theorem attain (hp : ∀ i, 0 < M.p i) (hne : ∃ x, M.Fits x) :
    ∃ x, M.Fits x ∧ ∀ y, M.Fits y → M.cost x ≤ M.cost y := by
  obtain ⟨x,hx⟩ := hne
  have compact : IsCompact (box J) := isCompact_Icc
  have cont : Continuous (aff M.d M.e) := by unfold aff; fun_prop
  have cw (i : I) : Continuous (fun x => M.width x i) := by unfold width aff; fun_prop
  obtain ⟨u,_,hu⟩ := compact.exists_isMinOn ⟨x,hx.1⟩ cont.continuousOn
  let B := max 1 (M.cost x - aff M.d M.e u)
  have B0 : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  let K := box J ∩ ⋂ i, {y | (M.p i)^2 ≤ B * M.width y i}
  have mem {y} (hy : M.Fits y) (hl : M.cost y ≤ M.cost x) : y ∈ K := by
    refine ⟨hy.1, Set.mem_iInter.mpr fun i => ?_⟩
    have s := Finset.single_le_sum (f := fun j => (M.p j)^2 / M.width y j)
      (fun j _ => div_nonneg (sq_nonneg _) (hy.2 j).le) (Finset.mem_univ i)
    apply (div_le_iff₀ (hy.2 i)).mp
    apply le_trans _ (le_max_right _ _)
    change aff M.d M.e y + (∑ i, (M.p i)^2 / M.width y i) ≤ M.cost x at hl
    have le : aff M.d M.e u ≤ aff M.d M.e y := hu hy.1
    exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact (add_le_add le s).trans hl)
  have fits {y} (hy : y ∈ K) : M.Fits y := by
    refine ⟨hy.1, fun i => ?_⟩
    have h : (M.p i)^2 ≤ B * M.width y i := Set.mem_iInter.mp hy.2 i
    exact pos_of_mul_pos_right ((sq_pos_of_pos (hp i)).trans_le h) B0.le
  have ck : IsCompact K := compact.inter_right (isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_const.mul (cw i)))
  have cc : ContinuousOn M.cost K := by
    apply cont.continuousOn.add
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.div (cw i).continuousOn (fun _ hy => ((fits hy).2 i).ne')
  obtain ⟨z,hz,hm⟩ := ck.exists_isMinOn ⟨x,mem hx le_rfl⟩ cc
  refine ⟨z,fits hz,fun y hy => ?_⟩
  rcases le_total (M.cost y) (M.cost x) with h|h
  · exact hm (mem hy h)
  · exact (hm (mem hx le_rfl)).trans h

private theorem deriv {x : J → ℝ} (hx : M.Fits x) (y : J → ℝ) :
    let h := fun i => M.p i / M.width x i
    HasDerivAt (fun t => M.cost (line x y t))
      (M.lower h (fun i => h i ^ 2) y - M.cost x) 0 := by
  intro h
  have da (b : ℝ) (c : J → ℝ) :
      HasDerivAt (fun t => aff b c (line x y t)) (aff b c y - aff b c x) 0 := by
    simp_rw [aff_line]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (aff b c y - aff b c x)).const_add (aff b c x)
  have dr (i : I) : HasDerivAt (fun t => (M.p i)^2 / M.width (line x y t) i)
      ((2*M.p i*h i - h i^2*M.width y i) - (M.p i)^2 / M.width x i) 0 := by
    have hx0 : line x y 0 = x := by ext; simp [line]
    have dw : HasDerivAt (fun t => M.width (line x y t) i)
        (M.width y i - M.width x i) 0 := da _ _
    have nz : M.width (line x y 0) i ≠ 0 := by rw [hx0]; exact (hx.2 i).ne'
    have d := (hasDerivAt_const (0 : ℝ) ((M.p i)^2)).div dw nz
    rw [hx0] at d
    convert d using 1
    dsimp [h]
    have := (hx.2 i).ne'
    field_simp
    ring
  have dsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => dr i)
  convert (da M.d M.e).add dsum using 1
  · rfl
  unfold lower cost
  simp only [Finset.sum_sub_distrib]
  ring

/-- At a minimum, linearizing gives a valid lower support on the entire box,
including its points with zero width. -/
theorem strong {x : J → ℝ} (hx : M.Fits x) (hm : ∀ y, M.Fits y → M.cost x ≤ M.cost y)
    {z : ℝ} (hz : z ≤ M.cost x) : M.Dual z := by
  let h := fun i => M.p i / M.width x i
  let r := fun i => h i ^ 2
  have low : ∀ y ∈ box J, z ≤ M.lower h r y := by
    intro y hy
    have d := (M.deriv hx y).tendsto_slope_zero_right
    apply hz.trans
    apply sub_nonneg.mp
    apply ge_of_tendsto d
    have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 < M.width (line x y t) i := by
      apply Filter.eventually_all.mpr
      intro i
      have c : Continuous (fun t => M.width (line x y t) i) := by
        unfold width aff line
        fun_prop
      have h0 : 0 < M.width (line x y 0) i := by
        rw [show line x y 0 = x by ext; simp [line]]
        exact hx.2 i
      exact (c.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (lt_mem_nhds h0)
    filter_upwards [pos, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht t0 t1
    have h0 : 0 < t := t0
    have h1 : t < 1 := t1
    have b := line_box hx.1 hy (show t ∈ Icc (0:ℝ) 1 from ⟨h0.le,h1.le⟩)
    simp only [zero_add, smul_eq_mul, show line x y 0 = x by ext; simp [line]]
    exact mul_nonneg (inv_nonneg.mpr h0.le) (sub_nonneg.mpr (hm _ ⟨b,ht⟩))
  simp_rw [lower_aff] at low
  obtain ⟨l,hl,le⟩ := (box_dual _ _ _).mp low
  exact ⟨h,r,l,fun _ => le_rfl,hl,le⟩

theorem dual_iff (hp : ∀ i, 0 < M.p i) (hne : ∃ x, M.Fits x) (z : ℝ) :
    M.Dual z ↔ ∀ x, M.Fits x → z ≤ M.cost x := by
  constructor
  · exact fun d _ hx => M.weak d hx
  · obtain ⟨x,hx,hm⟩ := M.attain hp hne
    exact fun h => M.strong hx hm (h x hx)


/-- The perspective of the epigraph uses a rotated cone per bin. The
coordinates `u` and reciprocal costs `t` are scaled by the flow `f`. -/
def Paid (f z : ℝ) :=
  0 ≤ f ∧ ∃ (u : J → ℝ) (t : I → ℝ),
    (∀ j, 0 ≤ u j ∧ u j ≤ f) ∧
    (∀ i, 0 ≤ t i ∧ 0 ≤ aff (f*M.b i) (M.c i) u ∧
      (f*M.p i)^2 ≤ t i * aff (f*M.b i) (M.c i) u) ∧
    aff (f*M.d) M.e u + ∑ i, t i ≤ z

private theorem scale (f b : ℝ) (c x : J → ℝ) :
    aff (f*b) c (fun j => f*x j) = f * aff b c x := by
  unfold aff
  rw [mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pay {x : J → ℝ} (hx : M.Fits x) {f z : ℝ}
    (hf : 0 ≤ f) (hz : f * M.cost x ≤ z) : M.Paid f z := by
  refine ⟨hf, fun j => f*x j, fun i => f*((M.p i)^2 / M.width x i), ?_, ?_, ?_⟩
  · intro j
    exact ⟨mul_nonneg hf (hx.1.1 j),mul_le_of_le_one_right hf (hx.1.2 j)⟩
  · intro i
    rw [scale]
    have hi := hx.2 i
    change 0 ≤ _ ∧ 0 ≤ f * M.width x i ∧ _ ≤ _ * (f * M.width x i)
    refine ⟨by positivity,by positivity,le_of_eq ?_⟩
    field_simp
  · rw [scale,← Finset.mul_sum,← mul_add]
    exact hz

/-- For arbitrary flow, including zero, the smallest payment equals
the flow times the optimal run cost. -/
theorem paid_iff (hp : ∀ i, 0 < M.p i) {x : J → ℝ} (hx : M.Fits x)
    (hm : ∀ y, M.Fits y → M.cost x ≤ M.cost y) (f z : ℝ) :
    M.Paid f z ↔ 0 ≤ f ∧ f * M.cost x ≤ z := by
  refine ⟨?_,fun h => M.pay hx h.1 h.2⟩
  rintro ⟨hf,u,t,hu,ht,hz⟩
  refine ⟨hf, ?_⟩
  rcases hf.eq_or_lt with rfl | pos
  · have ez : u = 0 := funext fun j => le_antisymm (hu j).2 (hu j).1
    simp [ez,aff] at hz
    simpa using (Finset.sum_nonneg (s := Finset.univ) (fun i _ => (ht i).1)).trans hz
  let y := fun j => u j / f
  have ey : u = fun j => f*y j := funext fun j => (mul_div_cancel₀ _ pos.ne').symm
  have cones (i : I) : 0 < M.width y i ∧ f*((M.p i)^2/M.width y i) ≤ t i := by
    obtain ⟨t0,w0,h⟩ := ht i
    rw [ey,scale] at h
    change (f*M.p i)^2 ≤ t i * (f*M.width y i) at h
    have w := pos_of_mul_pos_right
      (pos_of_mul_pos_right ((sq_pos_of_pos (mul_pos pos (hp i))).trans_le h) t0) pos.le
    refine ⟨w,?_⟩
    rw [← mul_div_assoc,div_le_iff₀ w]
    apply le_of_mul_le_mul_left _ pos
    linarith only [h]
  have hy : M.Fits y := by
    refine ⟨⟨fun j => div_nonneg (hu j).1 hf,fun j => (div_le_one pos).mpr (hu j).2⟩,
      fun i => (cones i).1⟩
  apply (mul_le_mul_of_nonneg_left (hm y hy) hf).trans
  rw [ey,scale] at hz
  unfold cost
  rw [mul_add,Finset.mul_sum]
  exact (add_le_add le_rfl (Finset.sum_le_sum fun i _ => (cones i).2)).trans hz

end Model
end LinearZero.Cone
