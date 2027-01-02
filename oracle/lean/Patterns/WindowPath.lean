module
public import Patterns.WindowGap
public import Patterns.Third
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! # A path separating an invisible tree from every old competitor

See oracle/notes/split-patterns.md, section 7.2. Coordinates are
relative to the target window, whose physical length is s. Costs are
totals. The selected part of a competitor can lie inside a much larger
tree. It need only have marked ends and contain the target window.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open Set

variable {ι κ : Type*} {S : ι → Pattern} {T : κ → Pattern}
    {t : PTree S} {u : PTree T} {l r L U s z η m δ : ℝ} {w : ℝ → ℝ}

def cost (s : ℝ) (w : ℝ → ℝ) (x y : ℝ) :=
  s^3 / 12 * cube x y + (w y - w x)^2 / (s * (y-x))

def selected (L U s : ℝ) (w : ℝ → ℝ) (x y : ℝ) :=
  if L ≤ x ∧ y ≤ U then cost s w x y else 0

theorem cost_nonneg (hs : 0 < s) {x y : ℝ} (h : x < y) : 0 ≤ cost s w x y := by
  unfold cost cube
  have := sub_pos.mpr h
  positivity

theorem selected_nonneg (hs : 0 < s) {x y : ℝ} (h : x < y) :
    0 ≤ selected L U s w x y := by
  unfold selected
  split
  · exact cost_nonneg hs h
  · exact le_rfl

private theorem outside {x y : ℝ} (hz : z ≤ y) (_h : x ≤ z) : cap x z y = z :=
  min_eq_left (hz.trans (le_max_right _ _))

private theorem inside {x y : ℝ} (hx : x ≤ y) (hz : y ≤ z) : cap x z y = y := by
  rw [cap,max_eq_right hx,min_eq_right hz]

private theorem before {x y : ℝ} (hy : y ≤ x) (hz : x ≤ z) : cap x z y = x := by
  rw [cap,max_eq_left hy,min_eq_right hz]

/-- Keep just the noise from L to the distant cut z. Apply
2v - b ≤ v²/b to each increment of length b in this range. -/
theorem noise_le (hlr : l < r) (hl : l ≤ L) (hr : U ≤ r)
    (hL : L ∈ t.marks l r) (hz : z ∈ t.marks l r)
    (hLz : L ≤ z) (hzU : z ≤ U) (hs : 0 < s) :
    2*(w z - w L) - s*(z-L) ≤ t.fold (selected L U s w) l r := by
  let F := fun x => 2*w (cap L z x) - s * cap L z x
  have eq : 2*(w z - w L) - s*(z-L) = F r - F l := by
    simp only [F,outside (hzU.trans hr) hLz,before hl hLz]
    ring
  rw [eq]
  apply lower_charge
  intro e he
  have h := (t.inside hlr he).2.1
  have hn : 0 ≤ selected L U s w e.1 e.2 := selected_nonneg hs h
  rcases t.gap hlr he hL with hx|hx
  · rcases t.gap hlr he hz with hy|hy
    · simpa only [F,outside hy hLz,outside (hy.trans h.le) hLz,sub_self] using hn
    have hb := mul_pos hs (sub_pos.mpr h)
    have hq : 2*(w e.2-w e.1) - s*(e.2-e.1) ≤ (w e.2-w e.1)^2 / (s*(e.2-e.1)) := by
      rw [le_div_iff₀ hb]
      linarith only [sq_nonneg (w e.2-w e.1-s*(e.2-e.1))]
    simp only [F,inside hx (h.le.trans hy),inside (hx.trans h.le) hy,
      selected,hx,hy.trans hzU,and_self,ite_true,cost]
    linarith only [hq,mul_nonneg (by positivity : 0 ≤ s^3/12) (cube_pos _ _ h)]
  · simpa only [F,before hx hLz,before (h.le.trans hx) hLz,sub_self] using hn

private theorem scale_charge (t : PTree S) (d : ℝ → ℝ → ℝ) (b k l r : ℝ) :
    t.fold (fun x y => b * d x y + k * (y-x)) l r = b * t.fold d l r + k * (r-l) := by
  induction t generalizing l r with
  | leaf => rfl
  | node i c ih =>
    simp only [PTree.fold,ih,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [(S i).telescope (fun x => x) l r]

theorem bias_le (hlr : l < r) (hL : L ∈ t.marks l r) (hU : U ∈ t.marks l r)
    (hL₀ : L ≤ 0) (hU₁ : 1 ≤ U) (hs : 0 < s) :
    s^3 / 12 * t.fold localCube l r ≤ t.fold (selected L U s w) l r := by
  have eq := scale_charge t localCube (s^3/12) 0 l r
  simp only [zero_mul,add_zero] at eq
  rw [← eq]
  apply t.fold_order
  intro e he
  have h := (t.inside hlr he).2.1
  have hn : 0 ≤ selected L U s w e.1 e.2 := selected_nonneg hs h
  rcases t.gap hlr he hL with hx|hx
  · rcases t.gap hlr he hU with hy|hy
    · have hy' := hU₁.trans hy
      simpa only [localCube,outside hy' zero_le_one,outside (hy'.trans h.le) zero_le_one,
        sub_self,zero_pow (by decide : 3 ≠ 0),mul_zero] using hn
    have hcap : cap 0 1 e.2 - cap 0 1 e.1 ≤ e.2-e.1 := by
      unfold cap
      grind
    have hpos : cap 0 1 e.1 ≤ cap 0 1 e.2 :=
      min_le_min le_rfl (max_le_max le_rfl h.le)
    simp only [selected,hx,hy,and_self,ite_true,cost]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hpos) hcap 3)
      (by positivity : 0 ≤ s^3/12)).trans (le_add_of_nonneg_right
        (div_nonneg (sq_nonneg _) (mul_pos hs (sub_pos.mpr h)).le))
  · have hx' := hx.trans hL₀
    simpa only [localCube,before hx' zero_le_one,before (h.le.trans hx') zero_le_one,
      sub_self,zero_pow (by decide : 3 ≠ 0),mul_zero] using hn

theorem target_le {g : ℝ} (hg : 0 < g) (hη : 0 < η) (hs : η ≤ s)
    (hm : 0 < m) (hw : ∀ e ∈ u.bins 0 1, m ≤ e.2-e.1)
    (hd : 4 * δ^2 ≤ g * η * m^2)
    (h : ∀ x ∈ u.marks 0 1, |w x| ≤ δ) :
    u.fold (cost s w) 0 1 ≤ s^3 / 12 * u.fold cube 0 1 + g := by
  have eq := scale_charge u cube (s^3/12) g 0 1
  rw [sub_zero,mul_one] at eq
  rw [← eq]
  apply u.fold_order
  intro e he
  have h₁ := abs_le.mp (h e.1 (Or.inr (Or.inr ⟨e,he,Or.inl rfl⟩)))
  have h₂ := abs_le.mp (h e.2 (Or.inr (Or.inr ⟨e,he,Or.inr rfl⟩)))
  have he' := hw e he
  have hp := hm.trans_le he'
  have inc : (w e.2 - w e.1)^2 ≤ 4 * δ^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*δ-(w e.2-w e.1))
      (by linarith : 0 ≤ 2*δ+(w e.2-w e.1))]
  apply add_le_add le_rfl
  rw [div_le_iff₀ (mul_pos (hη.trans_le hs) hp)]
  calc
    _ ≤ _ := inc.trans hd
    _ ≤ g * s * (e.2-e.1)^2 := mul_le_mul
      (mul_le_mul_of_nonneg_left hs hg.le) (pow_le_pow_left₀ hm.le he' 2)
      (sq_nonneg _) (mul_pos hg (hη.trans_le hs)).le
    _ = _ := by ring

/-- Flat at height H away from the target marks and zero off the window. -/
def tent (K : Set ℝ) (a H x : ℝ) : ℝ :=
  H * min 1 (Metric.infDist (cap 0 1 x) K / a)

theorem continuous_tent (K : Set ℝ) (a H : ℝ) : Continuous (tent K a H) := by
  have h : Continuous (cap 0 1) := by unfold cap; fun_prop
  exact continuous_const.mul (continuous_const.min
    (((Metric.continuous_infDist_pt K).comp h).div_const a))

theorem tent_zero {K : Set ℝ} {a H x : ℝ} (h : cap 0 1 x ∈ K) :
    tent K a H x = 0 := by
  simp [tent,Metric.infDist_zero_of_mem h]

theorem tent_far {a H : ℝ} (ha : 0 < a) (hz : z ∈ Icc (0:ℝ) 1)
    (h : ∀ x ∈ u.marks 0 1, a ≤ |x-z|) :
    tent (u.marks 0 1) a H z = H := by
  have hne : (u.marks 0 1).Nonempty := ⟨0,Or.inl rfl⟩
  have hh : a ≤ Metric.infDist z (u.marks 0 1) := by
    apply (Metric.le_infDist hne).mpr
    intro x hx
    rw [Real.dist_eq,abs_sub_comm]
    exact h x hx
  rw [tent,inside hz.1 hz.2,min_eq_left ((one_le_div ha).mpr hh),mul_one]

/-- A single tent and tolerance work for all containing roots, selected
ranges of physical length at most R, and target lengths in [η,1]. -/
def Separates (S : ι → Pattern) (u : PTree T) (η R : ℝ) : Prop :=
  ∃ a > (0:ℝ), ∃ H > (0:ℝ), ∃ δ > (0:ℝ), ∃ g > (0:ℝ),
    ∀ (s l r L U : ℝ) (t : PTree S) (w : ℝ → ℝ),
    η ≤ s → s ≤ 1 → l ≤ L → L ≤ 0 → 1 ≤ U → U ≤ r → s * (U-L) ≤ R →
    L ∈ t.marks l r → U ∈ t.marks l r →
    (∀ x ∈ Icc L U, |w x - tent (u.marks 0 1) a H x| ≤ δ) →
    u.fold (cost s w) 0 1 + g ≤ t.fold (selected L U s w) l r

theorem separate {R : ℝ} (h : ¬ Visible S (u.marks 0 1)) (hη : 0 < η) (hR : 0 < R) :
    Separates S u η R := by
  obtain ⟨a,ha,ρ,hρ,alt⟩ := invisible_gap h
  obtain ⟨m,hm,hw⟩ := u.min_width
  let g := η^3 * ρ / 24
  have hg : 0 < g := by unfold g; positivity
  obtain ⟨δ,hd,hδ⟩ := exists_between (lt_min zero_lt_one
    (by positivity : 0 < g * η * m^2 / 4))
  have small : 4 * δ^2 ≤ g * η * m^2 := by
    obtain ⟨a₁,a₂⟩ := lt_min_iff.mp hδ
    nlinarith
  let H := R + 2*δ + |u.fold cube 0 1|/12 + 2*g
  have hH : 0 < H := by unfold H; positivity
  refine ⟨a,ha,H,hH,δ,hd,g,hg,?_⟩
  intro s l r L U t w hs hs₁ hl hL₀ hU₁ hr hR' hL hU near
  have hs₀ := hη.trans_le hs
  have hlr : l < r := by linarith
  have low : ∀ x ∈ u.marks 0 1, |w x| ≤ δ := by
    intro x hx
    obtain ⟨hx₀,hx₁⟩ := u.marks_in hx
    have hx' : cap 0 1 x ∈ u.marks 0 1 := by rwa [inside hx₀ hx₁]
    simpa only [tent_zero hx',sub_zero] using near x ⟨hL₀.trans hx₀,hx₁.trans hU₁⟩
  have upper := target_le hg hη hs hm hw small low
  rcases alt l r (hl.trans hL₀) (hU₁.trans hr) t with ⟨z,hz,far⟩|bias
  · have hz' : z ∈ Icc (0:ℝ) 1 ∧ z ∈ t.marks l r := by
      rcases hz with h₀|h₁|h'
      · have f := far 0 (Or.inl rfl)
        simp [h₀] at f
        exact (ha.not_ge f).elim
      · have f := far 1 (Or.inr (Or.inl rfl))
        simp [h₁] at f
        exact (ha.not_ge f).elim
      · exact h'
    have hLz := hL₀.trans hz'.1.1
    have hzU := hz'.1.2.trans hU₁
    have left : cap 0 1 L ∈ u.marks 0 1 := Or.inl (before hL₀ zero_le_one)
    have smallL := near L ⟨le_rfl,hLz.trans hzU⟩
    rw [tent_zero left,sub_zero] at smallL
    have largeZ := near z ⟨hLz,hzU⟩
    rw [tent_far ha hz'.1 far] at largeZ
    have wb : s^3 / 12 * u.fold cube 0 1 ≤ |u.fold cube 0 1|/12 := by
      have hh : s^3 ≤ 1 := pow_le_one₀ hs₀.le hs₁
      nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (u.fold cube 0 1))
        (by positivity : 0 ≤ s^3),mul_le_mul_of_nonneg_right hh (abs_nonneg (u.fold cube 0 1))]
    apply le_trans _ (noise_le hlr hl hr hL hz'.2 hLz hzU hs₀)
    unfold H at largeZ
    linarith only [upper,wb,(abs_le.mp smallL).2,(abs_le.mp largeZ).1,
      mul_le_mul_of_nonneg_left (sub_le_sub hzU (le_refl L)) hs₀.le,hR',hR,hg,
      abs_nonneg (u.fold cube 0 1)]
  · apply le_trans _ (bias_le hlr hL hU hL₀ hU₁ hs₀)
    unfold g at *
    linarith only [upper,mul_le_mul_of_nonneg_left bias (by positivity : 0 ≤ s^3),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le hs 3) hρ.le]

/-- Concrete example from section 7: an iterated partition using
halving and thirds can beat every halving tree on a whole path tube. -/
theorem third_separation :
    ∃ u : PTree Third.menu, ∀ η R : ℝ, 0 < η → 0 < R → Separates Third.half u η R := by
  have h := Third.iterates_fail
  unfold Sees at h
  push Not at h
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun _ _ hη hR => separate hu hη hR⟩

#print axioms separate
#print axioms third_separation

end OracleCount.Patterns.Window
