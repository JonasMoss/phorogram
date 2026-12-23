module

public import GridCounts.Seq
public import Count.LowerBlock

/-! On a good block every fitted height is within a constant over T of the
density. Heights of adjacent bins of a minimizer increase, by at most the sum of
the two widths. So one height that is far from the density makes all heights of
the block far from it, and then the loss is too large. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

variable {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ} {T : ℝ}

/-- The fitted height of bin i. -/
def seqHeight (X : Fin n → ℝ) (G : ℕ) (g : ℕ → ℕ) (i : ℕ) : ℝ :=
  sampleHeight X ((g i:ℝ)/G) ((g (i+1):ℝ)/G)

theorem seqHeight_eq (X : Fin n → ℝ) (hn : 0 < n) (hG : 0 < G) (s : GridSeq B G m g) {i : ℕ}
    (hi : i < m) : seqHeight X G g i =
      (G:ℝ)/n*(((gridCum X G (g (i+1)):ℝ) - gridCum X G (g i))/((g (i+1):ℝ)-g i)) := by
  have hlt := s.lt i hi
  have h1 : (0:ℝ) < (g (i+1):ℝ)-g i := sub_pos.mpr (by exact_mod_cast hlt)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  rw [seqHeight,sampleHeight,grid_mass X hlt.le,← sub_div]
  field_simp

/-- Adjacent heights increase, by at most the two widths. -/
theorem height_step (hn : 0 < n) (hG : 0 < G) (hB : GridMinimizer X G B) (s : GridSeq B G m g)
    {i : ℕ} (hi : i+1 < m) : 0 ≤ seqHeight X G g (i+1) - seqHeight X G g i ∧
      seqHeight X G g (i+1) - seqHeight X G g i ≤ ((g (i+2):ℝ) - g i)/G := by
  have h1 := s.lt i (by omega)
  have h2 := s.lt (i+1) hi
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hgain := hB.join_gain (s.mem i (by omega)) (s.mem (i+1) hi)
  obtain ⟨h3,h4⟩ := (grid_gain X hn hG h1 h2).2.mp hgain
  have hq : (0:ℝ) < (g (i+1):ℝ)-g i := sub_pos.mpr (by exact_mod_cast h1)
  have hq' : (0:ℝ) < (g (i+1+1):ℝ)-g (i+1) := sub_pos.mpr (by exact_mod_cast h2)
  rw [seqHeight_eq X hn hG s hi,seqHeight_eq X hn hG s (by omega : i < m)]
  set k := (gridCum X G (g (i+1)):ℝ) - gridCum X G (g i)
  set k' := (gridCum X G (g (i+1+1)):ℝ) - gridCum X G (g (i+1))
  have e : (g (i+2):ℝ) - g i = ((g (i+1):ℝ)-g i) + ((g (i+1+1):ℝ)-g (i+1)) := by ring
  rw [e]
  set q := (g (i+1):ℝ)-g i
  set q' := (g (i+1+1):ℝ)-g (i+1)
  have e2 : (G:ℝ)/n*(k'/q') - (G:ℝ)/n*(k/q) = G*(k'*q-k*q')/(n*q*q') := by field_simp
  rw [e2]
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) hG']
  calc G*(k'*q-k*q')*G ≤ G*((n:ℝ)/G^2*q*q'*(q+q'))*G := by gcongr
    _ = _ := by field_simp

theorem height_steps (hn : 0 < n) (hG : 0 < G) (hB : GridMinimizer X G B) (s : GridSeq B G m g)
    {i j : ℕ} (hij : i ≤ j) (hj : j < m) : 0 ≤ seqHeight X G g j - seqHeight X G g i ∧
      seqHeight X G g j - seqHeight X G g i ≤ (((g (j+1):ℝ) - g i) + ((g j:ℝ) - g i))/G := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  induction j, hij using Nat.le_induction with
  | base =>
    have : (g i:ℝ) ≤ g (i+1) := by exact_mod_cast (s.lt i hj).le
    exact ⟨by rw [sub_self],by rw [sub_self,sub_self]; exact div_nonneg (by linarith) hG'.le⟩
  | succ j hij ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    obtain ⟨h3,h4⟩ := height_step hn hG hB s hj
    refine ⟨by linarith,?_⟩
    have e : ((g (j+1+1):ℝ) - g i + ((g (j+1):ℝ) - g i))/G =
      (((g (j+1):ℝ) - g i) + ((g j:ℝ) - g i))/G + ((g (j+2):ℝ) - g j)/G := by ring
    rw [e]; linarith

/-- Two bins between l and r have heights within twice the distance. -/
theorem inside_heights (hn : 0 < n) (hG : 0 < G) (hB : GridMinimizer X G B) {l r : ℝ}
    {e f : ℝ × ℝ} (he : e ∈ insideBins B l r) (hf : f ∈ insideBins B l r) :
    |sampleHeight X e.1 e.2 - sampleHeight X f.1 f.2| ≤ 2*(r-l) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨m,g,s⟩ := hB.valid.gridSeq hG
  obtain ⟨he,he1,he2⟩ := Finset.mem_filter.mp he
  obtain ⟨hf,hf1,hf2⟩ := Finset.mem_filter.mp hf
  obtain ⟨i,hi,rfl⟩ := s.all e he
  obtain ⟨j,hj,rfl⟩ := s.all f hf
  change |seqHeight X G g i - seqHeight X G g j| ≤ _
  have key {i j : ℕ} (hij : i ≤ j) (hj : j < m) (h1 : l ≤ (g i:ℝ)/G) (h2 : (g (j+1):ℝ)/G ≤ r) :
      |seqHeight X G g j - seqHeight X G g i| ≤ 2*(r-l) := by
    obtain ⟨h3,h4⟩ := height_steps hn hG hB s hij hj
    rw [abs_of_nonneg h3]
    have h5 : (g j:ℝ)/G ≤ (g (j+1):ℝ)/G :=
      div_le_div_of_nonneg_right (by exact_mod_cast (s.lt j hj).le) hG'.le
    refine h4.trans ?_
    rw [add_div,sub_div,sub_div]
    linarith
  rcases le_total i j with hij|hij
  · rw [abs_sub_comm]; exact key hij hj he1 hf2
  · exact key hij hi hf1 he2

/-- The widths of the bins between two knots cover the interval. -/
theorem inside_widths {allowed : ℝ → Prop} (h : PartitionOn allowed B) {l r : ℝ} (hl : 0 ≤ l)
    (hlr : l ≤ r) (hr : r ≤ 1) (hk : IsKnot B l) (hk' : IsKnot B r) :
    r-l ≤ ∑ e ∈ insideBins B l r, (e.2-e.1) := by
  have hsub : Ico l r ⊆ ⋃ e ∈ insideBins B l r, Ico e.1 e.2 := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := h.covers x ⟨hl.trans hx.1,hx.2.trans_le hr⟩
    refine mem_iUnion₂.mpr ⟨e,Finset.mem_filter.mpr ⟨he,?_,hk' e he (hxe.1.trans_lt hx.2)⟩,hxe⟩
    exact le_of_not_gt fun hel => hxe.2.not_ge ((hk e he hel).trans hx.1)
  have h1 : volume.real (Ico l r) ≤ volume.real (⋃ e ∈ insideBins B l r, Ico e.1 e.2) :=
    measureReal_mono hsub (by
      refine ne_of_lt ((measure_biUnion_finset_le _ _).trans_lt ?_)
      exact ENNReal.sum_lt_top.mpr fun e _ => by simp)
  have h2 := h1.trans (measureReal_biUnion_finset_le _ _)
  rw [Real.volume_real_Ico_of_le hlr] at h2
  refine h2.trans_eq (Finset.sum_congr rfl fun e he => ?_)
  exact Real.volume_real_Ico_of_le (h.proper e (Finset.mem_filter.mp he).1).2.1.le

/-- A height at distance c from the density costs c^2 per unit of length. -/
theorem far_loss {l r c : ℝ} (hlr : l < r) (hc : 0 ≤ c)
    (h : ∀ x ∈ Icc l r, c ≤ |density x - sampleHeight X l r|) : c^2*(r-l) ≤ sampleLoss X l r := by
  unfold sampleLoss binLoss
  have h1 : ∫ _ in l..r, c^2 ≤ ∫ x in l..r, (density x - sampleMass X l r/(r-l))^2 := by
    refine intervalIntegral.integral_mono_on hlr.le intervalIntegrable_const ?_ ?_
    · unfold density
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro x hx
      rw [← sq_abs (density x - _)]
      exact pow_le_pow_left₀ hc (h x hx) 2
  rw [intervalIntegral.integral_const,smul_eq_mul] at h1
  linarith

theorem density_near {x y l r : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    |density x - density y| ≤ r-l := by
  unfold density
  rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

/-- Every height between two knots with small loss is close to the density. -/
theorem heights_near (hn : 0 < n) (hG : 0 < G) (hT : 0 < T) (hnT : (n:ℝ) = T^3)
    (hB : GridMinimizer X G B) {l r d : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hk : IsKnot B l) (hk' : IsKnot B r) (hd : 0 < d) (hd1 : d ≤ 1) (hw : d ≤ T*(r-l))
    (hcost : (n:ℝ)*totalLoss X (insideBins B l r) ≤ 26*d^3) {e : ℝ × ℝ}
    (he : e ∈ insideBins B l r) {x : ℝ} (hx : x ∈ Icc e.1 e.2) :
    |sampleHeight X e.1 e.2 - density x| ≤ 6/T + 3*(r-l) := by
  by_contra! hfar
  have hin {f : ℝ × ℝ} (hf : f ∈ insideBins B l r) {y : ℝ} (hy : y ∈ Icc f.1 f.2) : y ∈ Icc l r :=
      by
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hf
    exact ⟨h1.trans hy.1,hy.2.trans h2⟩
  have hall : ∀ f ∈ insideBins B l r, (6/T)^2*(f.2-f.1) ≤ sampleLoss X f.1 f.2 := by
    intro f hf
    refine far_loss (hB.valid.proper f (Finset.mem_filter.mp hf).1).2.1 (by positivity) ?_
    intro y hy
    have h1 := inside_heights hn hG hB he hf
    have h2 := density_near (hin he hx) (hin hf hy)
    have h3 := abs_sub_le (sampleHeight X e.1 e.2) (sampleHeight X f.1 f.2) (density x)
    have h4 := abs_sub_le (sampleHeight X f.1 f.2) (density y) (density x)
    rw [abs_sub_comm (density y) (density x)] at h4
    rw [abs_sub_comm (density y)]
    linarith
  have hsum := Finset.sum_le_sum hall
  rw [← Finset.mul_sum] at hsum
  have h1 := (mul_le_mul_of_nonneg_left (inside_widths hB.valid hl hlr.le hr hk hk')
    (sq_nonneg (6/T))).trans hsum
  have h2 := (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)).trans hcost
  have h3 : (n:ℝ)*((6/T)^2*(r-l)) = 36*(T*(r-l)) := by rw [hnT]; field_simp; ring
  rw [h3] at h2
  have h4 : d^3 ≤ d := by nlinarith [sq_nonneg d,mul_pos hd hd]
  linarith

/-- The two buffer knots with an upper bound for the right one as well. -/
theorem buffer_knots {allowed : ℝ → Prop} {ε H L p d γ ρ η c : ℝ}
    (h : NearFit X allowed B ε) (a : BufferParams η H L d ρ γ)
    (b : FlatBlock X T c H L p d γ) (hall : ∀ x, OnGrid G x → allowed x)
    (hG : 0 < G) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hmesh : 2*T/(G:ℝ) ≤ ρ/2) (htol : (n:ℝ)*ε ≤ d^3) :
    ∃ l r, 0 ≤ l ∧ l < r ∧ r ≤ 1 ∧ IsKnot B l ∧ IsKnot B r ∧
      p-4*L ≤ T*cdf l ∧ T*cdf l < p ∧ p+2*d < T*cdf r ∧ T*cdf r ≤ p+2*d+4*L ∧
      |empZ X T c l| ≤ γ ∧ (n:ℝ)*totalLoss X (insideBins B l r) ≤ 26*d^3 := by
  have hm : 2*T/(G:ℝ) ≤ 1 := by linarith only [hmesh,a.small,a.hd1]
  have he : (n:ℝ)*ε ≤ 1 := by linarith only [htol,a.cheap]
  have hL : 0 ≤ L := by linarith only [a.wide,a.height]
  have hd := a.hd
  obtain ⟨l,hl,hk,hl₁,hl₂⟩ := h.force_knot hall hG hT hn hm he a.height a.wide
    b.left (by linarith only [b.right,hL,hd]) (b.guard _ ⟨by linarith, by linarith⟩)
  obtain ⟨r,hr,hk',hr₁,hr₂⟩ := h.force_knot hall hG hT hn hm he a.height a.wide
    (by linarith only [b.left,hL,hd]) b.right (b.guard _ ⟨by linarith, by linarith⟩)
  have hlp : T*cdf l < p := by linarith only [hl₂]
  have hlr : l < r :=
    (strictMonoOn_cdf.lt_iff_lt (Ioo_subset_Icc_self hl) (Ioo_subset_Icc_self hr)).mp
      (lt_of_mul_lt_mul_left (by linarith only [hlp,hr₁,hd]) hT.le)
  obtain ⟨C,hC,hcost⟩ := b.competitor a hall hG hT hn hmesh hl.1.le hr.2.le hlr
    (hk.allowed h.valid ⟨hl.1.le,hl.2⟩) (hk'.allowed h.valid ⟨hr.1.le,hr.2⟩)
    ⟨hl₁.le,hlp.le⟩ ⟨hr₁.le,hr₂.le⟩
  refine ⟨l,r,hl.1.le,hlr,hr.2.le,hk,hk',hl₁.le,hlp,hr₁,hr₂.le,
    b.flat l (Ioo_subset_Icc_self hl) (.inl ⟨hl₁.le,hlp.le⟩),?_⟩
  have hrpl := h.replace_loss hl.1.le hlr hr.2.le hk hk' hC
  linarith only [mul_le_mul_of_nonneg_left hrpl (Nat.cast_nonneg n),hcost,htol]

/-- The bin of an observation in the central window has height close to the density. -/
theorem block_height (hn : 0 < n) (hG : 0 < G) (hT : 0 < T) (hnT : (n:ℝ) = T^3)
    (hB : GridMinimizer X G B) {l r p d L : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hk : IsKnot B l) (hk' : IsKnot B r) (hd : 0 < d) (hd1 : d ≤ 1)
    (h1 : p-4*L ≤ T*cdf l) (h2 : T*cdf l < p) (h3 : p+2*d < T*cdf r) (h4 : T*cdf r ≤ p+2*d+4*L)
    (hcost : (n:ℝ)*totalLoss X (insideBins B l r) ≤ 26*d^3) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1)
    (ht : T*cdf x ∈ Ioc p (p+d)) :
    ∃ e ∈ B, x ∈ Ico e.1 e.2 ∧ |sampleHeight X e.1 e.2 - density x| ≤ (48*L+18)/T := by
  obtain ⟨e,he,hxe⟩ := hB.valid.covers x hx
  have hlx : l < x := (strictMonoOn_cdf.lt_iff_lt ⟨hl,hlr.le.trans hr⟩ (Ico_subset_Icc_self hx)).mp
    (lt_of_mul_lt_mul_left (h2.trans ht.1) hT.le)
  have hxr : x < r := (strictMonoOn_cdf.lt_iff_lt (Ico_subset_Icc_self hx) ⟨hl.trans hlr.le,hr⟩).mp
    (lt_of_mul_lt_mul_left (by linarith only [ht.2,h3,hd]) hT.le)
  have hin : e ∈ insideBins B l r := by
    refine Finset.mem_filter.mpr ⟨he,?_,hk' e he (hxe.1.trans_lt hxr)⟩
    exact le_of_not_gt fun hel => hxe.2.not_ge ((hk e he hel).trans hlx.le)
  have hc : cdf r - cdf l = (r-l)*(1+r+l)/2 := by unfold cdf; ring
  have hrl : 0 < r-l := sub_pos.mpr hlr
  have h5 : cdf r - cdf l ≤ 3/2*(r-l) := by rw [hc]; nlinarith
  have h6 : (r-l)/2 ≤ cdf r - cdf l := by rw [hc]; nlinarith
  have h7 := mul_le_mul_of_nonneg_left h5 hT.le
  have h8 := mul_le_mul_of_nonneg_left h6 hT.le
  have h := heights_near hn hG hT hnT hB hl hlr hr hk hk' hd hd1 (by linarith) hcost hin
    (Ico_subset_Icc_self hxe)
  refine ⟨e,he,hxe,h.trans ?_⟩
  rw [le_div_iff₀ hT,add_mul,div_mul_cancel₀ _ hT.ne']
  linarith

end OracleCount.GridFine
