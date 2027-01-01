import LossWeight.Density

/-! # The weighted loss: infima, measurability and joining blocks

The three infima are over all partitions, over partitions with at most K bins, and with a price t
for each bin. All are measurable, since partitions with knots in a countable set are enough.
`join_blocks` joins partitions of blocks on which v is nearly constant. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk SharpCount AlmostSure Budget

variable {v f g : ℝ → ℝ} {a b t l r δ : ℝ} {n K : ℕ} {B : Bins}

/-- The best weighted loss over all partitions into bins. -/
def oracleW {n : ℕ} (v f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  ⨅ B : {B : Bins // FreePartition B}, lossW v f X B

/-- The best weighted loss with at most K bins. -/
def budgetW {n : ℕ} (v f : ℝ → ℝ) (X : Fin n → ℝ) (K : ℕ) : ℝ :=
  ⨅ B : {B : Bins // FreePartition B ∧ B.card ≤ K}, lossW v f X B

/-- The best value of n times the weighted loss plus t for each bin. -/
def pricedW {n : ℕ} (v f : ℝ → ℝ) (t : ℝ) (X : Fin n → ℝ) : ℝ :=
  ⨅ B : {B : Bins // FreePartition B}, (n * lossW v f X B + t * B.1.card)

/-- n times the weighted loss of one bin. -/
def costW (v f : ℝ → ℝ) (n : ℕ) (w : Batch) (e : ℝ × ℝ) : ℝ :=
  n * ∫ x in e.1..e.2, v x * (f x - cnt w e.1 e.2 / (n * (e.2 - e.1))) ^ 2

/-! ### The loss -/

theorem lossW_nonneg (hv : Weight v a b) (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) :
    0 ≤ lossW v f X B :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun x =>
    mul_nonneg (hv.pos' x).le (sq_nonneg _)

theorem lossW_ext (v f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) :
    lossW v (ext f) X B = lossW v f X B := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [ext_eq hx]

theorem lossW_congr {v' : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, v x = v' x) (f : ℝ → ℝ) (X : Fin n → ℝ)
    (B : Bins) : lossW v f X B = lossW v' f X B := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [h x hx]

theorem errW_int (hv : Weight v a b) (hf : Continuous f) (X : Fin n → ℝ) (hB : FreePartition B)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    IntervalIntegrable (fun x => v x * (histogram X B x - f x)^2) volume l r :=
  (hist_err_int hf X hB hl hlr hr).continuousOn_mul hv.cont.continuousOn

theorem lossW_mono {v' : ℝ → ℝ} {a' b' : ℝ} (hv : Weight v a b) (hv' : Weight v' a' b')
    (hf : Continuous f) (X : Fin n → ℝ) (hB : FreePartition B) (h : ∀ x, v x ≤ v' x) :
    lossW v f X B ≤ lossW v' f X B :=
  intervalIntegral.integral_mono_on zero_le_one (errW_int hv hf X hB le_rfl zero_le_one le_rfl)
    (errW_int hv' hf X hB le_rfl zero_le_one le_rfl) fun x _ =>
      mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

theorem lossW_smul (c : ℝ) (v f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) :
    lossW (fun x => c * v x) f X B = c * lossW v f X B := by
  simp only [lossW, mul_assoc, intervalIntegral.integral_const_mul]

theorem lossW_le (hv : Weight v a b) (hf : Continuous f) (X : Fin n → ℝ) (hB : FreePartition B) :
    lossW v f X B ≤ b * histLoss f X B := by
  rw [histLoss, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one (errW_int hv hf X hB le_rfl zero_le_one le_rfl)
    ((hist_err_int hf X hB le_rfl zero_le_one le_rfl).const_mul b) fun x _ =>
      mul_le_mul_of_nonneg_right (hv.le x) (sq_nonneg _)

theorem sum_costW (hv : Weight v a b) (hf : Continuous f) (hn : 0 < n) (X : Fin n → ℝ)
    (hB : FreePartition B) : ∑ e ∈ B, costW v f n (draw n X) e = n * lossW v f X B := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h := (hB.integrate X (fun c z => v z * (c - f z)^2)
    fun c => hv.cont.mul ((continuous_const.sub hf).pow 2)).2
  rw [lossW, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [costW, cnt_draw, mul_div_mul_left _ _ hn']
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [sampleHeight]
  ring

/-- On an interval where v ≤ (1+δ) w the weighted cost is at most (1+δ) w times the cost. -/
theorem costW_le (hv : Weight v a b) (hf : Continuous f) (n : ℕ) (w : Batch) {c : ℝ} {e : ℝ × ℝ}
    (he : e.1 ≤ e.2) (h : ∀ x ∈ Icc e.1 e.2, v x ≤ c) :
    costW v f n w e ≤ c * binCost f n w e := by
  rw [costW, binCost, mul_left_comm, ← intervalIntegral.integral_const_mul c]
  have h1 (d : ℝ) : Continuous fun x => (f x - d)^2 := (hf.sub continuous_const).pow 2
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on he
    ((hv.cont.mul (h1 _)).intervalIntegrable (μ := volume) _ _)
    (((h1 _).const_mul c).intervalIntegrable (μ := volume) _ _)
    fun x hx => mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)) n.cast_nonneg

/-! ### The infima -/

variable {X : Fin n → ℝ}

theorem oracleW_le (hv : Weight v a b) (f : ℝ → ℝ) (X : Fin n → ℝ) (hB : FreePartition B) :
    oracleW v f X ≤ lossW v f X B :=
  ciInf_le ⟨0, forall_mem_range.2 fun C : {B : Bins // FreePartition B} =>
    lossW_nonneg hv f X C.1⟩ ⟨B, hB⟩

theorem oracleW_nonneg (hv : Weight v a b) (f : ℝ → ℝ) (X : Fin n → ℝ) : 0 ≤ oracleW v f X :=
  le_ciInf fun B => lossW_nonneg hv f X B.1

theorem budgetW_le (hv : Weight v a b) (f : ℝ → ℝ) (X : Fin n → ℝ) (hB : FreePartition B)
    (hK : B.card ≤ K) : budgetW v f X K ≤ lossW v f X B :=
  ciInf_le ⟨0, forall_mem_range.2 fun C : {B : Bins // FreePartition B ∧ B.card ≤ K} =>
    lossW_nonneg hv f X C.1⟩ ⟨B, hB, hK⟩

theorem budgetW_nonneg (hv : Weight v a b) (f : ℝ → ℝ) (X : Fin n → ℝ) (K : ℕ) :
    0 ≤ budgetW v f X K :=
  Real.iInf_nonneg fun B => lossW_nonneg hv f X B.1

theorem pricedW_le (hv : Weight v a b) (f : ℝ → ℝ) (ht : 0 ≤ t) (X : Fin n → ℝ)
    (hB : FreePartition B) : pricedW v f t X ≤ n * lossW v f X B + t * B.card :=
  ciInf_le ⟨0, forall_mem_range.2 fun C : {B : Bins // FreePartition B} => by
    have := lossW_nonneg hv f X C.1; positivity⟩ ⟨B, hB⟩

theorem pricedW_nonneg (hv : Weight v a b) (f : ℝ → ℝ) (ht : 0 ≤ t) (X : Fin n → ℝ) :
    0 ≤ pricedW v f t X :=
  le_ciInf fun B => by have := lossW_nonneg hv f X B.1; positivity

theorem pricedW_near (v f : ℝ → ℝ) (t : ℝ) (X : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, FreePartition B ∧ n * lossW v f X B + t * B.card ≤ pricedW v f t X + ε := by
  obtain ⟨B, h⟩ := exists_lt_of_ciInf_lt (show pricedW v f t X < pricedW v f t X + ε by linarith)
  exact ⟨B.1, B.2, h.le⟩

theorem pricedW_zero (v f : ℝ → ℝ) (X : Fin n → ℝ) : pricedW v f 0 X = n * oracleW v f X := by
  simp only [pricedW, oracleW, zero_mul, add_zero]
  exact (Real.mul_iInf_of_nonneg n.cast_nonneg _).symm

/-! ### Measurability -/

theorem costW_expand (hv : Weight v a b) (hf : Continuous f) (l r h : ℝ) :
    (∫ x in l..r, v x * (f x - h)^2) = (prim (fun x => v x * f x ^ 2) r -
      prim (fun x => v x * f x ^ 2) l) - 2*h*(prim (fun x => v x * f x) r -
        prim (fun x => v x * f x) l) + (prim v r - prim v l) * h^2 := by
  have c1 : Continuous fun x => v x * f x ^ 2 := hv.cont.mul (hf.pow 2)
  have c2 : Continuous fun x => v x * f x := hv.cont.mul hf
  have i1 := c1.intervalIntegrable (μ := volume) l r
  have i2 := (c2.const_mul (2*h)).intervalIntegrable (μ := volume) l r
  have i3 := (hv.cont.mul_const (h^2)).intervalIntegrable (μ := volume) l r
  rw [prim_sub c1, prim_sub c2, prim_sub hv.cont, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub i1 i2,
    ← intervalIntegral.integral_add (i1.sub i2) i3]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

theorem costW_tendsto (hv : Weight v a b) (hf : Continuous f) (hn : 0 < n) (w : Batch)
    {y z : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 l)) (hz : Tendsto z atTop (𝓝 r))
    (hyl : ∀ᶠ i in atTop, y i ≤ l) (hzr : ∀ᶠ i in atTop, z i ≤ r)
    (hyz : ∀ᶠ i in atTop, y i ≤ z i) (hlr : l < r) :
    Tendsto (fun i => costW v f n w (y i, z i)) atTop (𝓝 (costW v f n w (l,r))) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hc : Tendsto (fun i => (cnt w (y i) (z i) : ℝ) / (n * (z i - y i))) atTop
      (𝓝 (cnt w l r / (n * (r - l)))) := by
    refine Tendsto.div (tendsto_const_nhds.congr' ?_) ((hz.sub hy).const_mul _)
      (mul_ne_zero hn' (sub_pos.mpr hlr).ne')
    filter_upwards [cnt_left w hy hz hyl hzr hyz hlr.le] with i hi
    exact congrArg (Nat.cast (R := ℝ)) hi.symm
  have hp {φ : ℝ → ℝ} (h : Continuous φ) :
      Tendsto (fun i => prim φ (z i) - prim φ (y i)) atTop (𝓝 (prim φ r - prim φ l)) :=
    (((prim_cont h).tendsto r).comp hz).sub (((prim_cont h).tendsto l).comp hy)
  simp only [costW, costW_expand hv hf]
  exact (((hp (hv.cont.mul (hf.pow 2))).sub ((hc.const_mul 2).mul (hp (hv.cont.mul hf)))).add
    ((hp hv.cont).mul (hc.pow 2))).const_mul _

/-- A partition can be moved to knots in a countable set. Its loss changes little. -/
theorem lossW_shift (hv : Weight v a b) (hf : Continuous f) (hn : 0 < n) (X : Fin n → ℝ)
    (hB : FreePartition B) {y : ℝ} (hy : lossW v f X B < y) :
    ∃ P ∈ Threshold.pinRatBins 0 1, FreePartition P ∧ P.card ≤ B.card ∧ lossW v f X P < y := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hP := PartOn.free.mpr hB
  have h := ratShift_left 0 1
  have hle (x : ℝ) : ∀ᶠ G : ℕ in atTop, ratShift 0 1 G x ≤ x := h.le.mono fun i hi => hi x
  let S : Finset ℝ := insert 0 (insert 1 (knotSet B))
  have ma : (0:ℝ) ∈ (S : Set ℝ) := by simp [S]
  have mb : (1:ℝ) ∈ (S : Set ℝ) := by simp [S]
  have mk : ∀ x ∈ knotSet B, x ∈ (S : Set ℝ) := fun x hx => by simp [S, hx]
  have hcost : Tendsto (fun G : ℕ => ∑ e ∈ B,
      costW v f n (draw n X) (ratShift 0 1 G e.1, ratShift 0 1 G e.2)) atTop
      (𝓝 (∑ e ∈ B, costW v f n (draw n X) e)) := by
    refine tendsto_finsetSum _ fun e he => ?_
    have hlt := (hP.proper e he).2.1
    exact costW_tendsto hv hf hn _ (h.lim _) (h.lim _) (hle _) (hle _)
      (((h.lim e.1).eventually_lt (h.lim e.2) hlt).mono fun i hi => hi.le) hlt
  rw [sum_costW hv hf hn X hB] at hcost
  obtain ⟨G, h1, h2⟩ := ((h.mono_on S).and (hcost.eventually_lt_const
    (mul_lt_mul_of_pos_left hy hn'))).exists
  have h3 : FreePartition (move (ratShift 0 1 G) B) := by
    have := hP.move zero_le_one h1 ma mb mk
    rw [h.left, h.right] at this
    exact PartOn.free.mp this
  refine ⟨_, Threshold.move_mem 0 1 G B, h3, Finset.card_image_le, ?_⟩
  refine lt_of_mul_lt_mul_left ?_ hn'.le
  rwa [← sum_costW hv hf hn X h3, move, Finset.sum_image (move_inj (h1.mono mk))]

theorem measurable_lossW (hv : Weight v a b) (hf : Continuous f) (hn : 0 < n)
    (hB : FreePartition B) : Measurable fun X : Fin n → ℝ => lossW v f X B := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (fun X : Fin n → ℝ => lossW v f X B) =
      fun X => (∑ e ∈ B, costW v f n (draw n X) e) / n := by
    funext X
    rw [sum_costW hv hf hn X hB, mul_div_cancel_left₀ _ hn']
  have hP := PartOn.free.mpr hB
  rw [h1]
  refine (Finset.measurable_sum _ fun e he => ?_).div_const _
  exact (measurable_of_countable fun c : ℕ => n * ∫ x in e.1..e.2,
    v x * (f x - c/(n*(e.2-e.1)))^2).comp (((cnt_region (hP.proper e he).1
      (hP.proper e he).2.2).mono (AlmostSure.region_le _ _) le_rfl).comp (measurable_draw n))

/-- An infimum over partitions whose number of bins lies in a set closed downwards. -/
theorem measurable_infW (hv : Weight v a b) (h : H1Density f) (hn : 0 < n) (ht : 0 ≤ t)
    {S : ℕ → Prop} (hS : ∀ i j, i ≤ j → S j → S i)
    (hne : Nonempty {B : Bins // FreePartition B ∧ S B.card}) :
    Measurable fun X : Fin n → ℝ => ⨅ B : {B : Bins // FreePartition B ∧ S B.card},
      (n * lossW v f X B + t * B.1.card) := by
  have hf := h.dens.cont
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [← lossW_ext v f]
  refine measurable_of_Iio fun y => ?_
  have h1 : (fun X : Fin n → ℝ => ⨅ B : {B : Bins // FreePartition B ∧ S B.card},
      (n * lossW v (ext f) X B + t * B.1.card)) ⁻¹' Iio y = ⋃ P ∈ Threshold.pinRatBins 0 1,
        {X | (FreePartition P ∧ S P.card) ∧ n * lossW v (ext f) X P + t * P.card < y} := by
    ext X
    have hb : BddBelow (range fun B : {B : Bins // FreePartition B ∧ S B.card} =>
        (n * lossW v (ext f) X B + t * B.1.card)) :=
      ⟨0, forall_mem_range.2 fun B => by have := lossW_nonneg hv (ext f) X B.1; positivity⟩
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hX
      obtain ⟨⟨B, hB, hSB⟩, h2⟩ := exists_lt_of_ciInf_lt hX
      have h3 : lossW v (ext f) X B < (y - t * B.card) / n := by
        rw [lt_div_iff₀' hn']; linarith
      obtain ⟨P, p1, p2, p3, p4⟩ := lossW_shift hv hf hn X hB h3
      refine ⟨P, p1, ⟨p2, hS _ _ p3 hSB⟩, ?_⟩
      rw [lt_div_iff₀' hn'] at p4
      have p5 : t * (P.card:ℝ) ≤ t * B.card :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast p3) ht
      linarith
    · rintro ⟨P, -, hP, h2⟩
      exact (ciInf_le hb ⟨P, hP⟩).trans_lt h2
  rw [h1]
  refine .biUnion (Threshold.pinRatBins_countable 0 1) fun P _ => ?_
  by_cases hP : FreePartition P ∧ S P.card
  · simp only [hP, and_self, true_and]
    exact measurableSet_lt (((measurable_lossW hv hf hn hP.1).const_mul _).add_const _)
      measurable_const
  · simp only [hP, false_and]
    exact .empty

theorem measurable_pricedW (hv : Weight v a b) (h : H1Density f) (hn : 0 < n) (ht : 0 ≤ t) :
    Measurable fun X : Fin n → ℝ => pricedW v f t X := by
  have h1 := measurable_infW hv h hn ht (S := fun _ => True) (fun _ _ _ _ => trivial)
    ⟨⟨_, one_bin_free, trivial⟩⟩
  have h2 (X : Fin n → ℝ) : pricedW v f t X = ⨅ B : {B : Bins // FreePartition B ∧ True},
      (n * lossW v f X B + t * B.1.card) :=
    Function.Surjective.iInf_congr (fun B : {B : Bins // FreePartition B} => ⟨B.1, B.2, trivial⟩)
      (fun B => ⟨⟨B.1, B.2.1⟩, rfl⟩) fun _ => rfl
  simpa only [h2] using h1

theorem measurable_budgetW (hv : Weight v a b) (h : H1Density f) (hn : 0 < n) (K : ℕ) :
    Measurable fun X : Fin n → ℝ => n * budgetW v f X K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have : IsEmpty {B : Bins // FreePartition B ∧ B.card ≤ 0} := by
      refine ⟨fun ⟨B, hB, h⟩ => ?_⟩
      obtain ⟨e, he, -⟩ := hB.covers 0 ⟨le_rfl, one_pos⟩
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp h)] at he
      exact Finset.notMem_empty _ he
    simp only [budgetW, Real.iInf_of_isEmpty]
    exact measurable_const
  have h1 := measurable_infW hv h hn le_rfl (S := fun i => i ≤ K) (fun _ _ h1 h2 => h1.trans h2)
    (budget_nonempty hK)
  simp only [zero_mul, add_zero, ← Real.mul_iInf_of_nonneg (n.cast_nonneg (α := ℝ))] at h1
  exact h1

/-! ### Blocks -/

/-- v changes by a small factor on short intervals. -/
theorem Weight.near (hv : Weight v a b) (hδ : 0 < δ) : ∃ ρ > 0, ∀ x ∈ Icc (0:ℝ) 1,
    ∀ y ∈ Icc (0:ℝ) 1, |x - y| ≤ ρ → v x ≤ (1+δ) * v y := by
  have h := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ) 1)
    hv.cont.continuousOn
  obtain ⟨ρ, hρ, h1⟩ := Metric.uniformContinuousOn_iff.mp h (δ*a) (mul_pos hδ hv.pos)
  refine ⟨ρ/2, half_pos hρ, fun x hx y hy hxy => ?_⟩
  have h2 := h1 x hx y hy (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at h2
  have h3 := mul_le_mul_of_nonneg_left (hv.ge y) hδ.le
  linarith [(abs_lt.mp h2).2]

/-- **Joining.** Partitions of blocks with v ≤ (1+δ) w_J on block J give a partition of [0,1]. -/
theorem join_blocks (hv : Weight v a b) (hf : Continuous f) (hn : 0 < n) (X : Fin n → ℝ)
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) {z : ℕ → ℝ} (hz : Monotone z) (h0 : z 0 = 0) (h1 : z K = 1)
    {P : ℕ → Bins} {w : ℕ → ℝ} (hP : ∀ J < K, PartOn (z J) (z (J+1)) (P J))
    (hw : ∀ J < K, ∀ x ∈ Icc (z J) (z (J+1)), v x ≤ (1+δ) * w J) :
    ∃ B, FreePartition B ∧ n * lossW v f X B + t * B.card ≤
      (1+δ) * ∑ J ∈ Finset.range K, ∑ e ∈ P J, (w J * binCost f n (draw n X) e + t) := by
  obtain ⟨B, h2, h3⟩ := Threshold.paste_parts hz hP fun e => costW v f n (draw n X) e + t
  rw [h0, h1] at h2
  have hB := PartOn.free.mp h2
  refine ⟨B, hB, ?_⟩
  rw [Finset.sum_add_distrib, sum_costW hv hf hn X hB, Finset.sum_const, nsmul_eq_mul,
    mul_comm _ t] at h3
  rw [h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun J hJ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hJ' := Finset.mem_range.mp hJ
  have hp := (hP J hJ').proper e he
  have h4 := costW_le hv hf n (draw n X) hp.2.1.le fun x hx =>
    hw J hJ' x ⟨hp.1.trans hx.1, hx.2.trans hp.2.2⟩
  have h5 : 0 ≤ δ * t := mul_nonneg hδ ht
  linarith

end OracleCount.LossWeight
