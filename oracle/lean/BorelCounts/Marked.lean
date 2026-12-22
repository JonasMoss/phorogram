module

public import StepCounts.Bound
import Mathlib.Tactic

/-! Partitions whose knots may use either count at an observation. These are the limits
of ordinary partitions, in which a knot at an observation always uses the left count. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {f : ℝ → ℝ}
  {σ : ℝ → Bool} {l x r p q : ℝ}

/-- Local square integrability of the density. -/
structure SquareInt (f : ℝ → ℝ) : Prop where
  one : ∀ a b, IntervalIntegrable f volume a b
  two : ∀ a b, IntervalIntegrable (fun x => f x ^ 2) volume a b

theorem _root_.Continuous.squareInt (hf : Continuous f) : SquareInt f :=
  ⟨fun _ _ => hf.intervalIntegrable _ _, fun _ _ => (hf.pow 2).intervalIntegrable _ _⟩

theorem density_squareInt : SquareInt density :=
  Continuous.squareInt (by unfold density; fun_prop)

/-- Squared error on `[l,r]` of the constant with mass `p`. -/
def fitLoss (f : ℝ → ℝ) (l r p : ℝ) : ℝ := ∫ x in l..r, (f x - p / (r - l)) ^ 2

theorem binLossOf_eq_fit (l r : ℝ) : binLossOf f X l r = fitLoss f l r (sampleMass X l r) := rfl

theorem fitLoss_nonneg (h : l ≤ r) (p : ℝ) : 0 ≤ fitLoss f l r p :=
  intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _

theorem SquareInt.shift (hf : SquareInt f) (c a b : ℝ) :
    IntervalIntegrable (fun x => (f x - c) ^ 2) volume a b := by
  have : (fun x => (f x - c) ^ 2) = fun x => f x ^ 2 - 2 * c * f x + c ^ 2 := by ext; ring
  rw [this]
  exact ((hf.two a b).sub ((hf.one a b).const_mul _)).add intervalIntegrable_const

theorem fitLoss_eq (hf : SquareInt f) (l r p : ℝ) :
    fitLoss f l r p = (∫ x in l..r, f x ^ 2) - 2 * (p / (r - l)) * (∫ x in l..r, f x) +
      p ^ 2 / (r - l) := by
  have : (fun x => (f x - p / (r - l)) ^ 2) =
      fun x => f x ^ 2 - 2 * (p / (r - l)) * f x + (p / (r - l)) ^ 2 := by ext; ring
  rw [fitLoss, this, intervalIntegral.integral_add ((hf.two l r).sub ((hf.one l r).const_mul _))
    intervalIntegrable_const, intervalIntegral.integral_sub (hf.two l r) ((hf.one l r).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rcases eq_or_ne (r - l) 0 with h | h
  · simp [h]
  · field_simp

/-- A narrow bin with positive mass is expensive. -/
theorem fitLoss_ge (hf : SquareInt f) (hlr : l < r) (p : ℝ) :
    p ^ 2 / (2 * (r - l)) - (∫ x in l..r, f x ^ 2) ≤ fitLoss f l r p := by
  have h : 0 ≤ ∫ x in l..r, (2 * f x - p / (r - l)) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hlr.le fun _ => sq_nonneg _
  have e : (fun x => (2 * f x - p / (r - l)) ^ 2) =
      fun x => 4 * f x ^ 2 - 4 * (p / (r - l)) * f x + (p / (r - l)) ^ 2 := by ext; ring
  rw [e, intervalIntegral.integral_add (((hf.two l r).const_mul _).sub ((hf.one l r).const_mul _))
    intervalIntegrable_const, intervalIntegral.integral_sub ((hf.two l r).const_mul _)
      ((hf.one l r).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  rw [fitLoss_eq hf]
  have hw := (sub_pos.mpr hlr).ne'
  have e₁ : (r - l) * (p / (r - l)) ^ 2 = p ^ 2 / (r - l) := by field_simp
  have e₂ : p ^ 2 / (2 * (r - l)) = p ^ 2 / (r - l) / 2 := by field_simp
  rw [e₁] at h
  rw [e₂]
  linarith

theorem tendsto_integral {ι : Type*} {F : Filter ι} {a b : ι → ℝ} {g : ℝ → ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) (ha : Tendsto a F (𝓝 l)) (hb : Tendsto b F (𝓝 r)) :
    Tendsto (fun i => ∫ x in a i..b i, g x) F (𝓝 (∫ x in l..r, g x)) := by
  have hc := intervalIntegral.continuous_primitive hg 0
  have e (u v : ℝ) : (∫ x in u..v, g x) = (∫ x in (0 : ℝ)..v, g x) - ∫ x in (0 : ℝ)..u, g x :=
    (intervalIntegral.integral_interval_sub_left (hg _ _) (hg _ _)).symm
  rw [funext fun i => e (a i) (b i), e l r]
  exact ((hc.tendsto r).comp hb).sub ((hc.tendsto l).comp ha)

/-- The loss is continuous in both endpoints at a nondegenerate bin. -/
theorem tendsto_fitLoss (hf : SquareInt f) {ι : Type*} {F : Filter ι} {a b : ι → ℝ}
    (hlr : l ≠ r) (ha : Tendsto a F (𝓝 l)) (hb : Tendsto b F (𝓝 r)) (p : ℝ) :
    Tendsto (fun i => fitLoss f (a i) (b i) p) F (𝓝 (fitLoss f l r p)) := by
  simp_rw [fitLoss_eq hf]
  have hw : r - l ≠ 0 := sub_ne_zero.mpr hlr.symm
  have hd := hb.sub ha
  exact ((tendsto_integral hf.two ha hb).sub (((tendsto_const_nhds.div hd hw).const_mul 2).mul
    (tendsto_integral hf.one ha hb))).add (tendsto_const_nhds.div hd hw)

/-- The population analogue of the split gap. It equals `ab/2` for `f(x)=1/2+x`. -/
def fitTilt (f : ℝ → ℝ) (l x r : ℝ) : ℝ :=
  (x - l) * (∫ t in l..r, f t) / (r - l) - ∫ t in l..x, f t

/-- **Split formula for a general density.** -/
theorem fitLoss_split (hf : SquareInt f) (hlx : l < x) (hxr : x < r) (p q : ℝ) :
    fitLoss f l r p - (fitLoss f l x q + fitLoss f x r (p - q)) =
      (r - l) * splitGap (x - l) (r - x) p q *
        (2 * fitTilt f l x r - splitGap (x - l) (r - x) p q) / ((x - l) * (r - x)) := by
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hf.one l x) (hf.one x r)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hf.two l x) (hf.two x r)
  rw [fitLoss_eq hf, fitLoss_eq hf, fitLoss_eq hf, fitTilt, ← h₁, ← h₂, splitGap,
    show x - l + (r - x) = r - l by ring]
  generalize (∫ t in l..x, f t) = u
  generalize (∫ t in x..r, f t) = v
  have ha : x - l ≠ 0 := (sub_pos.mpr hlx).ne'
  have hb : r - x ≠ 0 := (sub_pos.mpr hxr).ne'
  have hw : r - l ≠ 0 := (sub_pos.mpr (hlx.trans hxr)).ne'
  field_simp
  ring

theorem fitTilt_density (hlx : l < x) (hxr : x < r) : fitTilt density l x r = (x - l) * (r - x) / 2 := by
  rw [fitTilt, integral_density, integral_density]
  have hw : r - l ≠ 0 := (sub_pos.mpr (hlx.trans hxr)).ne'
  unfold cdf
  field_simp
  ring

/-- A strictly increasing density has positive tilt at every interior point. -/
theorem fitTilt_pos (hf : SquareInt f) (hm : StrictMonoOn f (Icc l r)) (hlx : l < x) (hxr : x < r) :
    0 < fitTilt f l x r := by
  have hx : x ∈ Icc l r := ⟨hlx.le, hxr.le⟩
  have h₁ : ∫ t in l..x, f t ≤ (x - l) * f x := by
    have := intervalIntegral.integral_mono_on hlx.le (hf.one l x)
      (intervalIntegrable_const (c := f x)) fun t ht =>
        hm.monotoneOn ⟨ht.1, ht.2.trans hxr.le⟩ hx ht.2
    simpa using this
  have h₂ : (r - x) * f x < ∫ t in x..r, f t := by
    have := intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero hxr.le
      (intervalIntegrable_const (c := f x)) (hf.one x r)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht =>
        (hm.monotoneOn hx ⟨hlx.le.trans ht.1.le, ht.2⟩ ht.1.le))) ?_
    · simpa using this
    · rw [Measure.restrict_apply']
      · have : Ioc x r ⊆ {t | f x < f t} ∩ Ioc x r := fun t ht =>
          ⟨hm hx ⟨hlx.le.trans ht.1.le, ht.2⟩ ht.1, ht⟩
        intro h0
        have := measure_mono_null this h0
        rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
        linarith
      · exact measurableSet_Ioc
  have hw := sub_pos.mpr (hlx.trans hxr)
  rw [fitTilt, ← intervalIntegral.integral_add_adjacent_intervals (hf.one l x) (hf.one x r),
    sub_pos, lt_div_iff₀ hw]
  nlinarith [mul_lt_mul_of_pos_left h₂ (sub_pos.mpr hlx),
    mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr hxr).le]

/-! Counts at a knot. -/

/-- The empirical count used by a knot, left or right. -/
def markedCDF (X : Fin n → ℝ) (σ : ℝ → Bool) (t : ℝ) : ℝ :=
  if σ t then rightCDF X t else leftCDF X t

def markedMass (X : Fin n → ℝ) (σ : ℝ → Bool) (e : ℝ × ℝ) : ℝ :=
  markedCDF X σ e.2 - markedCDF X σ e.1

def markedLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (σ : ℝ → Bool) (B : Bins) : ℝ :=
  ∑ e ∈ B, fitLoss f e.1 e.2 (markedMass X σ e)

theorem leftCDF_le_rightCDF (X : Fin n → ℝ) (t : ℝ) : leftCDF X t ≤ rightCDF X t := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : X i < t
  · simp [h, h.le]
  · simp only [h, ite_false]; split_ifs <;> norm_num

theorem markedMass_nonneg (hlr : l < r) : 0 ≤ markedMass X σ (l, r) := by
  have := rightCDF_le_leftCDF X hlr
  have := leftCDF_le_rightCDF X l
  have := leftCDF_le_rightCDF X r
  unfold markedMass markedCDF
  simp only
  split_ifs <;> linarith

theorem leftCDF_after (X : Fin n → ℝ) (t : ℝ) :
    ∀ᶠ y in 𝓝[>] t, leftCDF X y = rightCDF X t ∧ rightCDF X y = rightCDF X t := by
  have h (i : Fin n) : ∀ᶠ y in 𝓝[>] t, (X i < y ↔ X i ≤ t) ∧ (X i ≤ y ↔ X i ≤ t) := by
    rcases le_or_gt (X i) t with h | h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : t < y := hy
      simp [h, h.trans_lt hy', (h.trans_lt hy').le]
    · filter_upwards [Ioo_mem_nhdsGT h] with y hy
      simp [not_le.mpr h, not_lt.mpr hy.2.le, not_le.mpr hy.2]
  filter_upwards [eventually_all.mpr h] with y hy
  unfold leftCDF rightCDF
  simp only [(hy _).1, (hy _).2, and_self]

theorem leftCDF_before (X : Fin n → ℝ) (t : ℝ) :
    ∀ᶠ y in 𝓝[≤] t, leftCDF X y = leftCDF X t := by
  have h (i : Fin n) : ∀ᶠ y in 𝓝[≤] t, X i < y ↔ X i < t := by
    rcases lt_or_ge (X i) t with h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y hy
      have hy' : X i < y := hy
      simp [h, hy']
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : y ≤ t := hy
      simp [not_lt.mpr h, not_lt.mpr (hy'.trans h)]
  filter_upwards [eventually_all.mpr h] with y hy
  unfold leftCDF
  simp only [hy]

theorem PartitionOn.split_sum (h : PartitionOn allowed B) (he : (l, r) ∈ B) (hlx : l < x)
    (hxr : x < r) (g : ℝ × ℝ → ℝ) :
    ∑ e ∈ splitBin B l x r, g e = ∑ e ∈ B, g e - g (l, r) + (g (l, x) + g (x, r)) := by
  have h₁ : (l, x) ∉ B := by
    intro hm
    have hsep := h.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have h₂ : (x, r) ∉ B := by
    intro hm
    have hsep := h.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have hn : (l, x) ∉ insert (x, r) (B.erase (l, r)) := by simp [h₁, hlx.ne]
  have hm : (x, r) ∉ B.erase (l, r) := by simp [h₂]
  unfold splitBin
  rw [← Finset.add_sum_erase B _ he, Finset.sum_insert hn, Finset.sum_insert hm]
  ring

theorem PartitionOn.prev (h : PartitionOn allowed B) {e : ℝ × ℝ} (he : e ∈ B) (h0 : 0 < e.1) :
    ∃ g ∈ B, g.2 = e.1 := by
  classical
  obtain ⟨g₀, hg₀, hm₀⟩ := h.covers 0 (by simp)
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image (B.filter fun g => g.1 < e.1) Prod.snd
    ⟨g₀, Finset.mem_filter.mpr ⟨hg₀, hm₀.1.trans_lt h0⟩⟩
  obtain ⟨hgB, hlt⟩ := Finset.mem_filter.mp hg
  have pe := h.proper e he
  have hle : g.2 ≤ e.1 := by
    rcases h.sep g hgB e he with rfl | h' | h'
    · exact (lt_irrefl _ hlt).elim
    · exact h'
    · linarith
  refine ⟨g, hgB, hle.antisymm ?_⟩
  by_contra! hgt
  obtain ⟨g', hg', he'⟩ := h.next hgB (by linarith)
  have := hmax g' (Finset.mem_filter.mpr ⟨hg', he' ▸ hgt⟩)
  have := (h.proper g' hg').2.1
  linarith

/-- Move the knots that use the right count to the right by ε. -/
def nudge (σ : ℝ → Bool) (ε t : ℝ) : ℝ := if σ t then t + ε else t

def nudgeBins (σ : ℝ → Bool) (ε : ℝ) (B : Bins) : Bins :=
  B.image fun e => (nudge σ ε e.1, nudge σ ε e.2)

theorem tendsto_nudge (σ : ℝ → Bool) (t : ℝ) : Tendsto (fun ε => nudge σ ε t) (𝓝[>] 0) (𝓝 t) := by
  unfold nudge
  split_ifs
  · have : Tendsto (fun ε : ℝ => t + ε) (𝓝 0) (𝓝 (t + 0)) :=
      (continuous_const_add t).tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · exact tendsto_const_nhds

theorem nudge_count (X : Fin n → ℝ) (σ : ℝ → Bool) (t : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), leftCDF X (nudge σ ε t) = markedCDF X σ t := by
  unfold nudge markedCDF
  split_ifs
  · have : Tendsto (fun ε : ℝ => t + ε) (𝓝[>] 0) (𝓝[>] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ => t + ε) (𝓝 0) (𝓝 (t + 0)) :=
      (continuous_const_add t).tendsto 0
        rw [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact lt_add_of_pos_right t hε
    exact (this.eventually (leftCDF_after X t)).mono fun _ h => h.1
  · exact Eventually.of_forall fun _ => rfl

theorem nudge_order (σ : ℝ → Bool) {s t ε : ℝ} (hε : 0 < ε) (h : ε < t - s) :
    nudge σ ε s < nudge σ ε t := by
  unfold nudge; split_ifs <;> linarith

theorem nudge_partition (h : FreePartition B) (h0 : σ 0 = false) (h1 : σ 1 = false) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), FreePartition (nudgeBins σ ε B) ∧
      Set.InjOn (fun e : ℝ × ℝ => (nudge σ ε e.1, nudge σ ε e.2)) B := by
  have hw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e ∈ B, ε < e.2 - e.1 :=
    (eventually_all_finset B).mpr fun e he =>
      mem_of_superset (Ioo_mem_nhdsGT (sub_pos.mpr (h.proper e he).2.1)) fun _ h => h.2
  have ht : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e ∈ B, nudge σ ε e.2 ≤ 1 := by
    refine (eventually_all_finset B).mpr fun e he => ?_
    unfold nudge
    split_ifs with hs
    · have : e.2 < 1 := lt_of_le_of_ne (h.proper e he).2.2 fun h' => by simp [h', h1] at hs
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr this)] with ε hε
      linarith [hε.2]
    · exact Eventually.of_forall fun _ => (h.proper e he).2.2
  filter_upwards [hw, ht, self_mem_nhdsWithin] with ε hw ht hε
  have hε' : 0 < ε := hε
  have up (t : ℝ) : t ≤ nudge σ ε t ∧ nudge σ ε t ≤ t + ε := by
    unfold nudge; split_ifs <;> constructor <;> linarith
  have sep (e : ℝ × ℝ) (he : e ∈ B) (g : ℝ × ℝ) (hg : g ∈ B) (hle : e.2 ≤ g.1) :
      nudge σ ε e.2 ≤ nudge σ ε g.1 := by
    rcases hle.eq_or_lt with h' | h'
    · rw [h']
    · have pg := h.proper g hg
      obtain ⟨k, hk, hke⟩ := h.next he (h'.trans (pg.2.1.trans_le pg.2.2))
      have hkg : k.2 ≤ g.1 := by
        rcases h.sep k hk g hg with rfl | h'' | h''
        · linarith
        · exact h''
        · linarith [(h.proper k hk).2.1]
      have := hw k hk
      linarith [(up e.2).2, (up g.1).1]
  refine ⟨⟨?_, fun _ _ => ⟨trivial, trivial⟩, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨e, hb, rfl⟩ := Finset.mem_image.mp he
    exact ⟨(h.proper e hb).1.trans (up _).1, nudge_order σ hε' (hw e hb), ht e hb⟩
  · intro e he g hg
    obtain ⟨e, hb, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨g, hc, rfl⟩ := Finset.mem_image.mp hg
    rcases h.sep e hb g hc with rfl | h' | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (sep e hb g hc h'))
    · exact Or.inr (Or.inr (sep g hc e hb h'))
  · intro t htt
    obtain ⟨e, he, hte⟩ := h.covers t htt
    by_cases hlt : nudge σ ε e.1 ≤ t
    · exact ⟨_, Finset.mem_image_of_mem _ he, hlt, hte.2.trans_le (up _).1⟩
    push Not at hlt
    have he0 : 0 < e.1 := by
      refine lt_of_le_of_ne (h.proper e he).1 fun h' => ?_
      rw [← h', nudge, h0] at hlt
      simp only [Bool.false_eq_true, ite_false] at hlt
      linarith [htt.1]
    obtain ⟨g, hg, hge⟩ := h.prev he he0
    refine ⟨_, Finset.mem_image_of_mem _ hg, ?_, by simpa only [hge] using hlt⟩
    have := hw g hg
    linarith [(up g.1).2, hte.1]
  · intro e he g hg heq
    simp only [Prod.mk.injEq] at heq
    rcases h.sep e he g hg with h' | h' | h'
    · exact h'
    · have := sep e he g hg h'
      have := nudge_order σ hε' (hw e he)
      linarith [heq.1]
    · have := sep g hg e he h'
      have := nudge_order σ hε' (hw g hg)
      linarith [heq.1]

/-- **Every marked partition is a limit of ordinary partitions** with the same bin masses,
and their losses converge to the marked loss. -/
theorem marked_approx (hf : SquareInt f) (X : Fin n → ℝ) (h : FreePartition B)
    (h0 : σ 0 = false) (h1 : σ 1 = false) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), FreePartition (nudgeBins σ ε B) ∧
      Set.InjOn (fun e : ℝ × ℝ => (nudge σ ε e.1, nudge σ ε e.2)) B ∧
      ∀ e ∈ B, sampleMass X (nudge σ ε e.1) (nudge σ ε e.2) = markedMass X σ e) ∧
    Tendsto (fun ε => lossOf f X (nudgeBins σ ε B)) (𝓝[>] 0) (𝓝 (markedLoss f X σ B)) := by
  have hmass : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e ∈ B,
      sampleMass X (nudge σ ε e.1) (nudge σ ε e.2) = markedMass X σ e := by
    refine (eventually_all_finset B).mpr fun e he => ?_
    filter_upwards [nudge_count X σ e.1, nudge_count X σ e.2, self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (sub_pos.mpr (h.proper e he).2.1)] with ε h₁ h₂ hε hw
    rw [sampleMass_eq X (nudge_order σ hε hw.2).le, h₁, h₂, markedMass]
  have hall := (nudge_partition h h0 h1).and hmass
  refine ⟨hall.mono fun ε h => ⟨h.1.1, h.1.2, h.2⟩, ?_⟩
  have hlim : Tendsto (fun ε => ∑ e ∈ B, fitLoss f (nudge σ ε e.1) (nudge σ ε e.2)
      (markedMass X σ e)) (𝓝[>] 0) (𝓝 (markedLoss f X σ B)) :=
    tendsto_finsetSum _ fun e he => tendsto_fitLoss hf (h.proper e he).2.1.ne
      (tendsto_nudge σ _) (tendsto_nudge σ _) _
  refine hlim.congr' ?_
  filter_upwards [hall] with ε hε
  rw [lossOf, nudgeBins, Finset.sum_image hε.1.2]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [binLossOf_eq_fit, hε.2 e he]

/-- A minimizer over the closure: no ordinary partition does better. -/
structure MarkedMin (f : ℝ → ℝ) (X : Fin n → ℝ) (σ : ℝ → Bool) (B : Bins) : Prop where
  valid : FreePartition B
  zero : σ 0 = false
  one : σ 1 = false
  best : ∀ C, FreePartition C → markedLoss f X σ B ≤ lossOf f X C

/-- A marked minimizer is also best among marked partitions. -/
theorem MarkedMin.le_marked (h : MarkedMin f X σ B) (hf : SquareInt f) {C : Bins} {ρ : ℝ → Bool}
    (hC : FreePartition C) (h0 : ρ 0 = false) (h1 : ρ 1 = false) :
    markedLoss f X σ B ≤ markedLoss f X ρ C := by
  obtain ⟨h₁, h₂⟩ := marked_approx hf X hC h0 h1
  exact ge_of_tendsto h₂ (h₁.mono fun ε hε => h.best _ hε.1)

end OracleCount
