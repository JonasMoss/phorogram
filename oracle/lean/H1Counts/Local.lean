module

public import H1Counts.Split
public import Count.LowerBlock

/-! Working inside an interval [A,B] where f lies between two positive
constants: comparison of physical and probability time, near minimizers and
local replacements. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {l t r x y T ε : ℝ} {B C : Bins}

theorem Dens.prim_lt (h : Dens f g) (hxy : x < y) (hp : 0 < f x ∨ 0 < f y) :
    prim f x < prim f y := by
  rw [← sub_pos, prim_sub h.cont]
  refine intervalIntegral.integral_pos hxy h.cont.continuousOn (fun _ _ => h.nonneg _) ?_
  exact hp.elim (fun h => ⟨x, left_mem_Icc.mpr hxy.le, h⟩) (fun h => ⟨y, right_mem_Icc.mpr hxy.le, h⟩)

theorem Dens.lt_iff (h : Dens f g) (hp : 0 < f x) : prim f y < prim f x ↔ y < x :=
  ⟨fun hlt => lt_of_not_ge fun hle => hlt.not_ge (h.mono hle), fun hlt => h.prim_lt hlt (Or.inr hp)⟩

theorem Dens.lt_iff' (h : Dens f g) (hp : 0 < f x) : prim f x < prim f y ↔ x < y :=
  ⟨fun hlt => lt_of_not_ge fun hle => hlt.not_ge (h.mono hle), fun hlt => h.prim_lt hlt (Or.inl hp)⟩

/-- Rescaled empirical discrepancy with strictly earlier observations. -/
def discr (f : ℝ → ℝ) (X : Fin n → ℝ) (T x : ℝ) : ℝ := T^2*(leftCDF X x - prim f x)

theorem discr_mass (hlr : l ≤ r) : T^2 * massErr f X l r = discr f X T r - discr f X T l := by
  rw [massErr, sampleMass_eq X hlr, discr, discr]; ring

/-- At a point of positive density the two versions of the empirical process
differ by at most one jump. -/
theorem Dens.discr_close (h : Dens f g) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hX : Reg f X)
    (hp : 0 < f x) : |discr f X T x - batchZ n T (times f X) (T*prim f x)| ≤ 1/T := by
  let S := Finset.univ.filter fun i => X i = x
  have hc : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi' j hj' => hX.inj (congrArg (prim f) ?_)
    exact (Finset.mem_filter.mp hi').2.trans (Finset.mem_filter.mp hj').2.symm
  have he (i : Fin n) : (if (times f X).2 i ≤ T*prim f x/T then (1:ℝ) else 0) =
      (if X i < x then 1 else 0) + (if X i = x then 1 else 0) := by
    have : (times f X).2 i ≤ T*prim f x/T ↔ X i ≤ x := by
      rw [mul_div_cancel_left₀ _ hT.ne']
      change prim f (X i) ≤ _ ↔ _
      rw [← not_lt, h.lt_iff' hp, not_lt]
    simp only [this]
    split_ifs <;> grind
  have h2 : discr f X T x - batchZ n T (times f X) (T*prim f x) = -((S.card:ℝ)/T) := by
    unfold batchZ
    change _ - ((∑ i : Fin n, if (times f X).2 i ≤ T*prim f x/T then (1:ℝ) else 0) - _)/T = _
    simp_rw [he, Finset.sum_add_distrib]
    rw [Finset.sum_boole (fun i => X i = x), discr, leftCDF, hn]
    unfold S
    field_simp
    ring
  rw [h2, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (S.card:ℝ)/T)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hT.le

/-! ### The interval -/

structure Spot (f : ℝ → ℝ) (lo hi A B : ℝ) : Prop where
  left : 0 ≤ A
  lt : A < B
  right : B ≤ 1
  pos : 0 < lo
  lower : ∀ x ∈ Icc A B, lo ≤ f x
  upper : ∀ x ∈ Icc A B, f x ≤ hi

variable {lo hi a b : ℝ}

theorem Spot.time (s : Spot f lo hi a b) (hf : Continuous f) (hT : 0 ≤ T) (hx : a ≤ x)
    (hxy : x ≤ y) (hy : y ≤ b) :
    lo*(T*(y-x)) ≤ T*prim f y - T*prim f x ∧ T*prim f y - T*prim f x ≤ hi*(T*(y-x)) := by
  have h1 : lo*(y-x) ≤ ∫ x in x..y, f x := by
    have := intervalIntegral.integral_mono_on (μ := volume) hxy (intervalIntegrable_const (c := lo))
      (hf.intervalIntegrable _ _) (fun z hz => s.lower z ⟨hx.trans hz.1, hz.2.trans hy⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  have h2 : (∫ x in x..y, f x) ≤ hi*(y-x) := by
    have := intervalIntegral.integral_mono_on (μ := volume) hxy
      (hf.intervalIntegrable _ _) (intervalIntegrable_const (c := hi))
      (fun z hz => s.upper z ⟨hx.trans hz.1, hz.2.trans hy⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  rw [← mul_sub, prim_sub hf]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hT]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hT]

theorem time_onto (hf : Continuous f) (hxy : x ≤ y) (ht : t ∈ Icc (T*prim f x) (T*prim f y)) :
    ∃ z ∈ Icc x y, T*prim f z = t :=
  intermediate_value_Icc hxy (continuous_const.mul (prim_cont hf)).continuousOn ht

theorem Spot.fpos (s : Spot f lo hi a b) (hx : x ∈ Icc a b) : 0 < f x :=
  s.pos.trans_le (s.lower x hx)

theorem Spot.hi_pos (s : Spot f lo hi a b) : 0 < hi :=
  (s.fpos (left_mem_Icc.mpr s.lt.le)).trans_le (s.upper a (left_mem_Icc.mpr s.lt.le))

/-! ### Near minimizers for the loss of f -/

structure H1Counts.Near (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (ε : ℝ) : Prop where
  valid : FreePartition B
  bound : ∀ C, FreePartition C → lossOf f X B ≤ lossOf f X C + ε

open H1Counts (Near)

theorem Patch.lossOf_append {allowed : ℝ → Prop} (h : Patch allowed l x B)
    (k : Patch allowed x r C) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    lossOf f X (B ∪ C) = lossOf f X B + lossOf f X C :=
  Finset.sum_union (h.disjoint k)

theorem binLossOf_nonneg (hlr : l ≤ r) : 0 ≤ binLossOf f X l r :=
  intervalIntegral.integral_nonneg_of_forall hlr fun _ => sq_nonneg _

theorem PartitionOn.binLossOf_le {allowed : ℝ → Prop} (h : PartitionOn allowed B)
    {e : ℝ × ℝ} (he : e ∈ B) : binLossOf f X e.1 e.2 ≤ lossOf f X B :=
  Finset.single_le_sum (f := fun e : ℝ × ℝ => binLossOf f X e.1 e.2)
    (fun e he => binLossOf_nonneg (h.proper e he).2.1.le) he

/-- Every single split gains at most the tolerance. -/
theorem H1Counts.Near.split (h : Near f X B ε) (he : (l,r) ∈ B) (hlx : l < x) (hxr : x < r) :
    binLossOf f X l r - binLossOf f X l x - binLossOf f X x r ≤ ε := by
  have h₁ : (l,x) ∉ B := by
    intro hm
    have hsep := h.valid.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have h₂ : (x,r) ∉ B := by
    intro hm
    have hsep := h.valid.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have hn : (l,x) ∉ insert (x,r) (B.erase (l,r)) := by simp [h₁, hlx.ne]
  have hm : (x,r) ∉ B.erase (l,r) := by simp [h₂]
  have hb := h.bound _ (h.valid.split he hlx hxr trivial)
  unfold lossOf splitBin at hb
  rw [← Finset.add_sum_erase B _ he, Finset.sum_insert hn, Finset.sum_insert hm] at hb
  linarith

theorem H1Counts.Near.replace (h : Near f X B ε) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hk : IsKnot B l) (hk' : IsKnot B r) (hp : Patch (fun _ => True) l r C) :
    lossOf f X (insideBins B l r) ≤ lossOf f X C + ε := by
  let L := insideBins B 0 l
  let M := insideBins B l r
  let R := insideBins B r 1
  have h0 : IsKnot B 0 := fun e he ht => (ht.not_ge (h.valid.proper _ he).1).elim
  have h1 : IsKnot B 1 := fun e he _ => (h.valid.proper _ he).2.2
  have hL := h.valid.inside_patch le_rfl (hlr.le.trans hr) h0 hk
  have hM := h.valid.inside_patch hl hr hk hk'
  have hR := h.valid.inside_patch (hl.trans hlr.le) le_rfl hk' h1
  have heq : L ∪ M ∪ R = B := by
    ext e
    simp only [L, M, R, insideBins, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h'|h')|h') <;> exact h'.1
    · intro he
      rcases lt_or_ge e.1 l with ht | ht
      · exact Or.inl (Or.inl ⟨he, (h.valid.proper _ he).1, hk e he ht⟩)
      rcases lt_or_ge e.1 r with ht' | ht'
      · exact Or.inl (Or.inr ⟨he, ht, hk' e he ht'⟩)
      · exact Or.inr ⟨he, ht', (h.valid.proper _ he).2.2⟩
  have hLM := hL.append hM hl hlr.le
  have hLC := hL.append hp hl hlr.le
  have hnew := hLC.append hR (hl.trans hlr.le) hr
  have hb := h.bound (L ∪ C ∪ R) ⟨hnew.proper, hnew.knots, hnew.sep, hnew.covers⟩
  rw [← heq, hLM.lossOf_append hR, hLC.lossOf_append hR, hL.lossOf_append hM,
    hL.lossOf_append hp] at hb
  change lossOf f X M ≤ _
  linarith only [hb]

/-- Loss between knots as an integral of the squared error. -/
theorem PartitionOn.inside_lossOf {allowed : ℝ → Prop} (h : PartitionOn allowed B)
    (hf : Continuous f) (X : Fin n → ℝ) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hk : IsKnot B l) (hk' : IsKnot B r) :
    lossOf f X (insideBins B l r) = ∫ z in l..r, (histogram X B z - f z)^2 := by
  let S := insideBins B l r
  have sub : S ⊆ B := Finset.filter_subset _ _
  have hp := h.inside_patch hl hr hk hk'
  have hu : (⋃ e ∈ S, Ico e.1 e.2) = Ico l r := by
    refine Subset.antisymm (iUnion₂_subset fun e he =>
      Ico_subset_Ico (hp.proper _ he).1 (hp.proper _ he).2.2) ?_
    intro t ht
    obtain ⟨e, he, ht'⟩ := hp.covers t ht
    exact mem_iUnion₂.mpr ⟨e, he, ht'⟩
  have hI (e : ℝ × ℝ) (he : e ∈ S) :
      IntegrableOn (fun z => (histogram X B z - f z)^2) (Ico e.1 e.2) := by
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    have hb := h.proper _ (sub he)
    exact (((h.integrate X (fun c z => (c - f z) ^ 2) (by intro c; fun_prop)).1).mono_set (by
      rw [uIcc_of_le hb.2.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hb.1 hb.2.2) : IntervalIntegrable _ volume e.1 e.2).1
  rw [intervalIntegral.integral_of_le hlr.le, ← integral_Ico_eq_integral_Ioc, ← hu,
    integral_biUnion_finset S (fun _ _ => measurableSet_Ico)
      (fun _ he _ hf hne => h.disjoint (sub he) (sub hf) hne) hI]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [binLossOf, intervalIntegral.integral_of_le (h.proper _ (sub he)).2.1.le,
    ← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t ht
  dsimp only
  rw [h.histogram_eq X (sub he) ht, sub_sq_comm]

/-- Equal bins. -/
theorem Dens.equal_patch (h : Dens f g) (X : Fin n → ℝ) (l : ℝ) {w : ℝ} (hw : 0 < w) (N : ℕ) :
    ∃ C, Patch (fun _ => True) l (l+(N+1:ℕ)*w) C ∧ C.card ≤ N+1 ∧
      lossOf f X C ≤ w^2*(∫ x in l..l+(N+1:ℕ)*w, g x ^ 2) +
        ∑ i ∈ Finset.range (N+1), massErr f X (l+i*w) (l+(i+1:ℕ)*w)^2/w := by
  induction N with
  | zero =>
    refine ⟨{(l, l+w)}, by simpa using Patch.singleton (by linarith) trivial trivial, by simp, ?_⟩
    have := h.loss_le (X := X) (show l < l+w by linarith)
    simpa [lossOf] using this
  | succ N ih =>
    obtain ⟨C, hC, hc, hl⟩ := ih
    have e : l+((N+1:ℕ)+1:ℕ)*w = l+(N+1:ℕ)*w+w := by push_cast; ring
    have hs := Patch.singleton (allowed := fun _ => True)
      (show l+(N+1:ℕ)*w < l+(N+1:ℕ)*w+w by linarith) trivial trivial
    refine ⟨C ∪ {(l+(N+1:ℕ)*w, l+(N+1:ℕ)*w+w)}, ?_, ?_, ?_⟩
    · rw [e]
      exact hC.append hs (le_add_of_nonneg_right (by positivity)) (by linarith)
    · exact (Finset.card_union_le _ _).trans (by simpa using hc)
    · rw [hC.lossOf_append hs, Finset.sum_range_succ, e,
        ← intervalIntegral.integral_add_adjacent_intervals (h.sq l (l+(N+1:ℕ)*w)) (h.sq _ _)]
      have := h.loss_le (X := X) (show l+(N+1:ℕ)*w < l+(N+1:ℕ)*w+w by linarith)
      rw [add_sub_cancel_left] at this
      have h2 : lossOf f X {(l+(N+1:ℕ)*w, l+(N+1:ℕ)*w+w)} =
        binLossOf f X (l+(N+1:ℕ)*w) (l+(N+1:ℕ)*w+w) := by simp [lossOf]
      rw [h2]
      linarith

end OracleCount
