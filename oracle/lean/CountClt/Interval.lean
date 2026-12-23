module

public import AlmostSure.Cut
public import CountClt.Glue
public import H1Counts.Counts
public import BorelCounts.Closure
import Mathlib.Tactic

/-! # The histogram problem on an interval

The partitions of [a,b) for a configuration of any size. The limiting counts of this problem are the
counts of marked minimizers: a knot at an observation may use the left or the right count. All
statements are transported from the problem on [0,1] by an affine map (`winCounts_eq`). If all
marked minimizers share the knot τ with its left count, the sets of counts add up at τ. -/

open MeasureTheory Set Filter
open scoped Topology Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n m : ℕ} {w : Batch} {a b l r x y τ : ℝ} {P Q C : Bins} {σ : ℝ → Bool}

/-! ### Definitions -/

/-- n times the loss on [a,b). The configuration w may have a size other than n. -/
def winCost (f : ℝ → ℝ) (n : ℕ) (w : Batch) (P : Bins) : ℝ := ∑ e ∈ P, binCost f n w e

/-- Limiting counts of the problem on [a,b). Both ends are knots. -/
def winCounts (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : Set ℕ :=
  {m | ∀ ε : ℝ, 0 < ε → ∃ P, PartOn a b P ∧
    (∀ Q, PartOn a b Q → winCost f n w P ≤ winCost f n w Q + ε) ∧ (occ w P).card = m}

def winLo (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : ℝ := (sInf (winCounts f n a b w) : ℕ)
def winHi (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : ℝ := (sSup (winCounts f n a b w) : ℕ)

/-- One of the two extreme counts of an interval. -/
def IsWin (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) : Prop := win = winLo ∨ win = winHi

/-- The observations of the bin [l,r) with marks. A marked knot uses its right count. -/
def markSet (σ : ℝ → Bool) (l r : ℝ) : Set ℝ :=
  {x | (if σ l then l < x else l ≤ x) ∧ if σ r then x ≤ r else x < r}

/-- Number of observations of a marked bin. -/
def markCnt (w : Batch) (σ : ℝ → Bool) (e : ℝ × ℝ) : ℕ := countIn (markSet σ e.1 e.2) w

/-- Cost of a marked partition. -/
def markCost (f : ℝ → ℝ) (n : ℕ) (w : Batch) (σ : ℝ → Bool) (P : Bins) : ℝ :=
  ∑ e ∈ P, n * ∫ x in e.1..e.2, (f x - markCnt w σ e / (n * (e.2 - e.1)))^2

/-- Occupied bins of a marked partition. -/
def markOcc (w : Batch) (σ : ℝ → Bool) (P : Bins) : Bins := P.filter fun e => 0 < markCnt w σ e

/-- A marked partition of [a,b) that no partition beats. -/
structure WinMin (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) (σ : ℝ → Bool) (P : Bins) : Prop where
  part : PartOn a b P
  left : σ a = false
  right : σ b = false
  best : ∀ Q, PartOn a b Q → markCost f n w σ P ≤ winCost f n w Q

theorem markSet_false (hl : σ l = false) (hr : σ r = false) : markSet σ l r = Ico l r := by
  ext x; simp [markSet, hl, hr]

/-- Without marks the marked cost is the cost. -/
theorem markCost_false (f : ℝ → ℝ) (n : ℕ) (w : Batch) (P : Bins) :
    markCost f n w (fun _ => false) P = winCost f n w P :=
  Finset.sum_congr rfl fun e _ => by rw [markCnt, markSet_false rfl rfl]; rfl

/-! ### The affine map -/

/-- The affine map from [0,1] to [a,b]. -/
def aff (a b y : ℝ) : ℝ := a + (b-a)*y

/-- Its action on bins. -/
def affBin (a b : ℝ) (e : ℝ × ℝ) : ℝ × ℝ := (aff a b e.1, aff a b e.2)

/-- The data in [a,b), scaled to [0,1). -/
def unitData (a b : ℝ) (w : Batch) : Batch :=
  let v := glue (fun _ : Unit => Ico a b) fun _ => w
  ⟨v.1, fun j => (v.2 j - a)/(b-a)⟩

theorem aff_lt (h : a < b) : aff a b x < aff a b y ↔ x < y := by
  have := sub_pos.mpr h
  unfold aff; constructor <;> intro h' <;> nlinarith

theorem aff_le (h : a < b) : aff a b x ≤ aff a b y ↔ x ≤ y := by
  rw [← not_lt, aff_lt h, not_lt]

theorem aff_inj (h : a < b) : Function.Injective (aff a b) := fun _ _ hxy =>
  le_antisymm ((aff_le h).mp hxy.le) ((aff_le h).mp hxy.ge)

theorem aff_zero (a b : ℝ) : aff a b 0 = a := by simp [aff]
theorem aff_one (a b : ℝ) : aff a b 1 = b := by simp [aff]

theorem aff_back (h : a < b) (x : ℝ) : aff a b ((x-a)/(b-a)) = x := by
  have := (sub_pos.mpr h).ne'
  unfold aff; field_simp; ring

theorem affBin_inj (h : a < b) : Function.Injective (affBin a b) := fun e d hed => by
  simp only [affBin, Prod.mk.injEq] at hed
  exact Prod.ext (aff_inj h hed.1) (aff_inj h hed.2)

/-- Counts of the scaled data. -/
theorem countIn_unit (h : a < b) (w : Batch) (S T : Set ℝ)
    (hST : ∀ y, aff a b y ∈ Ico a b → (y ∈ S ↔ aff a b y ∈ T)) :
    countIn S (unitData a b w) = countIn (T ∩ Ico a b) w := by
  classical
  let v := glue (fun _ : Unit => Ico a b) fun _ => w
  have h1 : countIn T v = countIn (T ∩ Ico a b) w := by
    rw [countIn_glue]; simp
  have h2 : countIn univ v = countIn (Ico a b) v := by
    rw [countIn_glue, countIn_glue]; simp
  have hin (j : Fin v.1) : v.2 j ∈ Ico a b := by
    by_contra hj
    have h3 : countIn (Ico a b)ᶜ v = 0 := by
      have h4 := countIn_union (disjoint_compl_right (a := Ico a b)) v
      rw [union_compl_self] at h4; omega
    rw [countIn_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h3
    exact h3 (Finset.mem_univ j) hj
  rw [← h1]
  change (∑ j : Fin v.1, _) = ∑ j : Fin v.1, _
  refine Finset.sum_congr rfl fun j _ => ?_
  have h5 : (v.2 j - a)/(b-a) ∈ S ↔ v.2 j ∈ T := by
    have h6 := hST ((v.2 j - a)/(b-a)) (by rw [aff_back h]; exact hin j)
    rwa [aff_back h] at h6
  change (if (v.2 j - a)/(b-a) ∈ S then (1:ℕ) else 0) = _
  by_cases h7 : v.2 j ∈ T
  · rw [ite_eq_left h7, ite_eq_left (h5.mpr h7)]
  · rw [ite_eq_right h7, ite_eq_right (fun h8 => h7 (h5.mp h8))]

theorem unit_size (w : Batch) : (unitData a b w).1 = cnt w a b := by
  classical
  have h : countIn univ (glue (fun _ : Unit => Ico a b) fun _ => w) = cnt w a b := by
    rw [countIn_glue]; simp [cnt]
  rw [← h, countIn_eq]; simp [unitData]

theorem partOn_aff (h : a < b) : PartOn a b (C.image (affBin a b)) ↔ PartOn 0 1 C := by
  constructor
  · intro hP
    refine ⟨fun e he => ?_, fun e he d hd => ?_, fun t ht => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hP.proper _ (Finset.mem_image_of_mem _ he)
      simp only [affBin] at h1 h2 h3
      exact ⟨(aff_le h).mp (by rwa [aff_zero]), (aff_lt h).mp h2, (aff_le h).mp (by rwa [aff_one])⟩
    · rcases hP.sep _ (Finset.mem_image_of_mem _ he) _ (Finset.mem_image_of_mem _ hd) with h1|h1|h1
      · exact Or.inl (affBin_inj h h1)
      · exact Or.inr (Or.inl ((aff_le h).mp h1))
      · exact Or.inr (Or.inr ((aff_le h).mp h1))
    · obtain ⟨d, hd, h1, h2⟩ := hP.covers (aff a b t)
        ⟨by have := (aff_le h).mpr ht.1; rwa [aff_zero] at this,
          by have := (aff_lt h).mpr ht.2; rwa [aff_one] at this⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨e, he, (aff_le h).mp h1, (aff_lt h).mp h2⟩
  · intro hC
    refine ⟨fun d hd => ?_, fun d hd d' hd' => ?_, fun t ht => ?_⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨h1, h2, h3⟩ := hC.proper e he
      have h4 := (aff_le h).mpr h1
      have h5 := (aff_le h).mpr h3
      rw [aff_zero] at h4
      rw [aff_one] at h5
      exact ⟨h4, (aff_lt h).mpr h2, h5⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hd'
      rcases hC.sep e he e' he' with rfl | h1 | h1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((aff_le h).mpr h1))
      · exact Or.inr (Or.inr ((aff_le h).mpr h1))
    · have h0 := sub_pos.mpr h
      obtain ⟨e, he, h1, h2⟩ := hC.covers ((t-a)/(b-a))
        ⟨div_nonneg (by linarith [ht.1]) h0.le, by rw [div_lt_one h0]; linarith [ht.2]⟩
      refine ⟨_, Finset.mem_image_of_mem _ he, ?_, ?_⟩
      · have := (aff_le h).mpr h1; rwa [aff_back h] at this
      · have := (aff_lt h).mpr h2; rwa [aff_back h] at this

/-- Every partition of [a,b) comes from one of [0,1). -/
theorem exists_aff (h : a < b) (hP : PartOn a b P) :
    ∃ C, FreePartition C ∧ P = C.image (affBin a b) := by
  have e : (P.image fun e => ((e.1-a)/(b-a), (e.2-a)/(b-a))).image (affBin a b) = P := by
    rw [Finset.image_image]
    refine (Finset.image_congr fun e _ => ?_).trans Finset.image_id
    simp only [Function.comp, affBin, aff_back h, id]
  exact ⟨_, PartOn.free.mp ((partOn_aff h).mp (by rwa [e])), e.symm⟩

/-- The factor between f on [a,b) and the density of the scaled problem. -/
def unitFactor (n : ℕ) (a b : ℝ) (w : Batch) : ℝ :=
  if cnt w a b = 0 then 1 else n*(b-a)/cnt w a b

/-- The target of the scaled problem. -/
def unitTarget (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) (y : ℝ) : ℝ :=
  unitFactor n a b w * f (aff a b y)

theorem unitFactor_pos (hn : 0 < n) (h : a < b) : 0 < unitFactor n a b w := by
  have := sub_pos.mpr h
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  unfold unitFactor
  split_ifs with h0
  · exact one_pos
  · have : (0:ℝ) < cnt w a b := by exact_mod_cast Nat.pos_of_ne_zero h0
    positivity

theorem unitTarget_cont (hf : Continuous f) : Continuous (unitTarget f n a b w) :=
  continuous_const.mul (hf.comp (continuous_const.add (continuous_const.mul continuous_id)))

/-- The loss of a scaled bin with c observations. -/
theorem fit_scale (hn : 0 < n) (h : a < b) {c : ℕ} (hc : c ≤ cnt w a b) (hlr : l < r) :
    fitLoss (unitTarget f n a b w) l r ((c:ℝ)/cnt w a b) = unitFactor n a b w^2/(n*(b-a)) *
      (n * ∫ x in aff a b l..aff a b r, (f x - c/(n*(aff a b r - aff a b l)))^2) := by
  have h0 := (sub_pos.mpr h).ne'
  have h1 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 := (sub_pos.mpr hlr).ne'
  have e1 : ((c:ℝ)/cnt w a b) = unitFactor n a b w * (c/(n*(b-a))) := by
    unfold unitFactor
    split_ifs with h3
    · have : c = 0 := by omega
      simp [this]
    · have : (cnt w a b : ℝ) ≠ 0 := by exact_mod_cast h3
      field_simp
  have e2 (y : ℝ) : (unitTarget f n a b w y - (c:ℝ)/cnt w a b/(r-l))^2 = unitFactor n a b w^2 *
      (f (a+(b-a)*y) - c/(n*(aff a b r - aff a b l)))^2 := by
    rw [e1, unitTarget, aff, show aff a b r - aff a b l = (b-a)*(r-l) by unfold aff; ring]
    field_simp
  unfold fitLoss
  simp_rw [e2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul
    (fun x => (f x - c/(n*(aff a b r - aff a b l)))^2) h0, smul_eq_mul]
  change _ = _ * (n * ∫ x in a+(b-a)*l..a+(b-a)*r, (f x - c/(n*(aff a b r - aff a b l)))^2)
  generalize (∫ x in a+(b-a)*l..a+(b-a)*r, (f x - c/(n*(aff a b r - aff a b l)))^2) = I
  field_simp

/-! ### Transport of counts and costs -/

/-- Counts of a marked bin in terms of the two empirical distribution functions. -/
theorem markedMass_eq (X : Fin n → ℝ) (σ : ℝ → Bool) (hlr : l < r) :
    markedMass X σ (l,r) = (markCnt (draw n X) σ (l,r) : ℝ)/n := by
  have low (t : ℝ) : markedCDF X σ t =
      (countIn {x | if σ t then x ≤ t else x < t} (draw n X) : ℝ)/n := by
    unfold markedCDF rightCDF leftCDF countIn draw
    push_cast
    split_ifs <;> simp only [mem_ofPred_eq]
  have hu : {x | if σ r then x ≤ r else x < r} =
      {x | if σ l then x ≤ l else x < l} ∪ markSet σ l r := by
    ext x
    simp only [markSet, mem_union, mem_ofPred_eq]
    constructor
    · intro hx
      by_cases h : (if σ l then x ≤ l else x < l)
      · exact Or.inl h
      · refine Or.inr ⟨?_, hx⟩
        split_ifs at h ⊢ <;> linarith
    · rintro (hx | hx)
      · split_ifs at hx ⊢ <;> linarith
      · exact hx.2
  have hd : Disjoint {x | if σ l then x ≤ l else x < l} (markSet σ l r) := by
    refine disjoint_left.mpr fun x h1 h2 => ?_
    have h3 := h2.1
    simp only [mem_ofPred_eq] at h1
    split_ifs at h1 h3 <;> linarith
  rw [markedMass, low, low]
  simp only
  rw [hu, countIn_union hd, markCnt]
  push_cast; ring

theorem cnt_aff (h : a < b) (h0 : 0 ≤ l) (h1 : r ≤ 1) :
    cnt (unitData a b w) l r = cnt w (aff a b l) (aff a b r) := by
  have h2 := (aff_le h).mpr h0
  have h3 := (aff_le h).mpr h1
  rw [aff_zero] at h2
  rw [aff_one] at h3
  rw [cnt, countIn_unit h w _ (Ico (aff a b l) (aff a b r)) fun y _ => by
    simp only [mem_Ico, aff_le h, aff_lt h], inter_eq_self_of_subset_left (Ico_subset_Ico h2 h3)]
  rfl

theorem markCnt_aff (h : a < b) (_ : σ a = false) (hb : σ b = false) (h0 : 0 ≤ l) (h1 : r ≤ 1) :
    markCnt (unitData a b w) (σ ∘ aff a b) (l,r) = markCnt w σ (affBin a b (l,r)) := by
  have h2 := (aff_le h).mpr h0
  have h3 := (aff_le h).mpr h1
  rw [aff_zero] at h2
  rw [aff_one] at h3
  rw [markCnt, countIn_unit h w _ (markSet σ (aff a b l) (aff a b r)) fun y _ => by
    simp only [markSet, mem_ofPred_eq, aff_le h, aff_lt h, Function.comp]]
  rw [inter_eq_self_of_subset_left]
  · rfl
  · intro x hx
    obtain ⟨h4, h5⟩ := hx
    constructor
    · split_ifs at h4 <;> linarith
    · split_ifs at h5 with h6
      · rcases h3.eq_or_lt with h7 | h7
        · rw [h7, hb] at h6; cases h6
        · linarith
      · linarith

/-- The factor between the cost on [a,b) and the loss of the scaled problem. -/
def scale (n : ℕ) (a b : ℝ) (w : Batch) : ℝ := unitFactor n a b w^2/(n*(b-a))

theorem scale_pos (hn : 0 < n) (h : a < b) : 0 < scale n a b w := by
  have h1 := unitFactor_pos (w := w) hn h
  have h2 := sub_pos.mpr h
  have h3 : (0:ℝ) < n := by exact_mod_cast hn
  unfold scale; positivity

/-- The sample of the scaled problem. -/
abbrev unitSample (a b : ℝ) (w : Batch) : Fin (unitData a b w).1 → ℝ := (unitData a b w).2

theorem sampleMass_eq_cnt (v : Batch) (l r : ℝ) : sampleMass v.2 l r = (cnt v l r : ℝ)/v.1 := by
  unfold sampleMass cnt countIn
  push_cast
  simp only [mem_Ico]

theorem sampleMass_unit (h : a < b) (h0 : 0 ≤ l) (h1 : r ≤ 1) : sampleMass (unitSample a b w) l r =
    (cnt w (aff a b l) (aff a b r) : ℝ)/cnt w a b := by
  rw [unitSample, sampleMass_eq_cnt, cnt_aff h h0 h1, unit_size]

theorem lossOf_aff (hn : 0 < n) (h : a < b) (hC : FreePartition C) :
    lossOf (unitTarget f n a b w) (unitSample a b w) C =
      scale n a b w * winCost f n w (C.image (affBin a b)) := by
  rw [winCost, Finset.sum_image fun e _ d _ hed => affBin_inj h hed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hC.proper e he
  rw [binLossOf_eq_fit, sampleMass_unit h h1 h3, fit_scale hn h (cnt_mono ?_ ?_) h2]
  · rfl
  · have := (aff_le h).mpr h1; rwa [aff_zero] at this
  · have := (aff_le h).mpr h3; rwa [aff_one] at this

theorem markCnt_le (h : a < b) (ha : σ a = false) (hb : σ b = false) (h0 : 0 ≤ l) (h1 : r ≤ 1) :
    markCnt w σ (affBin a b (l,r)) ≤ cnt w a b := by
  rw [← markCnt_aff h ha hb h0 h1, ← unit_size w]; exact countIn_le _ _

theorem markedMass_unit (h : a < b) (ha : σ a = false) (hb : σ b = false) (h0 : 0 ≤ l)
    (hlr : l < r) (h1 : r ≤ 1) : markedMass (unitSample a b w) (σ ∘ aff a b) (l,r) =
      (markCnt w σ (affBin a b (l,r)) : ℝ)/cnt w a b := by
  have h4 := markedMass_eq (unitSample a b w) (σ ∘ aff a b) hlr
  rw [show draw _ (unitSample a b w) = unitData a b w from rfl, markCnt_aff h ha hb h0 h1] at h4
  exact h4.trans (by rw [unit_size])

theorem markedLoss_aff (hn : 0 < n) (h : a < b) (ha : σ a = false) (hb : σ b = false)
    (hC : FreePartition C) :
    markedLoss (unitTarget f n a b w) (unitSample a b w) (σ ∘ aff a b) C =
      scale n a b w * markCost f n w σ (C.image (affBin a b)) := by
  rw [markCost, Finset.sum_image fun e _ d _ hed => affBin_inj h hed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hC.proper e he
  rw [show e = (e.1,e.2) from rfl, markedMass_unit h ha hb h1 h2 h3,
    fit_scale hn h (markCnt_le h ha hb h1 h3) h2]
  rfl

theorem occ_aff (h : a < b) (hC : FreePartition C) :
    (occ w (C.image (affBin a b))).card = occupied (unitSample a b w) C := by
  rw [occ, Finset.filter_image, Finset.card_image_of_injective _ (affBin_inj h), occupied]
  congr 1
  refine Finset.filter_congr fun e he => ?_
  obtain ⟨h1, -, h3⟩ := hC.proper e he
  rw [sampleMass_unit h h1 h3]
  have h5 : cnt w (aff a b e.1) (aff a b e.2) ≤ cnt w a b := by
    rw [← cnt_aff h h1 h3, ← unit_size w]; exact cnt_le _ _ _
  constructor
  · intro h4
    have : (0:ℝ) < cnt w (aff a b e.1) (aff a b e.2) := by exact_mod_cast h4
    have : (0:ℝ) < cnt w a b := by exact_mod_cast (show 0 < _ from h4).trans_le h5
    positivity
  · intro h4
    by_contra h6
    have h7 : cnt w (aff a b e.1) (aff a b e.2) = 0 := by
      simp only [affBin] at h6; omega
    simp [h7] at h4

theorem markOcc_aff (h : a < b) (ha : σ a = false) (hb : σ b = false) (hC : FreePartition C) :
    (markOcc w σ (C.image (affBin a b))).card =
      markedOccupied (unitSample a b w) (σ ∘ aff a b) C := by
  rw [markOcc, Finset.filter_image, Finset.card_image_of_injective _ (affBin_inj h), markedOccupied]
  congr 1
  refine Finset.filter_congr fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hC.proper e he
  rw [show e = (e.1,e.2) from rfl, markedMass_unit h ha hb h1 h2 h3]
  have h5 := markCnt_le (w := w) h ha hb h1 h3
  constructor
  · intro h4
    have : (0:ℝ) < markCnt w σ (affBin a b (e.1,e.2)) := by exact_mod_cast h4
    have : (0:ℝ) < cnt w a b := by exact_mod_cast (show 0 < _ from h4).trans_le h5
    positivity
  · intro h4
    by_contra h6
    have h7 : markCnt w σ (affBin a b (e.1,e.2)) = 0 := by
      change ¬ 0 < markCnt w σ (affBin a b (e.1,e.2)) at h6; omega
    simp [h7] at h4

/-! ### The sets of counts -/

/-- **The problem on [a,b) is a problem on [0,1).** -/
theorem winCounts_eq (hf : Continuous f) (hn : 0 < n) (h : a < b) (w : Batch) :
    winCounts f n a b w = oracleCounts (unitTarget f n a b w) (unitSample a b w) := by
  have hs := scale_pos (w := w) hn h
  have hS := (unitTarget_cont (n := n) (a := a) (b := b) (w := w) hf).squareInt
  ext m
  constructor
  · intro hm t ht
    obtain ⟨P, hP, hb, hc⟩ := hm (t/scale n a b w) (by positivity)
    obtain ⟨C, hC, rfl⟩ := exists_aff h hP
    refine ⟨C, hC, fun D hD => ?_, (occ_aff h hC).symm.trans hc⟩
    rw [hC.histLoss_eq_sum hS, hD.histLoss_eq_sum hS, lossOf_aff hn h hC, lossOf_aff hn h hD]
    have h1 := hb _ ((partOn_aff h).mpr (PartOn.free.mpr hD))
    calc _ ≤ scale n a b w * (winCost f n w (D.image (affBin a b)) + t/scale n a b w) := by gcongr
      _ = _ := by field_simp
  · intro hm t ht
    obtain ⟨C, hC, hb, hc⟩ := hm (scale n a b w * t) (by positivity)
    refine ⟨_, (partOn_aff h).mpr (PartOn.free.mpr hC), fun Q hQ => ?_, (occ_aff h hC).trans hc⟩
    obtain ⟨D, hD, rfl⟩ := exists_aff h hQ
    have h1 := hb D hD
    rw [hC.histLoss_eq_sum hS, hD.histLoss_eq_sum hS, lossOf_aff hn h hC, lossOf_aff hn h hD,
      ← mul_add] at h1
    exact le_of_mul_le_mul_left h1 hs

theorem winCounts_nonempty (hf : Continuous f) (hn : 0 < n) (h : a < b) (w : Batch) :
    (winCounts f n a b w).Nonempty := by
  rw [winCounts_eq hf hn h]
  obtain ⟨m, hm⟩ := countSet_nonempty (unitTarget f n a b w) (unitSample a b w)
  exact ⟨m, mem_countSet.mp hm⟩

/-- A limiting count is at most the number of observations in the interval. -/
theorem winCounts_le (hf : Continuous f) (hn : 0 < n) (h : a < b) (hm : m ∈ winCounts f n a b w) :
    m ≤ cnt w a b := by
  rw [winCounts_eq hf hn h] at hm
  obtain ⟨B, hB, -, rfl⟩ := hm 1 one_pos
  rw [← unit_size]; exact hB.occupied_le _

/-- A marked minimizer on [a,b) is one of the scaled problem. -/
theorem winMin_aff (hn : 0 < n) (h : a < b) (hC : FreePartition C) (ha : σ a = false)
    (hb : σ b = false) : WinMin f n a b w σ (C.image (affBin a b)) ↔
      MarkedMin (unitTarget f n a b w) (unitSample a b w) (σ ∘ aff a b) C := by
  have hs := scale_pos (w := w) hn h
  constructor
  · intro hP
    refine ⟨hC, by simpa [aff_zero] using ha, by simpa [aff_one] using hb, fun D hD => ?_⟩
    rw [markedLoss_aff hn h ha hb hC, lossOf_aff hn h hD]
    exact mul_le_mul_of_nonneg_left (hP.best _ ((partOn_aff h).mpr (PartOn.free.mpr hD))) hs.le
  · intro hM
    refine ⟨(partOn_aff h).mpr (PartOn.free.mpr hC), ha, hb, fun Q hQ => ?_⟩
    obtain ⟨D, hD, rfl⟩ := exists_aff h hQ
    have h1 := hM.best D hD
    rw [markedLoss_aff hn h ha hb hC, lossOf_aff hn h hD] at h1
    exact le_of_mul_le_mul_left h1 hs

theorem winMin_unscale (hn : 0 < n) (h : a < b) {ρ : ℝ → Bool}
    (hM : MarkedMin (unitTarget f n a b w) (unitSample a b w) ρ C) :
    WinMin f n a b w (fun x => ρ ((x-a)/(b-a))) (C.image (affBin a b)) ∧
      (markOcc w (fun x => ρ ((x-a)/(b-a))) (C.image (affBin a b))).card =
        markedOccupied (unitSample a b w) ρ C := by
  have h0 := (sub_pos.mpr h).ne'
  have e : (fun x => ρ ((x-a)/(b-a))) ∘ aff a b = ρ := by
    funext y; simp only [Function.comp, aff, add_sub_cancel_left, mul_div_cancel_left₀ _ h0]
  have ha : ρ ((a-a)/(b-a)) = false := by rw [sub_self, zero_div]; exact hM.zero
  have hb : ρ ((b-a)/(b-a)) = false := by rw [div_self h0]; exact hM.one
  constructor
  · rw [winMin_aff hn h hM.valid ha hb, e]; exact hM
  · rw [markOcc_aff h ha hb hM.valid, e]

/-- A marked minimizer is also best among the marked partitions. -/
theorem WinMin.le_marked (hP : WinMin f n a b w σ P) (hf : Continuous f) (hn : 0 < n) (h : a < b)
    {ρ : ℝ → Bool} (hQ : PartOn a b Q) (ha : ρ a = false) (hb : ρ b = false) :
    markCost f n w σ P ≤ markCost f n w ρ Q := by
  obtain ⟨C, hC, rfl⟩ := exists_aff h hP.part
  obtain ⟨D, hD, rfl⟩ := exists_aff h hQ
  have h1 := ((winMin_aff hn h hC hP.left hP.right).mp hP).le_marked (unitTarget_cont hf).squareInt
    (ρ := ρ ∘ aff a b) hD (by simpa [aff_zero] using ha) (by simpa [aff_one] using hb)
  rw [markedLoss_aff hn h hP.left hP.right hC, markedLoss_aff hn h ha hb hD] at h1
  exact le_of_mul_le_mul_left h1 (scale_pos hn h)

/-- Without observations all partitions have the same loss. -/
theorem histLoss_empty (g : ℝ → ℝ) {k : ℕ} (hk : k = 0) (X : Fin k → ℝ) (B : Bins) :
    histLoss g X B = ∫ z in (0:ℝ)..1, (0 - g z)^2 := by
  subst hk
  have h : histogram X B = fun _ => 0 := by
    funext z; simp [histogram, sampleHeight, sampleMass]
  rw [histLoss, h]

/-- **The limiting counts are the counts of the marked minimizers.** -/
theorem mem_winCounts (hf : Continuous f) (hn : 0 < n) (h : a < b) :
    m ∈ winCounts f n a b w ↔ ∃ σ P, WinMin f n a b w σ P ∧ (markOcc w σ P).card = m := by
  have hS := (unitTarget_cont (n := n) (a := a) (b := b) (w := w) hf).squareInt
  rcases Nat.eq_zero_or_pos (cnt w a b) with h0 | h0
  · -- without observations all partitions have the same cost
    have hz (σ : ℝ → Bool) (P) (hP : PartOn a b P) (ha : σ a = false) (hb : σ b = false) :
        markOcc w σ P = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun e he => ?_
      obtain ⟨C, hC, rfl⟩ := exists_aff h hP
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      have := markCnt_le (w := w) h ha hb (hC.proper d hd).1 (hC.proper d hd).2.2
      rw [h0] at this
      exact fun h1 => (h1.trans_le this).ne rfl
    have hbest : WinMin f n a b w (fun _ => false) {(a,b)} := by
      refine ⟨PartOn.single h, rfl, rfl, fun Q hQ => ?_⟩
      obtain ⟨D, hD, rfl⟩ := exists_aff h hQ
      have hU : FreePartition ({(0,1)} : Bins) := PartOn.free.mp (PartOn.single one_pos)
      have hi : ({(0,1)} : Bins).image (affBin a b) = {(a,b)} := by
        simp [affBin, aff_zero, aff_one]
      have hl {B : Bins} (hB : FreePartition B) :=
        hB.histLoss_eq_sum hS (unitSample a b w) ▸ histLoss_empty _ ((unit_size w).trans h0) _ B
      rw [markCost_false, ← hi]
      refine le_of_mul_le_mul_left (le_of_eq ?_) (scale_pos (w := w) hn h)
      rw [← lossOf_aff hn h hU, ← lossOf_aff hn h hD, hl hU, hl hD]
    constructor
    · intro hm
      have h1 := winCounts_le hf hn h hm
      exact ⟨_, _, hbest, by rw [hz _ _ hbest.part rfl rfl]; simp; omega⟩
    · rintro ⟨σ, P, hP, rfl⟩
      rw [hz σ P hP.part hP.left hP.right]
      obtain ⟨m, hm⟩ := winCounts_nonempty hf hn h w
      have := winCounts_le hf hn h hm
      have : m = 0 := by omega
      simpa [this] using hm
  · rw [winCounts_eq hf hn h, oracleCounts_eq hS (by rw [unit_size]; exact h0.ne')]
    constructor
    · rintro ⟨ρ, C, hC, rfl⟩
      exact ⟨_, _, winMin_unscale hn h hC⟩
    · rintro ⟨σ, P, hP, rfl⟩
      obtain ⟨C, hC, rfl⟩ := exists_aff h hP.part
      exact ⟨_, C, (winMin_aff hn h hC hP.left hP.right).mp hP,
        (markOcc_aff h hP.left hP.right hC).symm⟩

end OracleCount.CLT
