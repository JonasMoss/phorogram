module

public import TameBins.NormalInterface
public import StepCounts.Meetings
public import StepCounts.Bound
public import Count.Knots
public import Count.Mixture
import Mathlib.Tactic

/-!
# The greatest count for a uniform sample

The files `StepCounts.Uniform` and `StepCounts.Law` with the name `slot` for `cell`, since they cannot
be imported together with `H1Counts`, which has another `OracleCount.cell`. The greatest count for the
uniform density is the number of the `j ≤ n` such that exactly `j` observations are below `j/n`, and
the cells of the observations are uniform on the `n^n` assignments.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open OracleCount
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {δ : ℝ}

def slot (X : Fin n → ℝ) (i : Fin n) : ℕ := ⌊(n : ℝ) * X i⌋₊

def flat (_ : ℝ) : ℝ := 1

theorem leftCDF_grid (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (j : ℕ) :
    leftCDF X ((j : ℝ) / n) = (below (slot X) j : ℝ) / n := by
  unfold leftCDF below slot
  rw [Finset.sum_boole]
  congr 3
  ext i
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Nat.floor_lt (mul_nonneg hn.le (hX i).1), lt_div_iff₀ hn, mul_comm]

theorem leftCDF_nat (X : Fin n → ℝ) (t : ℝ) :
    leftCDF X t = ((Finset.univ.filter fun i => X i < t).card : ℝ) / n := by
  simp [leftCDF, Finset.sum_boole]

theorem flat_bound (x : ℝ) : |flat x| ≤ 1 := by simp [flat]

theorem flat_loss (h : PartitionOn allowed B) (X : Fin n → ℝ) :
    histLoss flat X B = lossOf flat X B := h.histLoss_eq X measurable_const flat_bound

/-- Exact partition through any set of meetings before time n. -/
theorem exists_exact (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 1 ≤ j ∧ j < n ∧ below (slot X) j = j) :
    ∃ B, PartitionOn (fun t => t = 0 ∨ t = 1 ∨ ∃ j ∈ S, t = (j : ℝ) / n) B ∧
      B.card = S.card + 1 ∧ ∀ e ∈ B, leftCDF X e.1 = e.1 ∧ leftCDF X e.2 = e.2 := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{(0, 1)}, ?_, by simp, ?_⟩
    · constructor <;> simp
    · intro e he
      rw [Finset.mem_singleton.mp he]
      constructor
      · simp [leftCDF, fun i => not_lt.mpr (hX i).1]
      · simp [leftCDF, fun i => (hX i).2, hn'.ne']
  | insert j S hj ih =>
    obtain ⟨B, hB, hc, hm⟩ := ih fun i hi => hS i (Finset.mem_insert_of_mem hi)
    obtain ⟨h1, hjn, hb⟩ := hS j (Finset.mem_insert_self _ _)
    have hj0 : (0 : ℝ) < (j : ℝ) / n := div_pos (by exact_mod_cast h1) hn'
    have hj1 : (j : ℝ) / n < 1 := (div_lt_one hn').mpr (by exact_mod_cast hjn)
    have hnew : ¬ ((j : ℝ) / n = 0 ∨ (j : ℝ) / n = 1 ∨ ∃ i ∈ S, (j : ℝ) / n = (i : ℝ) / n) := by
      rintro (h | h | ⟨i, hi, h⟩)
      · exact hj0.ne' h
      · exact hj1.ne h
      · have : j = i := by exact_mod_cast (div_left_inj₀ hn'.ne').mp h
        exact hj (this ▸ hi)
    obtain ⟨⟨l, r⟩, he, hlm⟩ := hB.covers _ ⟨hj0.le, hj1⟩
    have hl : l < (j : ℝ) / n := lt_of_le_of_ne hlm.1 fun h => hnew (h ▸ (hB.knots _ he).1)
    have hB' : PartitionOn (fun t => t = 0 ∨ t = 1 ∨ ∃ i ∈ insert j S, t = (i : ℝ) / n) B := by
      refine ⟨hB.proper, fun e he => ⟨?_, ?_⟩, hB.sep, hB.covers⟩
      · exact (hB.knots e he).1.imp_right (Or.imp_right
          fun ⟨i, hi, h⟩ => ⟨i, Finset.mem_insert_of_mem hi, h⟩)
      · exact (hB.knots e he).2.imp_right (Or.imp_right
          fun ⟨i, hi, h⟩ => ⟨i, Finset.mem_insert_of_mem hi, h⟩)
    refine ⟨splitBin B l ((j : ℝ) / n) r, hB'.split he hl hlm.2
      (Or.inr (Or.inr ⟨j, Finset.mem_insert_self _ _, rfl⟩)), ?_, ?_⟩
    · have h₁ : (l, (j : ℝ) / n) ∉ B := fun h => hnew (hB.knots _ h).2
      have h₂ : ((j : ℝ) / n, r) ∉ B := fun h => hnew (hB.knots _ h).1
      unfold splitBin
      rw [Finset.card_insert_of_notMem (by simp [h₁, hl.ne]),
        Finset.card_insert_of_notMem (by simp [h₂]), Finset.card_erase_add_one he, hc,
        Finset.card_insert_of_notMem hj]
    · have hx : leftCDF X ((j : ℝ) / n) = (j : ℝ) / n := by rw [leftCDF_grid hX, hb]
      intro e h
      simp only [splitBin, Finset.mem_insert] at h
      rcases h with rfl | rfl | h
      · exact ⟨(hm _ he).1, hx⟩
      · exact ⟨hx, (hm _ he).2⟩
      · exact hm e (Finset.mem_erase.mp h).2

/-- Zero loss with one occupied bin per meeting. -/
theorem meetings_attained (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) :
    ∃ B, FreePartition B ∧ histLoss flat X B = 0 ∧
      occupied X B = (meetTimes (slot X) n).card := by
  have hlast : n ∈ meetTimes (slot X) n := by
    refine mem_meetTimes.mpr ⟨⟨hn, le_rfl⟩, ?_⟩
    have h := leftCDF_grid hX n
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [div_self hn', eq_div_iff hn'] at h
    have h₁ : leftCDF X 1 = 1 := by simp [leftCDF, fun i => (hX i).2, hn']
    rw [h₁, one_mul] at h
    exact_mod_cast h.symm
  obtain ⟨B, hB, hc, hm⟩ := exists_exact hn hX ((meetTimes (slot X) n).erase n) (by
    intro j hj
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_meetTimes.mp hj
    exact ⟨h₁, lt_of_le_of_ne h₂ hne, h₃⟩)
  have hmass (e : ℝ × ℝ) (he : e ∈ B) : sampleMass X e.1 e.2 = e.2 - e.1 := by
    rw [sampleMass_eq X (hB.proper e he).2.1.le, (hm e he).1, (hm e he).2]
  refine ⟨B, hB.free, ?_, ?_⟩
  · rw [flat_loss hB]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [binLossOf_const (f := flat) (c := 1) (hB.proper e he).2.1 (fun _ _ => rfl), hmass e he]
    simp
  · rw [occupied, Finset.filter_true_of_mem, hc, Finset.card_erase_add_one hlast]
    intro e he
    rw [hmass e he]
    exact sub_pos.mpr (hB.proper e he).2.1

/-- At every knot the empirical CDF is within the root loss of the diagonal. -/
theorem knot_close (hX : ∀ i, 0 ≤ X i) (hB : PartitionOn allowed B) {e : ℝ × ℝ} (he : e ∈ B) :
    (leftCDF X e.2 - e.2) ^ 2 ≤ histLoss flat X B := by
  obtain ⟨h₀, h₁, h₂⟩ := hB.proper e he
  have h2 : 0 ≤ e.2 := h₀.trans h₁.le
  have hk := hB.at_knot hX ⟨h2, h₂⟩ (by
    intro g hg hlt
    rcases hB.sep g hg e he with rfl | h | h
    · exact le_rfl
    · exact h.trans h₁.le
    · linarith)
  let g : ℝ → ℝ := fun z => histogram X B z - 1
  have hg := (hB.integrate X (fun c _ => c - 1) fun _ => continuous_const).1
  have hg2 := (hB.integrate X (fun c _ => (c - 1) ^ 2) fun _ => continuous_const).1
  have hsub : uIcc 0 e.2 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le h2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl h₂
  have hg' : IntervalIntegrable g volume 0 e.2 := hg.mono_set hsub
  have hg2' : IntervalIntegrable (fun z => g z ^ 2) volume 0 e.2 := hg2.mono_set hsub
  have hI : (∫ z in (0 : ℝ)..e.2, g z) = leftCDF X e.2 - e.2 := by
    have hH : IntervalIntegrable (histogram X B) volume 0 e.2 :=
      (hB.histogram_integrable X).mono_set hsub
    simp only [g]
    rw [intervalIntegral.integral_sub hH intervalIntegrable_const, hk]
    simp
  set s := leftCDF X e.2 - e.2
  have hpos : 0 ≤ ∫ z in (0 : ℝ)..e.2, (g z - s) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall h2 fun _ => sq_nonneg _
  have hexp : (∫ z in (0 : ℝ)..e.2, (g z - s) ^ 2) =
      (∫ z in (0 : ℝ)..e.2, g z ^ 2) - 2 * s * s + e.2 * s ^ 2 := by
    have : ∀ z, (g z - s) ^ 2 = g z ^ 2 - 2 * s * g z + s ^ 2 := fun z => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (hg2'.sub (hg'.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2' (hg'.const_mul _),
      intervalIntegral.integral_const_mul, hI]
    simp
  have hle : (∫ z in (0 : ℝ)..e.2, g z ^ 2) ≤ histLoss flat X B := by
    exact intervalIntegral.integral_mono_interval le_rfl h2 h₂
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hg2
  nlinarith [sq_nonneg s]

/-- If no observation lies within δ of a multiple of 1/n, loss at most δ² leaves
at most one occupied bin per meeting. -/
theorem occupied_le_meetings (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (hgap : ∀ i, ∀ j ≤ n, δ < |X i - (j : ℝ) / n|)
    (hB : PartitionOn allowed B) (hl : histLoss flat X B ≤ δ ^ 2) :
    occupied X B ≤ (meetTimes (slot X) n).card := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let N : ℝ → ℕ := fun t => (Finset.univ.filter fun i => X i < t).card
  have hN (t : ℝ) : leftCDF X t = (N t : ℝ) / n := leftCDF_nat X t
  have hNle (t : ℝ) : N t ≤ n := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun i => X i < t
  have hlt (e : ℝ × ℝ) (he : e ∈ B) (hp : 0 < sampleMass X e.1 e.2) : N e.1 < N e.2 := by
    rw [sampleMass_eq X (hB.proper e he).2.1.le, hN, hN, sub_pos, div_lt_div_iff_of_pos_right hn'] at hp
    exact_mod_cast hp
  have hmono {a b : ℝ} (h : a ≤ b) : N a ≤ N b :=
    Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h' => lt_of_lt_of_le h' h)
  refine Finset.card_le_card_of_injOn (fun e => N e.2) ?_ ?_
  · intro e he
    obtain ⟨heB, hp⟩ := Finset.mem_filter.mp he
    refine mem_meetTimes.mpr ⟨⟨(Nat.zero_le _).trans_lt (hlt e heB hp), hNle _⟩, ?_⟩
    have hc := abs_le.mp (abs_le_of_sq_le_sq ((knot_close (fun i => (hX i).1) hB heB).trans hl) hδ)
    rw [hN] at hc
    have hsame : leftCDF X ((N e.2 : ℝ) / n) = leftCDF X e.2 := by
      unfold leftCDF
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hg := hgap i _ (hNle e.2)
      have : X i < (N e.2 : ℝ) / n ↔ X i < e.2 := by
        rcases lt_abs.mp hg with h | h
        · exact iff_of_false (by linarith) (by linarith [hc.1])
        · exact iff_of_true (by linarith) (by linarith [hc.2])
      simp only [this]
    rw [leftCDF_grid hX, hN, div_left_inj₀ hn'.ne'] at hsame
    exact_mod_cast hsame
  · intro e he g hg heq
    obtain ⟨heB, hpe⟩ := Finset.mem_filter.mp he
    obtain ⟨hgB, hpg⟩ := Finset.mem_filter.mp hg
    simp only at heq
    rcases hB.sep e heB g hgB with h | h | h
    · exact h
    · have := hmono h; have := hlt g hgB hpg; omega
    · have := hmono h; have := hlt e heB hpe; omega

/-- **The largest oracle count for the uniform density is the number of meetings**,
for every sample avoiding the multiples of 1/n. -/
theorem uniform_greatest (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1)
    (hgrid : ∀ i, ∀ j ≤ n, X i ≠ (j : ℝ) / n) :
    IsGreatest (oracleCounts flat X) (meetTimes (slot X) n).card := by
  obtain ⟨B₀, hB₀, hl₀, hc₀⟩ := meetings_attained hn hX
  constructor
  · intro τ hτ
    refine ⟨B₀, hB₀, fun C _ => ?_, hc₀⟩
    rw [hl₀]; linarith [histLoss_nonneg flat X C]
  · intro m hm
    have hne : (Finset.univ ×ˢ Finset.range (n + 1) : Finset (Fin n × ℕ)).Nonempty :=
      ⟨(⟨0, hn⟩, 0), by simp⟩
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _
      (fun p : Fin n × ℕ => |X p.1 - (p.2 : ℝ) / n|) hne
    have hpos : 0 < |X p.1 - (p.2 : ℝ) / n| := abs_pos.mpr (sub_ne_zero.mpr
      (hgrid _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2))))
    set d := |X p.1 - (p.2 : ℝ) / n|
    obtain ⟨B, hB, hl, rfl⟩ := hm ((d / 2) ^ 2) (by positivity)
    refine occupied_le_meetings hn hX (by positivity : (0 : ℝ) ≤ d / 2) ?_ hB ?_
    · intro i j hj
      have := hmin (i, j) (Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)
      simp only at this
      linarith
    · simpa [hl₀] using hl B₀ hB₀

def uniformLaw : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure uniformLaw := ⟨by simp [uniformLaw]⟩

theorem uniform_ae (n : ℕ) : ∀ᵐ X ∂iidLaw uniformLaw n,
    (∀ i, X i ∈ Ico (0 : ℝ) 1) ∧ ∀ i, ∀ j ≤ n, X i ≠ (j : ℝ) / n := by
  have h₁ : ∀ᵐ x ∂uniformLaw, x ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  have h₂ : ∀ᵐ x ∂uniformLaw, ∀ j : ℕ, x ≠ (j : ℝ) / n :=
    ae_all_iff.mpr fun j => ae_restrict_of_ae (Measure.ae_ne volume _)
  have h (i : Fin n) : ∀ᵐ X ∂iidLaw uniformLaw n,
      X i ∈ Ico (0 : ℝ) 1 ∧ ∀ j : ℕ, X i ≠ (j : ℝ) / n :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => uniformLaw) i).ae (h₁.and h₂)
  filter_upwards [ae_all_iff.mpr h] with X hX
  exact ⟨fun i => (hX i).1, fun i j _ => (hX i).2 j⟩

/-- The cells of a uniform sample are uniform on the n^n assignments. -/
theorem slot_law (hn : 0 < n) (Q : (Fin n → ℕ) → Prop) [DecidablePred Q] :
    (iidLaw uniformLaw n).real {X | Q (slot X)} =
      (((cells (Fin n) n).filter Q).card : ℝ) / (n : ℝ) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let R : (Fin n → ℕ) → Set (Fin n → ℝ) := fun c =>
    univ.pi fun i => Ico ((c i : ℝ) / n) (((c i : ℝ) + 1) / n)
  have hR (X : Fin n → ℝ) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (c : Fin n → ℕ) :
      X ∈ R c ↔ slot X = c := by
    simp only [R, mem_univ_pi, funext_iff, slot]
    refine forall_congr' fun i => ?_
    rw [Nat.floor_eq_iff (mul_nonneg hn'.le (hX i).1), mem_Ico, div_le_iff₀ hn', lt_div_iff₀ hn',
      mul_comm]
  have hae : {X | Q (slot X)} =ᵐ[iidLaw uniformLaw n] ⋃ c ∈ (cells (Fin n) n).filter Q, R c := by
    filter_upwards [uniform_ae n] with X hX
    change Q (slot X) ↔ X ∈ ⋃ c ∈ (cells (Fin n) n).filter Q, R c
    simp only [mem_iUnion, exists_prop, hR X hX.1]
    constructor
    · intro h
      refine ⟨slot X, Finset.mem_filter.mpr ⟨mem_cells.mpr fun i => ?_, h⟩, rfl⟩
      exact (Nat.floor_lt (mul_nonneg hn'.le (hX.1 i).1)).mpr (by nlinarith [(hX.1 i).2])
    · rintro ⟨c, hc, rfl⟩
      exact (Finset.mem_filter.mp hc).2
  have hm (c : Fin n → ℕ) : MeasurableSet (R c) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hv (c : Fin n → ℕ) (hc : c ∈ cells (Fin n) n) :
      (iidLaw uniformLaw n).real (R c) = 1 / (n : ℝ) ^ n := by
    have h₁ (i : Fin n) : uniformLaw (Ico ((c i : ℝ) / n) (((c i : ℝ) + 1) / n)) =
        ENNReal.ofReal (1 / n) := by
      have hs : Ico ((c i : ℝ) / n) (((c i : ℝ) + 1) / n) ⊆ Ico 0 1 := by
        refine Ico_subset_Ico (by positivity) ((div_le_one hn').mpr ?_)
        exact_mod_cast mem_cells.mp hc i
      rw [uniformLaw, Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hs,
        Real.volume_Ico]
      congr 1; ring
    rw [measureReal_def, iidLaw, Measure.pi_pi]
    simp_rw [h₁]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), one_div, inv_pow, one_div]
  have hd : Set.PairwiseDisjoint (↑((cells (Fin n) n).filter Q)) R := by
    intro c _ d _ hcd
    rw [Function.onFun, disjoint_left]
    intro X hc hd
    apply hcd
    ext i
    have h₁ := hc i (mem_univ i)
    have h₂ := hd i (mem_univ i)
    simp only [mem_Ico, div_le_iff₀ hn', lt_div_iff₀ hn'] at h₁ h₂
    have a : (c i : ℝ) < d i + 1 := h₁.1.trans_lt h₂.2
    have b : (d i : ℝ) < c i + 1 := h₂.1.trans_lt h₁.2
    have a' : c i < d i + 1 := by exact_mod_cast a
    have b' : d i < c i + 1 := by exact_mod_cast b
    omega
  rw [measureReal_congr hae, measureReal_biUnion_finset hd fun c _ => hm c,
    Finset.sum_congr rfl fun c hc => hv c (Finset.mem_filter.mp hc).1, Finset.sum_const,
    nsmul_eq_mul, mul_one_div]

end TameBins.FlatPiece
