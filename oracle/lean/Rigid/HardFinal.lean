module

public import Rigid.HardFrame
public import Rigid.HardFixed
import CountClt.PiecesLower
import Mathlib.Tactic

/-!
# The hard intervals hold few bins

The proof of `FewHard`. There are finitely many events, one for each anchor, two for the outer
knots of each critical point, one for the zones of each critical point, and one for the numbers of
observations. The bound Y is the sum of the greatest counts in the last zones.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount OracleCount.CLT
  OracleCount.GeneralPilot OracleCount.AlmostSure
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace Rigid

variable {g : ℝ → ℝ} {n : ℕ} {δ D ℓ : ℝ} {w : Batch} {Z W : Finset ℝ}

/-- Moments of a sum over a finite set, in one unit E. -/
theorem moments_finset (s : Finset ℝ) (M : ℝ → ℕ → ℝ) : ∃ B : ℕ → ℝ, ∀ (P : Measure Batch)
    [IsProbabilityMeasure P] (X : ℝ → Batch → ℝ) (E : ℝ), 0 ≤ E →
      (∀ z ∈ s, Moments P (X z) fun q => M z q * E^q) →
      Moments P (fun w => ∑ z ∈ s, X z w) fun q => B q * E^q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun P _ X E hE _ => ?_⟩
    simp only [Finset.sum_empty]
    refine (Moments.const le_rfl).weaken fun k => ?_
    rw [one_mul]; exact pow_le_pow_left₀ le_rfl hE k
  | insert a s ha ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨fun q => 2^(q-1)*(M a q + B q), fun P _ X E hE h => ?_⟩
    simp only [Finset.sum_insert ha]
    refine ((h a (Finset.mem_insert_self _ _)).add
      (hB P X E hE fun z hz => h z (Finset.mem_insert_of_mem hz))).weaken fun q => le_of_eq ?_
    ring

/-- The good event gives the list of cuts. -/
theorem list_of_events (hf : Frame Z W δ D)
    (hmono : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → (∀ z ∈ Z, z ∉ Ioo a b) →
      StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b))
    (hW : ∀ c ∈ W, c ≠ 0 → c ≠ 1 → ∃ τ ∈ Ioo (c - D/4) (c + D/4), AllHave g n 0 1 w τ)
    {ϑ : ℝ} {ρ : ℝ → ℝ} (hϑ : ϑ ≤ D/4) (hρ0 : ∀ z ∈ Z, 0 < ρ z) (hρ : ∀ z ∈ Z, ρ z ≤ ϑ)
    (hℓ : ∀ z ∈ Z, ℓ ≤ 3/4*ρ z) (hℓD : ℓ ≤ D/2)
    (h1 : ∀ z ∈ Z, ∃ τ ∈ Ioo (z - ϑ) (z - ϑ/2), AllHave g n 0 1 w τ)
    (h2 : ∀ z ∈ Z, ∃ τ ∈ Ioo (z + ϑ/2) (z + ϑ), AllHave g n 0 1 w τ)
    (h3 : ∀ z ∈ Z, CoreStep g n z ϑ (ρ z) w) (hfill : Filled g n ℓ w) :
    ∃ K, CutList g n w K ∧ hardCount g n δ w K ≤ ∑ z ∈ Z, winHi g n (z - ρ z) (z + ρ z) w := by
  classical
  have hD := hf.pos
  have hW' (c : ℝ) : ∃ τ, (c ∈ W → c ≠ 0 → c ≠ 1 → τ ∈ Ioo (c - D/4) (c + D/4) ∧
      AllHave g n 0 1 w τ) ∧ (c = 0 → τ = 0) ∧ (c = 1 → τ = 1) := by
    by_cases h0 : c = 0
    · subst h0
      exact ⟨0, fun _ h => absurd rfl h, fun _ => rfl, fun h => absurd h zero_ne_one⟩
    by_cases h1 : c = 1
    · subst h1
      exact ⟨1, fun _ _ h => absurd rfl h, fun h => absurd h one_ne_zero, fun _ => rfl⟩
    by_cases hc : c ∈ W
    · obtain ⟨τ, hτ, h⟩ := hW c hc h0 h1
      exact ⟨τ, fun _ _ _ => ⟨hτ, h⟩, fun h => absurd h h0, fun h => absurd h h1⟩
    · exact ⟨0, fun h => absurd h hc, fun h => absurd h h0, fun h => absurd h h1⟩
  choose s hs hs0 hs1 using hW'
  refine list_of_knots hf hmono (s := s) (hs0 0 rfl) (hs1 1 rfl) (fun c hc => ?_) (fun c hc => ?_)
    (fun c hc h0 h1 => (hs c hc h0 h1).2) hρ0 (fun z hz => (hρ z hz).trans hϑ) hℓ hℓD
    (fun z hz => ?_) hfill
  · by_cases h0 : c = 0
    · rw [h0, hs0 0 rfl, sub_self, abs_zero]; positivity
    by_cases h1 : c = 1
    · rw [h1, hs1 1 rfl, sub_self, abs_zero]; positivity
    have h4 := (hs c hc h0 h1).1
    exact abs_le.mpr ⟨by linarith [h4.1], by linarith [h4.2]⟩
  · by_cases h0 : c = 0
    · rw [h0, hs0 0 rfl]; simp
    by_cases h1 : c = 1
    · rw [h1, hs1 1 rfl]; simp
    have h4 := (hs c hc h0 h1).1
    have h5 := hf.sep c (Finset.mem_union_left _ hc) 0 (Finset.mem_union_left _ hf.zero) h0
    have h6 := hf.sep c (Finset.mem_union_left _ hc) 1 (Finset.mem_union_left _ hf.one) h1
    have h7 := hf.unit c (Finset.mem_union_left _ hc)
    rw [sub_zero, abs_of_nonneg h7.1] at h5
    rw [abs_sub_comm, abs_of_nonneg (by linarith [h7.2])] at h6
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  · obtain ⟨u, hu, hu'⟩ := h1 z hz
    obtain ⟨v, hv, hv'⟩ := h2 z hz
    exact h3 z hz u (Ioo_subset_Icc_self hu) v (Ioo_subset_Icc_self hv) hu' hv'

/-- A union of events that are not good. -/
theorem union_small {P : Measure Batch} [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι)
    {A : ι → Set Batch} {ε : ℝ} (h : ∀ i ∈ s, P.real (A i) ≤ ε) :
    P.real (⋃ i ∈ s, A i) ≤ s.card * ε := by
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **The hard intervals hold few bins.** -/
theorem few_hard : FewHard := by
  classical
  intro g hg h
  have hr := h.regular hg
  have := hr.h1.prob
  obtain ⟨Z₁, hcrit, hmono₁⟩ := h.crit
  -- the critical points inside of (0,1)
  set Z := Z₁.filter fun z => z ∈ Ioo (0:ℝ) 1
  have hZ (z : ℝ) (hz : z ∈ Z) : z ∈ Ioo (0:ℝ) 1 := (Finset.mem_filter.mp hz).2
  have hmono (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hno : ∀ z ∈ Z, z ∉ Ioo a b) :
      StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b) :=
    hmono₁ a b ha hab hb fun z hz hzI =>
      hno z (Finset.mem_filter.mpr ⟨hz, ha.trans_lt hzI.1, hzI.2.trans_le hb⟩) hzI
  have hcrit' : ∀ z ∈ Z, ∃ α, CritAt g z α := fun z hz => hcrit z (Finset.mem_filter.mp hz).1
  choose! α hα using hcrit'
  obtain ⟨e, he, he1⟩ := exists_pos_le Z (g := fun z => 1/(12+6*α z)) fun z hz => by
    have := (hα z hz).2.1
    positivity
  refine ⟨e, he, fun δ hδ q hq => ?_⟩
  obtain ⟨W, D, hf⟩ := exists_frame hZ hδ
  have hD := hf.pos
  have hcore (z : ℝ) (hz : z ∈ Z) := core_cuts hr (hα z hz)
  choose! ϑ₁ hϑ₁ hcore using hcore
  obtain ⟨ϑ₂, hϑ₂, h2⟩ := exists_pos_le Z hϑ₁
  obtain ⟨ϑ, hϑ, hϑ1, hϑ2⟩ : ∃ ϑ, 0 < ϑ ∧ ϑ ≤ ϑ₂ ∧ ϑ ≤ D/4 :=
    ⟨min ϑ₂ (D/4), lt_min hϑ₂ (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hin (c : ℝ) (hc : c ∈ W ∪ Z) (h0 : c ≠ 0) (h1 : c ≠ 1) : D ≤ c ∧ D ≤ 1 - c := by
    have h5 := hf.sep c hc 0 (Finset.mem_union_left _ hf.zero) h0
    have h6 := hf.sep c hc 1 (Finset.mem_union_left _ hf.one) h1
    have h7 := hf.unit c hc
    rw [sub_zero, abs_of_nonneg h7.1] at h5
    rw [abs_sub_comm, abs_of_nonneg (by linarith [h7.2])] at h6
    exact ⟨h5, h6⟩
  have hinZ (z : ℝ) (hz : z ∈ Z) : D ≤ z ∧ D ≤ 1 - z :=
    hin z (Finset.mem_union_right _ hz) (hZ z hz).1.ne' (hZ z hz).2.ne
  have hcore' (z : ℝ) (hz : z ∈ Z) := hcore z hz ϑ hϑ (hϑ1.trans (h2 z hz))
    (by linarith [hinZ z hz]) (by linarith [hinZ z hz])
  choose! M hM using hcore'
  obtain ⟨B, hB⟩ := moments_finset Z fun z q => |M z q|
  refine ⟨max 1 (B q), ?_⟩
  -- all events
  have a1 : ∀ᶠ n : ℕ in atTop, ∀ z ∈ Z, _ :=
    (Finset.eventually_all Z).mpr fun z hz => hM z hz (q+1)
  have a2 : ∀ᶠ n : ℕ in atTop, ∀ c ∈ W, c ≠ 0 → c ≠ 1 → (poissonSample (densLaw g) n).real
      {w | ¬ ∃ τ ∈ Ioo (c - D/4) (c + D/4), AllHave g n 0 1 w τ} ≤ ((n:ℝ)^(q+1))⁻¹ := by
    refine (Finset.eventually_all W).mpr fun c hc => ?_
    by_cases h0 : c = 0
    · exact .of_forall fun n h => absurd h0 h
    by_cases h1 : c = 1
    · exact .of_forall fun n _ h => absurd h1 h
    obtain ⟨h5, h6⟩ := hin c (Finset.mem_union_left _ hc) h0 h1
    exact (fixed_cut h hg (by linarith) (by linarith) (by linarith) (q+1)).mono fun n h _ _ => h
  have a3 : ∀ᶠ n : ℕ in atTop, ∀ z ∈ Z, (poissonSample (densLaw g) n).real
      {w | ¬ ∃ τ ∈ Ioo (z - ϑ) (z - ϑ/2), AllHave g n 0 1 w τ} ≤ ((n:ℝ)^(q+1))⁻¹ :=
    (Finset.eventually_all Z).mpr fun z hz =>
      fixed_cut h hg (by linarith [hinZ z hz]) (by linarith) (by linarith [hinZ z hz]) (q+1)
  have a4 : ∀ᶠ n : ℕ in atTop, ∀ z ∈ Z, (poissonSample (densLaw g) n).real
      {w | ¬ ∃ τ ∈ Ioo (z + ϑ/2) (z + ϑ), AllHave g n 0 1 w τ} ≤ ((n:ℝ)^(q+1))⁻¹ :=
    (Finset.eventually_all Z).mpr fun z hz =>
      fixed_cut h hg (by linarith [hinZ z hz]) (by linarith) (by linarith [hinZ z hz]) (q+1)
  filter_upwards [a1, a2, a3, a4, counts_ok hr (show 0 < ϑ/2 by positivity) (q+1),
    eventually_ge_atTop (W.card + Z.card + Z.card + Z.card + 1)] with n b1 b2 b3 b4 b5 hn
  choose! ρ r1 r2 r3 r4 using b1
  have hnp : 0 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hnp
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hnp
  set P := poissonSample (densLaw g) n
  set E := (n:ℝ)^(1/2 - e : ℝ)
  have hE : 0 < E := by positivity
  have hx : 0 < (n:ℝ)^(-(1/4):ℝ) := by positivity
  have hx1 : (n:ℝ)^(-(1/4):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hρ0 (z : ℝ) (hz : z ∈ Z) : 0 < ρ z := lt_of_lt_of_le (by positivity) (r1 z hz)
  -- the bound
  have hY : Moments P (fun w => ∑ z ∈ Z, winHi g n (z - ρ z) (z + ρ z) w) fun q => B q * E^q := by
    refine hB P (fun z => winHi g n (z - ρ z) (z + ρ z)) E hE.le fun z hz =>
      (r3 z hz).weaken fun k => ?_
    refine mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
      (abs_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [he1 z hz])
  refine ⟨_, hY.meas, hY.nonneg, hY.int q, (hY.le q).trans ?_, ?_⟩
  · rw [mul_pow]
    gcongr
    exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hq.ne')
  -- the bad event
  let A₁ (c : ℝ) : Set Batch := {w | c ≠ 0 ∧ c ≠ 1 ∧
    ¬ ∃ τ ∈ Ioo (c - D/4) (c + D/4), AllHave g n 0 1 w τ}
  let A₂ (z : ℝ) : Set Batch := {w | ¬ ∃ τ ∈ Ioo (z - ϑ) (z - ϑ/2), AllHave g n 0 1 w τ}
  let A₃ (z : ℝ) : Set Batch := {w | ¬ ∃ τ ∈ Ioo (z + ϑ/2) (z + ϑ), AllHave g n 0 1 w τ}
  let A₄ (z : ℝ) : Set Batch := {w | ¬ CoreStep g n z ϑ (ρ z) w}
  let A₅ : Set Batch := {w | ¬ Filled g n (ϑ/2*(n:ℝ)^(-(1/4):ℝ)) w}
  have hsub : {w | ¬ ∃ K, CutList g n w K ∧ hardCount g n δ w K ≤
      ∑ z ∈ Z, winHi g n (z - ρ z) (z + ρ z) w} ⊆
      (((⋃ c ∈ W, A₁ c) ∪ ⋃ z ∈ Z, A₂ z) ∪ ⋃ z ∈ Z, A₃ z) ∪ (⋃ z ∈ Z, A₄ z) ∪ A₅ := by
    intro w hw
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hnot
    refine hw (list_of_events hf hmono (ϑ := ϑ) (ρ := ρ) (ℓ := ϑ/2*(n:ℝ)^(-(1/4):ℝ))
      (fun c hc h0 h1 => by_contra fun h => k1 (mem_biUnion hc ⟨h0, h1, h⟩)) hϑ2 hρ0 r2
      (fun z hz => ?_) ?_ (fun z hz => by_contra fun h => k2 (mem_biUnion hz h))
      (fun z hz => by_contra fun h => k3 (mem_biUnion hz h))
      (fun z hz => by_contra fun h => k4 (mem_biUnion hz h)) (by_contra k5))
    · nlinarith [r1 z hz]
    · nlinarith
  have c1 := union_small (P := P) W (A := A₁) (ε := ((n:ℝ)^(q+1))⁻¹) fun c hc => by
    by_cases h0 : c = 0
    · simp only [A₁, h0]; simp
    by_cases h1 : c = 1
    · simp only [A₁, h1]; simp
    refine le_trans ?_ (b2 c hc h0 h1)
    exact measureReal_mono (fun w hw => hw.2.2) (measure_ne_top _ _)
  have c2 := union_small (P := P) Z (A := A₂) b3
  have c3 := union_small (P := P) Z (A := A₃) b4
  have c4 := union_small (P := P) Z (A := A₄) r4
  have hn' : ((W.card:ℝ) + Z.card + Z.card + Z.card + 1) ≤ n := by exact_mod_cast hn
  have c5 := measureReal_union_le (μ := P)
    ((((⋃ c ∈ W, A₁ c) ∪ ⋃ z ∈ Z, A₂ z) ∪ ⋃ z ∈ Z, A₃ z) ∪ (⋃ z ∈ Z, A₄ z)) A₅
  have c6 := measureReal_union_le (μ := P)
    (((⋃ c ∈ W, A₁ c) ∪ ⋃ z ∈ Z, A₂ z) ∪ ⋃ z ∈ Z, A₃ z) (⋃ z ∈ Z, A₄ z)
  have c7 := measureReal_union_le (μ := P) ((⋃ c ∈ W, A₁ c) ∪ ⋃ z ∈ Z, A₂ z) (⋃ z ∈ Z, A₃ z)
  have c8 := measureReal_union_le (μ := P) (⋃ c ∈ W, A₁ c) (⋃ z ∈ Z, A₂ z)
  have b5 : P.real A₅ ≤ ((n:ℝ)^(q+1))⁻¹ := b5
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  calc _ ≤ ((W.card:ℝ) + Z.card + Z.card + Z.card + 1)*((n:ℝ)^(q+1))⁻¹ := by linarith
    _ ≤ n*((n:ℝ)^(q+1))⁻¹ := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end Rigid
