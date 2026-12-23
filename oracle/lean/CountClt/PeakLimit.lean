module

public import CountClt.PeakClass
public import CountClt.PiecesApprox
public import CountClt.LimitFinal
import CountClt.LimitClt
import CountClt.LimitNear
import Mathlib.Tactic

/-! # One constant also for densities with a smooth maximum

Section 10.7 of `oracle/notes/clt-lean.md`. For the class `PeakSmooth` the variance of the count,
divided by n, has the same limit v as for smooth pieces. The windows outside of the zones around the
critical points add v times their probability (`IsGrid.peak_close`), and the zones have a small
probability. For each error the zones and the length of the windows are fixed before n is large.
`count_clt_peak` is the result for the class, and `count_clt_smooth` is the case of two
derivatives. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f : ℝ → ℝ} {Z : Finset ℝ} {ϑ L lo hi Λ v q₁ q₂ : ℝ} {n N K i₁ i₂ : ℕ} {s p : ℕ → ℝ}
  {r : ℕ → ℕ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-! ### Sums over the windows -/

/-- The variance of the sum over the windows. -/
theorem offCen_varP (g : Cuts p K) (hf : Continuous f) [IsProbabilityMeasure (densLaw f)]
    (hn : 0 < n) (hw : IsWin win) : varP (densLaw f) n (offCen win f n Z ϑ p K) =
      (∑ a ∈ Finset.range K, Var[offPart win f n Z ϑ p a; poissonSample (densLaw f) n])/n := by
  have own (a : Fin K) : Measurable[countField (HalfGrid.region p K a)]
      (offCen win f n Z ϑ p K a) :=
    (Measurable.sub_const (offPart_meas hw hf hn (g.lt a a.2)) _).mono
      (countField_mono subset_union_left) le_rfl
  have hi : iIndepFun (offCen win f n Z ϑ p K) (poissonSample (densLaw f) n) :=
    (iIndepFun_iff_iIndep _ _ _).mpr (iIndep_of_iIndep_of_le (field_iIndep _ _ g.region_disj)
      fun a => (own a).comap_le)
  have m (a : Fin K) := four_two (offPart_four (Z := Z) (ϑ := ϑ) hw hf hn (g.lt a a.2))
  have e : total (offCen win f n Z ϑ p K) = ∑ a, offCen win f n Z ϑ p K a := by
    funext w; rw [total, Finset.sum_apply]
  have m' (a : Fin K) : MemLp (offCen win f n Z ϑ p K a) 2 (poissonSample (densLaw f) n) :=
    (m a).sub (memLp_const _)
  rw [varP, e, IndepFun.variance_sum (fun a _ => m' a) fun a _ b _ hab => hi.indepFun hab,
    ← Fin.sum_univ_eq_sum_range fun a =>
      Var[offPart win f n Z ϑ p a; poissonSample (densLaw f) n]]
  congr 1
  exact Finset.sum_congr rfl fun a _ => variance_sub_const (m a).aestronglyMeasurable _

/-- The covariance of the sum over the windows with the sample size. -/
theorem offCen_covP (g : Cuts p K) (hf : Continuous f) [IsProbabilityMeasure (densLaw f)]
    (hn : 0 < n) (hw : IsWin win) : covP (densLaw f) n (offCen win f n Z ϑ p K) =
      (∑ a ∈ Finset.range K,
        cov[offPart win f n Z ϑ p a, fun w => (w.1:ℝ); poissonSample (densLaw f) n])/n := by
  have m (a : Fin K) := four_two (offPart_four (Z := Z) (ϑ := ϑ) hw hf hn (g.lt a a.2))
  have mN := four_two (size_facts (μ := densLaw f) (n := n)).1
  have e : total (offCen win f n Z ϑ p K) = ∑ a, offCen win f n Z ϑ p K a := by
    funext w; rw [total, Finset.sum_apply]
  have m' (a : Fin K) : MemLp (offCen win f n Z ϑ p K a) 2 (poissonSample (densLaw f) n) :=
    (m a).sub (memLp_const _)
  rw [covP, e, covariance_sum_left m' mN,
    ← Fin.sum_univ_eq_sum_range fun a =>
      cov[offPart win f n Z ϑ p a, fun w => (w.1:ℝ); poissonSample (densLaw f) n]]
  congr 1
  exact Finset.sum_congr rfl fun a _ =>
    covariance_sub_const_left ((m a).integrable one_le_two) _

/-- A sum over the windows is a sum over the gaps. -/
theorem IsGrid.sum_gaps (g : IsGrid n L N s K p r) (Φ : ℕ → ℝ) : ∑ a ∈ Finset.range K, Φ a =
    ∑ i ∈ Finset.range N, ∑ a ∈ Finset.Ico (r i) (r (i+1)), Φ a := by
  have key (j : ℕ) (hj : j ≤ N) : ∑ a ∈ Finset.Ico (r 0) (r j), Φ a =
      ∑ i ∈ Finset.range j, ∑ a ∈ Finset.Ico (r i) (r (i+1)), Φ a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih (by omega),
        Finset.sum_Ico_consecutive _ (g.mono j.zero_le (by omega)) (g.mono j.le_succ hj)]
  rw [← key N le_rfl, g.zero, g.one, Finset.range_eq_Ico]

/-- The gap of a window. -/
theorem IsGrid.exists_gap (g : IsGrid n L N s K p r) {a : ℕ} (ha : a < K) :
    ∃ i < N, a ∈ Finset.Ico (r i) (r (i+1)) := by
  obtain ⟨i, hi, h1, h2⟩ := HalfGrid.cell (p := fun i => (r i:ℝ)) (x := (a:ℝ))
    (by rw [g.zero]; simp) N (by rw [g.one]; exact_mod_cast ha)
  exact ⟨i, hi, Finset.mem_Ico.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩

/-- A sum of window statistics that are close to v times the mass, up to few bad windows and up to
windows without a statistic, which have a small mass. -/
theorem sum_off_close {R : ℕ} {U : ℕ → Prop} [DecidablePred U] {J : Finset ℕ} {Φ M : ℕ → ℝ}
    {η q m ζ T : ℝ} (hM : ∀ a < K, 0 ≤ M a) (hm : ∀ a < K, M a ≤ m) (hm0 : 0 ≤ m) (hq : 0 ≤ q)
    (hη : 0 ≤ η) (h1 : ∀ a < K, U a → a ∉ J → |Φ a - v*M a| ≤ η*M a)
    (h2 : ∀ a < K, U a → a ∈ J → |Φ a| ≤ q) (h3 : ∀ a < K, ¬U a → Φ a = 0) (hJ : J.card ≤ R)
    (hT : ∑ a ∈ Finset.range K, M a = T)
    (hζ : ∑ a ∈ Finset.range K, (if U a then 0 else M a) ≤ ζ) :
    |∑ a ∈ Finset.range K, Φ a - v*T| ≤ η*T + R*(q + |v| * m) + |v| * ζ := by
  classical
  have h0 : 0 ≤ q + |v| * m := by positivity
  have key (a) (ha : a ∈ Finset.range K) : |Φ a - v*M a| ≤
      η*M a + (if a ∈ J then q + |v| * m else 0) + |v| * (if U a then 0 else M a) := by
    have ha := Finset.mem_range.mp ha
    have e : |v*M a| = |v| * M a := by rw [abs_mul, abs_of_nonneg (hM a ha)]
    have b1 : 0 ≤ η*M a := mul_nonneg hη (hM a ha)
    by_cases hU : U a
    · rw [ite_eq_left hU, mul_zero, add_zero]
      split_ifs with hJ
      · have b2 := mul_le_mul_of_nonneg_left (hm a ha) (abs_nonneg v)
        exact (abs_sub _ _).trans (by rw [e]; linarith [h2 a ha hU hJ])
      · rw [add_zero]; exact h1 a ha hU hJ
    · rw [ite_eq_right hU, h3 a ha hU, zero_sub, abs_neg, e]
      split_ifs <;> linarith
  rw [← hT, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hT,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h5 : ((Finset.range K).filter fun a => a ∈ J).card ≤ R :=
    (Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2).trans hJ
  have h6 : (((Finset.range K).filter fun a => a ∈ J).card : ℝ) ≤ R := by exact_mod_cast h5
  have h7 := mul_le_mul_of_nonneg_right h6 h0
  have h8 := mul_le_mul_of_nonneg_left hζ (abs_nonneg v)
  linarith

/-- The mass of the windows in the zones. -/
theorem IsGrid.zone_mass (g : IsGrid n L N s K p r) (F : Frame Z ϑ q₁ q₂ N i₁ i₂ s) (hL : 0 < L)
    (hϑ : 0 ≤ ϑ) (hb : Bounds f lo hi Λ) (hhi : 0 < hi) (hf : Continuous f)
    [DecidablePred fun a => Icc (p a) (p (a+1)) ⊆ off Z ϑ] :
    ∑ a ∈ Finset.range K, (if Icc (p a) (p (a+1)) ⊆ off Z ϑ then 0
      else n*∫ x in p a..p (a+1), f x) ≤ N*(hi*(2*ϑ))*n := by
  have c := g.cuts hL F.zero F.one
  have hn := n.cast_nonneg (α := ℝ)
  rw [g.sum_gaps]
  have key (i) (hi' : i ∈ Finset.range N) : ∑ a ∈ Finset.Ico (r i) (r (i+1)),
      (if Icc (p a) (p (a+1)) ⊆ off Z ϑ then 0 else n*∫ x in p a..p (a+1), f x) ≤
        hi*(2*ϑ)*n := by
    have hi' := Finset.mem_range.mp hi'
    rcases F.zone i hi' with ⟨z, hz, e1, e2⟩ | hoff
    · rw [Finset.sum_congr rfl fun a ha => ite_eq_right (g.not_off hL hi' hz e1 e2 ha),
        ← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals_Ico
          (g.lt i hi').le fun k _ => hf.intervalIntegrable _ _, g.eq i hi'.le, g.eq (i+1) hi']
      have h1 := (hb.mass hf (F.mem hi'.le).1 (F.lt i hi').le (F.mem hi').2).2
      have h2 : s (i+1) - s i ≤ 2*ϑ := by
        have a1 : z - ϑ ≤ s i := e1 ▸ le_max_right _ _
        have a2 : s (i+1) ≤ z + ϑ := e2 ▸ min_le_right _ _
        linarith
      calc n*(∫ x in s i..s (i+1), f x) ≤ n*(hi*(2*ϑ)) := by
            gcongr; exact h1.trans (by gcongr)
        _ = _ := mul_comm _ _
    · rw [Finset.sum_congr rfl fun a ha => ite_eq_left
        (subset_trans (Icc_subset_Icc (g.sub_gap hL hi' ha).1 (g.sub_gap hL hi' ha).2) hoff)]
      rw [Finset.sum_const_zero]; positivity
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ### The sum over a grid -/

/-- **The sum over the windows outside of the zones.** The variance is about v n. The error comes
from the probability of the zones. -/
theorem Frame.peak_close (F : Frame Z ϑ q₁ q₂ N i₁ i₂ s) (hr : Regular f) (hϑ : 0 ≤ ϑ)
    (hb : Bounds f lo hi Λ) (hw : IsWin win)
    (h : ∀ i < N, Icc (s i) (s (i+1)) ⊆ off Z ϑ → LongClose f win v (s i) (s (i+1))) {η : ℝ}
    (hη : 0 < η) : ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ L, L₁ ≤ L → ∀ (K : ℕ → ℕ) (p : ℕ → ℕ → ℝ)
      (r : ℕ → ℕ → ℕ), (∀ᶠ n : ℕ in atTop, 0 < n ∧ IsGrid n L N s (K n) (p n) (r n)) →
      ∀ᶠ n : ℕ in atTop,
        |varP (densLaw f) n (offCen win f n Z ϑ (p n) (K n)) - v| ≤ η + |v| * (N*(hi*(2*ϑ))) ∧
        |covP (densLaw f) n (offCen win f n Z ϑ (p n) (K n))| ≤ η := by
  classical
  have := hr.h1.prob
  have hf := hr.cont
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hhi : 0 < hi := hb.lo_pos.trans_le ((hb.low 0 h01).trans (hb.high 0 h01))
  -- one set of points and one length for all gaps
  have h' : ∀ i, ∃ E : Finset ℝ, ∃ A : ℝ, 0 < A ∧ (i < N → Icc (s i) (s (i+1)) ⊆ off Z ϑ →
      ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ a b, s i ≤ a → a < b → b ≤ s (i+1) →
        (∀ e ∈ E, ¬(a < e ∧ e < b)) → A ≤ (b-a)*(n:ℝ)^(1/3:ℝ) → (b-a)*(n:ℝ)^(1/3:ℝ) ≤ B →
          NearMass f win v (η/2) n a b) := fun i => by
    by_cases h1 : i < N ∧ Icc (s i) (s (i+1)) ⊆ off Z ϑ
    · obtain ⟨E, h2⟩ := h i h1.1 h1.2
      obtain ⟨A, hA, h3⟩ := h2 (η/2) (half_pos hη)
      exact ⟨E, A, hA, fun _ _ => h3⟩
    · exact ⟨∅, 1, one_pos, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose E A hA h' using h'
  set E' := (Finset.range N).biUnion E
  have hsum : 0 ≤ ∑ i ∈ Finset.range N, A i := Finset.sum_nonneg fun i _ => (hA i).le
  refine ⟨1 + ∑ i ∈ Finset.range N, A i, by linarith, fun L hL K p r hg => ?_⟩
  have hL0 : 0 < L := by linarith
  have hAL (i : ℕ) (hi : i < N) : A i ≤ L := by
    have := Finset.single_le_sum (f := A) (fun i _ => (hA i).le) (Finset.mem_range.mpr hi)
    linarith
  obtain ⟨D, hD, hvar⟩ := crude_var hr hL0 (2*L)
  have hnear : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range N, Icc (s i) (s (i+1)) ⊆ off Z ϑ →
      ∀ a b, s i ≤ a → a < b → b ≤ s (i+1) → (∀ e ∈ E i, ¬(a < e ∧ e < b)) →
        A i ≤ (b-a)*(n:ℝ)^(1/3:ℝ) → (b-a)*(n:ℝ)^(1/3:ℝ) ≤ 2*L → NearMass f win v (η/2) n a b := by
    refine (Finset.eventually_all _).mpr fun i hi => ?_
    by_cases h1 : Icc (s i) (s (i+1)) ⊆ off Z ϑ
    · exact (h' i (Finset.mem_range.mp hi) h1 (2*L)).mono fun n h2 _ => h2
    · exact .of_forall fun n h2 => absurd h2 h1
  -- the part of the bad windows
  have hT1 : Tendsto (fun n : ℕ => D/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := scale_tendsto.const_div_atTop D
  have hT2 : Tendsto (fun n : ℕ => hi*(2*L)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
    scale_tendsto.const_div_atTop _
  have z1 : Tendsto (fun n : ℕ => E'.card*(D/(n:ℝ)^(1/3:ℝ) + |v| * (hi*(2*L)/(n:ℝ)^(1/3:ℝ))))
      atTop (𝓝 0) := by
    simpa using (hT1.add (hT2.const_mul |v|)).const_mul (E'.card:ℝ)
  have z2 : Tendsto (fun n : ℕ => E'.card*√(D/(n:ℝ)^(1/3:ℝ))) atTop (𝓝 0) := by
    simpa using hT1.sqrt.const_mul (E'.card:ℝ)
  filter_upwards [hnear, hvar, hg, z1.eventually_le_const (half_pos hη),
    z2.eventually_le_const (half_pos hη)] with n hnear hvar hg z1 z2
  obtain ⟨hn, g⟩ := hg
  have c := g.cuts hL0 F.zero F.one
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  have eT : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  -- the bad windows
  have hmono : Monotone fun j => p n (min j (K n)) := fun i j hij =>
    c.mono (min_le_min_right _ hij) (min_le_right _ _)
  obtain ⟨J, hJ, hgood⟩ := few_bad hmono E' (K n)
  have hgood (a) (ha : a < K n) (haJ : a ∉ J) (e) (he : e ∈ E') :
      ¬(p n a < e ∧ e < p n (a+1)) := by
    have := hgood a ha haJ e he
    simpa only [min_eq_left ha.le, min_eq_left (Nat.succ_le_of_lt ha)] using this
  set T := (n:ℝ)^(1/3:ℝ)
  let U (a : ℕ) : Prop := Icc (p n a) (p n (a+1)) ⊆ off Z ϑ
  let M (a : ℕ) : ℝ := n*∫ x in p n a..p n (a+1), f x
  have hlen (a) (ha : a < K n) :
      L ≤ (p n (a+1) - p n a)*T ∧ (p n (a+1) - p n a)*T ≤ 2*L := by
    obtain ⟨-, -, b1, b2⟩ := g.block a ha
    rw [mul_comm] at b1 b2
    exact ⟨b1, b2⟩
  have hmass (a) (ha : a < K n) := hb.mass hf (c.mem ha.le).1 (c.lt a ha).le (c.mem ha).2
  have hM0 (a) (ha : a < K n) : 0 ≤ M a :=
    mul_nonneg hn'.le ((mul_nonneg hb.lo_pos.le (sub_pos.mpr (c.lt a ha)).le).trans (hmass a ha).1)
  have hMm (a) (ha : a < K n) : M a ≤ hi*(2*L)/T*n := by
    have h1 : p n (a+1) - p n a ≤ 2*L/T := (le_div_iff₀ hT).mpr (hlen a ha).2
    calc M a ≤ n*(hi*(2*L/T)) := by
          simp only [M]; gcongr; exact (hmass a ha).2.trans (by gcongr)
      _ = _ := by ring
  have hMsum : ∑ a ∈ Finset.range (K n), M a = n := by
    simp only [M]
    rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals
      fun k _ => hf.intervalIntegrable _ _, c.zero, c.one, hr.h1.mass, mul_one]
  have hcl (a) (ha : a < K n) (hU : U a) (haJ : a ∉ J) :
      NearMass f win v (η/2) n (p n a) (p n (a+1)) := by
    obtain ⟨i, hi, hai⟩ := g.exists_gap ha
    obtain ⟨b1, b2⟩ := g.sub_gap hL0 hi hai
    rcases F.zone i hi with ⟨z, hz, e1, e2⟩ | hoff
    · exact absurd hU (g.not_off hL0 hi hz e1 e2 hai)
    · exact hnear i (Finset.mem_range.mpr hi) hoff _ _ b1 (c.lt a ha) b2
        (fun e he => hgood a ha haJ e
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, he⟩))
        ((hAL i hi).trans (hlen a ha).1) (hlen a ha).2
  have hbad (a) (ha : a < K n) := hvar (p n a) (p n (a+1)) (c.mem ha.le).1 (c.lt a ha) (c.mem ha).2
    (hlen a ha).1 (hlen a ha).2 win hw
  have eD : D*T^2 = D/T*n := by rw [eT]; field_simp
  have on (a : ℕ) (hU : U a) : offPart win f n Z ϑ (p n) a = win f n (p n a) (p n (a+1)) :=
    funext fun w => ite_eq_left hU
  have out (a : ℕ) (hU : ¬U a) : offPart win f n Z ϑ (p n) a = fun _ => 0 :=
    funext fun w => ite_eq_right hU
  have hζ := g.zone_mass F hL0 hϑ hb hhi hf
  constructor
  · have h1 := sum_off_close (v := v) (R := E'.card) (U := U) (M := M) (T := n)
      (Φ := fun a => Var[offPart win f n Z ϑ (p n) a; poissonSample (densLaw f) n]) hM0 hMm
      (by positivity) (by positivity : 0 ≤ D*T^2) (half_pos hη).le
      (fun a ha hU haJ => by rw [on a hU]; exact (hcl a ha hU haJ).1)
      (fun a ha hU _ => by
        rw [on a hU, abs_of_nonneg (variance_nonneg _ _)]; exact hbad a ha)
      (fun a _ hU => by rw [out a hU]; exact variance_zero _) hJ hMsum hζ
    rw [offCen_varP c hf hn hw]
    set S := ∑ a ∈ Finset.range (K n),
      Var[offPart win f n Z ϑ (p n) a; poissonSample (densLaw f) n]
    have e : S/n - v = (S - v*n)/n := by field_simp
    rw [e, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    refine h1.trans ?_
    calc _ = (η/2 + E'.card*(D/T + |v| * (hi*(2*L)/T)) + |v| * (N*(hi*(2*ϑ))))*n := by
          rw [eD]; ring
      _ ≤ _ := by gcongr; linarith
  · have h1 := sum_off_close (v := 0) (R := E'.card) (U := U) (M := M) (T := n)
      (Φ := fun a => cov[offPart win f n Z ϑ (p n) a, fun w => (w.1:ℝ);
        poissonSample (densLaw f) n]) hM0 hMm
      (by positivity) (by positivity : 0 ≤ √(D/T)*n) (half_pos hη).le
      (fun a ha hU haJ => by
        rw [on a hU, zero_mul, sub_zero]; exact (hcl a ha hU haJ).2)
      (fun a ha hU _ => by
        rw [on a hU]
        obtain ⟨s1, -, s2⟩ := size_facts (μ := densLaw f) (n := n)
        refine (abs_cov_le (four_two (hw.four hf hn (c.lt a ha))) (four_two s1)).trans ?_
        rw [s2, ← Real.sqrt_mul (variance_nonneg _ _)]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc _ ≤ D*T^2*n := by gcongr; exact hbad a ha
          _ = _ := by rw [eD]; ring)
      (fun a _ hU => by rw [out a hU]; exact covariance_const_left 0) hJ hMsum hζ
    rw [zero_mul, sub_zero, abs_zero, zero_mul, zero_mul, add_zero, add_zero] at h1
    rw [offCen_covP c hf hn hw, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    refine h1.trans ?_
    calc _ = (η/2 + E'.card*√(D/T))*n := by ring
      _ ≤ η*n := by gcongr; linarith

/-! ### The limit -/

/-- The limit of the variance for the class, from the limits in a window. -/
theorem peak_var {V : ℝ → ℝ} (hV : WindowLimit V) {σ : ℝ} (hσ : 0 < σ)
    (hrate : ∀ ϑ : ℝ, 0 < ϑ → ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ L, L₁ ≤ L → |V L/L - σ^2| ≤ ϑ)
    (h : PeakSmooth f) (hf : Continuous f) {count : (ℝ → ℝ) → ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hc : IsExtreme count) :
    Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 (σ^2)) := by
  have hB := h.bumpy
  have hr := hB.regular hf
  have hP := hr.h1.prob
  obtain ⟨Z, hcrit, hK, hS⟩ := h.crit
  obtain ⟨lo, hi, Λ, hb⟩ := exists_bounds hf hr.pos hr.lip
  have hhi : 0 < hi := hb.lo_pos.trans_le ((hb.low 0 (by simp)).trans (hb.high 0 (by simp)))
  obtain ⟨win, hw, hX⟩ := hc.exists_win hf
  have mX (n : ℕ) : MemLp (count f n) 2 (sampleLaw f n) := hc.memLp hr.h1 n
  have key : Tendsto (dev (fun n => iidLaw (densLaw f) n) (count f)) atTop (𝓝 σ) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨ε, hε, hε1, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 3*ε < e :=
      ⟨min 1 (e/4), by positivity, min_le_left _ _, by linarith [min_le_right 1 (e/4)]⟩
    -- first the zones, then the length of the windows, then n
    set N₀ : ℝ := 2*Z.card+3 with hN₀
    have hN₀' : 0 < N₀ := by positivity
    obtain ⟨ϑ, q₁, q₂, N, i₁, i₂, s, hϑ, hϑle, hN, F, L₀, -, h1⟩ :=
      hB.exists_zone_approx hf hcrit hK hw hε hX
        (show 0 < ε^2/(σ^2*(N₀*(hi*2))) by positivity)
    have hNle : (N:ℝ) ≤ N₀ := by rw [hN₀]; exact_mod_cast hN
    have hsmall : |σ^2| * (N*(hi*(2*ϑ))) ≤ ε^2 := by
      rw [abs_of_nonneg (sq_nonneg σ)]
      rw [le_div_iff₀ (by positivity)] at hϑle
      calc σ^2*(N*(hi*(2*ϑ))) ≤ σ^2*(N₀*(hi*(2*ϑ))) := by gcongr
        _ = ϑ*(σ^2*(N₀*(hi*2))) := by ring
        _ ≤ _ := hϑle
    obtain ⟨L₁, -, h2⟩ := F.peak_close hr hϑ.le hb hw (fun i hi' hoff =>
      (hS ϑ hϑ).long_close hV hrate hw hf hr.h1 hr.pos (F.mem hi'.le).1 (F.mem hi').2 hoff)
      (show 0 < ε^2 by positivity)
    obtain ⟨K, p, r, hg, ha, -⟩ := h1 (max L₀ L₁) (le_max_left _ _)
    have h3 := ha.dev_near mX hε (sq_nonneg σ) (ϑ := 3*ε^2) (by nlinarith) (by
      filter_upwards [h2 _ (le_max_right _ _) K p r hg] with n h4
      obtain ⟨b1, b2⟩ := abs_le.mp (h4.1.trans (add_le_add_right hsmall _))
      have b3 : (covP (densLaw f) n (offCen win f n Z ϑ (p n) (K n)))^2 ≤ ε^2 := by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) (h4.2.trans ?_) 2
        nlinarith
      have b4 := sq_nonneg (covP (densLaw f) n (offCen win f n Z ϑ (p n) (K n)))
      rw [sigP]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [Real.sqrt_sq hσ.le] at h3
    filter_upwards [h3] with n h7
    rw [Real.dist_eq]
    exact h7.trans_lt hεe
  exact (key.pow 2).congr fun n => dev_sq n

instance {f : ℝ → ℝ} [h : Fact (PeakSmooth f)] : Fact (Bumpy f) := ⟨h.out.bumpy⟩

/-- **One constant for densities with smooth pieces and critical points.** There is one number v > 0
such that for every density of the class `PeakSmooth`, and for the least and the greatest optimal
number of bins, the variance divided by n converges to v, and the count, centred at its mean and
divided by √(v n), converges in distribution to the standard normal law. The last line is the same
limit in elementary form. The class contains the one of `count_clt_normal` (`PieceSmooth.peak`), so
v is the same number. -/
theorem count_clt_peak : ∃ v : ℝ≥0, 0 < v ∧ ∀ (f : ℝ → ℝ) [Fact (PeakSmooth f)],
    ∀ count, IsExtreme count →
      Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v) ∧
      TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
          (count f n X - ∫ Y, count f n Y ∂sampleLaw f n)/√(v*n))
        atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1) ∧
      ∀ x : ℝ, Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
        (∫ Y, count f n Y ∂sampleLaw f n) + x*√(v*n)}) atTop
        (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  obtain ⟨V, hV⟩ := exists_windowLimit window_near
  obtain ⟨σ, hσ, hrate⟩ := exists_rate hV
  have hv : (0:ℝ≥0) < ⟨σ^2, sq_nonneg σ⟩ := by change 0 < σ^2; positivity
  refine ⟨⟨σ^2, sq_nonneg σ⟩, hv, fun f hF count hc => ?_⟩
  have hf := hF.out
  have hl : Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 (σ^2)) := by
    obtain ⟨S, hS⟩ := lipOn_of hf.lip
    obtain ⟨g, hg, he⟩ := hS.extend_real
    have h1 (x) (hx : x ∈ Icc (0:ℝ) 1) : g x = f x := (he hx).symm
    have h2 := peak_var hV hσ hrate (hf.congr h1) hg.continuous hc
    have e (n : ℕ) : count g n = count f n := hc.congr (fun _ => counts_congr h1) n
    simpa only [sampleLaw, e, densLaw_congr h1] using h2
  exact ⟨hl, clt_of_limit hf.bumpy.h1 hc hv hl (count_normal_bumpy (f := f) hc).2⟩

/-- **The number of bins for smooth densities.** There is one number v > 0 with the following
property. Let f be a positive density on [0,1] with two derivatives, and let f'' ≠ 0 at all zeros
of f'. Let m be the least or the greatest optimal number of bins of a sample of size n. Then the
variance of m divided by n converges to v, and m, centred at its mean and divided by √(v n), is
normal in the limit. The second derivative need not be continuous. -/
theorem count_clt_smooth : ∃ v : ℝ, 0 < v ∧ ∀ f f' f'' : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, 0 < f x) →
    (∫ x in (0:ℝ)..1, f x) = 1 →
    (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) →
    (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x) →
    (∀ x ∈ Icc (0:ℝ) 1, f' x = 0 → f'' x ≠ 0) →
    ∀ m : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (m = fun _ => loCount f) ∨ (m = fun _ => hiCount f) →
      Tendsto (fun n : ℕ => Var[m n; sampleLaw f n]/n) atTop (𝓝 v) ∧
      ∀ x : ℝ, Tendsto (fun n : ℕ => (sampleLaw f n).real
        {X | m n X ≤ (∫ Y, m n Y ∂sampleLaw f n) + x*√(v*n)}) atTop
        (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  obtain ⟨v, hv, h⟩ := count_clt_peak
  refine ⟨v, hv, fun f f' f'' hpos hmass h1 h2 hne m hm => ?_⟩
  have hF : Fact (PeakSmooth f) := ⟨peak_of_deriv hpos hmass h1 h2 hne⟩
  rcases hm with rfl | rfl
  · obtain ⟨a, -, b⟩ := h f (fun f _ X => loCount f X) (.inl rfl)
    exact ⟨a, b⟩
  · obtain ⟨a, -, b⟩ := h f (fun f _ X => hiCount f X) (.inr rfl)
    exact ⟨a, b⟩

end OracleCount.CLT
