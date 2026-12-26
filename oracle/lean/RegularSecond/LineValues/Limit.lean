module

public import RegularSecond.LineValues.Series

/-! # The density: the limit of the stages -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues

variable {c : ℝ} {s : ℕ → State c} {r r' : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {N n : ℕ → ℕ} {F F' g g' : ℝ → ℝ}

/-- The swings of the bias of F. -/
def Swings (F F' : ℝ → ℝ) (P : (ℝ → ℝ → ℝ) → ℝ → ℕ → Prop) : Prop := ∀ ε > (0:ℝ), ∃ N n : ℕ,
  1 / ε ≤ N ∧ 0 < n ∧ |(∫ x, F' x ^ 2) * n / (6 * N ^ 3) - 1| ≤ ε ∧
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ P (rough F n) δ N

section
variable (H : Chain c s r r' p N n)
include H

theorem Chain.zero (l : ℕ) {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : r l x = 0 ∧ r' l x = 0 :=
  ⟨(H.st l).supp x fun hc => hx (H.unit l hc), (H.st l).supp' x fun hc => hx (H.unit l hc)⟩

theorem Chain.zero' (l : ℕ) {x : ℝ} (hx : x ∉ Ioc (0:ℝ) 1) : r l x = 0 ∧ r' l x = 0 := by
  have k : x ∉ Icc (p l) ((s l).ρ / 2) := fun hc =>
    hx ⟨(H.st l).p0.trans_le hc.1, (H.unit l hc).2⟩
  exact ⟨(H.st l).supp x k, (H.st l).supp' x k⟩

theorem Chain.int (l : ℕ) : Integrable (r l) ∧ Integrable (r' l) ∧ Integrable fun x => r' l x ^ 2 := by
  have z (x : ℝ) (hx : 1 < |x|) : x ∉ Icc (0:ℝ) 1 := fun hc => by
    rw [abs_of_nonneg hc.1] at hx; linarith [hc.2]
  exact ⟨integrable_of_supp (H.st l).smooth.cont fun x hx => (H.zero l (z x hx)).1,
    integrable_of_supp (H.st l).smooth.cont' fun x hx => (H.zero l (z x hx)).2,
    (memLp_of_supp (H.st l).smooth.cont' fun x hx => (H.zero l (z x hx)).2).integrable_sq⟩

/-- The bias of the limit. -/
theorem Chain.robust (i : ℕ) {h : ℝ} (hw : Win (N i) h) (a : ℝ) :
    rough (s i).g (n i) h a + bias (r i) h a ≤ rough (fun x => (s 0).g x + ∑' l, r l x) (n i) h a ∧
    rough (fun x => (s 0).g x + ∑' l, r l x) (n i) h a ≤
      rough (s i).g (n i) h a + bias (r i) h a + (s i).tol * scale (N i) := by
  have S := H.st i
  have hN : (0:ℝ) < N i := by have := S.two; exact_mod_cast (by omega : 0 < N i)
  obtain ⟨hh, _, _, _, w4⟩ := hw.bounds
  have h1 : h < p i / 2 := by
    refine lt_of_le_of_lt ?_ S.fine
    rw [le_div_iff₀ hN]; linarith
  obtain ⟨k1, k2⟩ := H.tail_bias i hh a
  have z (x : ℝ) (hx : 1 < |x|) : x ∉ Icc (0:ℝ) 1 := fun hc => by
    rw [abs_of_nonneg hc.1] at hx; linarith [hc.2]
  have k3 := bias_split (s i).smooth.ev (Ev.of_supp S.smooth.cont fun x hx => (H.zero i (z x hx)).1)
    (Ev.of_supp (R := 1) (H.tail_cont i) fun x hx => H.tail_zero i x fun hc => z x hx
      ⟨hc.1, by linarith [hc.2, S.pρ, (s i).ρ1, S.p0]⟩) (s i).ρ1 S.pρ (s i).flat S.supp
    (H.tail_zero i) hh h1 a
  rw [rough, rough, funext (H.split i), k3]
  constructor <;> linarith

/-- The energy of the later stages. -/
theorem Chain.tail_energy (i : ℕ) : Summable (fun l => ∫ x, r' (l + i) x ^ 2) ∧
    ∑' l, ∫ x, r' (l + i) x ^ 2 ≤ 2 * (s i).tol := by
  obtain ⟨h1, h2⟩ := H.tol_sum i
  have b (l : ℕ) : ∫ x, r' (l + i) x ^ 2 ≤ (s (l + i)).tol := by
    refine (H.st (l + i)).small.trans ?_
    nlinarith [(s (l + i)).tol0, (s (l + i)).tol1]
  have h3 := Summable.of_nonneg_of_le (fun l => integral_nonneg fun _ => sq_nonneg _) b h1
  exact ⟨h3, (h3.tsum_le_tsum b h1).trans h2⟩

theorem Chain.energy_lim : Integrable (fun x => ((s 0).g' x + ∑' l, r' l x) ^ 2) ∧
    ∫ x, ((s 0).g' x + ∑' l, r' l x) ^ 2 = (∫ x, (s 0).g' x ^ 2) + ∑' l, ∫ x, r' l x ^ 2 := by
  have h1 := (H.tail_energy 0).1
  simp only [add_zero] at h1
  obtain ⟨i1, i2⟩ := series_facts (e := fun l x => r' l x ^ 2)
    (fun l => (H.st l).smooth.cont'.pow 2) (fun l => (H.int l).2.2) (fun x => (H.sum' x).2.1)
    (by simpa only [abs_pow, sq_abs] using h1)
  obtain ⟨R, _, h2⟩ := (s 0).smooth.supp
  have i3 := (memLp_of_supp (s 0).smooth.cont' h2).integrable_sq
  have e : (fun x => ((s 0).g' x + ∑' l, r' l x) ^ 2) =
      fun x => (s 0).g' x ^ 2 + ∑' l, r' l x ^ 2 := by
    ext x
    have : (s 0).g' x * ∑' l, r' l x = 0 := by
      rw [← tsum_mul_left]
      convert tsum_zero with l
      by_cases hx : x ∈ Icc (p l) ((s l).ρ / 2)
      · have : (s l).ρ ≤ (s 0).ρ := H.ρ_anti (Nat.zero_le l)
        rw [(s 0).flat' ⟨by linarith [(H.st l).p0, hx.1], by linarith [hx.2]⟩, zero_mul]
      · rw [(H.st l).supp' x hx, mul_zero]
    rw [← (H.sum' x).2.2]
    linear_combination 2 * this
  rw [e]
  exact ⟨i3.add i1, by rw [integral_add i3 i1, i2.tsum_eq]⟩

/-- The slopes sum in L¹. -/
theorem Chain.l1 : Summable fun l => ∫ x, |r' l x| := by
  have h1 := (H.tol_sum 0).1
  simp only [add_zero] at h1
  exact .of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun l =>
    integral_abs_le (s l).tol0 (H.st l).smooth.cont' (fun x hx => (H.zero l hx).2) (H.st l).small) h1

theorem Chain.ftc (x y : ℝ) : ((s 0).g y + ∑' l, r l y) - ((s 0).g x + ∑' l, r l x) =
    ∫ t in x..y, ((s 0).g' t + ∑' l, r' l t) := by
  have key (x y : ℝ) (hxy : x ≤ y) : ((s 0).g y + ∑' l, r l y) - ((s 0).g x + ∑' l, r l x) =
      ∫ t in x..y, ((s 0).g' t + ∑' l, r' l t) := by
    have f1 {u u' : ℝ → ℝ} (K : Smooth u u') : ∫ t in x..y, u' t = u y - u x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => K.deriv t)
        (K.cont'.intervalIntegrable _ _)
    have i1 := (series_facts (fun l => (H.st l).smooth.cont') (fun l => (H.int l).2.1)
      (fun x => (H.sum' x).1) H.l1).1
    have h2 : HasSum (fun l => ∫ t in Ioc x y, r' l t) (∫ t in Ioc x y, ∑' l, r' l t) := by
      refine hasSum_integral_of_summable_integral_norm (fun l => (H.int l).2.1.integrableOn) ?_
      exact .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun l =>
        setIntegral_le_integral (H.int l).2.1.abs (.of_forall fun _ => abs_nonneg _)) H.l1
    simp only [← intervalIntegral.integral_of_le hxy, f1 (H.st _).smooth] at h2
    have s1 := (H.sum 0 x).1
    have s2 := (H.sum 0 y).1
    simp only [add_zero] at s1 s2
    rw [intervalIntegral.integral_add ((s 0).smooth.cont'.intervalIntegrable _ _)
      i1.intervalIntegrable, f1 (s 0).smooth, ← h2.tsum_eq, s2.tsum_sub s1]
    ring
  rcases le_total x y with h | h
  · exact key x y h
  · rw [intervalIntegral.integral_symm, ← key y x h]; ring

theorem Chain.mean : ∫ x, ∑' l, r l x = 0 := by
  have h1 := (H.tol_sum 0).1
  simp only [add_zero] at h1
  have h2 := (series_facts (fun l => (H.st l).smooth.cont) (fun l => (H.int l).1)
    (fun x => by simpa using (H.sum 0 x).1) (.of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun l => integral_unit_le (fun x hx => (H.zero l hx).1) (H.st l).sup) h1)).2
  simp only [(H.st _).mean] at h2
  exact h2.unique hasSum_zero

theorem Chain.tol_lim : Tendsto (fun i => (s i).tol) atTop (𝓝 0) := by
  simpa using (H.tol_sum 0).1.tendsto_atTop_zero

/-- The sample sizes fit the energy of the limit. -/
theorem Chain.size (i : ℕ) :
    |(∫ x, ((s 0).g' x + ∑' l, r' l x) ^ 2) * n i / (6 * N i ^ 3) - 1| ≤
      (1 + 4 / ∫ x, (s 0).g' x ^ 2) * (s i).tol := by
  have S := H.st i
  have hN : (0:ℝ) < N i := by have := S.two; exact_mod_cast (by omega : 0 < N i)
  have h0 := (s 0).energy
  obtain ⟨a1, a2⟩ := H.tail_energy i
  have a3 := (H.tail_energy 0).1
  simp only [add_zero] at a3
  have a4 := a3.sum_add_tsum_nat_add i
  have a5 := H.energy_eq i
  have a6 := S.size
  have a7 : 0 ≤ ∑ l ∈ Finset.range i, ∫ x, r' l x ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have a8 : 0 ≤ ∑' l, ∫ x, r' (l + i) x ^ 2 := tsum_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have t1 := (s i).tol1
  have t0 := (s i).tol0
  rw [H.energy_lim.2, ← a4, ← add_assoc, ← a5]
  rw [mul_div_assoc] at a6 ⊢
  set E := ∫ x, (s i).g' x ^ 2
  set E₀ := ∫ x, (s 0).g' x ^ 2
  set t := ∑' l, ∫ x, r' (l + i) x ^ 2
  set q := (n i : ℝ) / (6 * N i ^ 3)
  have q0 : 0 ≤ q := by positivity
  obtain ⟨b1, b2⟩ := abs_le.mp a6
  have b3 : q ≤ 2 / E₀ := by rw [le_div_iff₀ h0]; nlinarith
  have b4 : t * q ≤ 4 / E₀ * (s i).tol := by
    calc _ ≤ (2 * (s i).tol) * (2 / E₀) := by gcongr
      _ = _ := by ring
  have b5 : 0 ≤ t * q := by positivity
  rw [abs_le]
  constructor <;> nlinarith

theorem Chain.swings (P : (ℝ → ℝ → ℝ) → ℝ → ℕ → Prop) (e : ℕ → ℕ) (he : Tendsto e atTop atTop)
    (hP : ∀ i, P (rough (fun x => (s 0).g x + ∑' l, r l x) (n (e i))) (2 * (s (e i)).tol) (N (e i))) :
    Swings (fun x => (s 0).g x + ∑' l, r l x) (fun x => (s 0).g' x + ∑' l, r' l x) P := by
  intro ε hε
  have h0 := (s 0).energy
  set K := 1 + 4 / ∫ x, (s 0).g' x ^ 2
  have hK : 0 < K := by positivity
  obtain ⟨i, h1, h2⟩ := (((H.tol_lim.comp he).eventually_le_const
    (show 0 < ε / 2 by positivity)).and ((H.tol_lim.comp he).eventually_le_const
    (show 0 < ε / K by positivity))).exists
  change (s (e i)).tol ≤ _ at h1 h2
  have t0 := (s (e i)).tol0
  refine ⟨N (e i), n (e i), ?_, (H.st _).pos, (H.size _).trans ?_, _, ?_, ?_, hP i⟩
  · exact (one_div_le_one_div_of_le t0 (by linarith)).trans (H.st (e i)).large
  · rw [le_div_iff₀ hK] at h2; linarith
  · positivity
  · linarith

end

/-- **The limit density**, before the domain is chosen. -/
theorem exists_limit (H : Base g g' c) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 4) :
    ∃ F F' : ℝ → ℝ, (∀ x ∉ Ioc (0:ℝ) 1, F x = g x ∧ F' x = g' x) ∧ (∀ x, |F x - g x| ≤ 2 * τ) ∧
      Integrable (fun x => F x - g x) ∧ ∫ x, (F x - g x) = 0 ∧ MemLp F' 2 volume ∧
      (∀ x y, F y - F x = ∫ t in x..y, F' t) ∧ 0 < ∫ x, F' x ^ 2 ∧ Swings F F' Low ∧ Swings F F' High := by
  obtain ⟨s, r, r', p, N, n, K, e1, e2, e3⟩ := exists_chain H h0 h1
  have two (i) : 1 ≤ N i := by have := (K.st i).two; omega
  refine ⟨fun x => (s 0).g x + ∑' l, r l x, fun x => (s 0).g' x + ∑' l, r' l x, fun x hx => ?_,
    fun x => ?_, ?_, ?_, ?_, K.ftc, ?_, K.swings _ (fun i => 2 * i) ?_ fun i => ?_,
    K.swings _ (fun i => 2 * i + 1) ?_ fun i => ?_⟩
  · simp [(K.zero' _ hx).1, (K.zero' _ hx).2, e1, e2]
  · have := (K.sum 0 x).2
    simp only [add_zero] at this
    rw [← e1, add_sub_cancel_left, ← e3]; exact this
  · simp only [← e1, add_sub_cancel_left]
    have h2 := (K.tol_sum 0).1
    simp only [add_zero] at h2
    exact (series_facts (fun l => (K.st l).smooth.cont) (fun l => (K.int l).1)
      (fun x => by simpa using (K.sum 0 x).1) (.of_nonneg_of_le
        (fun _ => integral_nonneg fun _ => abs_nonneg _)
        (fun l => integral_unit_le (fun x hx => (K.zero l hx).1) (K.st l).sup) h2)).1
  · simp only [← e1, add_sub_cancel_left]
    exact K.mean
  · refine (memLp_two_iff_integrable_sq ?_).mpr K.energy_lim.1
    exact (s 0).smooth.cont'.aestronglyMeasurable.add
      (series_facts (fun l => (K.st l).smooth.cont') (fun l => (K.int l).2.1)
        (fun x => (K.sum' x).1) K.l1).1.aestronglyMeasurable
  · rw [K.energy_lim.2]
    exact add_pos_of_pos_of_nonneg (s 0).energy
      (tsum_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  · exact tendsto_atTop_mono (fun i => (by omega : i ≤ 2 * i)) tendsto_id
  · have hp := (K.link (2 * i)).prop
    rw [Kind, ite_eq_left (even_two_mul i)] at hp
    exact hp.robust (s _).tol0 (by linarith [(s (2 * i)).tol1]) (two _) fun h a hw => K.robust _ hw a
  · exact tendsto_atTop_mono (fun i => (by omega : i ≤ 2 * i + 1)) tendsto_id
  · have hp := (K.link (2 * i + 1)).prop
    rw [Kind, ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i))] at hp
    exact hp.robust (s _).tol0 (two _) fun h a hw => K.robust _ hw a

end OracleCount.RegularSecond.LineValues
