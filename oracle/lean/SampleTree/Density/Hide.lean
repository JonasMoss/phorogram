import SampleTree.Density.Prior
import SampleTree.Energy

/-! # Hiding the large coefficients of a density

One induction on the depth, with the energy and the trees of `SampleTree.Energy`. The prior must stay near the uniform
density. So energy that is sent up is taken from the lowest intervals first. Then the prior on an interval I has one of two
shapes. Either it uses all its energy. Then f̄_I + θ is an average of f over finer intervals, up to the invisible steps
that are left out, so it is between -3 and M + 3 (`full`). Or the steps near the top are left out. Then θ is the difference
of two such averages, plus one partial step (`free`). -/

open MeasureTheory Set
noncomputable section
namespace SampleTree

/-- The Haar coefficients of f, times √ν. -/
def wt (ν : ℝ) (f : ℝ → ℝ) : Coeff := fun I => Real.sqrt (ν * len I) * step I f

/-- A bound for the sum of the invisible steps below an interval. -/
def slack (ν : ℝ) : ℝ := 3 * (1 - 1 / Real.sqrt ν)

/-- The shape of a prior that uses all its energy. Here m is the mean of f. -/
def full (M ν m : ℝ) : Set ℝ := Icc (-slack ν - m) (M + slack ν - m)
/-- The shape of the other priors. -/
def free (M : ℝ) : Set ℝ := Icc (-(2*M+3)) (2*M+3)

variable {c ν M m s : ℝ} {f g : ℝ → ℝ} {N : ℕ}

lemma left_wt (ν : ℝ) (f : ℝ → ℝ) : left (wt ν f) = wt (ν/2) (half false f) := by
  funext I; simp only [left, wt, step, len_cons]; congr 2; ring
lemma right_wt (ν : ℝ) (f : ℝ → ℝ) : right (wt ν f) = wt (ν/2) (half true f) := by
  funext I; simp only [right, wt, step, len_cons]; congr 2; ring
lemma wt_sq (hν : 0 ≤ ν) (f : ℝ → ℝ) (I : Node) : wt ν f I ^ 2 = ν * len I * step I f ^ 2 := by
  rw [wt, mul_pow, Real.sq_sqrt (mul_nonneg hν (len_pos I).le)]
lemma wt_nil (hν : 0 ≤ ν) (f : ℝ → ℝ) : wt ν f [] ^ 2 = ν * step [] f ^ 2 := by rw [wt_sq hν]; simp [len]

lemma slack_mem (hν : 1 ≤ ν) : 0 ≤ slack ν ∧ slack ν ≤ 3 := by
  have h := Real.one_le_sqrt.2 hν
  have h1 : 1 / Real.sqrt ν ≤ 1 := (div_le_one (by linarith)).2 h
  have h2 : 0 ≤ 1 / Real.sqrt ν := by positivity
  unfold slack; constructor <;> linarith

lemma slack_half (hν : 0 < ν) {k : ℝ} (hk : 0 ≤ k) : k * slack (ν/2) + k * (1 / Real.sqrt ν) ≤ k * slack ν := by
  have h1 : 1 / Real.sqrt (ν/2) = Real.sqrt 2 * (1 / Real.sqrt ν) := by
    rw [Real.sqrt_div hν.le, one_div_div, mul_one_div]
  have h2 : 1.4 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3 : 0 ≤ 1 / Real.sqrt ν := by positivity
  rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ hk
  unfold slack; rw [h1]; nlinarith

lemma abs_le_of_mul_sq (hν : 0 < ν) {r : ℝ} (h : ν * r^2 ≤ 1) : |r| ≤ 1 / Real.sqrt ν := by
  rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
  exact Real.abs_le_sqrt (by rw [le_div_iff₀ hν]; linarith)

lemma full_sub_free (hν : 1 ≤ ν) (h0 : 0 ≤ m) (h1 : m ≤ M) : full M ν m ⊆ Icc (-(M+3)) (M+3) := by
  obtain ⟨a, b⟩ := slack_mem hν
  exact Icc_subset_Icc (by linarith) (by linarith)

lemma zero_mem_full (hν : 1 ≤ ν) (h0 : 0 ≤ m) (h1 : m ≤ M) : (0:ℝ) ∈ full M ν m := by
  obtain ⟨a, b⟩ := slack_mem hν
  exact ⟨by linarith, by linarith⟩

/-- A step s between the means, of which t is used. -/
lemma full_shift (hν : 0 < ν) {t y : ℝ} (h : |s - t| ≤ 1 / Real.sqrt ν) (hy : y ∈ full M (ν/2) (m+s)) :
    t + y ∈ full M ν m := by
  have h1 := slack_half hν zero_le_one
  obtain ⟨a, b⟩ := abs_le.1 h
  obtain ⟨p, q⟩ := hy
  exact ⟨by linarith, by linarith⟩

lemma exp_le {e₀ e₁ e₂ e : ℝ} {k₁ k₂ k : ℕ} (hc : 0 ≤ c) (he : e₀ + e₁ + e₂ ≤ e) (hk : k₁ + k₂ ≤ k) :
    Real.exp (2*c*e₀) * (Real.exp (2*c*e₁) * 2^k₁ * (Real.exp (2*c*e₂) * 2^k₂)) ≤ Real.exp (2*c*e) * 2^k := by
  calc _ = Real.exp (2*c*(e₀+e₁+e₂)) * 2^(k₁+k₂) := by
        rw [pow_add, mul_add, mul_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr; exact one_le_two

/-- The claim of the induction. The number H is the energy that can be hidden inside. With e more to send up, the prior uses
H + e, or everything. -/
def Hidden (c M : ℝ) (N : ℕ) (ν : ℝ) (f : ℝ → ℝ) : Prop := ∃ H : ℝ, 0 ≤ H ∧ H ≤ energy N (wt ν f) ∧
  min (energy N (wt ν f)) (grown N (wt ν f)) ≤ H + (2 * count N (wt ν f) - 1 : ℕ) ∧ ∀ e, 0 ≤ e →
    (energy N (wt ν f) ≤ H + e → DPrior c ν f (energy N (wt ν f)) (Real.exp (2*c*e) * 2^(2 * count N (wt ν f) - 1))
      (full M ν (avg f))) ∧
    (H + e ≤ energy N (wt ν f) → DPrior c ν f (H + e) (Real.exp (2*c*e) * 2^(2 * count N (wt ν f) - 1)) (free M))

/-- The step where only the half g has visible coefficients. -/
lemma hidden_step (hc : 0 ≤ c) (hc5 : c ≤ 1/5) (hν : 2 ≤ ν) (hf : 0 ≤ avg f ∧ avg f ≤ M) (hg : 0 ≤ avg g ∧ avg g ≤ M)
    (hs : |avg g - avg f| ≤ 1 / Real.sqrt ν)
    (hp : ∀ {E X K B₁ B}, DPrior c (ν/2) g E X B₁ → B₁ ⊆ Icc (-K) K → B₁ ⊆ B → (0:ℝ) ∈ B → DPrior c ν f E (1/2 + X/2) B)
    (ih : Hidden c M N (ν/2) g) (hW : energy (N+1) (wt ν f) = energy N (wt (ν/2) g))
    (hk : count (N+1) (wt ν f) = count N (wt (ν/2) g)) (h1 : 1 ≤ count N (wt (ν/2) g))
    (hG : grown (N+1) (wt ν f) = 1 + min (energy N (wt (ν/2) g)) (grown N (wt (ν/2) g))) : Hidden c M (N+1) ν f := by
  obtain ⟨H, h0, hH, h2, h3⟩ := ih
  rw [Hidden, hW, hk, hG]
  set W := energy N (wt (ν/2) g)
  set G := grown N (wt (ν/2) g)
  set k := 2 * count N (wt (ν/2) g) - 1
  have hν0 : 0 < ν := by linarith
  have sub1 := full_sub_free (ν := ν/2) (by linarith) hg.1 hg.2
  have sub2 : full M (ν/2) (avg g) ⊆ full M ν (avg f) := fun y hy => by
    have := full_shift (m := avg f) (s := avg g - avg f) (t := 0) hν0 (by rwa [sub_zero]) (by rwa [add_sub_cancel])
    rwa [zero_add] at this
  have sub3 : full M (ν/2) (avg g) ⊆ free M := sub1.trans (Icc_subset_Icc (by linarith) (by linarith))
  have z1 := zero_mem_full (ν := ν) (by linarith) hf.1 hf.2
  have z2 : (0:ℝ) ∈ free M := ⟨by linarith, by linarith⟩
  have hexp : ∀ e, 0 ≤ e → 1/2 + Real.exp (2*c*(e+1)) * 2^k / 2 ≤ Real.exp (2*c*e) * 2^k := fun e he => by
    have := hide_step (e := 5*c*e) (e' := 5*c*(e+1)) (k := k) (by positivity) (by linarith) (by omega)
    rwa [show 2*(5*c*(e+1))/5 = 2*c*(e+1) by ring, show 2*(5*c*e)/5 = 2*c*e by ring] at this
  refine ⟨min W (H+1), le_min (h0.trans hH) (by linarith), min_le_left _ _, ?_, fun e he => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hk0 : (0:ℝ) ≤ (k:ℝ) := by positivity
    have a1 := min_le_left W (1 + min W G)
    have a2 := min_le_right W (1 + min W G)
    rcases min_choice W (H+1) with q | q <;> rw [q] <;> linarith
  · refine (hp ((h3 (e+1) (by linarith)).1 ?_) sub1 sub2 z1).mono (hexp e he) subset_rfl
    linarith [min_le_right W (H+1)]
  · rcases le_total W (H+1) with q | q
    · rw [min_eq_left q] at h ⊢
      obtain rfl : e = 0 := by linarith
      rw [add_zero]
      exact (hp ((h3 (0+1) (by norm_num)).1 (by linarith)) sub1 sub3 z2).mono (hexp 0 le_rfl) subset_rfl
    · rw [min_eq_right q] at h ⊢
      have := (hp ((h3 (e+1) (by linarith)).2 (by linarith)) subset_rfl subset_rfl z2).mono (hexp e he) subset_rfl
      rwa [show H + 1 + e = H + (e+1) by ring]

theorem hidden (hc : 0 ≤ c) (hc5 : c ≤ 1/5) (N : ℕ) (ν : ℝ) (f : ℝ → ℝ) (hν : 2^N ≤ ν) (hf : Bd f) (f0 : ∀ x, 0 ≤ f x)
    (f1 : ∀ x, f x ≤ M) : Hidden c M N ν f := by
  have hM : 0 ≤ M := (f0 0).trans (f1 0)
  have z2 : (0:ℝ) ∈ free M := ⟨by linarith, by linarith⟩
  induction N generalizing ν f with
  | zero =>
    have h0 : energy 0 (wt ν f) = 0 := by simp [energy, words]
    have hm := avg_mem hf f0 f1
    refine ⟨0, le_rfl, h0.ge, by simp [h0, grown], fun e he => ?_⟩
    have hX : 1 ≤ Real.exp (2*c*e) * 2^(2 * count 0 (wt ν f) - 1) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ one_le_two)
    rw [h0]
    refine ⟨fun _ => (DPrior.zero _ _ _ (zero_mem_full (by simpa using hν) hm.1 hm.2)).mono hX subset_rfl, fun h => ?_⟩
    obtain rfl : e = 0 := by linarith
    simpa using (DPrior.zero c ν f z2).mono hX subset_rfl
  | succ N ih =>
    have hp2 : (1:ℝ) ≤ 2^N := one_le_pow₀ one_le_two
    have hν2 : 2^N ≤ ν/2 := by rw [pow_succ] at hν; linarith
    have hν' : 2 ≤ ν := by linarith
    have hν0 : 0 < ν := by linarith
    have hm := avg_mem hf f0 f1
    have g0 : ∀ b x, 0 ≤ half b f x := fun b x => by cases b <;> exact f0 _
    have g1 : ∀ b x, half b f x ≤ M := fun b x => by cases b <;> exact f1 _
    have i1 := ih (ν/2) (half false f) hν2 (hf.half _) (g0 _) (g1 _)
    have i2 := ih (ν/2) (half true f) hν2 (hf.half _) (g0 _) (g1 _)
    have m1 := avg_mem (hf.half false) (g0 _) (g1 _)
    have m2 := avg_mem (hf.half true) (g0 _) (g1 _)
    obtain ⟨e1, e2⟩ := avg_half hf
    have hC := count_succ N (wt ν f)
    have hW := energy_succ N (wt ν f)
    have hG : grown (N+1) (wt ν f) = 1 + min (energy N (wt (ν/2) (half false f))) (grown N (wt (ν/2) (half false f))) +
        min (energy N (wt (ν/2) (half true f))) (grown N (wt (ν/2) (half true f))) := by rw [grown, left_wt, right_wt]
    rw [left_wt, right_wt] at hC hW
    have hb := wt_nil hν0.le f
    by_cases h0 : count (N+1) (wt ν f) = 0
    · have h1 := energy_eq_zero h0
      refine ⟨0, le_rfl, h1.ge, by simp [h1, grown_nonneg], fun e he => ?_⟩
      have hX : 1 ≤ Real.exp (2*c*e) * 2^(2 * count (N+1) (wt ν f) - 1) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ one_le_two)
      rw [h1]
      refine ⟨fun _ => (DPrior.zero _ _ _ (zero_mem_full (by linarith) hm.1 hm.2)).mono hX subset_rfl, fun h => ?_⟩
      obtain rfl : e = 0 := by linarith
      simpa using (DPrior.zero c ν f z2).mono hX subset_rfl
    by_cases hj : 2 * count N (wt (ν/2) (half false f)) - 1 + (2 * count N (wt (ν/2) (half true f)) - 1) + 1 ≤
        2 * count (N+1) (wt ν f) - 1
    · obtain ⟨H₁, p0, p1, p2, p3⟩ := i1
      obtain ⟨H₂, q0, q1, q2, q3⟩ := i2
      set W₁ := energy N (wt (ν/2) (half false f))
      set W₂ := energy N (wt (ν/2) (half true f))
      have w0 := big_nonneg (wt ν f [])
      have w1 := big_le (wt ν f [])
      set w := big (wt ν f []) with hw
      have hst : |step [] f| ≤ M/2 := abs_le.2 ⟨by linarith [m1.1, m2.2], by linarith [m1.2, m2.1]⟩
      have s1 := full_sub_free (M := M) (ν := ν/2) (by linarith) m1.1 m1.2
      have s2 := full_sub_free (M := M) (ν := ν/2) (by linarith) m2.1 m2.2
      have hk' : 2 * count N (wt (ν/2) (half false f)) - 1 + (2 * count N (wt (ν/2) (half true f)) - 1) ≤
        2 * count (N+1) (wt ν f) - 1 := by omega
      -- a single value at the top
      have top : ∀ {t e₀ E₁ E₂ X₁ X₂ B₁ B₂ B}, ν * t^2 = e₀ → |t| ≤ |step [] f| →
          DPrior c (ν/2) (half false f) E₁ X₁ B₁ → DPrior c (ν/2) (half true f) E₂ X₂ B₂ → B₁ ⊆ free M → B₂ ⊆ free M →
          (0:ℝ) ∈ B → (∀ y ∈ B₁, t + y ∈ B) → (∀ y ∈ B₂, -t + y ∈ B) →
          DPrior c ν f (e₀ + (E₁ + E₂)) (Real.exp (2*c*e₀) * (X₁ * X₂)) B := by
        intro t e₀ E₁ E₂ X₁ X₂ B₁ B₂ B ht hle h1 h2 k1 k2 b0 b1 b2
        refine DPrior.join (κ := Unit) (t := fun _ => t) (fun _ => ht) (fun _ => hle) ?_ h1 h2 k1 k2 b0 (fun _ => b1) fun _ => b2
        rw [← ht]; simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_unit]
        refine le_of_eq ?_
        rw [Nat.cast_one, one_pow, one_mul]; congr 1; ring
      refine ⟨H₁ + H₂, by linarith, by linarith, ?_, fun e he => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have : ((2 * count N (wt (ν/2) (half false f)) - 1 : ℕ):ℝ) + (2 * count N (wt (ν/2) (half true f)) - 1 : ℕ) + 1 ≤
            (2 * count (N+1) (wt ν f) - 1 : ℕ) := by exact_mod_cast hj
        rw [hG]; exact (min_le_right _ _).trans (by linarith)
      · rw [hW] at h ⊢
        have a1 := (p3 (W₁-H₁) (by linarith)).1 (by linarith)
        have a2 := (q3 (W₂-H₂) (by linarith)).1 (by linarith)
        have ht : ∃ t, ν * t^2 = w ∧ |t| ≤ |step [] f| ∧ |step [] f - t| ≤ 1 / Real.sqrt ν := by
          by_cases hv : 1 ≤ wt ν f [] ^ 2
          · refine ⟨step [] f, by rw [hw, big, ite_eq_left hv, hb], le_rfl, by rw [sub_self, abs_zero]; positivity⟩
          · refine ⟨0, by rw [hw, big, ite_eq_right hv]; ring, by rw [abs_zero]; positivity, ?_⟩
            rw [sub_zero]; exact abs_le_of_mul_sq hν0 (by rw [← hb]; exact (not_le.1 hv).le)
        obtain ⟨t, t1, t2, t3⟩ := ht
        rw [e1] at a1; rw [e2] at a2
        refine (top t1 t2 a1 a2 ?_ ?_ (zero_mem_full (by linarith) hm.1 hm.2) (fun y hy => full_shift hν0 t3 hy)
          fun y hy => full_shift hν0 (s := -step [] f) (by rw [← abs_neg]; convert t3 using 2; ring) (by rwa [← sub_eq_add_neg])).mono
          (exp_le hc (by linarith) hk') subset_rfl
        · rw [← e1]; exact s1.trans (Icc_subset_Icc (by linarith) (by linarith))
        · rw [← e2]; exact s2.trans (Icc_subset_Icc (by linarith) (by linarith))
      · rw [hW] at h
        by_cases h4 : H₁ + H₂ + e ≤ W₁ + W₂
        · obtain ⟨e₁, a1, a2, a3, a4⟩ : ∃ e₁, 0 ≤ e₁ ∧ H₁ + e₁ ≤ W₁ ∧ 0 ≤ e - e₁ ∧ H₂ + (e - e₁) ≤ W₂ := by
            rcases le_total e (W₁ - H₁) with r | r
            · exact ⟨e, he, by linarith, by linarith, by linarith⟩
            · exact ⟨W₁ - H₁, by linarith, by linarith, by linarith, by linarith⟩
          have := (top (t := 0) (e₀ := 0) (by ring) (by rw [abs_zero]; positivity) ((p3 e₁ a1).2 a2) ((q3 _ a3).2 a4)
            subset_rfl subset_rfl z2 (fun y hy => by rwa [zero_add]) fun y hy => by rwa [neg_zero, zero_add]).mono
            (exp_le (e := e) hc (by linarith) hk') subset_rfl
          convert this using 1; ring
        · push Not at h4
          have a1 := (p3 (W₁-H₁) (by linarith)).1 (by linarith)
          have a2 := (q3 (W₂-H₂) (by linarith)).1 (by linarith)
          set e₀ := H₁ + H₂ + e - (W₁ + W₂) with he0
          have ht : ν * Real.sqrt (e₀/ν) ^ 2 = e₀ := by
            rw [Real.sq_sqrt (div_nonneg (by linarith) hν0.le)]; field_simp
          have ht' : |Real.sqrt (e₀/ν)| ≤ |step [] f| := by
            refine sq_le_sq.1 (le_of_mul_le_mul_left ?_ hν0)
            rw [ht, ← hb]; linarith
          obtain ⟨t1, t2⟩ := abs_le.1 (ht'.trans hst)
          have sh : ∀ {B₁ : Set ℝ} {t : ℝ}, B₁ ⊆ Icc (-(M+3)) (M+3) → -(M/2) ≤ t → t ≤ M/2 → ∀ y ∈ B₁, t + y ∈ free M :=
            fun hB h1 h2 y hy => ⟨by linarith [(hB hy).1], by linarith [(hB hy).2]⟩
          have hsub : Icc (-(M+3)) (M+3) ⊆ free M := Icc_subset_Icc (by linarith) (by linarith)
          have := (top ht ht' a1 a2 (s1.trans hsub) (s2.trans hsub) z2 (sh s1 t1 t2) (sh s2 (by linarith) (by linarith))).mono
            (exp_le (e := e) hc (by linarith) hk') subset_rfl
          convert this using 1; rw [he0]; ring
    · have hr : ¬ 1 ≤ wt ν f [] ^ 2 := fun hr => by rw [ite_eq_left hr] at hC; omega
      have hs := abs_le_of_mul_sq hν0 (by rw [← hb]; exact (not_le.1 hr).le)
      rw [ite_eq_right hr] at hC
      rw [big, ite_eq_right hr] at hW
      rcases Nat.eq_zero_or_pos (count N (wt (ν/2) (half true f))) with h2 | h2
      · have z := energy_eq_zero h2
        refine hidden_step hc hc5 hν' hm m1 (by rw [e1]; simpa using hs) DPrior.hide_left i1 (by rw [hW, z]; ring) (by omega)
          (by omega) ?_
        rw [hG, z, min_eq_left (grown_nonneg _ _), add_zero]
      · have h1 : count N (wt (ν/2) (half false f)) = 0 := by omega
        have z := energy_eq_zero h1
        refine hidden_step hc hc5 hν' hm m2 (by rw [e2, sub_sub_cancel_left, abs_neg]; exact hs) DPrior.hide_right i2
          (by rw [hW, z]; ring) (by omega) (by omega) ?_
        rw [hG, z, min_eq_left (grown_nonneg _ _), add_zero]

end SampleTree
