module

public import PriceLimit.OneStep
import Mathlib.Tactic

/-! # Lemma C: local times on all scales are close

The steps of `step_scale` with q = 4 go from the length 4^I bd, which is about 1, down to bd.
`chain_bound` adds them up: the errors are a geometric sum. `lemC` puts the steps together outside
the union of finitely many bad sets. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {d Λ : ℝ} {b q : ℕ}

/-! ### The sum of the steps -/

/-- T i is the local time on the scale t i. The numbers y i grow like the errors, and z is the
value of y at the largest scale τ₁ for which there is a step. -/
theorem chain_bound {U : Type*} {I : ℕ} {T : ℕ → U → ℝ} {t y : ℕ → ℝ} {l τ₁ z C κ A₀ : ℝ}
    (hl : 0 ≤ l) (hτ₁ : 0 < τ₁) (hτ1 : τ₁ ≤ 1) (hκ : 0 < κ) (hz : 0 < z) (hκz : κ*z ≤ 1/2)
    (hA₀ : A₀ = 4/√τ₁) (ht0 : ∀ i, 0 < t i) (ht : ∀ i, t (i+1) = 4*t i) (htI : 1/4 ≤ t I)
    (hy0 : ∀ i, 0 < y i) (hy : ∀ i, C*y (i+1) ≤ κ*(y (i+1) - y i))
    (hyz : ∀ i, t i ≤ τ₁ → y i ≤ z) (hyz' : ∀ i, τ₁ < t i → z ≤ y i) (hym : ∀ i, y i ≤ y (i+1))
    (h0 : ∀ i u, 0 ≤ T i u) (htriv : ∀ i u, T i u ≤ l/√(t i))
    (hstep : ∀ i < I, t (i+1) ≤ τ₁ → (∀ u, ∀ i', i < i' → i' ≤ I → T i' u ≤ A₀*l) →
      ∀ u, |T i u - T (i+1) u| ≤ C*A₀*y (i+1)*l) :
    ∀ i ≤ I, ∀ u, T i u ≤ A₀*l ∧
      ∀ i' ≤ i, |T i' u - T i u| ≤ (κ*A₀ + A₀/z)*y i*l := by
  have hr : 0 < √τ₁ := Real.sqrt_pos.2 hτ₁
  have hA : 0 < A₀ := by rw [hA₀]; positivity
  have hAl : 0 ≤ A₀*l := by positivity
  have hb (i : ℕ) : A₀*l*(1/2 + κ*max (z - y i) 0) ≤ A₀*l := by
    have h1 : max (z - y i) 0 ≤ z := max_le (by linarith [hy0 i]) hz.le
    have h2 : κ*max (z - y i) 0 ≤ κ*z := by gcongr
    nlinarith
  -- scales above τ₁/4 need no step
  have big (i : ℕ) (u : U) (h : τ₁/4 ≤ t i) : T i u ≤ A₀*l*(1/2 + κ*max (z - y i) 0) := by
    have h1 : √τ₁/2 ≤ √(t i) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt hτ₁.le]; linarith
    have h2 : l/√(t i) ≤ l/(√τ₁/2) := by gcongr
    have h3 : l/(√τ₁/2) = A₀*l*(1/2) := by rw [hA₀]; field_simp; ring
    have h4 : 0 ≤ A₀*l*(κ*max (z - y i) 0) := by positivity
    linarith [htriv i u]
  have down : ∀ n i, i ≤ I → I ≤ i + n → ∀ u, T i u ≤ A₀*l*(1/2 + κ*max (z - y i) 0) := by
    intro n
    induction n with
    | zero =>
      intro i h1 h2 u
      obtain rfl : i = I := by omega
      exact big i u (by linarith)
    | succ n ih =>
      intro i h1 h2 u
      rcases h1.eq_or_lt with rfl | h3
      · exact big i u (by linarith)
      rcases lt_or_ge τ₁ (t (i+1)) with h4 | h4
      · exact big i u (by rw [ht] at h4; linarith)
      have h5 := (abs_le.1 (hstep i h3 h4 (fun u i' h6 h7 =>
        (ih i' h7 (by omega) u).trans (hb i')) u)).2
      have h6 := ih (i+1) h3 (by omega) u
      have h7 := hyz _ h4
      rw [max_eq_left (by linarith)] at h6
      rw [max_eq_left (by linarith [hym i])]
      have h8 := mul_le_mul_of_nonneg_left (hy i) hAl
      linarith
  have h1 (i : ℕ) (hi : i ≤ I) (u : U) : T i u ≤ A₀*l := (down I i hi (by omega) u).trans (hb i)
  have tele (i' : ℕ) (u : U) : ∀ n, i'+n ≤ I → t (i'+n) ≤ τ₁ →
      |T i' u - T (i'+n) u| ≤ κ*A₀*(y (i'+n) - y i')*l := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro h2 h3
      have h4 : t (i'+n) ≤ τ₁ := by
        have h5 := ht (i'+n); have := ht0 (i'+n); rw [← add_assoc] at h3; linarith
      have h5 := ih (by omega) h4
      have h6 := hstep (i'+n) (by omega) h3 (fun u j _ h7 => h1 j h7 u) u
      have h8 := mul_le_mul_of_nonneg_left (hy (i'+n)) hAl
      rw [← add_assoc]
      refine (abs_sub_le _ (T (i'+n) u) _).trans ?_
      linarith
  refine fun i hi u => ⟨h1 i hi u, fun i' hi' => ?_⟩
  have h9 : 0 ≤ A₀/z*y i*l := by have := hy0 i; positivity
  have h10 : 0 ≤ κ*A₀*y i*l := by have := hy0 i; positivity
  rcases le_or_gt (t i) τ₁ with h2 | h2
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi'
    refine (tele i' u n hi h2).trans ?_
    have h11 : 0 ≤ κ*A₀*y i'*l := by have := hy0 i'; positivity
    linarith
  · have h3 : A₀*l ≤ A₀/z*y i*l := by
      have h4 : 1 ≤ y i/z := (one_le_div hz).2 (hyz' i h2)
      calc A₀*l = A₀*1*l := by ring
        _ ≤ A₀*(y i/z)*l := by gcongr
        _ = _ := by ring
    have h4 := h1 i hi u
    have h5 := h1 i' (hi'.trans hi) u
    have h6 := h0 i u
    have h7 := h0 i' u
    rw [abs_le]; constructor <;> linarith

/-! ### Probabilities and scales -/

theorem failP_nonneg (d τ l : ℝ) : 0 ≤ failP d τ l := by unfold failP; positivity

theorem failP_tendsto (hd : 0 < d) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun M : ℕ => failP d τ ((M*k:ℕ):ℝ)) atTop (𝓝 0) := by
  have key {c : ℝ} (hc : 0 < c) : Tendsto (fun M : ℕ => 2*Real.exp (-((M:ℝ)*c))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => (M:ℝ)*c) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hc
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
  have hL := lgt_pos hτ hτ1
  have h1 := (key (show 0 < k*d by positivity)).add
    (key (show 0 < k*d*τ^2/(2*lgt τ) by positivity))
  rw [add_zero] at h1
  refine h1.congr fun M => ?_
  unfold failP
  congr 3
  · push_cast; ring
  · push_cast; ring

/-- The top of the tree. -/
theorem exists_top {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ∃ I : ℕ, 1/4 ≤ 4^I*t ∧ 4^I*t < 1 := by
  classical
  have hex : ∃ I : ℕ, 1/4 ≤ 4^I*t := by
    obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (1/t) (show (1:ℝ) < 4 by norm_num)
    rw [div_lt_iff₀ h0] at hI
    exact ⟨I, by linarith⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h2 | h2
  · rw [h2]; simpa using h1
  · have h3 := Nat.find_min hex (Nat.sub_lt h2 one_pos)
    rw [not_le] at h3
    have h4 : (4:ℝ)^(Nat.find hex) = 4*4^(Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h4]; linarith

/-- The steps from the scale qbd to bd, for most paths. -/
theorem sure_step (hΛ : 1 ≤ Λ) (hB : LemB Λ) (hq : 2 ≤ q) : ∃ τq C : ℝ, 0 < τq ∧ τq ≤ 1 ∧ 0 < C ∧
    ∀ (A₀ d : ℝ) (b I : ℕ), 1 ≤ A₀ → 0 < d → 0 < b → 1/4 ≤ 4^I*((q*b:ℕ)*d) →
      4^I*((q*b:ℕ)*d) < 1 → (q*b:ℕ)*d ≤ τq → ∀ k : ℕ, k = 4^I*(q*b) → ∀ M : ℕ, 0 < M →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
        gaussLaw.real E ≤ failP d ((q*b:ℕ)*d) ((M*k:ℕ):ℝ) ∧
        ∀ g, g ∉ E → (∀ u, Curve d Λ (M*k) u → ∀ i ≤ I,
            locT d (4^i*(q*b)) (M*k) (fun x => path d g x - u x) ≤ A₀*((M*k:ℕ)*d)) →
          ∀ u, Curve d Λ (M*k) u →
            |locT d b (M*k) (fun x => path d g x - u x) -
              locT d (q*b) (M*k) (fun x => path d g x - u x)| ≤
                C*A₀*((q*b:ℕ)*d)^(1/20:ℝ)*((M*k:ℕ)*d) := by
  obtain ⟨τq, C, h1, h2, h3, h4⟩ := step_scale hΛ hB hq
  refine ⟨τq, C, h1, h2, h3, fun A₀ d b I hA hd hb h5 h6 h7 k hk M hM => ?_⟩
  have h8 := h4 A₀ d b I M hA hd hb hM (by rwa [mul_assoc]) (by rwa [mul_assoc]) h7
  rw [mul_assoc M, ← hk] at h8
  exact h8

/-- **Lemma C.** -/
theorem lemC (hΛ : 1 ≤ Λ) (hB : LemB Λ) : LemC Λ := by
  obtain ⟨τ₄, C, ht₄, ht₄1, hC, hstep⟩ := sure_step (q := 4) hΛ hB (by norm_num)
  set ρ : ℝ := 4^(1/20:ℝ) with hρ
  have hρ1 : 1 < ρ := Real.one_lt_rpow (by norm_num) (by norm_num)
  set κ := C*ρ/(ρ-1) with hκ
  have hκ0 : 0 < κ := div_pos (by positivity) (by linarith)
  set τ₁ := min (min τ₄ (1/2)) ((1/(2*κ))^20) with hτ₁
  have hτ0 : 0 < τ₁ := lt_min (lt_min ht₄ (by norm_num)) (by positivity)
  have hτ4 : τ₁ ≤ τ₄ := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : τ₁ ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  set z := τ₁^(1/20:ℝ) with hz
  have hz0 : 0 < z := by positivity
  have hκz : κ*z ≤ 1/2 := by
    have h1 : z ≤ 1/(2*κ) := by
      calc z ≤ ((1/(2*κ))^20)^(1/20:ℝ) :=
            Real.rpow_le_rpow hτ0.le (min_le_right _ _) (by norm_num)
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc κ*z ≤ κ*(1/(2*κ)) := by gcongr
      _ = 1/2 := by field_simp
  set A₀ := 4/√τ₁ with hA₀
  have hA1 : 1 ≤ A₀ := by
    rw [hA₀, one_le_div (Real.sqrt_pos.2 hτ0)]
    exact (Real.sqrt_le_one.2 (by linarith)).trans (by norm_num)
  -- all scales 4^i b d
  have part1 : ∀ (d : ℝ) (b : ℕ), 0 < d → 0 < b → b*d ≤ τ₁ → Sure fun m g => ∀ u,
      Curve d Λ m u → ∀ i : ℕ, 4^i*b*d < 1 →
        locT d (4^i*b) m (fun x => path d g x - u x) ≤ A₀ * (m*d) ∧
        ∀ i' ≤ i, |locT d (4^i'*b) m (fun x => path d g x - u x) -
          locT d (4^i*b) m (fun x => path d g x - u x)| ≤
            (κ*A₀ + A₀/z) * (4^i*b*d)^(1/20:ℝ) * (m*d) := by
    intro d b hd hb hbd
    have hbd0 : (0:ℝ) < b*d := by positivity
    obtain ⟨I, hI1, hI2⟩ := exists_top hbd0 (by linarith)
    set t : ℕ → ℝ := fun i => 4^i*b*d with ht
    set k := 4^I*b with hk
    have hk0 : 0 < k := by positivity
    have ht0 (i : ℕ) : 0 < t i := by simp only [ht]; positivity
    have hts (i : ℕ) : t (i+1) = 4*t i := by simp only [ht]; ring
    have hc (i : ℕ) : ((4*(4^i*b):ℕ):ℝ)*d = t (i+1) := by simp only [ht]; push_cast; ring
    -- one bad set for each step
    have hE (M i : ℕ) : ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ (0 < M → i < I →
        gaussLaw.real E ≤ if t (i+1) ≤ τ₁ then failP d (t (i+1)) ((M*k:ℕ):ℝ) else 0) ∧
        (0 < M → i < I → t (i+1) ≤ τ₁ → ∀ g, g ∉ E →
          (∀ u, Curve d Λ (M*k) u → ∀ i', i < i' → i' ≤ I →
            locT d (4^i'*b) (M*k) (fun x => path d g x - u x) ≤ A₀*((M*k:ℕ)*d)) →
          ∀ u, Curve d Λ (M*k) u →
            |locT d (4^i*b) (M*k) (fun x => path d g x - u x) -
              locT d (4^(i+1)*b) (M*k) (fun x => path d g x - u x)| ≤
                C*A₀*(t (i+1))^(1/20:ℝ)*((M*k:ℕ)*d)) := by
      by_cases h : 0 < M ∧ i < I ∧ t (i+1) ≤ τ₁
      · obtain ⟨hM, hi, hti⟩ := h
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hi
        have h1 : (4:ℝ)^n*((4*(4^i*b):ℕ)*d) = 4^(i+n+1)*(b*d) := by push_cast; ring
        obtain ⟨E, e1, e2, e3⟩ := hstep A₀ d (4^i*b) n hA1 hd (by positivity) (by rwa [h1])
          (by rwa [h1]) (by rw [hc]; exact hti.trans hτ4) k (by rw [hk]; ring) M hM
        rw [hc] at e2 e3
        refine ⟨E, e1, fun _ _ => by rwa [ite_eq_left hti], fun _ _ _ g hg h2 u hu => ?_⟩
        have h3 := e3 g hg (fun u hu j hj => ?_) u hu
        · rwa [show 4*(4^i*b) = 4^(i+1)*b by ring] at h3
        · have h4 := h2 u hu (i+1+j) (by omega) (by omega)
          rwa [show 4^j*(4*(4^i*b)) = 4^(i+1+j)*b by ring]
      · refine ⟨∅, MeasurableSet.empty, fun _ _ => ?_, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
        rw [measureReal_empty]
        split_ifs
        · exact failP_nonneg _ _ _
        · exact le_rfl
    choose E e1 e2 e3 using hE
    refine sure_of (k := k) hk0 (B := fun M => ⋃ i ∈ Finset.range I, E M i)
      (e := fun M => ∑ i ∈ Finset.range I,
        if t (i+1) ≤ τ₁ then failP d (t (i+1)) ((M*k:ℕ):ℝ) else 0) ?_ fun M hM => ?_
    · have h0 : ∑ _i ∈ Finset.range I, (0:ℝ) = 0 := by simp
      rw [← h0]
      refine tendsto_finsetSum (x := atTop) (Finset.range I) fun i _ => ?_
      by_cases h : t (i+1) ≤ τ₁
      · simpa only [h, ite_true] using failP_tendsto hd (ht0 (i+1)) (by linarith) hk0
      · simp [h]
    refine ⟨Finset.measurableSet_biUnion _ fun i _ => e1 M i,
      (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi =>
        e2 M i hM (Finset.mem_range.1 hi)), fun g hg => ?_⟩
    have hg' (i : ℕ) (hi : i < I) : g ∉ E M i := fun h =>
      hg (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) h)
    have hl : (0:ℝ) ≤ (M*k:ℕ)*d := by positivity
    have hy (i : ℕ) : (t (i+1))^(1/20:ℝ) = ρ*(t i)^(1/20:ℝ) := by
      rw [hts, Real.mul_rpow (by norm_num) (ht0 i).le]
    have hy0 (i : ℕ) : 0 < (t i)^(1/20:ℝ) := Real.rpow_pos_of_pos (ht0 i) _
    have main := chain_bound (U := {u // Curve d Λ (M*k) u}) (I := I) (t := t)
      (T := fun i u => locT d (4^i*b) (M*k) (fun x => path d g x - u.1 x))
      (y := fun i => (t i)^(1/20:ℝ)) (C := C) hl hτ0 (by linarith) hκ0 hz0 hκz hA₀ ht0 hts
      (by simpa only [ht, mul_assoc] using hI1) hy0 (fun i => ?_)
      (fun i h => Real.rpow_le_rpow (ht0 i).le h (by norm_num))
      (fun i h => Real.rpow_le_rpow hτ0.le h.le (by norm_num)) (fun i => ?_)
      (fun i u => locT_nonneg _ _ _ _) (fun i u => ?_) (fun i hi h1 h2 u => ?_)
    · intro u hu i hi
      have h1 : i ≤ I := by
        by_contra h2
        have h3 : (4:ℝ)^(I+1) ≤ 4^i := pow_le_pow_right₀ (by norm_num) (by omega)
        have h4 := mul_le_mul_of_nonneg_right h3 hbd0.le
        rw [pow_succ] at h4
        rw [mul_assoc] at hi
        linarith
      exact main i h1 ⟨u, hu⟩
    · have h1 : κ*(ρ-1) = C*ρ := by rw [hκ]; exact div_mul_cancel₀ _ (by linarith)
      have h2 := hy0 i
      rw [hy]
      have h3 : κ*(ρ*(t i)^(1/20:ℝ) - (t i)^(1/20:ℝ)) = κ*(ρ-1)*(t i)^(1/20:ℝ) := by ring
      rw [h3, h1]; exact le_of_eq (by ring)
    · rw [hy]
      exact le_mul_of_one_le_left (hy0 i).le hρ1.le
    · have h1 := locT_le (m := M*k) hd (by positivity : 0 < 4^i*b) (fun x => path d g x - u.1 x)
      refine h1.trans (le_of_eq ?_)
      simp only [ht]; push_cast; ring_nf
    · exact e3 M i hM hi h1 g (hg' i hi) (fun u hu i' h3 h4 => h2 ⟨u, hu⟩ i' h3 h4) u.1 u.2
  refine ⟨τ₁, A₀, κ*A₀ + A₀/z, hτ0, by linarith, by positivity, part1, fun q hq => ?_⟩
  obtain ⟨τq, C', hq0, hq1, hC', hstep'⟩ := sure_step hΛ hB hq
  refine ⟨min τq τ₁, C'*A₀, lt_min hq0 hτ0, by positivity, fun d b hd hb hbd => ?_⟩
  have hqb : 0 < q*b := by positivity
  have hcast : ((q*b:ℕ):ℝ)*d = q*b*d := by push_cast; ring
  have h0 : (0:ℝ) < (q*b:ℕ)*d := by positivity
  have h1 : ((q*b:ℕ):ℝ)*d ≤ τ₁ := by rw [hcast]; exact hbd.trans (min_le_right _ _)
  have h2 : ((q*b:ℕ):ℝ)*d ≤ τq := by rw [hcast]; exact hbd.trans (min_le_left _ _)
  obtain ⟨I, hI1, hI2⟩ := exists_top h0 (by linarith)
  have hk0 : 0 < 4^I*(q*b) := by positivity
  have s1 := part1 d (q*b) hd hqb h1
  have hE (M : ℕ) := hstep' A₀ d b I hA1 hd hb hI1 hI2 h2 (4^I*(q*b)) rfl M
  have s2 : Sure fun m g => (∀ u, Curve d Λ m u → ∀ i ≤ I,
      locT d (4^i*(q*b)) m (fun x => path d g x - u x) ≤ A₀*(m*d)) → ∀ u, Curve d Λ m u →
        |locT d b m (fun x => path d g x - u x) - locT d (q*b) m (fun x => path d g x - u x)| ≤
          C'*A₀*((q*b:ℕ)*d)^(1/20:ℝ)*(m*d) := by
    refine sure_of hk0 (B := fun M => if hM : 0 < M then (hE M hM).choose else ∅)
      (failP_tendsto hd h0 (by linarith) hk0) fun M hM => ?_
    simp only [hM, dite_true]
    exact (hE M hM).choose_spec
  refine (s1.and s2).mono (Eventually.of_forall fun m g h u hu => ?_)
  rw [← hcast]
  refine h.2 (fun u hu i hi => ?_) u hu
  refine (h.1 u hu i ?_).1
  have h3 : (4:ℝ)^i ≤ 4^I := pow_le_pow_right₀ (by norm_num) hi
  calc _ = 4^i*((q*b:ℕ)*d) := mul_assoc _ _ _
    _ ≤ 4^I*((q*b:ℕ)*d) := by gcongr
    _ < 1 := hI2

end OracleCount.PriceLimit
