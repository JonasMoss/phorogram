import RandomCuts.Rate

/-! # Greedy splitting with random candidates, for samples

The final statement: from equal bins that are wide enough, but not much wider than n^{-1/3}, greedy
splitting with M random candidates per bin has mean loss C_M ∫(f|f'|)^{2/3} n^{-2/3}. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
open SharpRisk GeneralPilot

variable {f g : ℝ → ℝ} {x L α β A c : ℝ} {n M : ℕ}

/-- The width of k equal bins in units of n^{-1/3}. -/
def width (n k : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)/k

/-- The distance of the scaled mean loss from the limit c. -/
def miss (M : ℕ) (f : ℝ → ℝ) (c : ℝ) (n k : ℕ) : ℝ := |(n:ℝ)^(2/3:ℝ) * startRisk M f n k - c|

theorem ceil_width (hA : 0 < A) :
    Tendsto (fun n : ℕ => width n ⌈(n:ℝ)^(1/3:ℝ)/A⌉₊) atTop (𝓝 A) := by
  have hroot : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)/A) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).atTop_div_const hA
  have h := ((tendsto_nat_ceil_div_atTop (R := ℝ)).comp hroot).inv₀ one_ne_zero
  have h2 := h.const_mul A
  rw [inv_one, mul_one] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp, width, inv_div]
  field_simp

/-- Uniformity over the number of starting bins. -/
theorem start_uniform (hD : Dens f g) (hM : 1 ≤ M) (hg : Measurable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → A₀ ≤ width n k → width n k ≤ A →
      miss M f (greedyConst M hM * ∫ x in (0:ℝ)..1, (f x*|g x|)^(2/3:ℝ)) n k ≤ ε := by
  set c := greedyConst M hM * ∫ x in (0:ℝ)..1, (f x*|g x|)^(2/3:ℝ)
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (startLimit_tendsto hD hM hg) ε hε)
  refine ⟨max A₁ 1, by positivity, fun A => ?_⟩
  by_contra hbad
  simp only [not_eventually, not_forall, not_le] at hbad
  obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop hbad
  choose κ h0 h1 h2 h3 using hb
  obtain ⟨a, ha, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun i => width (φ i) (κ i))
    (s := Icc (max A₁ 1) A) fun i => ⟨h1 i, h2 i⟩
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha.1
  have hθ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  classical
  -- extend the bad numbers of bins to all n
  let k (n : ℕ) : ℕ := if h : ∃ i, φ (ψ i) = n then κ (ψ h.choose) else max 1 ⌈(n:ℝ)^(1/3:ℝ)/a⌉₊
  have hkθ (i : ℕ) : k (φ (ψ i)) = κ (ψ i) := by
    have h : ∃ j, φ (ψ j) = φ (ψ i) := ⟨i, rfl⟩
    simp only [k, dite_eq_left h]
    rw [hθ.injective h.choose_spec]
  have hk (n : ℕ) : 0 < k n := by
    simp only [k]; split_ifs
    exacts [h0 _, by positivity]
  have hw : Tendsto (fun n => width n (k n)) atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim δ hδ
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (ceil_width ha0) δ hδ
    refine ⟨max (max (φ (ψ N₁)) N₂) 1, fun n hn => ?_⟩
    have hn1 : φ (ψ N₁) ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hn3 : 1 ≤ n := (le_max_right _ _).trans hn
    by_cases h : ∃ i, φ (ψ i) = n
    · obtain ⟨i, rfl⟩ := h
      rw [hkθ]
      exact hN₁ i (hθ.le_iff_le.mp hn1)
    · have e : k n = ⌈(n:ℝ)^(1/3:ℝ)/a⌉₊ := by
        simp only [k, dite_eq_right h]
        refine max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne')
        have : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn3) _
        positivity
      rw [e]; exact hN₂ n hn2
  have h4 := (start_at (M := M) hD hk ha0 hw).comp hθ.tendsto_atTop
  have h5 : Tendsto (fun i => miss M f c (φ (ψ i)) (κ (ψ i))) atTop (𝓝 |startLimit M f g a - c|) := by
    refine (h4.sub_const c).abs.congr fun i => ?_
    simp only [Function.comp, hkθ, miss]
  have h6 := ge_of_tendsto' h5 fun i => (h3 (ψ i)).le
  have h7 := hA₁ a ((le_max_left _ _).trans ha.1)
  rw [Real.dist_eq] at h7
  exact absurd h6 (not_le.mpr h7)

/-- Growing slowly enough. -/
theorem slow {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ ∀ᶠ n in atTop, P (a n) n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun j => P j n) n, ?_, ?_⟩
  · refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [h j, eventually_ge_atTop j] with n h1 h2
    exact Nat.le_findGreatest h2 h1
  · filter_upwards [h 0] with n h1
    exact Nat.findGreatest_spec (P := fun j => P j n) (Nat.zero_le n) h1

/-! ### Densities on [0,1] -/

theorem startRisk_ext (h : H1Density f) (n k : ℕ) (hk : 0 < k) : startRisk M (ext f) n k = startRisk M f n k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl : sampleLaw (ext f) n = sampleLaw f n := by rw [sampleLaw, sampleLaw, h.law_ext]
  rw [startRisk, startRisk, hl]
  have good : ∀ᵐ p : (Fin n → ℝ) × (Fin k → Tree (Fin M → ℝ))
      ∂(sampleLaw f n).prod (Measure.pi fun _ => cutLaw M), ∀ J, Inside (p.2 J) := by
    refine ae_all_iff.mpr fun J => ?_
    exact Measure.quasiMeasurePreserving_snd.ae
      ((measurePreserving_eval (fun _ : Fin k => cutLaw M) J).quasiMeasurePreserving.ae inside_ae)
  refine integral_congr_ae (good.mono fun p hp => ?_)
  refine Finset.sum_congr rfl fun J _ => ?_
  have hJ := block_right J.2
  have hw : (0:ℝ) < 1/k := by positivity
  have a1 := lastCost_map (l := (J:ℝ)/k) (w := 1/k) (K := binLossOf f p.1) one_pos (hp J)
    (K' := fun s t => binLossOf f p.1 ((J:ℝ)/k+1/k*s) ((J:ℝ)/k+1/k*t)) fun s t _ _ _ => (one_mul _).symm
  have a2 := lastCost_map (l := (J:ℝ)/k) (w := 1/k) (K := binLossOf (ext f) p.1) one_pos (hp J)
    (K' := fun s t => binLossOf f p.1 ((J:ℝ)/k+1/k*s) ((J:ℝ)/k+1/k*t)) fun s t hs hst ht => by
      rw [one_mul, binLossOf, binLossOf]
      refine intervalIntegral.integral_congr fun u hu => ?_
      have h1 : (J:ℝ)/k+1/k*s ≤ (J:ℝ)/k+1/k*t := by gcongr
      rw [uIcc_of_le h1] at hu
      have h2 : 0 ≤ (J:ℝ)/k+1/k*s := by positivity
      have h3 : 1/(k:ℝ)*t ≤ 1/k := mul_le_of_le_one_right hw.le ht
      simp only [ext_eq (f := f) ⟨h2.trans hu.1, by linarith [hu.2]⟩]
  rw [one_mul] at a1 a2
  rw [add_div, ← a1, ← a2]

/-- **The constant of random candidates holds for samples**, uniformly in the number k of equal
starting bins. Here n^{1/3}/k is the width of a starting bin in units of n^{-1/3}. -/
theorem random_cuts_uniform (h : H1Density f) (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k →
      A₀ ≤ (n:ℝ)^(1/3:ℝ)/k → (n:ℝ)^(1/3:ℝ)/k ≤ A →
      |(n:ℝ)^(2/3:ℝ) * startRisk M f n k -
        greedyConst M hM * ∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ)| ≤ ε := by
  obtain ⟨A₀, h0, h1⟩ := start_uniform h.dens hM ((measurable_deriv f).indicator measurableSet_Ioc) hε
  refine ⟨A₀, h0, fun A => (h1 A).mono fun n hn k hk ha hb => ?_⟩
  have := hn k hk ha hb
  rwa [miss, ext_integral, startRisk_ext h n k hk] at this

/-- **Greedy splitting of a sample with M random candidates per bin**, from k equal bins whose width
is n^{-1/3} times a factor that tends to infinity slowly enough. The constant is that of the
Brownian model, the same for all densities. -/
theorem random_cuts_samples (h : H1Density f) (hM : 1 ≤ M) :
    ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧ ∀ k : ℕ → ℕ, (∀ n, 0 < k n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)/k n) atTop atTop →
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/k n ≤ a n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * startRisk M f n (k n)) atTop
        (𝓝 (greedyConst M hM * ∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ))) := by
  choose A₀ _ h1 using fun i : ℕ => random_cuts_uniform h hM (ε := 1/((i:ℝ)+1)) (by positivity)
  obtain ⟨a, ha, hP⟩ := slow (P := fun j n => ∀ i ∈ Finset.range (j+1), ∀ k : ℕ, 0 < k →
    A₀ i ≤ (n:ℝ)^(1/3:ℝ)/k → (n:ℝ)^(1/3:ℝ)/k ≤ j → |(n:ℝ)^(2/3:ℝ) * startRisk M f n k -
      greedyConst M hM * ∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ)| ≤ 1/((i:ℝ)+1))
    fun j => (Finset.eventually_all _).mpr fun i _ => h1 i j
  refine ⟨fun n => a n, tendsto_natCast_atTop_atTop.comp ha, fun k hk hw hle => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  filter_upwards [hP, hle, hw.eventually_ge_atTop (A₀ i), ha.eventually_ge_atTop i] with n e1 e2 e3 e4
  exact (e1 i (Finset.mem_range.mpr (by omega)) (k n) (hk n) e3 e2).trans_lt hi

end OracleCount.RandomCuts
