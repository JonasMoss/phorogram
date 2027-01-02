module

public import RegularSecond.Formula.Prob
public import RegularSecond.Select.Localize

/-! # A competing count beats one fixed count in noise

We use a very short list of competitors starting at N. Its cardinality is polynomial
in the optimal count, so a downward fluctuation still reaches a fixed fraction of
the hindsight scale. A separate bound controls noise on the whole central window. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Formula
variable {f v : ℝ → ℝ} {n T : ℕ}

/-- The competitors form a short interval inside the window for the lower bound. -/
private theorem short_list (hf : UnitH1 f v) (hT : 20 ≤ T) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, Near v (2*T) n N → ∃ S : Finset ℕ,
      S ⊆ Formula.win v T n ∧ N ∈ S ∧
      (∀ m ∈ S, N ≤ m ∧ (m:ℝ) ≤ N + √N ∧ CloseTo v n m) ∧
      bestCount v n ^ (1/32:ℝ) ≤ S.card ∧ (S.card:ℝ) ≤ (n:ℝ)^(1/40:ℝ) := by
  have ha : 0 < slopeEnergy v := hf.nonuniform
  have ht : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  filter_upwards [(tendsto_bestCount ha).eventually_ge_atTop (max (8 * T ^ 2) (slopeEnergy v + 1)),
    (tendsto_bestCount_rpow ha (show (0:ℝ) < 15/16 by norm_num)).eventually_ge_atTop 2,
    (tendsto_natCast_rpow (show (0:ℝ) < 1/40 - 1/64 by norm_num)).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with n h1 h2 h3 hn N hN
  set b := bestCount v n
  have hb8 : 8 * (T:ℝ) ^ 2 ≤ b := (le_max_left _ _).trans h1
  have hbA : slopeEnergy v + 1 ≤ b := (le_max_right _ _).trans h1
  have hb : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hnear := abs_le.mp (hN.half (by omega))
  have hn1 : b / 2 ≤ N := by linarith
  have hn2 : (N:ℝ) ≤ 2*b := by linarith
  have hr : b ^ (1/32:ℝ) ≤ √N := by
    refine le_sqrt_of_sq_le (le_trans ?_ hn1)
    rw [← rpow_natCast, ← rpow_mul hb0.le]
    have aux : 2 * b ^ (1/32 * (↑(2:ℕ):ℝ)) ≤ b := by
      calc
        _ ≤ b ^ (15/16:ℝ) * b ^ (1/32 * (↑(2:ℕ):ℝ)) := by gcongr
        _ = _ := by rw [← rpow_add hb0]; norm_num
    linarith
  have hd : 2 * T * √N ≤ b := by
    have h : (2 * T * √N) ^ 2 ≤ b ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity)]
      calc
        _ ≤ (2 * T : ℝ)^2 * (2*b) := by gcongr
        _ = (8 * T^2) * b := by ring
        _ ≤ b^2 := by rw [sq b]; gcongr
    exact le_of_sq_le_sq h hb0.le
  let l := ⌊b ^ (1/32:ℝ)⌋₊
  have hl : (l:ℝ) ≤ b ^ (1/32:ℝ) := Nat.floor_le (by positivity)
  let S := Finset.Icc N (N+l)
  have hw (m : ℕ) (hm : m ∈ S) : N ≤ m ∧ (m:ℝ) ≤ N + √N ∧ Near v T n m := by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have h₁ : (N:ℝ) ≤ m := by exact_mod_cast hm1
    have h₂ : (m:ℝ) ≤ N + l := by exact_mod_cast hm2
    have h₃ : (m:ℝ) ≤ N + √N := by linarith
    refine ⟨hm1, h₃, ?_⟩
    have h4 : |(m:ℝ) - b| ≤ √N + |(N:ℝ) - b| := by
      refine (abs_sub_le _ (N:ℝ) _).trans (add_le_add ?_ le_rfl)
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]; linarith
    unfold Near at hN ⊢
    push_cast at hN
    have h5 := mul_le_mul_of_nonneg_left h4 ht.le
    linarith only [h5, hN, hd]
  have hcard : (S.card:ℝ) = l + (1:ℝ) := by
    rw [show S.card = l+1 by simp only [S,Nat.card_Icc]; omega]
    push_cast; rfl
  refine ⟨S, fun m hm => (mem_win (by omega) hb0).mpr (hw m hm).2.2,
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩, fun m hm =>
      ⟨(hw m hm).1, (hw m hm).2.1, (hw m hm).2.2.half (by omega)⟩, ?_, ?_⟩
  · rw [hcard]; exact (Nat.lt_floor_add_one _).le
  have hbn : b^2 ≤ n := by
    have hcube : 6 * b^3 = slopeEnergy v * n := Noise.best_cube hf n
    refine le_of_mul_le_mul_left ?_ ha
    rw [← hcube, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (show slopeEnergy v ≤ 6*b by linarith) (sq_nonneg b)]
  have hbp : b ^ (1/32:ℝ) ≤ (n:ℝ) ^ (1/64:ℝ) := by
    calc
      _ = (b^2) ^ (1/64:ℝ) := by rw [← rpow_natCast, ← rpow_mul hb0.le]; norm_num
      _ ≤ _ := by gcongr
  rw [hcard]
  calc
    _ ≤ 2 * (n:ℝ) ^ (1/64:ℝ) := by linarith [one_le_rpow hb.le (by norm_num : (0:ℝ) ≤ 1/32)]
    _ ≤ (n:ℝ) ^ (1/40-1/64:ℝ) * (n:ℝ) ^ (1/64:ℝ) := by gcongr
    _ = _ := by rw [← rpow_add hn0, sub_add_cancel]

/-- The Gaussian quadratic forms on the whole central window have a two-sided
maximum of order γ. We bound the two signs separately. -/
private theorem gauss_central (hf : UnitH1 f v) {ε : ℝ} (he : 0 < ε) :
    ∃ D > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M →
      (∀ m ∈ Noise.menuF n, m ∣ M) →
      (normalLaw (Fin M)).real {w | ∃ m ∈ Formula.win v 20 n, D * unitScale f v n <
        |gNoise f n M w m|} ≤ ε := by
  obtain ⟨C, hC, hv⟩ := Noise.frame_var hf lossWeights_far 0
  obtain ⟨R, hR, hr⟩ := Noise.near_size hf
  obtain ⟨q, hq, hop⟩ := lossA_op hf
  have hl := Noise.l2_pos hf
  let B := √(3*C*R/(2 * Noise.l2 f ^ 2))
  have hB : 0 < B := by unfold B; positivity
  have hpow := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
    ((Noise.best_tendsto hf).const_mul_atTop (show (0:ℝ) < 3 by norm_num))
  refine ⟨3*B, by positivity, ?_⟩
  filter_upwards [hr, scale_facts hf 40, win_facts hf (show 2 ≤ 20 by omega),
    op_small hf (q := q) (show 0 < (1/2)/66 * B by positivity),
    hpow.eventually_le_const (half_pos he)]
    with n h1 ⟨hn,hb,h40,h40',hγ,hV⟩ ⟨_, hw⟩ hq' hprob M hM hd
  let b := bestCount v n
  have hb0 : 0 < b := by unfold b; linarith
  have hle : 1 ≤ 3*b := by unfold b; linarith
  let W := Formula.win v 20 n
  let σ := B * √(vol f v n / 3)
  have hσ : 0 < σ := by unfold σ; positivity
  have hcard : (Fintype.card W : ℝ) ≤ 3*b := by
    rw [Fintype.card_coe]
    exact (win_card (by norm_num : 2 ≤ 20) (by norm_num; exact h40)).2
  let A := fun m : W => lossA f n M m
  have ho (m : W) := hop hn (hw _ m.2).2.2.2 hM (hd m (hw _ m.2).2.2.1)
  have hqσ : q / n * gLevel (3*b) ≤ (1/2)/66 * σ := by
    rw [show σ = B * √(vol f v n / 3) from rfl, ← mul_assoc]; exact hq'
  have hvar (m : W) : gVar (A m) 0 ≤ (1 + (1/2) / 66) * σ ^ 2 := by
    have ih := hv hn (hw _ m.2).2.2.2 hM (hd m (hw _ m.2).2.2.1)
    rw [frB_zero] at ih
    calc
      _ ≤ C * Noise.vSize n m := ih
      _ ≤ C * (R * (b / n^2)) := by exact mul_le_mul_of_nonneg_left (h1 _ (hw _ m.2).1) hC.le
      _ = σ ^ 2 := by
        rw [show σ = B * √(vol f v n / 3) from rfl, mul_pow,
          sq_sqrt (by positivity : 0 ≤ vol f v n / 3), vol, ← Noise.l2_sq]
        rw [show B^2 = 3*C*R/(2 * Noise.l2 f ^ 2) from sq_sqrt (by positivity)]
        unfold b; field_simp
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
  have htop : σ * ((1 + 1/2) * gLevel (3*b) + 0) ≤ 3 * B * unitScale f v n := by
    have hlev : Formula.lev b (3*b) ≤ 2 := by
      have hlb : 0 < log b := log_pos hb
      refine lev_le hlb (by norm_num) ?_
      rw [log_mul (by norm_num) hb0.ne']
      have := log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
      change 40 ≤ log b at h40'
      linarith
    calc
      _ = (1+1/2)*B * (√(vol f v n / 3) * gLevel (3*b)) := by unfold σ; ring
      _ = (1+1/2)*B * (Formula.lev b (3*b) * unitScale f v n) := by rw [lev_scale hn hb hle]
      _ ≤ (1+1/2)*B * (2 * unitScale f v n) := by gcongr
      _ = _ := by ring
  let E (A : W → Matrix (Fin M) (Fin M) ℝ) := {w | ∃ m : W,
    σ * ((1 + 1/2) * gLevel (3*b) + 0) ≤ gForm (A m) 0 w}
  have one {J : W → Matrix (Fin M) (Fin M) ℝ} (hs : ∀ m, (J m).IsSymm)
      (hop' : ∀ m, OpBound (J m) (q/n))
      (hv' : ∀ m, gVar (J m) 0 ≤ (1 + (1/2) / 66) * σ ^ 2) :
      (normalLaw (Fin M)).real (E J) ≤ ε/2 := by
    have hu := maxima_upper (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1) J (fun _ => 0)
      hle hcard hσ hs hop' hqσ hv' (le_refl 0)
    rw [zero_mul, neg_zero, exp_zero, mul_one] at hu
    exact hu.trans hprob
  have hp := one (J := A) (fun m => (ho m).1) (fun m => (ho m).2) hvar
  have hm := one (J := fun m => -A m) (fun m => (ho m).1.neg)
    (fun m => opBound_neg (ho m).2) (fun m => by rw [gVar_neg]; exact hvar m)
  refine (measureReal_mono (s₂ := E A ∪ E (fun m => -A m)) ?_).trans
    ((measureReal_union_le _ _).trans (by linarith))
  rintro w ⟨m, hm, hl⟩
  rw [gNoise, ite_eq_left (hw _ hm).2.2.1] at hl
  rcases le_abs.mp (htop.trans hl.le) with h|h
  · exact .inl ⟨⟨m,hm⟩,h⟩
  · exact .inr ⟨⟨m,hm⟩, by rw [gForm_neg]; exact h⟩

private theorem central (hf : UnitH1 f v) {ε : ℝ} (he : 0 < ε) :
    ∃ D > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      sampleLaw f n {X | ¬ (Inside X ∧ ∀ m : ℕ, Near v 20 n m →
        |Formula.noise f m X| ≤ D*unitScale f v n)} ≤ ENNReal.ofReal ε := by
  obtain ⟨D,hD,hG⟩ := gauss_central hf (half_pos he)
  obtain ⟨C,hC,M,htr⟩ := noise_transfer hf
  refine ⟨D + 1, by positivity, ?_⟩
  filter_upwards [hG, htr, Noise.log_le_scale hf 5 one_pos, win_facts hf (by norm_num : 2 ≤ 20),
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (half_pos he),
    (Noise.best_tendsto hf).eventually_gt_atTop 0]
    with n hg ⟨hM, _, hd, h⟩ hlog ⟨_,hw⟩ hc hb
  let E (c : ℝ) := {z : ℕ → ℝ | ∃ m ∈ Formula.win v 20 n, c * unitScale f v n < |z m|}
  have hm (c : ℝ) : MeasurableSet (E c) := by
    have : E c = ⋃ m ∈ Formula.win v 20 n, {z : ℕ → ℝ | c * unitScale f v n < |z m|} := by
      ext; simp [E]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun m _ =>
      measurableSet_lt measurable_const (measurable_pi_apply m).abs
  have h1 := h (E (D+1)) (E D) (hm _) (hm _) (by
    rintro z z' hz ⟨m,hmem,hm⟩
    refine ⟨m,hmem,?_⟩
    linarith [abs_sub_abs_le_abs_sub (z m) (z' m), hz m (hw m hmem).2.2.1])
  have h2 : normalLaw (Fin (M n)) {w | gNoise f n (M n) w ∈ E D} ≤ ENNReal.ofReal (ε/2) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hg _ hM hd)
  refine (measure_mono_ae ?_).trans (h1.trans ((add_le_add (ENNReal.ofReal_le_ofReal hc) h2).trans ?_))
  · filter_upwards [hf.ae_mem n] with X hX hbad
    by_contra hno
    refine hbad ⟨hX, fun m hm => le_of_not_gt ?_⟩
    exact fun hgt => hno ⟨m,(mem_win (by norm_num) hb).mpr hm,hgt⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- With probability at least 1−3ε, a member of a small deterministic list
improves on the reference noise and all central noise remains bounded. -/
theorem random (hf : UnitH1 f v) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/100) :
    ∃ T : ℕ, 20 ≤ T ∧ ∃ D > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, Near v (2*T) n N →
      ∃ S : Finset ℕ, N ∈ S ∧
      (∀ m ∈ S, N ≤ m ∧ (m:ℝ) ≤ N + √N ∧ CloseTo v n m) ∧
      (S.card:ℝ) ≤ (n:ℝ)^(1/40:ℝ) ∧
      sampleLaw f n {X | ¬ (Inside X ∧
        (∃ m ∈ S, Formula.noise f m X + (1/20)*unitScale f v n ≤ Formula.noise f N X) ∧
        (∀ m : ℕ, Near v 20 n m → |Formula.noise f m X| ≤ D*unitScale f v n))} ≤
          ENNReal.ofReal (3*ε) := by
  obtain ⟨L,hL,hl⟩ := noise_lower hf he (show (0:ℝ) < 1/32 by norm_num)
  obtain ⟨U,hU,hu⟩ := noise_upper hf he
  obtain ⟨D,hD,hc⟩ := central hf he
  let T := max 20 (max L U)
  have hT : 20 ≤ T := le_max_left _ _
  refine ⟨T,hT,D,hD,?_⟩
  filter_upwards [hl,hu,hc,short_list hf hT,scale_facts hf 1] with
    n hl hu hc hlist ⟨_, hb, _, _, hγ, _⟩ N hN
  obtain ⟨S,hw,hmem,hwin,hsize,hcard⟩ := hlist N hN
  have hb0 : 0 < bestCount v n := by linarith
  have hsw : S ⊆ Formula.win v L n := fun m hm =>
    (mem_win (by omega) hb0).mpr (((mem_win (by omega) hb0).mp (hw hm)).mono
      ((le_max_left L U).trans (le_max_right _ _)))
  have hnw : N ∈ Formula.win v U n :=
    (mem_win (by omega) hb0).mpr (hN.mono (by unfold T; omega))
  have hlev : 1/5 ≤ Formula.lev (bestCount v n) S.card := by
    have hlog := log_le_log (by positivity) hsize
    rw [log_rpow hb0] at hlog
    unfold Formula.lev
    apply le_sqrt_of_sq_le
    rw [← mul_div_assoc, le_div_iff₀ (log_pos hb)]
    linarith [log_pos hb]
  refine ⟨S,hmem,hwin,hcard,?_⟩
  have hlow := hl S hsw hsize
  have hup := hu {N} (Finset.singleton_subset_iff.mpr hnw)
  simp only [Finset.mem_singleton, exists_eq_left, Finset.card_singleton,
    Nat.cast_one, Formula.lev, log_one, zero_div, mul_zero, sqrt_zero, zero_add] at hup
  have all := (measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hlow hup)) hc)
  refine (measure_mono ?_).trans (all.trans ?_)
  · intro X hx
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
    obtain ⟨⟨hlow,hup⟩,hin,hbound⟩ := hno
    push Not at hlow
    obtain ⟨m,hm,hlow⟩ := hlow
    refine hx ⟨hin,⟨m,hm,?_⟩,hbound⟩
    have hgap : 1/20 + ε ≤ Formula.lev (bestCount v n) S.card - ε := by linarith
    linarith [mul_le_mul_of_nonneg_right hgap hγ.le]
  · rw [← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add (by positivity) he.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end OracleCount.RegularSecond.Counter
