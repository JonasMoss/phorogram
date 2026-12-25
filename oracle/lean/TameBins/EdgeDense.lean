module

public import TameBins.EdgeDenseProb
public import TameBins.EdgeDenseMoment
public import TameBins.EdgePartsCut
public import TameBins.ZoneVar
import Mathlib.Tactic

/-!
# Dense cells

`denseCell_of`: the cell `[c,d]` holds a shell `[T,2T]` with many units, and a bounded mass on both
sides of it. The good event has two cuts and `Long.Tame` for four stretches (`exists_event`). The
bound `M` is the sum of the envelopes near the two ends of the shell, of the envelope of the whole
shell on the bad event, and of the numbers of observations outside of the shell. The count of
`[c,d]` differs from that of the zone `[T,2T]` by at most `4 M`, so its variance follows from that of
one zone.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge.Dense
open OracleCount (Batch poissonSample countIn draw)
open OracleCount.CLT (countField countField_le countField_mono countIn_field IsWin winCounts)
open Zone (units unit few)
open Rest (inside)
open FreeCuts (below)

variable {f : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {T c d D : ℝ} {w : Batch}

/-- Powers of the number of units against the probabilities. -/
theorem decay {c : ℝ} (hc : 0 < c) : ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (φ s a b : ℝ),
    0 ≤ units n φ s a b → Real.exp (-(c * √(few n φ s a b))) * units n φ s a b ^ 4 ≤ A := by
  obtain ⟨A, hA, h⟩ := Zone.exp_root (half_pos hc)
  refine ⟨A ^ 2, by positivity, fun n φ s a b hK => ?_⟩
  have h0 : 0 ≤ few n φ s a b := Real.rpow_nonneg hK _
  have h1 : units n φ s a b = few n φ s a b ^ 8 := by
    rw [few, ← Real.rpow_natCast, ← Real.rpow_mul hK]; norm_num
  have h2 := pow_le_pow_left₀ (by positivity) (h _ h0) 2
  refine le_trans (le_of_eq ?_) h2
  rw [h1, mul_pow, ← Real.exp_natCast_mul]
  have : ((2 : ℕ) : ℝ) * -(c / 2 * √(few n φ s a b)) = -(c * √(few n φ s a b)) := by push_cast; ring
  rw [this]; ring

/-- **The good event** of a shell with many units. -/
theorem exists_event : ∃ A K₁ : ℝ, 0 < A ∧ 256 ≤ K₁ ∧ ∀ (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) (T : ℝ),
    Density f → Slow f I → 0 < n → T ∈ off I → 2 * T ∈ I → K₁ ≤ size f n T →
      ∃ E : Set Batch, MeasurableSet[countField (Ico T (2 * T))] E ∧
        (∀ w ∈ E, (∃ τ, Rigid.LocalCut f n w T (2 * T) (T + len f n T) (T + 2 * len f n T) τ) ∧
          ∃ τ, Rigid.LocalCut f n w T (2 * T) (2 * T - 3 * len f n T + len f n T)
            (2 * T - 3 * len f n T + 2 * len f n T) τ) ∧
        ∀ (J : Set ℝ) (θ : ℝ), J.OrdConnected → J ⊆ off I → Icc T (2 * T) ⊆ J → 1 / 2 ≤ θ → θ ≤ 1 →
          (poissonSample (law f) n).real (E ∩ {w | Blocks f n J θ T w})ᶜ * size f n T ^ 3 ≤ A ∧
          (poissonSample (law f) n).real (E ∩ {w | Blocks f n J θ T w})ᶜ ≤ 1 / 2 := by
  obtain ⟨C₁, c₁, K₀, hC₁, hc₁, H₁⟩ := cuts_event
  obtain ⟨C₂, c₂, hC₂, hc₂, H₂⟩ := blocks_prob
  obtain ⟨A₁, hA₁, a1⟩ := decay hc₁
  obtain ⟨A₂, hA₂, a2⟩ := decay hc₂
  set A := C₁ * A₁ + C₂ * A₂ with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A, max (max 256 K₀) (2 * A), hA0, (le_max_left _ _).trans (le_max_left _ _),
    fun f I n T hf hs hn hT hT2 hK => ?_⟩
  obtain ⟨hK, hK3⟩ := max_le_iff.1 hK
  obtain ⟨hK1, hK2⟩ := max_le_iff.1 hK
  obtain ⟨E, e1, e2, e3⟩ := H₁ f I n T hf hs hn hT hT2 hK1 hK2
  have := hf.prob
  refine ⟨E, e1, e3, fun J θ hJ hJI hsub hθ hθ1 => ?_⟩
  have b2 := H₂ f I J n T θ hf hs hn hT hT2 hK1 hJ hJI hsub hθ hθ1
  set P := (poissonSample (law f) n).real (E ∩ {w | Blocks f n J θ T w})ᶜ
  have k0 : 0 ≤ P := measureReal_nonneg
  have k1 : P ≤ C₁ * Real.exp (-(c₁ * √(few n (f T) (f T / (5 * T)) T (2 * T)))) +
      C₂ * Real.exp (-(c₂ * √(few n (f T) (f T / (5 * T)) T (2 * T)))) := by
    refine le_trans ?_ (add_le_add e2 b2)
    simp only [P, compl_inter]
    exact measureReal_union_le _ _
  have hu : 0 ≤ size f n T := by linarith
  have k2 : P * size f n T ^ 4 ≤ A := by
    have h1 := mul_le_mul_of_nonneg_left (a1 n (f T) (f T / (5 * T)) T (2 * T) hu) hC₁.le
    have h2 := mul_le_mul_of_nonneg_left (a2 n (f T) (f T / (5 * T)) T (2 * T) hu) hC₂.le
    have h3 := mul_le_mul_of_nonneg_right k1 (pow_nonneg hu 4)
    unfold size at h3 ⊢
    linarith
  have h1 : 1 ≤ size f n T := by linarith
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ k0) k2
    exact pow_le_pow_right₀ h1 (by norm_num)
  · have h3 : P * size f n T ≤ A := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ k0) k2
      exact le_self_pow₀ h1 (by norm_num)
    nlinarith

theorem Icc_sub (hs : Slow f I) (hc : c ∈ I) (hd : d ∈ I) : Icc c d ⊆ I := hs.interval.out hc hd

/-- The counts of windows, for one sample. -/
theorem win_close (hwin : PartsWin) (hf : Density f) (hs : Slow f I) (hn : 0 < n) (hc : c ∈ I)
    (hd : d ∈ I) (hc0 : 0 < c) (hcT : c ≤ T) (hTd : 2 * T ≤ d) (hX : Function.Injective w.2)
    {good : Prop} {M N : ℝ} (h : Site (mass f n) I w.2 T (2 * T) good M) (hM : 0 ≤ M) (hN0 : 0 ≤ N)
    (hN : ∀ p e s, Opt (mass f n) I w.2 p e s →
      (inside (Icc c T) s : ℝ) + inside (Icc (2 * T) d) s ≤ N) {win} (hw : IsWin win) :
    |win f n c d w - win f n T (2 * T) w| ≤ 4 * (M + N + 2) := by
  have hT : T < 2 * T := by linarith
  have W {x y : ℝ} (h1 : c ≤ x) (h2 : x < y) (h3 : y ≤ d) :
      winCounts f n x y w = counts (mass f n) I w.2 (x, below w.2 x) (some (y, below w.2 y)) ∧
      (winCounts f n x y w).Nonempty ∧ BddAbove (winCounts f n x y w) := by
    have hsub : Icc x y ⊆ I := (Icc_subset_Icc h1 h3).trans (Icc_sub hs hc hd)
    have hcont := hs.continuousOn hsub (hc0.trans_le h1)
    exact ⟨hwin f I n w.1 w.2 x y hf hn hX h2 hsub hcont, Zone.counts_nonempty h2 hcont hn w⟩
  obtain ⟨a1, a2, a3⟩ := W le_rfl (hcT.trans_lt (hT.trans_le hTd)) le_rfl
  obtain ⟨b1, b2, b3⟩ := W hcT hT hTd
  obtain ⟨c1, c2, -⟩ := W hcT (hT.trans_le hTd) le_rfl
  obtain ⟨d1, d2, -⟩ := W le_rfl (hcT.trans_lt hT) hTd
  have mc : c ∈ Icc c T := ⟨le_rfl, hcT⟩
  have mT : T ∈ Icc c T := ⟨hcT, le_rfl⟩
  have md : d ∈ Icc (2 * T) d := ⟨hTd, le_rfl⟩
  have mT2 : 2 * T ∈ Icc (2 * T) d := ⟨le_rfl, hTd⟩
  have k1 := compare h hT.le hcT hTd hM hN0 hN (p := (c, below w.2 c)) (p' := (T, below w.2 T))
    (q := (d, below w.2 d)) (q' := (2 * T, below w.2 (2 * T))) mc mT md mT2 (c1 ▸ c2) (b1 ▸ b2)
  have k2 := compare h hT.le hcT hTd hM hN0 hN (p := (T, below w.2 T)) (p' := (c, below w.2 c))
    (q := (2 * T, below w.2 (2 * T))) (q' := (d, below w.2 d)) mT mc mT2 md (d1 ▸ d2) (a1 ▸ a2)
  rw [← a1, ← b1] at k1 k2
  obtain ⟨r1, r2⟩ := k1.ends k2 a2 b2 a3 b3
  rcases hw with rfl | rfl
  exacts [r1, r2]

/-- **The site of a shell**, for almost all samples. -/
theorem shell_site (hcut : CutInsert) (hf : Density f) (hs : Slow f I) (hI : IsClosed I)
    (hn : 0 < n) (hT : T ∈ off I) (hT2 : 2 * T ∈ I) (hK : 256 ≤ size f n T) {E : Set Batch}
    (hE : ∀ w ∈ E, (∃ τ, Rigid.LocalCut f n w T (2 * T) (T + len f n T) (T + 2 * len f n T) τ) ∧
      ∃ τ, Rigid.LocalCut f n w T (2 * T) (2 * T - 3 * len f n T + len f n T)
        (2 * T - 3 * len f n T + 2 * len f n T) τ) {Y₁ Y₂ Y₃ : Batch → ℝ} (h1 : ∀ w, 0 ≤ Y₁ w)
    (h2 : ∀ w, 0 ≤ Y₂ w) (h3 : ∀ w, 0 ≤ Y₃ w) (hX : Function.Injective w.2) (hX0 : ∀ i, w.2 i ≠ 0)
    (k1 : ∀ I : Set ℝ, Icc T (T + 3 * len f n T) ⊆ I → ∀ p e s, Opt (mass f n) I w.2 p e s →
      (inside (Icc T (T + 3 * len f n T)) s : ℝ) ≤ Y₁ w)
    (k2 : ∀ I : Set ℝ, Icc (2 * T - 3 * len f n T) (2 * T - 3 * len f n T + 3 * len f n T) ⊆ I →
      ∀ p e s, Opt (mass f n) I w.2 p e s →
        (inside (Icc (2 * T - 3 * len f n T) (2 * T - 3 * len f n T + 3 * len f n T)) s : ℝ) ≤ Y₂ w)
    (k3 : ∀ I : Set ℝ, Icc T (2 * T) ⊆ I → ∀ p e s, Opt (mass f n) I w.2 p e s →
      (inside (Icc T (2 * T)) s : ℝ) ≤ Y₃ w) :
    Site (mass f n) I w.2 T (2 * T) (w ∈ E ∩ {w | Blocks f n (off I) (3 / 4) T w})
      (Y₁ w + Y₂ w + (E ∩ {w | Blocks f n (off I) (3 / 4) T w})ᶜ.indicator Y₃ w) := by
  obtain ⟨H, -, -, -, h0, h6, -⟩ := numbers hs hn hT hT2 hK
  have hsub := Icc_off hs hT hT2
  have hsubI : Icc T (2 * T) ⊆ I := hsub.trans inter_subset_left
  have hoff : (off I).OrdConnected := hs.interval.inter ordConnected_Ioi
  have n3 : 0 ≤ (E ∩ {w | Blocks f n (off I) (3 / 4) T w})ᶜ.indicator Y₃ w :=
    indicator_nonneg (fun _ _ => h3 _) w
  refine site hcut hf hn hX hX0 hI hs.nonneg hs.interval (anti hs) hsubI
    (shell_zone hs hT hT2).cont h0 (fun x hx hx' => stretch hs hT hT2 hoff Subset.rfl hsub hx
      (by linarith) hx') (by linarith) (fun hg => ⟨hg.2.1, hg.2.2, hE w hg.1⟩)
    (fun p e s ho => ⟨?_, ?_⟩) fun hg p e s ho => ?_
  · have := k1 I ((Icc_subset_Icc_right (by linarith)).trans hsubI) p e s ho
    linarith [h2 w]
  · have := k2 I ((Icc_subset_Icc (by linarith) (by linarith)).trans hsubI) p e s ho
    linarith [h1 w]
  · rw [indicator_of_mem (show w ∈ (E ∩ {w | Blocks f n (off I) (3 / 4) T w})ᶜ from hg)]
    linarith [k3 I hsubI p e s ho, h1 w, h2 w]

theorem sqrt_cube {x : ℝ} (hx : 0 ≤ x) : √x ^ 3 = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- The number of observations in an interval with a bounded mass. -/
theorem count_cubed (M₀ : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : ℝ → ℝ) (n : ℕ) (a b : ℝ), Density f → a ≤ b →
    mass f n b - mass f n a ≤ M₀ →
      Cubed (poissonSample (law f) n) (fun w => (countIn (Icc a b) w : ℝ)) B := by
  obtain ⟨A, hA, h⟩ := Envelope.count_moments (abs_nonneg M₀)
  refine ⟨|M₀| * A 2, mul_nonneg (abs_nonneg _) (hA 2), fun f n a b hf hab hm => ?_⟩
  have := hf.prob
  have k := h (law f) (Icc a b) n |M₀| measurableSet_Icc
    (by rw [mass_real hf n hab]; exact hm.trans (le_abs_self _)) le_rfl
  exact ⟨k.meas, k.nonneg, k.int 3, by simpa using k.le 3⟩

theorem win_memLp (hf : Density f) (hn : 0 < n) (hcd : c < d) (hc : ContinuousOn f (Icc c d))
    {win} (hw : IsWin win) : MemLp (win f n c d) 2 (poissonSample (law f) n) := by
  have := hf.prob
  obtain ⟨F, hF, h⟩ := Zone.exists_ext hcd hc
  rw [win_congr hw (.of_forall fun x hx => h x (Ioo_subset_Icc_self hx)) n]
  exact (hw.four hF hn hcd).mono_exponent (by norm_num)

/-- **Dense cells.** -/
theorem denseCell_of (hcut : CutInsert) (hwin : PartsWin) (hE : PoissonEnvelope) : DenseCell := by
  obtain ⟨A₀, K₁, hA₀, hK₁, H₁⟩ := exists_event
  obtain ⟨C₁, hC₁, H₂⟩ := near_bound hE
  obtain ⟨C₂, κ, hC₂, hκ, H₃⟩ := blocks_far
  obtain ⟨C₃, K₂, hC₃, H₄⟩ := Zone.zoneVariance
  set K₃ := max K₁ K₂ with hK₃
  have hK₃1 : 256 ≤ K₃ := hK₁.trans (le_max_left _ _)
  refine ⟨50 * K₃ ^ 3, ?_, fun M₀ => ?_⟩
  · have : 1 ≤ K₃ ^ 3 := one_le_pow₀ (by linarith)
    linarith
  obtain ⟨B, hB, H₅⟩ := count_cubed M₀
  set a₁ := 729 * C₁ + 1 with ha₁
  set a₃ := C₁ + A₀ with ha₃
  set C₄ := 4 * (4 * (4 * (4 * (a₁ + a₁) + a₃) + 4 * (B + B)) + 8) with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  refine ⟨C₄ + (2 * C₃ + 32 * (1 + C₄)) + C₂, κ, 1 / 2, by positivity, hκ, by norm_num,
    fun f I n c d hf hs hI hn hc hd hc0 ⟨T, hcT, hTd, ⟨x, hx, hLx⟩, m1, m2⟩ => ?_⟩
  have := hf.prob
  have hT0 : 0 < T := hc0.trans_le hcT
  have hTT : T < 2 * T := by linarith
  have hcd : c < d := by linarith
  have hcI := Icc_sub hs hc hd
  have hT : T ∈ off I := ⟨hcI ⟨hcT, by linarith⟩, hT0⟩
  have hT2 : 2 * T ∈ I := hcI ⟨by linarith, hTd⟩
  have hsub := Icc_off hs hT hT2
  -- the number of units
  have hlam := lam_eq hs hn hT hT2
  change lam f n T = 25 * size f n T ^ 3 at hlam
  have hZ := shell_zone hs hT hT2
  have hK0 : 0 ≤ size f n T :=
    div_nonneg (by linarith) (Zone.unit_pos hn hZ.pos hZ.slope_pos).le
  have hK : K₃ ≤ size f n T := by
    have h1 := hLx.trans (lam_top hs hT (hsub hx) hx.1 hx.2)
    refine (pow_le_pow_iff_left₀ (by linarith) hK0 three_ne_zero).1 ?_
    linarith
  have hK256 := hK₃1.trans hK
  have hK1 : 1 ≤ size f n T := by linarith
  -- the mass of the cell
  set m := mass f n d - mass f n c with hm
  have hm0 := mass_mono hf n
  have hmT := hm0 hcT
  have hmd := hm0 hTd
  have hKm : size f n T ^ 3 ≤ m := by
    have h1 := (shell_mass (n := n) hf hs hT hT2).1
    have : 0 ≤ size f n T ^ 3 := by positivity
    linarith
  have hm1 : 0 ≤ m := (by positivity : 0 ≤ size f n T ^ 3).trans hKm
  set R := √(1 + m) with hR
  have hR2 : R ^ 2 = 1 + m := Real.sq_sqrt (by linarith)
  have hR1 : 1 ≤ R := Real.one_le_sqrt.2 (by linarith)
  have hR0 : 0 < R := by linarith
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR1
  have hKR : size f n T ^ 3 ≤ R ^ 2 := by linarith
  set P := poissonSample (law f) n with hP
  -- the events
  obtain ⟨E, e1, e2, e3⟩ := H₁ f I n T hf hs hn hT hT2 ((le_max_left _ _).trans hK)
  have hoff : (off I).OrdConnected := hs.interval.inter ordConnected_Ioi
  have hoffI : off I ⊆ I := inter_subset_left
  set S : Set Batch := E ∩ {w | Blocks f n (off I) (3 / 4) T w} with hS
  have mS : MeasurableSet[countField I] S := by
    have h1 := countField_mono (Ico_subset_Icc_self.trans (hsub.trans hoffI)) _ e1
    have h2 := countField_mono hoffI _
      (blocks_measurable (θ := 3 / 4) hf hs hn hT hT2 hK256 hoff Subset.rfl hsub)
    let _ : MeasurableSpace Batch := countField I
    exact h1.inter h2
  have mS' := countField_le _ _ mS
  obtain ⟨b1, -⟩ := e3 (off I) (3 / 4) hoff Subset.rfl hsub (by norm_num) (by norm_num)
  -- the envelopes
  obtain ⟨H, N, -, hlen, h0, h6, -⟩ := numbers hs hn hT hT2 hK256
  have hH := N.two
  have hHK : H ^ 2 ≤ size f n T := by
    rw [N.pow]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have near (a b : ℝ) (ha : T ≤ a) (hb : b ≤ 2 * T) (hab : b - a = 3 * len f n T) :
      ∃ Y : Batch → ℝ, Measurable[countField I] Y ∧ (∀ w, 0 ≤ Y w) ∧ Cubed P Y (a₁ * R ^ 3) ∧
        ∀ᵐ w ∂P, ∀ I : Set ℝ, Icc a b ⊆ I → ∀ p e s,
          Opt (mass f n) I w.2 p e s → (inside (Icc a b) s : ℝ) ≤ Y w := by
    obtain ⟨Y, y1, y2, y3, y4, y5⟩ := H₂ f I n T a b (3 * H) _ hf hs hn hT hT2 ha hb rfl hK1
      (by linarith) (by rw [hab, hlen]; ring)
    have y6 := y1.mono (countField_mono ((Icc_subset_Icc ha hb).trans (hsub.trans hoffI))) le_rfl
    refine ⟨Y, y6, y2, ?_, y5⟩
    have := Cubed.of_six (S := univ) (G := 1) (D := R ^ 3) (A := 729 * C₁) (B := 1)
      (y6.mono (countField_le _) le_rfl) y2 y3 .univ one_pos (by positivity) (y4.trans ?_) (by simp)
    · rwa [indicator_univ] at this
    · change C₁ * ((3 * H) ^ 2 * size f n T ^ 2) ^ 3 ≤ _
      have h1 : (3 * H) ^ 2 * size f n T ^ 2 ≤ 9 * R ^ 2 := by
        calc _ = 9 * (H ^ 2 * size f n T ^ 2) := by ring
          _ ≤ 9 * (size f n T * size f n T ^ 2) := by gcongr
          _ = 9 * size f n T ^ 3 := by ring
          _ ≤ _ := by gcongr
      calc _ ≤ C₁ * (9 * R ^ 2) ^ 3 := by gcongr
        _ = _ := by ring
  obtain ⟨Y₁, p1, p2, p3, p4⟩ := near T (T + 3 * len f n T) le_rfl (by linarith) (by ring)
  obtain ⟨Y₂, q1, q2, q3, q4⟩ := near (2 * T - 3 * len f n T)
    (2 * T - 3 * len f n T + 3 * len f n T) (by linarith) (by linarith) (by ring)
  obtain ⟨Y₃, r1, r2, r3, r4, r5⟩ := H₂ f I n T T (2 * T) (size f n T) _ hf hs hn hT hT2 le_rfl
    le_rfl rfl hK1 hK1 (by
      have := (Zone.unit_pos hn hZ.pos hZ.slope_pos).ne'
      unfold size; rw [units, div_mul_cancel₀ _ this])
  have r6 := r1.mono (countField_mono (hsub.trans hoffI)) le_rfl
  have r7 : Cubed P (Sᶜ.indicator Y₃) (a₃ * R ^ 3) := by
    refine Cubed.of_six (G := size f n T ^ 3) (r6.mono (countField_le _) le_rfl) r2 r3 mS'.compl
      (by positivity) (by positivity) (r4.trans ?_) b1
    change C₁ * (size f n T ^ 2 * size f n T ^ 2) ^ 3 ≤ _
    calc _ = C₁ * size f n T ^ 3 * (size f n T ^ 3) ^ 3 := by ring
      _ ≤ C₁ * size f n T ^ 3 * (R ^ 2) ^ 3 := by gcongr
      _ = _ := by ring
  have n1 := H₅ f n c T hf hcT m1
  have n2 := H₅ f n (2 * T) d hf hTd m2
  -- the bound
  let M : Batch → ℝ := fun w => Y₁ w + Y₂ w + Sᶜ.indicator Y₃ w +
    ((countIn (Icc c T) w : ℝ) + countIn (Icc (2 * T) d) w) + 2
  have hM : Cubed P M (C₄ * R ^ 3) := by
    refine ((((p3.add q3).add r7).add (n1.add n2)).add (Cubed.const zero_le_two)).mono ?_
    have h1 : 4 * (B + B) ≤ 4 * (B + B) * R ^ 3 := le_mul_of_one_le_right (by positivity) hR3
    rw [hC₄]
    linarith
  have mM : Measurable[countField I] M := by
    have h1 := countIn_field (A := I) measurableSet_Icc
      ((Icc_subset_Icc_right (by linarith)).trans hcI : Icc c T ⊆ I)
    have h2 := countIn_field (A := I) measurableSet_Icc
      ((Icc_subset_Icc_left (by linarith)).trans hcI : Icc (2 * T) d ⊆ I)
    let _ : MeasurableSpace Batch := countField I
    have h3 : Measurable fun k : ℕ => (k : ℝ) := measurable_of_countable _
    exact (((p1.add q1).add (r6.indicator mS.compl)).add ((h3.comp h1).add (h3.comp h2))).add_const 2
  have hinj : ∀ᵐ w ∂P, Function.Injective w.2 := by
    have := Rest.law_noAtoms f
    exact OracleCount.poissonSample_injective _
  have hne : ∀ᵐ w ∂P, ∀ i, w.2 i ≠ 0 := by
    have := Rest.law_noAtoms f
    exact OracleCount.CLT.no_point (law f) n 0
  have hN (w : Batch) (p e s) (ho : Opt (mass f n) I w.2 p e s) :
      (inside (Icc c T) s : ℝ) + inside (Icc (2 * T) d) s ≤
        (countIn (Icc c T) w : ℝ) + countIn (Icc (2 * T) d) w := by
    have h1 := inside_le_count (c := c) (d := T) ho.1
    have h2 := inside_le_count (c := 2 * T) (d := d) ho.1
    exact_mod_cast add_le_add h1 h2
  have hsite : ∀ᵐ w ∂P, Function.Injective w.2 ∧ Site (mass f n) I w.2 T (2 * T) (w ∈ S)
      (Y₁ w + Y₂ w + Sᶜ.indicator Y₃ w) := by
    filter_upwards [hinj, hne, p4, q4, r5] with w hX hX0 k1 k2 k3
    exact ⟨hX, shell_site hcut hf hs hI hn hT hT2 hK256 e2 p2 q2 r2 hX hX0 k1 k2 k3⟩
  have i0 (w) : 0 ≤ Y₁ w + Y₂ w + Sᶜ.indicator Y₃ w :=
    add_nonneg (add_nonneg (p2 w) (q2 w)) (indicator_nonneg (fun _ _ => r2 _) w)
  have hrm : 0 ≤ 1 + m := by linarith
  refine ⟨S, M, ⟨mM, hM.nonneg, hM.memLp, ?_, fun win hw => ?_, ?_⟩, mS, fun l hl r hr hlc hdr => ?_⟩
  · -- the third moment
    refine hM.le.trans ?_
    rw [hR, sqrt_cube hrm]
    gcongr
    have : 0 ≤ 2 * C₃ + 32 * (1 + C₄) + C₂ := by positivity
    linarith
  · -- the variance
    obtain ⟨-, v1, v2⟩ := H₄ f (f T) (f T / (5 * T)) T (2 * T) n hf hn hZ
      ((le_max_right _ _).trans hK) win hw
    obtain ⟨s1, s2⟩ := hM.sq hR0
    have v3 := var_near (win_memLp hf hn hcd (hs.continuousOn hcI hc0) hw) v1 (s1.const_mul 16)
      (hsite.mono fun w h => by
        obtain ⟨hX, h1⟩ := h
        have h2 := win_close hwin hf hs hn hc hd hc0 hcT hTd hX h1 (i0 w)
          (by positivity) (hN w) hw
        have h3 : |win f n c d w - win f n T (2 * T) w| ≤ 4 * M w := h2
        have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rw [sq_abs] at h4
        linarith)
    rw [integral_const_mul] at v3
    have v4 : Var[win f n T (2 * T); P] ≤ C₃ * (1 + m) := by
      refine v2.trans ?_
      rw [mul_assoc, mul_comm _ (n : ℝ), mass_real hf n hTT.le]
      gcongr
      linarith
    rw [hR2] at s2
    refine v3.trans ?_
    have : 0 ≤ (C₄ + C₂) * (1 + m) := by positivity
    nlinarith
  · -- the site
    filter_upwards [hsite] with w h1
    exact site_grow h1.2 hTT.le hcT hTd (by positivity) (hN w)
  · -- the data near the cell
    have hJI : Icc l r ∩ off I ⊆ off I := inter_subset_right
    have hl0 := hs.nonneg l hl
    have hsubJ : Icc T (2 * T) ⊆ Icc l r ∩ off I :=
      subset_inter (Icc_subset_Icc (by linarith) (by linarith)) hsub
    have hJ : (Icc l r ∩ off I).OrdConnected := ordConnected_Icc.inter hoff
    have h1 := countField_mono (Ico_subset_Icc_self.trans (hsubJ.trans inter_subset_left)) _ e1
    have h2 := countField_mono inter_subset_left _
      (blocks_measurable (θ := 1 / 2) hf hs hn hT hT2 hK256 hJ hJI hsubJ)
    have h3 : MeasurableSet[countField (Icc l r)]
        (E ∩ {w | Blocks f n (Icc l r ∩ off I) (1 / 2) T w}) := by
      let _ : MeasurableSpace Batch := countField (Icc l r)
      exact h1.inter h2
    refine ⟨_, h3, ?_, ?_⟩
    · have h4 := (e3 _ (1 / 2) hJ hJI hsubJ le_rfl (by norm_num)).2
      rw [probReal_compl_eq_one_sub (countField_le _ _ h3)] at h4
      linarith
    · refine (measureReal_mono (fun w hw => ?_) (measure_ne_top _ _)).trans
        ((H₃ f I n T c d l r hf hs hn hT hT2 hK256 hc hd hcT hTd hl hr hlc hdr).trans ?_)
      · exact ⟨hw.1.2, fun h => hw.2 ⟨hw.1.1, h⟩⟩
      · gcongr
        have : 0 ≤ C₄ + (2 * C₃ + 32 * (1 + C₄)) := by positivity
        linarith

end TameBins.Edge.Dense

/-- **Dense cells**, without open inputs. -/
theorem TameBins.Edge.denseCell : TameBins.Edge.DenseCell :=
  TameBins.Edge.Dense.denseCell_of TameBins.Edge.cutInsert TameBins.Edge.partsWin
    TameBins.Edge.poissonEnvelope
