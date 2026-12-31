module

public import JumpRisk.Tree.Split

/-! # The estimate on a unit interval for an unknown height

The candidates are the estimates `q` for the heights 0 and 2^i/2^s, where 1 ≤ i ≤ 2s+1. A third sample
selects one of them. `piece_risk`: a density with values in [0,M] has a risk of at most a constant
times e + (L+s)M/m, where e is the error of any lines on any tree with L pieces.

The sample may have observations outside of the unit interval. If the first sample has none in the
interval, then all candidates are zero. So the large heights cost little if the interval has little
mass. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {M : ℝ} {P : Measure ℝ} {f : ℝ → ℝ} {s m : ℕ}

/-- An estimate for a known height B, from two samples of size m. -/
abbrev Fitter := ℝ → ∀ m : ℕ, (Fin m → ℝ) × (Fin m → ℝ) → ℝ → ℝ

/-- What the proof needs: values in [0,B], zero if the first sample misses the interval, and a risk
bound against every tree. -/
structure Fitter.Good (q : Fitter) : Prop where
  meas : ∀ B m, Measurable (Function.uncurry (q B m))
  cand : ∀ {B : ℝ} {m : ℕ}, 0 ≤ B → ∀ p, Cand B (q B m p)
  dead : ∀ {B : ℝ} {m : ℕ}, 0 ≤ B → ∀ {p : (Fin m → ℝ) × (Fin m → ℝ)},
    (∀ i, p.1 i ∉ Ioc (0:ℝ) 1) → q B m p = 0
  risk : ∀ {M B : ℝ} {P : Measure ℝ} {f : ℝ → ℝ} {m : ℕ}, Box M P f → 0 < B → M ≤ B → 0 < m →
    ∀ {T : Tree}, T ∈ Tree.upTo m → ∀ {e : ℝ}, JumpRisk.Good f T 0 1 e →
      ∫ p, sqDist (q B m p) f ∂(Measure.pi fun _ => P).prod (Measure.pi fun _ => P) ≤
        3 * e + 86 * B / m * T.leaves

/-- The selected tree. -/
def oneTree : Fitter := fun B m => est B m m

theorem oneTree_good : oneTree.Good where
  meas B m := measurable_est B m m
  cand h p := est_cand h p
  dead := fun {_ _} h {_} hp => cand_dead hp h _
  risk := fun {_ _ _ _ _} h hB hM hm {_} hT {_} hg => est_risk h hB hM hm hT hg

variable {q : Fitter}

/-- The heights. -/
def height (s : ℕ) (i : Fin (2 * s + 2)) : ℝ := if i.val = 0 then 0 else 2 ^ i.val / 2 ^ s

theorem height_nonneg (i : Fin (2 * s + 2)) : 0 ≤ height s i := by
  unfold height; split_ifs <;> positivity

theorem height_le (i : Fin (2 * s + 2)) : height s i ≤ 2 * 2 ^ s := by
  unfold height
  split_ifs
  · positivity
  · rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ one_le_two (by omega)

/-- Three independent samples of size m. -/
abbrev Three (m : ℕ) := ((Fin m → ℝ) × (Fin m → ℝ)) × (Fin m → ℝ)

/-- The law of three samples. -/
abbrev threeLaw (P : Measure ℝ) (m : ℕ) : Measure (Three m) :=
  ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P)).prod (Measure.pi fun _ => P)

theorem exists_choose (hq : q.Good) (s m : ℕ) : ∃ t : Three m → Fin (2 * s + 2),
    (∀ j, MeasurableSet {p | t p = j}) ∧ ∀ p j,
      score (q (height s (t p)) m p.1) (price (height s (t p)) m s) p.2 ≤
        score (q (height s j) m p.1) (price (height s j) m s) p.2 :=
  exists_argmin (S := fun j (p : Three m) =>
    score (q (height s j) m p.1) (price (height s j) m s) p.2) fun _ =>
    measurable_score (measurable_part (hq.meas _ m) measurable_fst) measurable_snd _

/-- The selected height. -/
def choice (hq : q.Good) (s m : ℕ) : Three m → Fin (2 * s + 2) := (exists_choose hq s m).choose

/-- **The estimate** on a unit interval. -/
def piece (hq : q.Good) (s m : ℕ) (p : Three m) : ℝ → ℝ := q (height s (choice hq s m p)) m p.1

theorem measurable_piece (hq : q.Good) (s m : ℕ) : Measurable (Function.uncurry (piece hq s m)) := by
  have hp : Measurable (choice hq s m) := measurable_to_countable' (exists_choose hq s m).choose_spec.1
  have hF : Measurable fun r : Fin (2 * s + 2) × Three m × ℝ =>
      q (height s r.1) m r.2.1.1 r.2.2 := measurable_from_prod_countable_right fun j =>
    measurable_part (hq.meas (height s j) m) (φ := Prod.fst) measurable_fst
  have h2 : ∀ F : Fin (2 * s + 2) × Three m × ℝ → ℝ, Measurable F →
      Measurable fun r : Three m × ℝ => F (choice hq s m r.1, r) := fun F h => by fun_prop
  exact h2 _ hF

theorem piece_cand (hq : q.Good) (p : Three m) : Cand (2 * 2 ^ s) (piece hq s m p) :=
  have h := hq.cand (m := m) (height_nonneg (choice hq s m p)) p.1
  ⟨h.meas, h.nonneg, fun x => (h.le x).trans (height_le _), h.out⟩

/-- A good height exists. -/
theorem exists_height (hq : q.Good) (h : Box M P f) (hM : 0 < M) (hs : M ≤ 2 ^ s) (hm : 0 < m)
    (hms : (m:ℝ) ≤ 2 ^ s) {T : Tree} (hT : T ∈ Tree.upTo m) {e : ℝ} (hg : Good f T 0 1 e) :
    ∃ i : Fin (2 * s + 2), height s i ≤ 2 * M ∧
      ∫ p, sqDist (q (height s i) m p) f ∂(Measure.pi fun _ => P).prod (Measure.pi fun _ => P)
        ≤ 3 * e + 172 * (M / m * T.leaves) := by
  have := h.prob
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h2 : (0:ℝ) < 2 ^ s := by positivity
  have hL : (1:ℝ) ≤ T.leaves := by exact_mod_cast T.leaves_pos
  have ha : M / m ≤ M / m * T.leaves := le_mul_of_one_le_right (by positivity) hL
  rcases lt_or_ge (M * 2 ^ s) 1 with h1 | h1
  · have h0 : height s 0 = 0 := by simp [height]
    refine ⟨0, h0 ▸ by positivity, ?_⟩
    have h3 : M ^ 2 ≤ M / m := by
      rw [le_div_iff₀ hm', sq, mul_assoc]
      exact mul_le_of_le_one_right hM.le ((mul_le_mul_of_nonneg_left hms hM.le).trans h1.le)
    refine (integral_mono_of_nonneg (g := fun _ => M ^ 2) (ae_of_all _ fun _ => sqDist_nonneg _ _)
      (integrable_const _) (ae_of_all _ fun p => ?_)).trans ?_
    · have := sqDist_le (hq.cand (m := m) (height_nonneg (s := s) 0) p) h.cand
      rwa [h0, zero_add] at this
    · simp only [integral_const, probReal_univ, one_smul]
      have : 0 < M / m := by positivity
      linarith [hg.nonneg zero_le_one]
  · obtain ⟨k, k1, k2⟩ := exists_nat_pow_near h1 one_lt_two
    have hk : k ≤ 2 * s := by
      refine (pow_le_pow_iff_right₀ one_lt_two).mp (k1.trans ?_)
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right hs h2.le
    have e1 : height s ⟨k+1, by omega⟩ = 2 ^ (k+1) / 2 ^ s := by simp [height]
    have b1 : M ≤ 2 ^ (k+1) / 2 ^ s := (le_div_iff₀ h2).mpr k2.le
    have b2 : (2:ℝ) ^ (k+1) / 2 ^ s ≤ 2 * M := by
      rw [div_le_iff₀ h2, pow_succ']; linarith
    refine ⟨⟨k+1, by omega⟩, e1 ▸ b2, ?_⟩
    rw [e1]
    refine (hq.risk h (hM.trans_le b1) b1 hm hT hg).trans (add_le_add_right ?_ _)
    have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right b2 hm'.le)
      (zero_le_one.trans hL)
    have r1 : ∀ B : ℝ, 86 * B / m * T.leaves = 86 * (B / m * T.leaves) := fun B => by ring
    rw [r1]
    have r2 : 2 * M / m * T.leaves = 2 * (M / m * T.leaves) := by ring
    linarith

/-- One height in the sum of `select_risk`, if the first sample has an observation. -/
theorem price_term (hM : 0 < M) (hm : 0 < m) (hms : (m:ℝ) ≤ 2 ^ s) {B v : ℝ} (hB : B ≤ 2 * 2 ^ s)
    (hB0 : 0 ≤ B) (hv : 1 / m ≤ v) :
    32 * max B (2 * M) / m * Real.exp (-((m:ℝ) / (16 * max B (2 * M)) * price B m s)) ≤
      64 / m * (M + v) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  rcases le_total B (2 * M) with h | h
  · rw [max_eq_right h]
    have h1 : Real.exp (-((m:ℝ) / (16 * (2 * M)) * price B m s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold price; positivity))
    refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
    rw [show 32 * (2 * M) / m = 64 / m * M by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [max_eq_left h, exp_price (by linarith) hm]
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le exp_two_le s
    have h2 : (2:ℝ) ^ s * (1/4) ^ s = 1 / 2 ^ s := by
      rw [eq_div_iff (by positivity), mul_right_comm, ← mul_pow, ← mul_pow]; norm_num
    calc 32 * B / m * Real.exp (-2) ^ s ≤ 32 * (2 * 2 ^ s) / m * (1/4) ^ s := by gcongr
      _ = 64 / m * (1 / 2 ^ s) := by rw [← h2]; ring
      _ ≤ 64 / m * (1 / m) := by gcongr
      _ ≤ _ := by gcongr; linarith

/-- **The risk of the estimate** on a unit interval. -/
theorem piece_risk (hq : q.Good) (h : Box M P f) (hM : 0 < M) (hs : M ≤ 2 ^ s) (hm : 0 < m)
    (hms : (m:ℝ) ≤ 2 ^ s) {T : Tree} (hT : T ∈ Tree.upTo m) {e : ℝ} (hg : Good f T 0 1 e) :
    ∫ p, sqDist (piece hq s m p) f ∂threeLaw P m ≤ 800 * (e + M / m * (T.leaves + s)) := by
  have := h.prob
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨i, hi, hR⟩ := exists_height hq h hM hs hm hms hT hg
  let N : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun p => emp p.1 (u0 0 1)
  have hN : ∀ p, 0 ≤ N p := fun p => div_nonneg (Finset.sum_nonneg fun _ _ =>
    indicator_nonneg (fun _ _ => zero_le_one) _) (Nat.cast_nonneg _)
  have hS : ∀ p, ∫ W, sqDist (piece hq s m (p, W)) f ∂(Measure.pi fun _ => P) ≤
      3 * sqDist (q (height s i) m p) f + 2 * price (2 * M) m s +
        (2 * s + 2) * (64 / m * (M + N p)) := fun p => by
    by_cases hp : ∀ i, p.1 i ∉ Ioc (0:ℝ) 1
    · simp only [piece, hq.dead (height_nonneg _) hp, integral_const, probReal_univ, one_smul]
      have h1 : 0 ≤ price (2 * M) m s := by unfold price; positivity
      have h2 : 0 ≤ (2 * (s:ℝ) + 2) * (64 / m * (M + N p)) := by have := hN p; positivity
      linarith [sqDist_nonneg 0 f]
    · push Not at hp
      obtain ⟨k, hk⟩ := hp
      have hv : 1 / (m:ℝ) ≤ N p := by
        have h1 := Finset.single_le_sum (f := fun j => u0 0 1 (p.1 j))
          (fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ k)
        have h2 : u0 0 1 (p.1 k) = 1 := indicator_of_mem (by simpa using hk) _
        rw [← h2]
        simpa [N, emp] using div_le_div_of_nonneg_right h1 hm'.le
      have h1 := select_risk (κ := Fin m) h (S := Finset.univ)
        (g := fun j => q (height s j) m p) (B := height s)
        (D := fun j => max (height s j) (2 * M)) (c := fun j => price (height s j) m s)
        (fun j => hq.cand (height_nonneg j) p) (i := i)
        (fun j => ⟨lt_max_of_lt_right (by positivity), le_max_of_le_right (by linarith),
          le_max_left _ _, hi.trans (le_max_right _ _)⟩) (s := fun W => choice hq s m (p, W))
        fun W => ⟨Finset.mem_univ _, (exists_choose hq s m).choose_spec.2 (p, W) i⟩
      simp only [Fintype.card_fin] at h1
      refine h1.trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left ?_ two_pos.le) _)
        ((Finset.sum_le_sum fun j _ =>
          price_term hM hm hms (height_le j) (height_nonneg j) hv).trans_eq ?_))
      · unfold price; gcongr
      · simp
  rw [integral_prod _ (loss_integrable (measurable_piece hq s m) (piece_cand hq) h.cand)]
  have hu : ∫ x, u0 0 1 x ∂P ≤ M := by
    have h1 := h.law_indicator le_rfl zero_le_one (zero_add _).le fun _ => 1
    rw [show ∫ x, u0 0 1 x ∂P = _ from h1]
    refine (intervalIntegral.integral_mono_on (g := fun _ => M) (by norm_num)
      (h.intervalIntegrable continuous_const _ _) intervalIntegrable_const
      fun x _ => by simpa using h.le x).trans_eq (by simp)
  have i1 : Integrable (fun p => sqDist (q (height s i) m p) f)
      ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P)) :=
    loss_integrable (hq.meas _ m) (fun p => hq.cand (height_nonneg i) p) h.cand
  have i2 : Integrable N ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P)) :=
    integrable_bdd (measurable_emp (φ := fun _ => u0 0 1) measurable_fst
      (u0_meas.comp measurable_snd)) fun p => abs_emp_le zero_le_one u0_bdd p.1
  have e2 : ∫ p, N p ∂(Measure.pi fun _ => P).prod (Measure.pi fun _ => P) = ∫ x, u0 0 1 x ∂P := by
    have e3 := integral_fun_fst (μ := Measure.pi fun _ : Fin m => P)
      (ν := Measure.pi fun _ : Fin m => P) fun Y => emp Y (u0 0 1)
    rw [probReal_univ, one_smul, emp_mean u0_meas u0_bdd] at e3
    exact e3
  have i3 := (i1.const_mul 3).add (integrable_const (2 * price (2 * M) m s))
  have i4 := (((integrable_const M).add i2).const_mul (64 / m)).const_mul (2 * (s:ℝ) + 2)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => sqDist_nonneg _ _)
    (i3.add i4) (ae_of_all _ hS)).trans ?_
  have e3 := integral_add i3 i4
  have e4 := integral_add (i1.const_mul 3) (integrable_const (2 * price (2 * M) m s))
  have e5 := integral_add (integrable_const M) i2
  simp only [Pi.add_apply] at e3 e4 e5 ⊢
  rw [e3, e4, integral_const_mul (3:ℝ), integral_const_mul (2 * (s:ℝ) + 2),
    integral_const_mul (64 / (m:ℝ)), e5, e2]
  simp only [integral_const, probReal_univ, one_smul]
  have hL : (1:ℝ) ≤ T.leaves := by exact_mod_cast T.leaves_pos
  have ha := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ M / m)
  have h1 : (2 * (s:ℝ) + 2) * (64 / m * (M + ∫ x, u0 0 1 x ∂P)) ≤
      256 * (M / m * s) + 256 * (M / m) := by
    calc _ ≤ (2 * (s:ℝ) + 2) * (64 / m * (M + M)) := by gcongr
      _ = _ := by ring
  have h2 : 2 * price (2 * M) m s = 128 * (M / m * s) := by unfold price; ring
  have h3 : 0 ≤ M / m * s := by positivity
  have h4 : 0 < M / m := by positivity
  rw [h2, mul_add (M / (m:ℝ))]
  linarith [hg.nonneg zero_le_one]

end OracleCount.JumpRisk
