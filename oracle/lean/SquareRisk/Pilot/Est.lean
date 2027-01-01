module

public import SquareRisk.Pilot.Choose
public import SquareRisk.Pilot.Rate
public import JumpRisk.LineTree.Parts

/-! # The first estimate

`est m (Y,W)`: the lines with the thresholds 1, …, log₂ m + 1 from the sample Y, clipped to
[0, m^(1/3)], and the one of them with the best least squares score on the sample W. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
open JumpRisk GeneralPilot
variable {f u : ℝ → ℝ} {m : ℕ} {G : ℝ}

/-- Clipped to [0,G], and zero outside of (0,1]. -/
def cl (G : ℝ) (u : ℝ → ℝ) : ℝ → ℝ := (Ioc 0 1).indicator fun x => max 0 (min G (u x))

theorem cl_cand (hG : 0 ≤ G) (hu : Measurable u) : Cand G (cl G u) where
  meas := (measurable_const.max (measurable_const.min hu)).indicator measurableSet_Ioc
  nonneg := indicator_nonneg fun _ _ => le_max_left _ _
  le := indicator_le' (fun _ _ => max_le hG (min_le_left _ _)) fun _ _ => hG
  out _ hx := indicator_of_notMem hx _

/-- **Clipping** costs at most the top of f². -/
theorem cl_dist (h : QDens f) (hG : 0 ≤ G) (hu : Measurable u)
    (hi : IntervalIntegrable (fun x => (u x - f x) ^ 2) volume 0 1) :
    sqDist (cl G u) f ≤ sqDist u f + tl f G 0 1 := by
  have i2 := top_int h G le_rfl zero_le_one le_rfl
  unfold sqDist tl
  rw [zero_add, ← intervalIntegral.integral_add hi i2]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (dist_int h (cl_cand hG hu))
    (hi.add i2) fun x hx => ?_
  have h0 := h.nonneg x
  have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1, hx.2.le⟩
  rw [cl, indicator_of_mem hx']
  unfold top
  split_ifs with c
  · rcases le_total (u x) 0 with h1 | h1
    · rw [min_eq_right (h1.trans hG), max_eq_left h1]; nlinarith [sq_nonneg (u x - f x)]
    · rcases le_total (u x) G with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]; nlinarith
      · rw [min_eq_left h2, max_eq_right hG]; nlinarith [sq_nonneg (u x - f x)]
  · have c := not_lt.mp c
    rcases le_total (u x) 0 with h1 | h1
    · rw [min_eq_right (h1.trans hG), max_eq_left h1]; nlinarith
    · rcases le_total (u x) G with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]; linarith
      · rw [min_eq_left h2, max_eq_right hG]; nlinarith

/-- The two samples. -/
abbrev Two (m : ℕ) := (Fin m → ℝ) × (Fin m → ℝ)

/-- The height of the clipping. -/
def cap (m : ℕ) : ℝ := (m:ℝ) ^ (1/3:ℝ)

theorem cap_nonneg (m : ℕ) : 0 ≤ cap m := by unfold cap; positivity

/-- The candidates. -/
def menu (m : ℕ) (i : Fin (Nat.log 2 m + 1)) (Y : Fin m → ℝ) : ℝ → ℝ :=
  cl (cap m) (lines (i+1) Y)

theorem lines_meas_at (k : ℕ) (Y : Fin m → ℝ) : Measurable (lines k Y) := by
  have h := (lines_meas (m := m) k).comp (measurable_prodMk_left (x := Y))
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using h

theorem menu_cand (i : Fin (Nat.log 2 m + 1)) (Y : Fin m → ℝ) : Cand (cap m) (menu m i Y) :=
  cl_cand (cap_nonneg m) (lines_meas_at _ Y)

theorem menu_meas (i : Fin (Nat.log 2 m + 1)) : Measurable (Function.uncurry (menu m i)) := by
  have h := lines_meas (m := m) (i+1)
  have h1 : ∀ v : (Fin m → ℝ) × ℝ → ℝ, Measurable v → Measurable fun p =>
      (Ioc (0:ℝ) 1).indicator (fun _ => max 0 (min (cap m) (v p))) p.2 := fun v hv => by
    simp only [indicator_apply]
    exact Measurable.ite (measurable_snd measurableSet_Ioc) (by fun_prop) measurable_const
  exact h1 _ h

/-- The score of a candidate on the second sample. -/
def mark (m : ℕ) (i : Fin (Nat.log 2 m + 1)) (p : Two m) : ℝ := score (menu m i p.1) 0 p.2

theorem exists_choice (m : ℕ) : ∃ s : Two m → Fin (Nat.log 2 m + 1),
    (∀ j, MeasurableSet {p | s p = j}) ∧ ∀ p j, mark m (s p) p ≤ mark m j p :=
  exists_argmin fun i => measurable_score (G := fun p : Two m => menu m i p.1)
    (measurable_part (menu_meas i) measurable_fst) measurable_snd 0

/-- The chosen threshold. -/
def choice (m : ℕ) : Two m → Fin (Nat.log 2 m + 1) := (exists_choice m).choose

/-- **The first estimate** from two samples. -/
def est (m : ℕ) (p : Two m) : ℝ → ℝ := menu m (choice m p) p.1

theorem est_cand (p : Two m) : Cand (cap m) (est m p) := menu_cand _ _

theorem est_meas (m : ℕ) : Measurable (Function.uncurry (est m)) := by
  have hp : Measurable (choice m) := measurable_to_countable' (exists_choice m).choose_spec.1
  have hF : Measurable fun q : Fin (Nat.log 2 m + 1) × (Two m × ℝ) => menu m q.1 q.2.1.1 q.2.2 :=
    measurable_from_prod_countable_right fun i =>
      measurable_part (menu_meas i) (φ := fun p : Two m => p.1) measurable_fst
  have h2 : ∀ F : Fin (Nat.log 2 m + 1) × (Two m × ℝ) → ℝ, Measurable F →
      Measurable fun q : Two m × ℝ => F (choice m q.1, q) := fun F h => by fun_prop
  exact h2 _ hF

/-- The loss is integrable. -/
theorem est_loss_int (h : QDens f) (μ : Measure (Two m)) [IsFiniteMeasure μ] :
    Integrable (fun p => sqDist (est m p) f) μ := by
  have hz : Cand (cap m) fun _ : ℝ => 0 :=
    ⟨measurable_const, fun _ => le_rfl, fun _ => cap_nonneg m, fun _ _ => rfl⟩
  refine integrable_bdd (B := 2 * cap m ^ 2 + 2 * ∫ x in (0:ℝ)..1, f x ^ 2) ?_ fun p => ?_
  · have hf := h.meas
    have h1 : Measurable fun q : Two m × ℝ => (Function.uncurry (est m) q - f q.2) ^ 2 := by
      have := est_meas m
      fun_prop
    simp only [sqDist_eq]
    exact measurable_int (G := fun p x => (est m p x - f x) ^ 2) _ h1
  · rw [abs_of_nonneg (sqDist_nonneg _ _)]
    have hc := est_cand p
    have h2 := (h.nice 0 1 le_rfl zero_le_one le_rfl).2
    have e : 2 * cap m ^ 2 + 2 * ∫ x in (0:ℝ)..1, f x ^ 2 =
        ∫ x in (0:ℝ)..1, (2 * cap m ^ 2 + 2 * f x ^ 2) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (h2.const_mul 2),
        intervalIntegral.integral_const_mul]
      simp
    rw [e, sqDist]
    refine intervalIntegral.integral_mono_on zero_le_one (dist_int h hc)
      (intervalIntegrable_const.add (h2.const_mul 2)) fun x _ => ?_
    have h3 := pow_le_pow_left₀ (hc.nonneg x) (hc.le x) 2
    nlinarith [sq_nonneg (est m p x + f x)]

/-- **The risk of the estimate** against one of the candidates. -/
theorem est_risk (h : QDens f) (hm : 0 < m) {k : ℕ} (hk : 20000 ≤ k) (hkm : k ≤ Nat.log 2 m + 1)
    {t μ : ℝ} (ht : 0 < t) (hμ0 : 0 < μ) (hμ : ∫ x in (0:ℝ)..1, over f t x ≤ μ) :
    ∫ p, sqDist (est m p) f
        ∂(Measure.pi fun _ : Fin m => densLaw f).prod (Measure.pi fun _ : Fin m => densLaw f) ≤
      3 * (∫ Y : Fin m → ℝ, sqDist (lines k Y) f ∂(Measure.pi fun _ => densLaw f)) +
        3 * tl f (cap m) 0 1 +
        (8 * t * (Nat.log 2 m + 1 : ℕ) / m + cap m ^ 2 * μ / (2 * t)) := by
  have := h.law
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hG : 0 < cap m := by unfold cap; positivity
  let i : Fin (Nat.log 2 m + 1) := ⟨k - 1, by omega⟩
  have hi : (i:ℕ) + 1 = k := by simp only [i]; omega
  have hm2 : ∀ Y : Fin m → ℝ, menu m i Y = cl (cap m) (lines k Y) := fun Y => by rw [menu, hi]
  set R := 8 * t * (Nat.log 2 m + 1 : ℕ) / m + cap m ^ 2 * μ / (2 * t)
  rw [integral_prod _ (est_loss_int h _)]
  obtain ⟨i1, -⟩ := lines_risk h hm hk
  have h1 : ∀ Y : Fin m → ℝ, ∫ W, sqDist (est m (Y, W)) f ∂(Measure.pi fun _ => densLaw f) ≤
      3 * sqDist (lines k Y) f + (3 * tl f (cap m) 0 1 + R) := fun Y => by
    have h2 := choose_risk (ι := Fin (Nat.log 2 m + 1)) (g := fun j => menu m j Y) h hm hG ht hμ0 hμ
      (fun j => menu_cand j Y) i (s := fun W => choice m (Y, W))
      fun W => (exists_choice m).choose_spec.2 (Y, W) i
    rw [Fintype.card_fin, hm2] at h2
    have h3 := cl_dist h hG.le (lines_meas_at k Y) (lines_error h k Y).1
    change _ ≤ _ at h2
    refine h2.trans ?_
    linarith
  have h4 := integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => sqDist_nonneg _ _)
    ((i1.const_mul 3).add (integrable_const (3 * tl f (cap m) 0 1 + R))) (ae_of_all _ h1)
  have e := integral_add (i1.const_mul 3) (integrable_const
    (μ := Measure.pi fun _ : Fin m => densLaw f) (3 * tl f (cap m) 0 1 + R))
  simp only [Pi.add_apply] at e h4
  rw [e, integral_const_mul] at h4
  simp only [integral_const, probReal_univ, one_smul] at h4
  linarith

/-! ### The two halves of one sample -/

/-- The places of the two halves. -/
def spot (n : ℕ) : Fin (n/2) ⊕ Fin (n/2) → Fin n
  | .inl i => ⟨i, by omega⟩
  | .inr i => ⟨n/2 + i, by omega⟩

theorem spot_injective (n : ℕ) : Function.Injective (spot n) := by
  rintro (i | i) (j | j) h <;> simp only [spot, Fin.mk.injEq] at h <;>
    first | omega | (congr; omega)

/-- The two halves of the sample. -/
def halves {n : ℕ} (X : Fin n → ℝ) : Two (n/2) :=
  (fun i => X (spot n (.inl i)), fun i => X (spot n (.inr i)))

theorem halves_law {P : Measure ℝ} [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving (halves (n := n)) (Measure.pi fun _ => P)
      ((Measure.pi fun _ : Fin (n/2) => P).prod (Measure.pi fun _ : Fin (n/2) => P)) :=
  (measurePreserving_sumPiEquivProdPi fun _ : Fin (n/2) ⊕ Fin (n/2) => P).comp
    (reindex (spot_injective n))

/-- **The rule**: the estimate from the two halves of the sample. -/
def first (n : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := est (n/2) (halves X)

theorem first_l2 (n : ℕ) : L2Pilot (first n) where
  meas := measurable_part (est_meas _) (by unfold halves; fun_prop)
  memLp X := by
    have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
    have h := est_cand (halves X)
    exact .of_bound h.meas.aestronglyMeasurable (cap (n/2)) (ae_of_all _ h.abs_le)

end OracleCount.SquareRisk.Pilot
