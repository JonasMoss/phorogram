module

public import Budget.SmallTally
public import Budget.SmallPrice
import Mathlib.Tactic

/-! # The least value grows quickly at small prices

For the linear density and small t the mean of the least value at the price 2t exceeds the mean at
the price t by at least a constant times t^(5/6) n^{1/3} (`increment_lower`). The cells have length
about t^{1/3} n^{-1/3}. The tube has about t^{-1/6} n^{1/3} cells, few of them are escapes, and the
others have knots or are promising. Promising cells often have knots. So near minimizers for the
price 2t have at least about t^{-1/6} n^{1/3} bins. -/

open MeasureTheory ProbabilityTheory Set Filter OracleCount.GridH1 OracleCount.Dyadic
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure SharpCount

variable {n M : ℕ}

theorem least_mono {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') (X : Fin n → ℝ) :
    least s n X ≤ least s' n X := by
  have : Nonempty {P : Bins // PartOn 0 1 P} := ⟨⟨_, .single one_pos⟩⟩
  refine le_ciInf fun P => (least_le hs X P.2).trans ?_
  rw [val_sum]
  unfold val
  gcongr

/-- The promising cells are few in the mean. -/
theorem promising_mean {x : ℕ → ℝ} (hx : Monotone x) {p₀ : ℝ} (hp : 0 < p₀)
    {B : (Fin n → ℝ) → Bins} {E : ℕ → Set (Fin n → ℝ)}
    (hC : ∀ k, MeasurableSet {X | ¬ NoKnot (B X) (x k) (x (k+1))})
    (hE : ∀ k < M, MeasurableSet (E k) ∧ p₀*(iidLaw (densLaw lin) n).real (E k) ≤
      (iidLaw (densLaw lin) n).real {X | ¬ NoKnot (B X) (x k) (x (k+1))})
    {Δ : (Fin n → ℝ) → ℝ} (hΔ : Integrable Δ (iidLaw (densLaw lin) n))
    (hB : ∀ X, ((B X).card:ℝ) ≤ Δ X) :
    Integrable (fun X => ∑ k ∈ Finset.range M, (E k).indicator (fun _ => (1:ℝ)) X)
      (iidLaw (densLaw lin) n) ∧
    ∫ X, ∑ k ∈ Finset.range M, (E k).indicator (fun _ => (1:ℝ)) X ∂iidLaw (densLaw lin) n ≤
      2/p₀*∫ X, Δ X ∂iidLaw (densLaw lin) n := by
  classical
  have := lin_dens.prob
  set μ := iidLaw (densLaw lin) n
  let C (k : ℕ) : Set (Fin n → ℝ) := {X | ¬ NoKnot (B X) (x k) (x (k+1))}
  have h1 (k) (hk : k ∈ Finset.range M) : Integrable ((E k).indicator fun _ => (1:ℝ)) μ :=
    (integrable_const _).indicator (hE k (Finset.mem_range.mp hk)).1
  have h2 (k) (_ : k ∈ Finset.range M) : Integrable ((C k).indicator fun _ => (1:ℝ)) μ :=
    (integrable_const _).indicator (hC k)
  refine ⟨integrable_finsetSum _ h1, ?_⟩
  have h3 : ∫ X, ∑ k ∈ Finset.range M, (C k).indicator (fun _ => (1:ℝ)) X ∂μ ≤
      ∫ X, 2*Δ X ∂μ := by
    refine integral_mono (integrable_finsetSum _ h2) (hΔ.const_mul 2) fun X => ?_
    have h4 : ∑ k ∈ Finset.range M, (C k).indicator (fun _ => (1:ℝ)) X =
        (knotCells M x (B X)).card := by
      rw [knotCells, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [indicator_apply, C, mem_ofPred_eq]
    change ∑ k ∈ Finset.range M, (C k).indicator (fun _ => (1:ℝ)) X ≤ 2*Δ X
    rw [h4]
    have h5 : ((knotCells M x (B X)).card:ℝ) ≤ 2*(B X).card := by
      exact_mod_cast knotCells_card hx (B X)
    linarith [hB X]
  rw [integral_finsetSum _ h2, integral_const_mul] at h3
  rw [integral_finsetSum _ h1, div_mul_eq_mul_div, le_div_iff₀' hp, Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk => ?_).trans h3
  rw [integral_indicator_const _ (hE k (Finset.mem_range.mp hk)).1,
    integral_indicator_const _ (hC k), smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact (hE k (Finset.mem_range.mp hk)).2

/-- The counts and lengths of one cell satisfy the hypotheses of `promising_bound`. -/
theorem cell_numbers {T r κ θ : ℝ} {N₀ : ℕ} (hT : 0 < T) (hn : (n:ℝ) = T^3) (hM : 0 < M)
    (hr : r = T/M) (hr1 : r ≤ 1/4) (hT1 : 1 ≤ T) (hκ : 0 ≤ κ) (hθ : 0 < θ) (hrθ : 50*θ^2 ≤ r)
    (hN₀ : 2*N₀ ≤ T^2*r) {ℓ c : ℝ} (h1 : 2/3*(1/M) ≤ ℓ) (h2 : ℓ ≤ 2*(1/M))
    (h3 : n/M/2 ≤ c) (h4 : c ≤ 2*(n/M)) :
    0 < ℓ ∧ ℓ ≤ 1/2 ∧ n*ℓ^3 ≤ 8 ∧ 3*(2*θ^6) + 2*(θ^6/2) < n*ℓ^3/600 ∧ N₀ ≤ c ∧ c ≤ 3*(n*ℓ) ∧
      2*(κ*√r*T) + n*ℓ^2/256 ≤ 2*(2*κ+1)*√c := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hr0 : 0 < r := by rw [hr]; positivity
  have e1 : 1/(M:ℝ) = r/T := by rw [hr]; field_simp
  have e2 : (n:ℝ)/M = T^2*r := by rw [hr, hn]; field_simp
  rw [e1] at h1 h2
  rw [e2] at h3 h4
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by positivity) h1
  have hrT : r/T ≤ r := div_le_self hr0.le hT1
  have e3 : (n:ℝ)*(r/T)^3 = r^3 := by rw [hn]; field_simp
  have e4 : (n:ℝ)*(r/T)^2 = T*r^2 := by rw [hn]; field_simp
  have e5 : (n:ℝ)*(r/T) = T^2*r := by rw [hn]; field_simp
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  refine ⟨hℓ, by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · calc n*ℓ^3 ≤ n*(2*(r/T))^3 := by gcongr
      _ = 8*(n*(r/T)^3) := by ring
      _ ≤ 8 := by rw [e3]; nlinarith [pow_le_one₀ (n := 3) hr0.le (by linarith : r ≤ 1)]
  · have h5 : (50*θ^2)^3 ≤ r^3 := by gcongr
    have h6 : n*(2/3*(r/T))^3 ≤ n*ℓ^3 := by gcongr
    have h7 : n*(2/3*(r/T))^3 = 8/27*(n*(r/T)^3) := by ring
    rw [h7, e3] at h6
    have h8 : (50*θ^2)^3 = 125000*θ^6 := by ring
    have h9 : 0 < θ^6 := by positivity
    linarith
  · have h5 : n*(2/3*(r/T)) ≤ n*ℓ := by gcongr
    linarith
  · have h5 : T*√r/2 ≤ √c := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, mul_pow, Real.sq_sqrt hr0.le]
      have : 0 ≤ T^2*r := by positivity
      linarith
    have h6 : n*ℓ^2/256 ≤ T*√r := by
      have h7 : n*ℓ^2 ≤ n*(2*(r/T))^2 := by gcongr
      have h8 : n*(2*(r/T))^2 = 4*(n*(r/T)^2) := by ring
      rw [h8, e4] at h7
      have h9 : r^2 ≤ √r := by
        refine Real.le_sqrt_of_sq_le ?_
        have : r^3 ≤ 1 := pow_le_one₀ hr0.le (by linarith)
        nlinarith
      have h10 := mul_le_mul_of_nonneg_left h9 hT.le
      have : 0 ≤ T*√r := by positivity
      linarith
    have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2*(2*κ+1) by positivity)
    linarith

/-- The scale of the cells. -/
theorem exists_depth {T θ : ℝ} (hT2 : 2 ≤ T) (hn : (n:ℝ) = T^3) (hθ : 0 < θ)
    (m2 : 1 ≤ T*θ^2) (hθ1 : θ ≤ 1/20) : ∃ N d J : ℕ, T ≤ 2^d ∧ Scales n T d J ∧ N ≤ d+J ∧
      50*θ^2 ≤ T/(2^N:ℕ) ∧ T/(2^N:ℕ) ≤ (10*θ)^2 := by
  have hT : 0 < T := by linarith
  have hθ2 : 0 < 50*θ^2 := by positivity
  obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near (x := T/(50*θ^2)) (y := (2:ℝ))
    (by rw [le_div_iff₀ hθ2]; nlinarith) one_lt_two
  obtain ⟨d, J, hd, hJ, hj⟩ := upper_scales hT2 hn
  have hp : (0:ℝ) < 2^N := by positivity
  have hs : Scales n T d J := ⟨hn, hd, fun j h => (hj j h).1, fun j h => (hj j h).2.1⟩
  refine ⟨N, d, J, ?_, hs, ?_, ?_, ?_⟩
  · have h := (hj 0 (Nat.zero_le _)).2.2
    rw [Nat.add_zero, pow_zero, Real.sqrt_one, div_one, Real.sqrt_le_left hT.le, hn] at h
    have h1 : T*width d ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ (show 0 < T^2 by positivity)
      linarith
    have h2 := width_mul d
    push_cast at h2
    exact le_of_mul_le_mul_right (by linarith) (width_pos d)
  · by_contra! h
    have h1 : (2:ℝ)^(d+J) ≤ 2^N := pow_le_pow_right₀ (by norm_num) h.le
    have h2 := width_mul (d+J)
    push_cast at h2
    have h3 : (n:ℝ) ≤ 2*2^(d+J) := by
      calc (n:ℝ) = n*width (d+J)*2^(d+J) := by rw [mul_assoc, mul_comm (width _), h2, mul_one]
        _ ≤ _ := by gcongr
    have h4 : T^3 ≤ 2*(T/(50*θ^2)) := by rw [← hn]; linarith
    have h5 : 2*(T/(50*θ^2)) ≤ T*(1/θ^2) := by
      have : 0 ≤ T/θ^2 := by positivity
      calc 2*(T/(50*θ^2)) = 1/25*(T/θ^2) := by field_simp; norm_num
        _ ≤ T/θ^2 := by linarith
        _ = _ := by ring
    have h6 : 1/θ^2 ≤ T := by rw [div_le_iff₀ (by positivity)]; exact m2
    have h7 := mul_le_mul_of_nonneg_left h6 hT.le
    have h8 : T^3 = T*T*T := by ring
    have h9 : 0 < T*T := by positivity
    nlinarith
  · push_cast
    rw [le_div_iff₀ hθ2] at hN1
    rw [le_div_iff₀ hp]; linarith
  · push_cast
    rw [pow_succ (2:ℝ) N, div_lt_iff₀ hθ2] at hN2
    rw [div_le_iff₀ hp]; nlinarith

/-- The arithmetic at the end. The number D is the increment and I is the mean of its bound. -/
theorem final_numbers {T r κ θ t c₁ A C₀ p₀ m D V Q pF : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hr : r = T/m) (hr3 : r ≤ 1) (hθ : 0 < θ) (ht : t = θ^6) (hsr : √r ≤ 10*θ) (hc₁ : 0 < c₁)
    (hA : 0 ≤ A) (hκ : κ = 8*(6*A+2)/c₁) (hp : 0 < p₀) (hC : C₀ = 2+2/p₀) (hT5 : 4+C₀/2 ≤ T)
    (hF : 1/4 ≤ pF) (hV : V ≤ A*(√T*√m)) (hQ : Q ≤ 2/p₀*(D/t+1/2))
    (h : pF*(c₁*(κ*√r)*m/2) ≤ 2*(D/t+1/2) + Q + (6*V+4)) : 1/(10*C₀)*θ^5*T ≤ D := by
  have ht0 : 0 < t := by rw [ht]; positivity
  have hC₀ : 0 < C₀ := by rw [hC]; positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  have hsr0 : 0 < √r := Real.sqrt_pos.mpr hr0
  have hMr : m = T/r := by rw [hr]; field_simp
  obtain ⟨y, hy⟩ : ∃ y, y = T/√r := ⟨_, rfl⟩
  have y1 : √r*m = y := by
    rw [hy, hMr]
    have := Real.sq_sqrt hr0.le
    rw [eq_div_iff hsr0.ne', mul_div_assoc', div_mul_eq_mul_div, div_eq_iff hr0.ne']
    linear_combination T*this
  have y2 : √T*√m = y := by
    rw [hMr, ← Real.sqrt_mul hT.le, show T*(T/r) = T^2/r by ring,
      Real.sqrt_div (sq_nonneg T), Real.sqrt_sq hT.le, hy]
  have y0 : 0 < y := by rw [hy]; positivity
  have y3 : T ≤ y := by
    rw [hy, le_div_iff₀ hsr0]
    have : √r ≤ 1 := Real.sqrt_le_one.mpr hr3
    nlinarith
  have y4 : T ≤ y*(10*θ) := by
    calc T = y*√r := by rw [hy]; field_simp
      _ ≤ _ := by gcongr
  rw [y2] at hV
  have e1 : c₁*(κ*√r)*m/2 = 4*(6*A+2)*y := by
    rw [← y1, hκ]; field_simp; ring
  rw [e1] at h
  have e2 : (6*A+2)*y ≤ pF*(4*(6*A+2)*y) := by
    have : 0 ≤ 4*(6*A+2)*y := by positivity
    nlinarith
  have e3 : 2*y ≤ C₀*(D/t+1/2) + 4 := by
    rw [hC]; linarith
  have e4 : y ≤ C₀*(D/t) := by linarith
  have e5 : y*t ≤ C₀*D := by
    have := mul_le_mul_of_nonneg_right e4 ht0.le
    rwa [mul_assoc, div_mul_cancel₀ _ ht0.ne'] at this
  have e6 : θ^5*T ≤ 10*(y*t) := by
    calc θ^5*T ≤ θ^5*(y*(10*θ)) := by gcongr
      _ = _ := by rw [ht]; ring
  calc 1/(10*C₀)*θ^5*T = (θ^5*T)/(10*C₀) := by ring
    _ ≤ D := by rw [div_le_iff₀ (by positivity)]; linarith

/-- The conclusion of `promising_bound` with the constant 2(2κ+1). -/
def PromisingBound (κ p₀ : ℝ) (N₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (u ℓ A s δ : ℝ), 0 < n → 0 ≤ u → 0 < ℓ → ℓ ≤ 1/2 → u+ℓ ≤ 1 → n*ℓ^3 ≤ 8 →
    3*s + 2*δ < n*ℓ^3/600 → ∀ B : (Fin n → ℝ) → Bins, (∀ X, PartOn 0 1 (B X)) →
    (∀ X Q, PartOn 0 1 Q → val s n (draw n X) (B X) ≤ val s n (draw n X) Q + δ) →
    MeasurableSet {X | ¬ NoKnot (B X) u (u+ℓ)} →
    ∃ E, MeasurableSet E ∧ p₀*(iidLaw (densLaw lin) n).real E ≤
        (iidLaw (densLaw lin) n).real {X | ¬ NoKnot (B X) u (u+ℓ)} ∧
      ∀ X, Promising s δ A u (u+ℓ) n (draw n X) → N₀ ≤ cnt (draw n X) u (u+ℓ) →
        (cnt (draw n X) u (u+ℓ) : ℝ) ≤ 3*(n*ℓ) →
        A + n*ℓ^2/256 ≤ 2*(2*κ+1)*√(cnt (draw n X) u (u+ℓ)) → X ∈ E

/-- The conclusion of `level_visits`. -/
def VisitsBound (A₀ A : ℝ) : Prop :=
  ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T → (n:ℝ) = T^3 → T ≤ 2^d → Scales n T d J →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw lin) n) →
    ∫ X, D X ∂iidLaw (densLaw lin) n ≤ A₀*T →
    ∃ H : ℕ → (Fin n → ℝ) → ℝ, (∀ i ≤ d+J, Integrable (H i) (iidLaw (densLaw lin) n) ∧
      (∀ X, 0 ≤ H i X) ∧ ∫ X, H i X ∂iidLaw (densLaw lin) n ≤ A*(√T*√((2:ℝ)^i))) ∧
      ∀ᵐ X ∂iidLaw (densLaw lin) n, ∀ B, FreePartition B → n*histLoss density X B ≤ D X →
        ∀ β : ℝ, ∀ i ≤ d+J, ∀ W : Finset ℕ,
        (∀ k ∈ W, ∃ z ∈ Ioc (0:ℝ) 1, gap X B z = β ∧ cellOf i (prim lin z) = k) →
        (W.card:ℝ) ≤ H i X

/-- One set for each cell: promising cells of samples with even counts. -/
theorem exists_promising {T r κ θ p₀ : ℝ} {N₀ : ℕ} (hT1 : 1 ≤ T) (hn : (n:ℝ) = T^3)
    (hn0 : 0 < n) (hM : 0 < M) (hr : r = T/M) (hr1 : r ≤ 1/4) (hκ : 0 ≤ κ) (hθ : 0 < θ)
    (hrθ : 50*θ^2 ≤ r) (hN₀ : 2*N₀ ≤ T^2*r) {x : ℕ → ℝ} (hc : Cut M x)
    {B : (Fin n → ℝ) → Bins} (hB1 : ∀ X, PartOn 0 1 (B X))
    (hB2 : ∀ X, val (2*θ^6) n (draw n X) (B X) ≤ least (2*θ^6) n X + θ^6/2)
    (hB3 : ∀ S : Set Bins, MeasurableSet {X | B X ∈ S})
    (H : PromisingBound κ p₀ N₀) :
    ∃ E : ℕ → Set (Fin n → ℝ), ∀ k < M, (MeasurableSet (E k) ∧
      p₀*(iidLaw (densLaw lin) n).real (E k) ≤
        (iidLaw (densLaw lin) n).real {X | ¬ NoKnot (B X) (x k) (x (k+1))}) ∧
      ∀ X, Even M x n X → Promising (2*θ^6) (θ^6/2) (2*(κ*√r*T)) (x k) (x (k+1)) n (draw n X) →
        X ∈ E k := by
  have hθ6 : 0 < θ^6 := by positivity
  have key (k : ℕ) (hk : k < M) : ∃ E, (MeasurableSet E ∧ p₀*(iidLaw (densLaw lin) n).real E ≤
      (iidLaw (densLaw lin) n).real {X | ¬ NoKnot (B X) (x k) (x (k+1))}) ∧ ∀ X, Even M x n X →
      Promising (2*θ^6) (θ^6/2) (2*(κ*√r*T)) (x k) (x (k+1)) n (draw n X) → X ∈ E := by
    obtain ⟨l1, l2⟩ := hc.length hM hk
    have hev (c : ℝ) (h3 : n/M/2 ≤ c) (h4 : c ≤ 2*(n/M)) := cell_numbers (κ := κ) (N₀ := N₀)
      (by linarith) hn hM hr hr1 hT1 hκ hθ hrθ hN₀ l1 l2 h3 h4
    have hnM : 0 ≤ (n:ℝ)/M := by positivity
    obtain ⟨a1, a2, a3, a4, -⟩ := hev (n/M) (by linarith) (by linarith)
    obtain ⟨E, h1, h2, h3⟩ := H n (x k) (x (k+1) - x k) (2*(κ*√r*T)) (2*θ^6) (θ^6/2) hn0
      (hc.mem k).1 a1 a2 (by rw [add_sub_cancel]; exact (hc.mem (k+1)).2) a3 a4 B hB1
      (fun X Q hQ => (hB2 X).trans (by linarith [least_le (show 0 ≤ 2*θ^6 by positivity) X hQ]))
      (hB3 {P | ¬ NoKnot P (x k) (x k + (x (k+1) - x k))})
    rw [add_sub_cancel] at h2 h3
    refine ⟨E, ⟨h1, h2⟩, fun X hX hPr => ?_⟩
    obtain ⟨-, -, -, -, b1, b2, b3⟩ := hev _ (hX k hk).1 (hX k hk).2
    exact h3 X hPr (by exact_mod_cast b1) b2 b3
  choose! E hE using key
  exact ⟨E, hE⟩

/-- The probability of the good event. -/
theorem good_event {F₁ F₂ : Set (Fin n → ℝ)} {x : ℕ → ℝ} {T K : ℝ} (hF₁ : MeasurableSet F₁)
    (hF₂ : MeasurableSet F₂) (hP₁ : (iidLaw (densLaw lin) n).real F₁ᶜ ≤ 1/4)
    (hP₂ : (iidLaw (densLaw lin) n).real F₂ᶜ ≤ 1/4) (hc : Cut M x) (hM : 0 < M) (hn0 : 0 < n)
    (hn : (n:ℝ) = T^3) (hN1 : (M:ℝ) ≤ T*K) (hK : 16*K^2 ≤ T) :
    1/4 ≤ (iidLaw (densLaw lin) n).real ((F₁ ∩ F₂) ∩ {X | Even M x n X}) := by
  have := lin_dens.prob
  have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
  set F := (F₁ ∩ F₂) ∩ {X | Even M x n X}
  have hF : MeasurableSet F := (hF₁.inter hF₂).inter (even_measurable M x n)
  have h1 : (iidLaw (densLaw lin) n).real Fᶜ ≤ 1/4 + 1/4 + 4*M^2/n := by
    have h2 : Fᶜ ⊆ (F₁ᶜ ∪ F₂ᶜ) ∪ {X | Even M x n X}ᶜ := by
      simp only [F, compl_inter]; exact subset_rfl
    refine (measureReal_mono h2 (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans ?_)
    exact add_le_add ((measureReal_union_le _ _).trans (add_le_add hP₁ hP₂))
      (counts_event hc hM hn0)
  have h2 : 4*(M:ℝ)^2/n ≤ 1/4 := by
    rw [div_le_iff₀ hn0', hn]
    have h3 : (M:ℝ)^2 ≤ (T*K)^2 := by gcongr
    have h4 := mul_le_mul_of_nonneg_left hK (sq_nonneg T)
    nlinarith
  rw [measureReal_compl hF, probReal_univ] at h1
  linarith

open Classical in
/-- The count for one sample of the good event. -/
theorem good_count {T r κ t c₁ V Δ : ℝ} {N : ℕ} {X : Fin n → ℝ} {x : ℕ → ℝ} {B : Bins}
    {E : ℕ → Set (Fin n → ℝ)} (hMN : M = 2^N) (hT : 0 < T) (hn0 : 0 < n) (hκ : 0 < κ) (hr : 0 < √r)
    (ht : 0 < t) (ht1 : t ≤ 1) (hc : Cut M x) (hreg : Reg lin X) (hne : ∀ k : ℕ, ∀ i, X i ≠ x (k+1))
    (hB : PartOn 0 1 B) (hopt : val (2*t) n (draw n X) B ≤ least (2*t) n X + t/2)
    (hE : Even M x n X) (hEk : ∀ k < M, Promising (2*t) (t/2) (2*(κ*√r*T)) (x k) (x (k+1)) n
      (draw n X) → X ∈ E k)
    (hV : ∀ B, FreePartition B → n*histLoss density X B ≤ least 2 n X + 1 → ∀ β : ℝ,
      ∀ W : Finset ℕ, (∀ k ∈ W, ∃ z ∈ Ioc (0:ℝ) 1, gap X B z = β ∧ cellOf N (prim lin z) = k) →
      (W.card:ℝ) ≤ V)
    (hobs : c₁*(κ*√r)*n ≤ Set.ncard {i | |gap X B (X i)| ≤ κ*√r*T}) (hΔ : (B.card:ℝ) ≤ Δ) :
    c₁*(κ*√r)*M/2 ≤
      2*Δ + ∑ k ∈ Finset.range M, (E k).indicator (fun _ => (1:ℝ)) X + (6*V + 4) := by
  have hM : 0 < M := by rw [hMN]; positivity
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
  have hBf := PartOn.free.mp hB
  have g3 : n*histLoss density X B ≤ least 2 n X + 1 := by
    have h1 := hopt
    rw [val_loss _ hn0 X hB] at h1
    have h2 := least_mono (show 0 ≤ 2*t by positivity) (show 2*t ≤ 2 by linarith) X
    have h3 : (0:ℝ) ≤ 2*t*B.card := by positivity
    linarith
  have g4 := tube_tally (V := V) (A := (Finset.range M).filter fun k => X ∈ E k) hc hM hreg
    (fun k _ => hne k) hBf (show 0 ≤ 2*t by positivity) (show 0 < κ*√r*T by positivity)
    hopt hE (fun β W hW hW' => hV B hBf g3 β W fun k hk => by
      obtain ⟨z, hz, hz1⟩ := hW' k hk
      have hk' := Finset.mem_range.mp (hW hk)
      subst hMN
      exact ⟨z, ⟨(hc.mem k).1.trans_lt hz.1, hz.2.trans (hc.mem (k+1)).2⟩, hz1,
        hc.cellOf_eq hk' hz⟩) hobs
    fun k hk hPr => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hEk k hk hPr⟩
  have g5 : (((Finset.range M).filter fun k => X ∈ E k).card:ℝ) =
      ∑ k ∈ Finset.range M, (E k).indicator (fun _ => (1:ℝ)) X := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [indicator_apply]
  rw [g5] at g4
  have g6 : ((knotCells M x B).card:ℝ) ≤ 2*Δ := by
    have : ((knotCells M x B).card:ℝ) ≤ 2*B.card := by exact_mod_cast knotCells_card hc.mono B
    linarith
  have g7 : c₁*(κ*√r)*M/2 ≤ (knotCells M x B).card +
      ∑ k ∈ Finset.range M, (E k).indicator (fun _ => (1:ℝ)) X + (6*V + 4) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 2*((n:ℝ)/M) by positivity)
    refine le_trans (le_of_eq ?_) g4
    field_simp
  linarith

theorem count_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Set Ω} {Δ S H : Ω → ℝ} {q : ℝ} (hF : MeasurableSet F) (h1 : Integrable Δ μ)
    (h2 : Integrable S μ) (h3 : Integrable H μ)
    (h : ∀ᵐ X ∂μ, F.indicator (fun _ => q) X ≤ 2*Δ X + S X + (6*H X + 4)) :
    μ.real F*q ≤ 2*(∫ X, Δ X ∂μ) + (∫ X, S X ∂μ) + (6*(∫ X, H X ∂μ) + 4) := by
  have i1 : Integrable (fun X => 2*Δ X) μ := h1.const_mul 2
  have i2 : Integrable (fun X => 6*H X) μ := h3.const_mul 6
  have i3 : Integrable (fun X => 2*Δ X + S X) μ := i1.add h2
  have i4 : Integrable (fun X => 6*H X + 4) μ := i2.add (integrable_const 4)
  have h4 := integral_mono_ae ((integrable_const q).indicator hF) (i3.add i4) h
  rw [integral_indicator_const _ hF, smul_eq_mul] at h4
  refine h4.trans (le_of_eq ?_)
  change ∫ X, (2*Δ X + S X) + (6*H X + 4) ∂μ = _
  rw [integral_add i3 i4, integral_add i1 h2, integral_add i2 (integrable_const 4),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

theorem quotient_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (t : ℝ) :
    ∫ X, ((f X - g X)/t + 1/2) ∂μ = ((∫ X, f X ∂μ) - ∫ X, g X ∂μ)/t + 1/2 := by
  have h1 : Integrable (fun X => f X - g X) μ := hf.sub hg
  have h2 : Integrable (fun X => (f X - g X)/t) μ := h1.div_const t
  rw [integral_add h2 (integrable_const _), integral_div, integral_sub hf hg, integral_const,
    probReal_univ, one_smul]

/-- The increment for one sample size. The sets are the events of `tube_obs` and `near_small`. -/
theorem increment_one {T θ t κ c₁ b₁ p₀ A₀ A C₀ : ℝ} {N₀ : ℕ} {F₁ F₂ : Set (Fin n → ℝ)}
    (hn0 : 0 < n) (hn : (n:ℝ) = T^3) (hθ : 0 < θ) (k2 : θ ≤ 1/20) (k3 : θ*(10*κ) ≤ b₁)
    (htdef : t = θ^6) (hc₁ : 0 < c₁) (hA : 0 ≤ A) (hκdef : κ = 8*(6*A+2)/c₁) (hp₀ : 0 < p₀)
    (hC₀def : C₀ = 2+2/p₀) (hprom : PromisingBound κ p₀ N₀) (hvis : VisitsBound A₀ A)
    (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂)
    (hP₁ : (iidLaw (densLaw lin) n).real F₁ᶜ ≤ 1/4)
    (hP₂ : (iidLaw (densLaw lin) n).real F₂ᶜ ≤ 1/4)
    (hF₁' : ∀ X ∈ F₁, ∀ B, Excess density X B c₁ → ∀ a : ℝ, 0 < a → a ≤ b₁ → 1 ≤ a*T →
      c₁*a*(n:ℝ) ≤ Set.ncard {i | |gap X B (X i)| ≤ a*T})
    (hF₂' : ∀ X ∈ F₂, ∀ B, FreePartition B →
      val (2*t) n (draw n X) B ≤ least (2*t) n X + t/2 → Excess density X B c₁)
    (hn3 : (∫ X, (least 2 n X + 1) ∂iidLaw (densLaw lin) n) ≤ A₀*T)
    (m1 : 2 ≤ T) (m2 : 1 ≤ T*θ^2) (m3 : 1 ≤ T*(κ*θ)) (m4 : 2*N₀ ≤ T*(50*θ^2)) (m5 : 4+C₀/2 ≤ T)
    (m6 : 16*(1/(50*θ^2))^2 ≤ T) :
    1/(10*C₀)*θ^5*T ≤ (∫ X, least (2*t) n X ∂iidLaw (densLaw lin) n) -
      ∫ X, least t n X ∂iidLaw (densLaw lin) n := by
  classical
  have := lin_dens.prob
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hθ1 : θ ≤ 1 := by linarith
  have ht : 0 < t := by rw [htdef]; positivity
  have ht1 : t ≤ 1 := by rw [htdef]; exact pow_le_one₀ hθ.le hθ1
  have hT : 0 < T := by linarith
  -- the scale of the cells
  have hθ2 : 0 < 50*θ^2 := by positivity
  obtain ⟨N, d, J, hTd, hs, hNJ, hr1, hr2⟩ := exists_depth m1 hn hθ m2 k2
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = 2^N := ⟨_, rfl⟩
  rw [← hMdef] at hr1 hr2
  have hM : 0 < M := by rw [hMdef]; positivity
  have hMc : (M:ℝ) = 2^N := by rw [hMdef]; push_cast; rfl
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  obtain ⟨r, hrdef⟩ : ∃ r, r = T/M := ⟨_, rfl⟩
  rw [← hrdef] at hr1 hr2
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have hr3 : r ≤ 1/4 := by nlinarith
  have hsr : √r ≤ 10*θ := by rw [Real.sqrt_le_left (by positivity)]; exact hr2
  have hsr1 : θ ≤ √r := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg θ])
  have hsr0 : 0 < √r := Real.sqrt_pos.mpr hr0
  have hN1 : (M:ℝ) ≤ T*(1/(50*θ^2)) := by
    rw [mul_one_div, le_div_iff₀ hθ2]
    rw [hrdef, le_div_iff₀ hM'] at hr1; linarith
  -- cells and the near minimizer
  obtain ⟨x, hc⟩ := exists_cut hM
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_choice (s := 2*t) (δ := t/2) hn0 (by positivity)
    (by positivity)
  have hBf (X) : FreePartition (B X) := PartOn.free.mp (hB1 X)
  let μ := iidLaw (densLaw lin) n
  -- visited cells
  obtain ⟨H, hH, hHv⟩ := hvis n T d J (by linarith) hn hTd hs (fun X => least 2 n X + 1)
    ((least_measurable hn0 (by norm_num)).add_const 1)
    (fun X => by have := least_nonneg (s := 2) (by norm_num) X; positivity)
    ((least_integrable hn0 (by norm_num)).add (integrable_const _)) hn3
  obtain ⟨hV1, hV2, hV3⟩ := hH N hNJ
  -- promising cells
  obtain ⟨E, hE⟩ := exists_promising (N₀ := N₀) (κ := κ) (by linarith) hn hn0 hM hrdef hr3 hκ.le hθ
    hr1 (by nlinarith) hc hB1 (by rwa [htdef] at hB2) hB3 hprom
  let Δ (X : Fin n → ℝ) : ℝ := (least (2*t) n X - least t n X)/t + 1/2
  have hi2 := least_integrable hn0 (show 0 ≤ 2*t by positivity)
  have hi1 := least_integrable hn0 ht.le
  have hΔi : Integrable Δ μ := ((hi2.sub hi1).div_const t).add (integrable_const _)
  have hΔ (X) : ((B X).card:ℝ) ≤ Δ X := by
    have h1 := choice_card ht X (hB1 X) (hB2 X)
    simp only [Δ]
    rw [← sub_le_iff_le_add, le_div_iff₀ ht]
    linarith
  obtain ⟨hPi, hPm⟩ := promising_mean hc.mono hp₀ (B := B) (E := E) (Δ := Δ)
    (fun k => hB3 {P | ¬ NoKnot P (x k) (x (k+1))}) (fun k hk => (hE k hk).1) hΔi hΔ
  -- the good event
  have hF : MeasurableSet ((F₁ ∩ F₂) ∩ {X | Even M x n X}) :=
    (hF₁.inter hF₂).inter (even_measurable M x n)
  have hFp := good_event hF₁ hF₂ hP₁ hP₂ hc hM hn0 hn hN1 m6
  have hcount : ∀ᵐ X ∂μ, ((F₁ ∩ F₂) ∩ {X | Even M x n X}).indicator
      (fun _ => c₁*(κ*√r)*M/2) X ≤
      2*Δ X + ∑ k ∈ Finset.range M, (E k).indicator (fun _ => (1:ℝ)) X + (6*H N X + 4) := by
    have hne : ∀ᵐ X ∂μ, ∀ k : ℕ, ∀ i, X i ≠ x (k+1) :=
      ae_all_iff.mpr fun k => ae_ne lin_dens n _
    filter_upwards [hHv, lin_dens.reg n, hne] with X hX hreg hneX
    have hsum : 0 ≤ ∑ k ∈ Finset.range M, (E k).indicator (fun _ => (1:ℝ)) X :=
      Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => zero_le_one) _
    have hΔ0 : 0 ≤ Δ X := (Nat.cast_nonneg _).trans (hΔ X)
    by_cases hXF : X ∈ (F₁ ∩ F₂) ∩ {X | Even M x n X}
    · rw [indicator_of_mem hXF]
      obtain ⟨⟨f1, f2⟩, f3⟩ := hXF
      have g1 := hF₂' X f2 (B X) (hBf X) (hB2 X)
      have g2 := hF₁' X f1 (B X) g1 (κ*√r) (by positivity) (by nlinarith) (by nlinarith)
      exact good_count hMdef hT hn0 hκ hsr0 ht ht1 hc hreg hneX (hB1 X) (hB2 X) f3
        (fun k hk => by rw [htdef]; exact (hE k hk).2 X f3)
        (fun B hB hl β => hX B hB hl β N hNJ) g2 (hΔ X)
    · rw [indicator_of_notMem hXF]
      have := hV2 X
      positivity
  have hint := count_integral hF hΔi hPi hV1 hcount
  have hΔint : ∫ X, Δ X ∂μ = ((∫ X, least (2*t) n X ∂μ) - ∫ X, least t n X ∂μ)/t + 1/2 := by
    exact quotient_integral hi2 hi1 t
  rw [hΔint] at hint hPm
  rw [← hMc] at hV3
  exact final_numbers hT hM' hrdef (by linarith) hθ htdef hsr hc₁ hA hκdef hp₀ hC₀def m5 hFp hV3
    hPm hint

/-- **The increment at small prices.** Here t is θ⁶. -/
theorem increment_theta : ∃ c θ₀ : ℝ, 0 < c ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    ∀ᶠ n : ℕ in atTop, c*θ^5*(n:ℝ)^(1/3:ℝ) ≤ (∫ X, least (2*θ^6) n X ∂iidLaw (densLaw lin) n) -
      ∫ X, least (θ^6) n X ∂iidLaw (densLaw lin) n := by
  classical
  have := lin_dens.prob
  obtain ⟨c₁, b₁, hc₁, hb₁, htube⟩ := tube_obs
  obtain ⟨t₁, ht₁, ht₁1, hnear⟩ := near_small hc₁
  obtain ⟨A₀, hA₀, hmean⟩ := least_mean
  obtain ⟨A, hA, hvis⟩ := level_visits hA₀
  set κ := 8*(6*A+2)/c₁ with hκdef
  have hκ : 0 < κ := by positivity
  obtain ⟨p₀, N₀, hp₀, hN₀, hprom⟩ := promising_bound (2*(2*κ+1))
  set C₀ := 2+2/p₀ with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨1/(10*C₀), min t₁ (min (1/20) (b₁/(10*κ))), by positivity, by positivity,
    (min_le_left _ _).trans ht₁1, fun θ hθ hθ₀ => ?_⟩
  obtain ⟨k1, k2, k3⟩ : θ ≤ t₁ ∧ θ ≤ 1/20 ∧ θ ≤ b₁/(10*κ) :=
    ⟨hθ₀.trans (min_le_left _ _), hθ₀.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hθ₀.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  rw [le_div_iff₀ (by positivity)] at k3
  have hθ1 : θ ≤ 1 := by linarith
  set t := θ^6 with htdef
  have ht : 0 < t := by positivity
  have htθ : t ≤ θ := by
    calc t = θ^5*θ := by rw [htdef]; ring
      _ ≤ 1*θ := by gcongr; exact pow_le_one₀ hθ.le hθ1
      _ = θ := one_mul θ
  filter_upwards [htube, hnear t ht (htθ.trans k1), hmean, eventually_gt_atTop 0,
    large_root (max 2 (max (1/θ^2) (max (1/(κ*θ)) (max (2*N₀/(50*θ^2)) (max (4+C₀/2)
      (16*(1/(50*θ^2))^2))))))] with n ⟨F₁, hF₁, hP₁, hF₁'⟩ ⟨F₂, hF₂, hP₂, hF₂'⟩ hn3 hn0 hTm
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  simp only [max_le_iff] at hTm
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hTm
  have hθ2 : 0 < 50*θ^2 := by positivity
  rw [div_le_iff₀ (by positivity)] at m2 m3 m4
  rw [sampleLaw, ← lin_law] at hP₁ hP₂
  exact increment_one hn0 (root_cube n) hθ k2 k3 htdef hc₁ hA hκdef hp₀ hC₀def hprom hvis hF₁ hF₂
    hP₁ hP₂ hF₁' hF₂' hn3 m1 m2 m3 m4 m5 m6

/-- **The lower bound.** -/
theorem priceP_order_lower : ∃ c : ℝ, 0 < c ∧ ∀ s, 0 < s → s ≤ 1 →
    c*s^(5/6:ℝ) ≤ priceP s - sharpC := by
  obtain ⟨c, θ₀, hc, hθ₀, hθ₀1, H⟩ := increment_theta
  have hI := linI_pos
  -- the bound at 4 θ⁶
  have h1 (θ : ℝ) (hθ : 0 < θ) (hθθ : θ ≤ θ₀) : c/linI*θ^5 ≤ priceP (4*θ^6) - sharpC := by
    have ht : 0 < θ^6 := by positivity
    have h2 := (least_tendsto (show 0 ≤ 2*θ^6 by positivity)).sub (least_tendsto ht.le)
    have h3 : c*θ^5 ≤ priceG density (2*θ^6) - priceG density (θ^6) := by
      refine ge_of_tendsto h2 ?_
      filter_upwards [H θ hθ hθθ, large_root 1] with n h4 hT
      rw [← sub_div, le_div_iff₀ (by linarith)]
      exact h4
    have h4 := (priceG_bounds (show 0 ≤ 2*θ^6 by positivity)).2
    have h5 := (priceG_bounds ht.le).1
    have h6 : sharpC ≤ priceP (2/3*θ^6) := by
      rw [← priceP_zero]
      exact priceP_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by positivity)) (by positivity)
    have h7 := mul_le_mul_of_nonneg_left h6 hI.le
    rw [show 2*(2*θ^6) = 4*θ^6 by ring] at h4
    rw [div_mul_eq_mul_div, div_le_iff₀ hI]
    nlinarith
  -- all s
  refine ⟨c/linI*(θ₀/4)^5, by positivity, fun s hs hs1 => ?_⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = s^(1/6:ℝ) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσdef]; positivity
  have hσ1 : σ ≤ 1 := by rw [hσdef]; exact Real.rpow_le_one hs.le hs1 (by norm_num)
  have e1 : s = σ^6 := by
    rw [hσdef, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have e2 : s^(5/6:ℝ) = σ^5 := by
    rw [hσdef, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have h2 := h1 (θ₀/4*σ) (by positivity) (by nlinarith)
  rw [e2]
  calc c/linI*(θ₀/4)^5*σ^5 = c/linI*(θ₀/4*σ)^5 := by ring
    _ ≤ priceP (4*(θ₀/4*σ)^6) - sharpC := h2
    _ ≤ priceP s - sharpC := by
        refine sub_le_sub_right (priceP_mono (mem_Ici.mpr (by positivity))
          (mem_Ici.mpr hs.le) ?_) _
        rw [e1, mul_pow, div_pow]
        have h3 : θ₀^6 ≤ 1 := pow_le_one₀ hθ₀.le hθ₀1
        have h4 : 0 < σ^6 := by positivity
        nlinarith

end OracleCount.Budget
