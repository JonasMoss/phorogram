module

public import CountClt.WaveHalf
import Mathlib.Tactic

/-! # The number of bins in a half wave

`half_wave` bounds the up-crossings in a half cell by (T/R) times a variable with bounded mean plus
the energy of the fitted curve. The constants do not depend on R. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {T lo hi Λ u v m θ : ℝ}

/-- Bound for the mean of Θ. -/
def thetaMean : ℝ :=
  1 + Tube.momentBound 2 3 2 + 256 * Tube.momentBound 2 1 4 + windowBound 18

/-- Factor of Θ in the count of a half wave. -/
def waveA (lo hi : ℝ) : ℝ := 2*(36*(1 + 120*hi/lo) + 1)

/-- Factor of the energy in the count of a half wave. -/
def waveB (lo hi : ℝ) : ℝ := 2*(4*(1 + 120*hi/lo) + 120)/lo

theorem momentBound_scale (C A : ℝ) (k : ℕ) :
    Tube.momentBound C A k = A^k * Tube.momentBound C 1 k := by
  unfold Tube.momentBound
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by unfold Tube.momentTerm; ring

/-- A point lies in at most one cell. -/
theorem cell_unique {p : ℕ → ℝ} (hp : Monotone p) (N : Finset ℕ) (x : ℝ) :
    (N.filter fun j => x ∈ Ico (p j) (p (j+1))).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj => ?_
  have h1 := (Finset.mem_filter.mp hi).2
  have h2 := (Finset.mem_filter.mp hj).2
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (h1.2.trans_le (hp h)) h2.1.not_gt
  · exact h
  · exact absurd (h2.2.trans_le (hp h)) h1.1.not_gt

/-- The sum of the counts over the pieces that the observations meet. -/
theorem met_sum {N : ℕ} {c V E : ℕ → ℝ} {M : Finset ℕ} {D K B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hM : M ⊆ Finset.range N) (h0 : ∀ j ∈ Finset.range N, j ∉ M → c j = 0)
    (hV : ∀ j, 0 ≤ V j) (hE : ∀ j, 0 ≤ E j)
    (h : ∀ j ∈ Finset.range N, c j ≤ D*(K + V j + B*E j)) :
    ∑ j ∈ Finset.range N, c j ≤
      D*(M.card*K + ∑ j ∈ Finset.range N, V j + B*∑ j ∈ Finset.range N, E j) := by
  rw [← Finset.sum_subset hM h0]
  refine (Finset.sum_le_sum fun j hj => h j (hM hj)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum]
  gcongr
  · exact fun j _ _ => hV j
  · exact fun j _ _ => hE j

/-- **Few bins in a half wave.** -/
theorem half_wave (h : Bounds f lo hi Λ) (hf : Continuous f) {R : ℕ} (hR : 1 ≤ R)
    (hT : 2*(R:ℝ)^16 ≤ T) (hn : (n:ℝ) = T^3)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hsl : MinSlope (lawTime ν) (lo/2)) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hm : ∫ x in u..v, f x = m) (hm1 : 1/2 ≤ T*m) (hm2 : T*m ≤ 1) (hθ : |θ| = (R:ℝ)^16/T)
    (hν : ∀ l r, u ≤ l → l ≤ r → r ≤ v →
      lawTime ν r - lawTime ν l = (1+θ)*∫ x in l..r, f x) :
    ∃ Θ : Batch → ℝ, Integrable Θ (poissonSample ν n) ∧ (∀ w, 0 ≤ Θ w) ∧
      (∫ w, Θ w ∂poissonSample ν n) ≤ thetaMean ∧
      ∀ᵐ w ∂poissonSample ν n, ∀ (g e : ℝ → ℝ) s k C, Integrable g →
        Integrable (fun x => g x ^ 2) → Integrable e → Integrable (fun x => e x ^ 2) →
        (∀ l r, u ≤ l → l ≤ r → r ≤ v →
          ∫ x in l..r, g x = (∫ x in l..r, e x) - θ*∫ x in l..r, f x) →
        (∀ l r, u ≤ l → l ≤ r → r ≤ v →
          ∫ x in l..r, g x ^ 2 ≤ 2*(∫ x in l..r, e x ^ 2) + 2*θ^2*∫ x in l..r, f x ^ 2) →
        (∀ u, UpSet (lawTime ν) n C w (timeCurve (lawTime ν) g n) u s k) →
          ((s.filter fun t => t ∈ Ico u v).card:ℝ) ≤
            T/R*(waveA lo hi * Θ w + waveB lo hi * (n * ∫ x in u..v, e x ^ 2)) := by
  classical
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  set ρ : ℝ := (R:ℝ) with hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ16 : 1 ≤ ρ^16 := one_le_pow₀ hR'
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlo := h.lo_pos
  have hhi : 0 < hi := hlo.trans_le ((h.low 0 (by simp)).trans (h.high 0 (by simp)))
  have hm0 : 0 < m := pos_of_mul_pos_right (by linarith : 0 < T*m) hT0.le
  have hθ1 : |θ| ≤ 1/2 := by rw [hθ, div_le_iff₀ hT0]; linarith
  have hθa := (abs_le.mp hθ1).1
  have hθb := (abs_le.mp hθ1).2
  have hI (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  have hsub (a b : ℝ) : ∫ x in a..b, f x = (∫ x in u..b, f x) - ∫ x in u..a, f x :=
    (intervalIntegral.integral_interval_sub_left (hI _ _) (hI _ _)).symm
  have hF0 {a b : ℝ} (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) : 0 ≤ ∫ x in a..b, f x :=
    le_trans (mul_nonneg hlo.le (sub_nonneg.mpr hab))
      (h.mass hf (hu.trans ha) hab (hb.trans hv)).1
  -- the noise in the half cell
  obtain ⟨O, hO, hOw⟩ := exists_noise_small ν (A := 3) (p := u) (q := v) hT1 hn
    (hsl.lt hu huv hv) (by
      rw [hν u v le_rfl huv.le le_rfl, hm]
      have h1 : √(2*(T*((1+θ)*m))) ≤ 2 := by
        rw [Real.sqrt_le_left zero_le_two]
        nlinarith
      have h2 : 1/T ≤ 1 := (div_le_one hT0).mpr hT1
      linarith)
  -- the noise in the short windows
  have hJ1 : 0 < R^8 := pow_pos hR 8
  have c1 : ((R^8:ℕ):ℝ) = ρ^8 := by push_cast; rfl
  obtain ⟨p, hpm, hp0, hpJ, hpI, hpF⟩ := mass_grid h hf hu huv hv hm hJ1
  rw [c1] at hpF
  have hstep (i : ℕ) (hi : i < R^8) : p i < p (i+1) := by
    refine (hpm (Nat.le_succ i)).lt_of_ne fun h1 => ?_
    have h2 := hpF i hi.le
    rw [h1, hpF (i+1) hi] at h2
    have h3 : m/ρ^8 = 0 := by push_cast at h2; linear_combination h2
    exact (div_pos hm0 (by positivity)).ne' h3
  have hwin (i : ℕ) (hi : i < R^8) : ∫ x in p i..p (i+2), f x ≤ 2*m/ρ^8 := by
    rw [hsub, hpF i hi.le]
    have h0 : 0 < m/ρ^8 := div_pos hm0 (by positivity)
    rcases Nat.lt_or_ge (i+1) (R^8) with h1 | h1
    · rw [hpF (i+2) h1]; push_cast; exact le_of_eq (by ring)
    · have h2 : i+1 = R^8 := le_antisymm hi h1
      rw [hpJ (i+2) (by omega), ← hpJ (i+1) h1, hpF (i+1) hi]
      push_cast
      have : (i+1:ℝ)/ρ^8*m - i/ρ^8*m = m/ρ^8 := by ring
      rw [this, mul_div_assoc]; linarith
  have hshort (i : ℕ) (hi : i < R^8) := exists_noise_small ν (A := 4/ρ^4) (p := p i)
    (q := p (i+2)) hT1 hn (hsl.lt (hu.trans (hpI i).1) ((hstep i hi).trans_le (hpm (by omega)))
      ((hpI _).2.trans hv)) (by
      rw [hν _ _ (hpI i).1 (hpm (by omega)) (hpI _).2]
      have h0 := hF0 (hpI i).1 (hpm (by omega : i ≤ i+2)) (hpI _).2
      have h1 : √(2*(T*((1+θ)*∫ x in p i..p (i+2), f x))) ≤ 3/ρ^4 := by
        rw [Real.sqrt_le_left (by positivity)]
        calc 2*(T*((1+θ)*∫ x in p i..p (i+2), f x)) ≤ 2*(T*((1+1/2)*(2*m/ρ^8))) := by
              gcongr; exact hwin i hi
          _ = 6*(T*m)/ρ^8 := by ring
          _ ≤ 6*1/ρ^8 := by gcongr
          _ ≤ 9/ρ^8 := by gcongr; norm_num
          _ = _ := by ring
      have h2 : 1/T ≤ 1/ρ^4 := one_div_le_one_div_of_le (by positivity)
        ((pow_le_pow_right₀ hR' (by norm_num : 4 ≤ 16)).trans (by linarith))
      calc _ ≤ 3/ρ^4 + 1/ρ^4 := add_le_add h1 h2
        _ = _ := by ring)
  choose! U hU hUw using hshort
  -- the pieces
  have hJ2 : 0 < R^32 := pow_pos hR 32
  have c2 : ((R^32:ℕ):ℝ) = ρ^32 := by push_cast; rfl
  obtain ⟨y, hym, hy0, hyJ, hyI, hyF⟩ := mass_grid h hf hu huv hv hm hJ2
  rw [c2] at hyF
  have hyF' (j : ℕ) (hj : j < R^32) : ∫ x in y j..y (j+1), f x = m/ρ^32 := by
    rw [hsub, hyF j hj.le, hyF (j+1) hj]; push_cast; ring
  have hpiece (j : ℕ) (hj : j < R^32) := piece_count (n := n) (T := T) (D := 2/ρ^16) ν hsl hT0.le
    (by positivity) (hu.trans (hyI j).1) (hym (Nat.le_succ j)) ((hyI _).2.trans hv) (by
      rw [hν _ _ (hyI j).1 (hym (Nat.le_succ j)) (hyI _).2, hyF' j hj, hn]
      have h1 : 4*ρ^32 ≤ T^2 := by
        calc 4*ρ^32 = (2*ρ^16)^2 := by ring
          _ ≤ _ := by gcongr
      calc 1 = 4*ρ^32*(1/2)*(1/2)/ρ^32 := by field_simp; norm_num
        _ ≤ T^2*(1+θ)*(T*m)/ρ^32 := by
          gcongr
          all_goals first | linarith | exact mul_nonneg (sq_nonneg T) (by linarith)
        _ = _ := by ring) (by
      rw [hν _ _ (hyI j).1 (hym (Nat.le_succ j)) (hyI _).2, hyF' j hj, hn]
      calc T^3*((1+θ)*(m/ρ^32)) = T^2*((1+θ)*(T*m)/ρ^32) := by ring
        _ ≤ T^2*(4*1/ρ^32) := by gcongr; linarith
        _ = _ := by ring)
  choose! V hV hVw using hpiece
  let U4 (w : Batch) : ℝ := ∑ i ∈ Finset.range (R^8), U i w ^ 4
  let V18 (w : Batch) : ℝ := ∑ j ∈ Finset.range (R^32), V j w ^ 18
  have hU4 (w) : 0 ≤ U4 w := Finset.sum_nonneg fun i _ => by positivity
  have hV18 (w) : 0 ≤ V18 w := Finset.sum_nonneg fun i _ => by positivity
  have iU : Integrable U4 (poissonSample ν n) :=
    integrable_finsetSum _ fun i hi => (hU i (Finset.mem_range.mp hi)).int 4
  have iV : Integrable V18 (poissonSample ν n) :=
    integrable_finsetSum _ fun i hi => (hV i (Finset.mem_range.mp hi)).int 18
  let Θ (w : Batch) : ℝ := 1 + O w ^ 2 + ρ^8*U4 w + 1/ρ^32*V18 w
  have i1 : Integrable (fun w => 1 + O w ^ 2) (poissonSample ν n) :=
    (integrable_const _).add (hO.int 2)
  have i2 : Integrable (fun w => 1 + O w ^ 2 + ρ^8*U4 w) (poissonSample ν n) :=
    i1.add (iU.const_mul _)
  have hΘ1 (w) : 1 ≤ Θ w := by
    have := hU4 w
    have := hV18 w
    have h1 : 0 ≤ O w ^ 2 + ρ^8*U4 w + 1/ρ^32*V18 w := by positivity
    simp only [Θ]; linarith
  refine ⟨Θ, i2.add (iV.const_mul _), fun w => zero_le_one.trans (hΘ1 w), ?_, ?_⟩
  · have e1 : ∫ w, U4 w ∂poissonSample ν n ≤ ρ^8*((4/ρ^4)^4*Tube.momentBound 2 1 4) := by
      simp only [U4]
      rw [integral_finsetSum _ fun i hi => (hU i (Finset.mem_range.mp hi)).int 4]
      refine (Finset.sum_le_sum fun i hi => (hU i (Finset.mem_range.mp hi)).le 4).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, c1, momentBound_scale]
    have e2 : ∫ w, V18 w ∂poissonSample ν n ≤ ρ^32*windowBound 18 := by
      simp only [V18]
      rw [integral_finsetSum _ fun i hi => (hV i (Finset.mem_range.mp hi)).int 18]
      refine (Finset.sum_le_sum fun i hi => (hV i (Finset.mem_range.mp hi)).le 18).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, c2]
    simp only [Θ]
    rw [integral_add i2 (iV.const_mul _), integral_add i1 (iU.const_mul _),
      integral_add (integrable_const _) (hO.int 2), integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have e3 : ρ^8*(ρ^8*((4/ρ^4)^4*Tube.momentBound 2 1 4)) = 256*Tube.momentBound 2 1 4 := by
      field_simp; ring
    have e4 : 1/ρ^32*(ρ^32*windowBound 18) = windowBound 18 := by field_simp
    have e5 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ ρ^8)
    have e6 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 1/ρ^32)
    have e7 := hO.le 2
    unfold thetaMean
    linarith
  have hUw' := (ae_ball_iff (to_countable (Iio (R^8)))).mpr hUw
  have hVw' := (ae_ball_iff (to_countable (Iio (R^32)))).mpr hVw
  filter_upwards [hOw, hUw', hVw', poissonSample_injective (μ := ν) n] with w hO1 hU1 hV1 hinj
  intro g e s k C hg hg2 he he2 hge hge2 hs
  set E := n * ∫ x in u..v, e x ^ 2 with hE
  have hE0 : 0 ≤ E := mul_nonneg (Nat.cast_nonneg n)
    (intervalIntegral.integral_nonneg_of_forall huv.le fun _ => sq_nonneg _)
  set sH := s.filter fun t => t ∈ Ico u v with hsH
  let M := (Finset.range (R^32)).filter
    fun j => (s.filter fun t => t ∈ Ico (y j) (y (j+1))).Nonempty
  -- the number of pieces that are met
  have hMcard : (M.card:ℝ) ≤ ρ^14*(36*Θ w + 4*(E/lo)) := by
    have hbase : 4 ≤ ρ^14*(4*Θ w) := by
      have : 1 ≤ ρ^14 := one_le_pow₀ hR'
      nlinarith [hΘ1 w]
    have hEl : 0 ≤ ρ^14*(4*(E/lo)) := by positivity
    have hΘ0 : 0 ≤ ρ^14*(32*Θ w) := by have := hΘ1 w; positivity
    have hin {j : ℕ} {t : ℝ} (ht : t ∈ s.filter fun t => t ∈ Ico (y j) (y (j+1))) : t ∈ sH := by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨h1, (hyI j).1.trans h2.1, h2.2.trans_le (hyI _).2⟩
    rcases Nat.lt_or_ge 2 sH.card with hc | hc
    swap
    · have h1 : M ⊆ sH.biUnion fun x => (Finset.range (R^32)).filter
          fun j => x ∈ Ico (y j) (y (j+1)) := fun j hj => by
        obtain ⟨hj1, t, ht⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_biUnion.mpr ⟨t, hin ht,
          Finset.mem_filter.mpr ⟨hj1, (Finset.mem_filter.mp ht).2⟩⟩
      have h2 := (Finset.card_le_card h1).trans
        (Finset.card_biUnion_le_card_mul _ _ 1 fun x _ => cell_unique hym _ x)
      have h3 : (M.card:ℝ) ≤ 2 := by exact_mod_cast h2.trans (by omega)
      linarith
    obtain ⟨a, ha, b, hb, x1, hx1, x2, -, g1, g2, g3⟩ := knot_span hc
      (fun t ht => (hs 0).left t (Finset.mem_filter.mp ht).1)
      fun t ht y hy => (hs 0).order t (Finset.mem_filter.mp ht).1 y (Finset.mem_filter.mp hy).1
    obtain ⟨ha1, -⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    have hka : u ≤ k a := (Finset.mem_filter.mp hx1).2.1.trans g1
    have hkb : k b < v := ((hs 0).left b hb1).trans_lt hb2.2
    set r := T*∫ x in k a..k b, f x with hr
    have hr0 : 0 ≤ r := mul_nonneg hT0.le (hF0 hka g2 hkb.le)
    have drift {N : ℝ} (hN : |(cnt w (k a) (k b) : ℝ) -
        n*(lawTime ν (k b) - lawTime ν (k a))| ≤ 2*T*N + 1) :
        3/4*(ρ^16*r) ≤ 2*N + 2/T + E/lo/ρ^16 := by
      have := knot_drift h hf hT0 hn (by positivity) hθ hu hv hinj hsl hν hg he he2 hge hs
        ha1 hb1 hka g2 hkb.le hN
      rw [← hr, ← hE] at this
      have h1 : T*(3/4*(ρ^16*r)) ≤ T*(2*N + 2/T + E/lo/ρ^16) := by
        have e1 : T*(2*N + 2/T + E/lo/ρ^16) = 2*T*N + 2 + T*(E/(lo*ρ^16)) := by field_simp
        rw [e1]; linarith
      exact le_of_mul_le_mul_left h1 hT0
    have hsmall : ρ^16*r ≤ 1/ρ^2*(16*(1 + O w^2 + ρ^8*U4 w) + 2*(E/lo)) := by
      refine span_small hR' (hU4 w) (by positivity)
        (one_div_le_one_div_of_le (by positivity)
          ((pow_le_pow_right₀ hR' (by norm_num : 2 ≤ 16)).trans (by linarith)))
        (fun hrs => ?_) (drift (hO1 _ _ hka g2 hkb.le))
      obtain ⟨i, hi, hi1, hi2⟩ := exists_cell (t := p) (N := R^8) (y := k a) (hp0.trans_le hka)
        ((g2.trans_lt hkb).trans_eq (hpJ _ le_rfl).symm)
      have hkb2 : k b ≤ p (i+2) := by
        rcases Nat.lt_or_ge (i+1) (R^8) with h1 | h1
        · refine mass_back h hf hu hv hkb.le (hpI _).1 ?_
          have h2 := hF0 hka hi2.le (hpI _).2
          rw [hsub, hpF (i+1) hi] at h2
          have h3 : ∫ x in k a..k b, f x ≤ m/ρ^8 := by
            refine le_of_mul_le_mul_left ?_ hT0
            calc _ ≤ 1/(2*ρ^8) := hrs
              _ = 1/2/ρ^8 := by field_simp
              _ ≤ T*m/ρ^8 := by gcongr
              _ = _ := by ring
          rw [hsub] at h3
          rw [hpF (i+2) h1]
          push_cast at h2 ⊢
          have h4 : ((i:ℝ)+2)/ρ^8*m = (i+1)/ρ^8*m + m/ρ^8 := by ring
          linarith
        · rw [hpJ (i+2) (by omega)]; exact hkb.le
      have h1 := drift (hU1 i hi _ _ hi1 g2 hkb2)
      have h2 := young_four (U := U i w) (a := 1/ρ^2) (by positivity) ((hU i hi).nonneg w)
      have h3 : U i w ^ 4/(1/ρ^2)^3 = ρ^6*U i w ^ 4 := by field_simp
      have h4 : U i w ^ 4 ≤ U4 w :=
        Finset.single_le_sum (f := fun i => U i w ^ 4) (fun i _ => by positivity)
          (Finset.mem_range.mpr hi)
      have h5 : ρ^6*U i w ^ 4 ≤ ρ^6*U4 w := by gcongr
      rw [h3] at h2
      linarith
    let N := (Finset.range (R^32)).filter
      fun j => ∃ t, k a ≤ t ∧ t ≤ k b ∧ t ∈ Ico (y j) (y (j+1))
    have hMsub : M ⊆ ((Finset.range (R^32)).filter fun j => x1 ∈ Ico (y j) (y (j+1))) ∪
        ((Finset.range (R^32)).filter fun j => x2 ∈ Ico (y j) (y (j+1))) ∪ N := fun j hj => by
      obtain ⟨hj1, t, ht⟩ := Finset.mem_filter.mp hj
      have ht2 := (Finset.mem_filter.mp ht).2
      rcases g3 t (hin ht) with rfl | rfl | h1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj1, ht2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj1, ht2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj1, t, h1.1, h1.2, ht2⟩)
    have h1 : M.card ≤ 1 + 1 + N.card := (Finset.card_le_card hMsub).trans
      ((Finset.card_union_le _ _).trans (add_le_add_left ((Finset.card_union_le _ _).trans
        (add_le_add (cell_unique hym _ x1) (cell_unique hym _ x2))) _))
    have h2 : (N.card:ℝ) ≤ ρ^32/m*(∫ x in u..k b, f x) - ρ^32/m*(∫ x in u..k a, f x) + 2 := by
      refine card_between N ?_ fun j hj => ?_
      · have := hF0 hka g2 hkb.le
        rw [hsub] at this
        gcongr; linarith
      · obtain ⟨hj1, t, t1, t2, t3⟩ := Finset.mem_filter.mp hj
        have hj1 := Finset.mem_range.mp hj1
        have hut := (hyI j).1.trans t3.1
        have htv := t3.2.le.trans (hyI (j+1)).2
        have k1 := hF0 (hyI j).1 (t3.1.trans t2) hkb.le
        rw [hsub, hyF j hj1.le] at k1
        have k2 := (h.mass hf (hu.trans hka) (t1.trans t3.2.le) ((hyI _).2.trans hv)).1
        rw [hsub, hyF (j+1) hj1] at k2
        have k3 := mul_pos hlo (sub_pos.mpr (t1.trans_lt t3.2))
        push_cast at k2
        constructor
        · rw [div_mul_eq_mul_div, div_lt_iff₀ hm0]
          have : ((j:ℝ)+1)*m = ρ^32*(((j:ℝ)+1)/ρ^32*m) := by field_simp
          rw [this]; gcongr; linarith
        · rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
          have : (j:ℝ)*m = ρ^32*((j:ℝ)/ρ^32*m) := by field_simp
          rw [this]; gcongr; linarith
    have h3 : ρ^32/m*(∫ x in u..k b, f x) - ρ^32/m*(∫ x in u..k a, f x) ≤
        ρ^14*(32*(1 + O w^2 + ρ^8*U4 w) + 4*(E/lo)) := by
      calc _ = ρ^32*(r/(T*m)) := by rw [hr, hsub (k a) (k b)]; field_simp
        _ ≤ ρ^32*(2*r) := by
          gcongr
          rw [div_le_iff₀ (by linarith)]; nlinarith
        _ = 2*ρ^16*(ρ^16*r) := by ring
        _ ≤ 2*ρ^16*(1/ρ^2*(16*(1 + O w^2 + ρ^8*U4 w) + 2*(E/lo))) := by gcongr
        _ = _ := by field_simp; ring
    have h4 : (M.card:ℝ) ≤ 1 + 1 + N.card := by exact_mod_cast h1
    have h5 : ρ^14*(32*(1 + O w^2 + ρ^8*U4 w) + 4*(E/lo)) ≤ ρ^14*(32*Θ w + 4*(E/lo)) := by
      have : 0 ≤ 1/ρ^32*V18 w := mul_nonneg (by positivity) (hV18 w)
      gcongr
      simp only [Θ]; linarith
    linarith
  -- the sum over the pieces
  have hGj (j : ℕ) : 0 ≤ n * ∫ x in y j..y (j+1), e x ^ 2 := mul_nonneg (Nat.cast_nonneg n)
    (intervalIntegral.integral_nonneg_of_forall (hym (Nat.le_succ j)) fun _ => sq_nonneg _)
  have hsum := met_sum (N := R^32) (M := M) (D := T*(2/ρ^16)) (K := ρ*(1 + 120*hi/lo)) (B := 120/lo)
    (c := fun j => ((s.filter fun t => t ∈ Ico (y j) (y (j+1))).card:ℝ))
    (V := fun j => V j w ^ 18/ρ^17) (E := fun j => n * ∫ x in y j..y (j+1), e x ^ 2)
    (by positivity) (by positivity) (Finset.filter_subset _ _) (fun j hj hjM => by
      have : ¬ (s.filter fun t => t ∈ Ico (y j) (y (j+1))).Nonempty :=
        fun h1 => hjM (Finset.mem_filter.mpr ⟨hj, h1⟩)
      rw [Finset.not_nonempty_iff_eq_empty.mp this]; simp)
    (fun j => div_nonneg (Even.pow_nonneg (by decide) _) (by positivity)) hGj (fun j hj => by
      have hj := Finset.mem_range.mp hj
      refine (hV1 j hj g s k C hg hg2 hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have k1 := hge2 _ _ (hyI j).1 (hym (Nat.le_succ j)) (hyI (j+1)).2
      have k2 : ∫ x in y j..y (j+1), f x ^ 2 ≤ hi*(m/ρ^32) := by
        rw [← hyF' j hj, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (hym (Nat.le_succ j))
          ((hf.pow 2).intervalIntegrable _ _) ((hI _ _).const_mul _) fun x hx => ?_
        have hx1 : x ∈ Icc (0:ℝ) 1 :=
          ⟨hu.trans ((hyI j).1.trans hx.1), (hx.2.trans (hyI _).2).trans hv⟩
        rw [sq]
        exact mul_le_mul_of_nonneg_right (h.high x hx1) (hlo.le.trans (h.low x hx1))
      have k3 : n*(2*θ^2*∫ x in y j..y (j+1), f x ^ 2) ≤ 2*hi := by
        calc _ ≤ n*(2*θ^2*(hi*(m/ρ^32))) := by gcongr
          _ = 2*hi*(T*m) := by rw [← sq_abs θ, hθ, hn]; field_simp
          _ ≤ 2*hi*1 := by gcongr
          _ = _ := by ring
      have k4 := mul_le_mul_of_nonneg_left k1 (Nat.cast_nonneg (α := ℝ) n)
      have k5 : n * ∫ x in y j..y (j+1), g x ^ 2 ≤
          2*(n * ∫ x in y j..y (j+1), e x ^ 2) + 2*hi := by linarith
      have k6 := young_high hρ0 ((hV j hj).nonneg w) 17
      have k7 := mul_le_mul_of_nonneg_left k5 (by positivity : 0 ≤ 60/lo)
      have k8 : 30*(1/(lo/2)*(n * ∫ x in y j..y (j+1), g x ^ 2)) =
          60/lo*(n * ∫ x in y j..y (j+1), g x ^ 2) := by ring
      have k9 : 120*hi/lo ≤ ρ*(120*hi/lo) := le_mul_of_one_le_left (by positivity) hR'
      rw [k8]
      have k10 : 60/lo*(2*(n * ∫ x in y j..y (j+1), e x ^ 2) + 2*hi) =
          120/lo*(n * ∫ x in y j..y (j+1), e x ^ 2) + 120*hi/lo := by ring
      linarith)
  have hsE : ∑ j ∈ Finset.range (R^32), n * ∫ x in y j..y (j+1), e x ^ 2 = E := by
    rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals fun j _ =>
      he2.intervalIntegrable, hy0, hyJ _ le_rfl]
  have hsV : ∑ j ∈ Finset.range (R^32), V j w ^ 18/ρ^17 ≤ ρ^15*Θ w := by
    rw [← Finset.sum_div]
    have h1 : V18 w/ρ^17 = ρ^15*(1/ρ^32*V18 w) := by field_simp
    change V18 w/ρ^17 ≤ _
    rw [h1]
    have := hU4 w
    have : 0 ≤ 1 + O w^2 + ρ^8*U4 w := by positivity
    gcongr
    simp only [Θ]; linarith
  rw [hsE] at hsum
  refine (filter_cells s hy0 (hyJ _ le_rfl)).trans (hsum.trans ?_)
  have hρ15 : 1 ≤ ρ^15 := one_le_pow₀ hR'
  calc _ ≤ T*(2/ρ^16)*(ρ^14*(36*Θ w + 4*(E/lo))*(ρ*(1 + 120*hi/lo)) + ρ^15*Θ w +
        ρ^15*(120/lo*E)) := by
        have k1 : 0 ≤ 120/lo*E := mul_nonneg (by positivity) hE0
        have k2 : 120/lo*E ≤ ρ^15*(120/lo*E) := le_mul_of_one_le_left k1 hρ15
        have k3 : 0 ≤ ρ*(1 + 120*hi/lo) := by positivity
        have k4 := mul_le_mul_of_nonneg_right hMcard k3
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by unfold waveA waveB; field_simp; ring

end OracleCount.CLT
