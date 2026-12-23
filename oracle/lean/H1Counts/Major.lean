module

public import H1Counts.Charge
public import Count.UpperScale

/-! One integrable bound for the occupied counts of all partitions. A failed
parent cell with infimum λ > 0 has n · loss > λ, which pays for the typical
part of its children. The rest is paid by fourth moments, or by the variation
of f. No lower bound for f is used. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n d p q J : ℕ} {T : ℝ}

/-- Infimum on a parent cell relative to its level. -/
def level' (f : ℝ → ℝ) (d p q : ℕ) : ℝ := cellMin f (d+p) q * √((2:ℝ)^p)

def Hard (f : ℝ → ℝ) (d p q : ℕ) : Prop := 1 ≤ level' f d p q ∧ Tame f (d+p) q

def rate (f : ℝ → ℝ) (d p q : ℕ) : ℝ := if Hard f d p q then 1/√(level' f d p q)^3 else 1

def H1Counts.share (f : ℝ → ℝ) (d p q : ℕ) (K : ℝ) : ℝ :=
  if Hard f d p q then K^4/√(level' f d p q)^3 else K

open H1Counts (phi share)

/-- Deterministic cost of a cell in expectation. -/
theorem Dens.rate_le (hD : Dens f g) (hT : 0 < T) (hd : (2:ℝ)^d ≤ 2*T) (hq : q < 2^(d+p)) :
    T/√((2:ℝ)^p)*rate f d p q ≤
      4*T^2*(phi (level' f d p q)*cellInt f (fun _ => 1) (d+p) q) +
      T*√T*(cellInt f (fun x => |g x|) (d+p) q + cellInt f (fun _ => 1) (d+p) q) := by
  let s := √((2:ℝ)^p)
  have hs : 0 < s := by positivity
  have hs2 : s^2 = (2:ℝ)^p := sq_sqrt (by positivity)
  let W := cellInt f (fun _ => 1) (d+p) q
  let V := cellInt f (fun x => |g x|) (d+p) q
  have hW : 0 ≤ W := cellInt_nonneg hD.cont (fun _ => zero_le_one) _ _
  have hV : 0 ≤ V := cellInt_nonneg hD.cont (fun _ => abs_nonneg _) _ _
  have hlam := hD.cellMin_nonneg (d+p) q
  have hr : 0 ≤ level' f d p q := mul_nonneg hlam hs.le
  have hφ := phi_nonneg hr
  have h1 {Y : ℝ} (hY : 0 ≤ Y) (h : width (d+p) ≤ Y) : 1 ≤ 2*T*s^2*Y := by
    have h2 := width_mul (d+p)
    push_cast at h2
    rw [pow_add] at h2
    rw [← h2, hs2]
    have := width_pos (d+p)
    gcongr
  change T/s*_ ≤ 4*T^2*(_*W) + T*√T*(V+W)
  by_cases ht : Tame f (d+p) q
  · have h2 := h1 (by positivity) (hD.width_le hq ht)
    have h3 : 0 ≤ T*√T*(V+W) := by positivity
    have h0 : 0 ≤ rate f d p q := by unfold rate; split_ifs <;> positivity
    have h4 : rate f d p q * level' f d p q = phi (level' f d p q) := by
      unfold rate phi
      by_cases h5 : 1 ≤ level' f d p q
      · rw [ite_eq_left (show Hard f d p q from ⟨h5, ht⟩), ite_eq_right h5.not_gt]
        have h6 : 0 < √(level' f d p q) := by positivity
        nth_rw 2 [← sq_sqrt hr]
        field_simp
      · rw [ite_eq_right (fun h : Hard f d p q => h5 h.1), ite_eq_left (not_le.mp h5), one_mul]
    calc T/s*rate f d p q ≤ T/s*rate f d p q*(2*T*s^2*(2*cellMin f (d+p) q*W)) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = 4*T^2*((rate f d p q*level' f d p q)*W) := by
          change _ = 4*T^2*((_*(cellMin f (d+p) q*s))*W); field_simp; ring
      _ = 4*T^2*(phi (level' f d p q)*W) := by rw [h4]
      _ ≤ _ := le_add_of_nonneg_right h3
  · have h2 := h1 (by positivity) (hD.wild hq ht)
    change 1 ≤ 2*T*s^2*(2*V*W) at h2
    have h0 : rate f d p q = 1 := ite_eq_right fun h : Hard f d p q => ht h.2
    have h3 : 1 ≤ √T*s*(V+W) := by
      refine (one_le_sq_iff₀ (by positivity)).mp ?_
      rw [mul_pow, mul_pow, sq_sqrt hT.le]
      refine h2.trans ?_
      have : 4*V*W ≤ (V+W)^2 := by nlinarith [sq_nonneg (V-W)]
      have h5 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ T*s^2)
      linarith
    rw [h0, mul_one]
    calc T/s ≤ T/s*(√T*s*(V+W)) := le_mul_of_one_le_right (by positivity) h3
      _ = T*√T*(V+W) := by field_simp
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- A child of a failed parent is paid by moments and by the parent's loss. -/
theorem share_le {l K : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hl : 0 ≤ l) (h0 : 0 ≤ cellMin f (d+p) q)
    (hf : ¬ (0 < cellMin f (d+p) q ∧ l ≤ cellMin f (d+p) q)) :
    T/√((2:ℝ)^p)*K ≤ T/√((2:ℝ)^p)*share f d p q K + T*(phi (level' f d p q)*l) := by
  have hs : 0 < √((2:ℝ)^p) := by positivity
  have hr : 0 ≤ level' f d p q := mul_nonneg h0 hs.le
  have hφ := phi_nonneg hr
  by_cases h : Hard f d p q
  · have h1 := h.1
    rw [share, ite_eq_left h]
    have hlam : 0 < cellMin f (d+p) q := by
      rcases h0.eq_or_lt with h2 | h2
      · unfold level' at h1; rw [← h2, zero_mul] at h1; linarith
      · exact h2
    have hll : cellMin f (d+p) q < l := lt_of_not_ge fun h2 => hf ⟨hlam, h2⟩
    set r := level' f d p q with hrdef
    have hr0 : 0 < √r := by positivity
    have h3 : K ≤ √r + K^4/√r^3 := by
      by_cases h4 : K ≤ √r
      · linarith [show 0 ≤ K^4/√r^3 by positivity]
      · have h5 : √r^3 ≤ K^3 := pow_le_pow_left₀ hr0.le (not_le.mp h4).le 3
        have h6 : K ≤ K^4/√r^3 := by
          rw [le_div_iff₀ (by positivity)]
          calc K*√r^3 ≤ K*K^3 := by gcongr
            _ = K^4 := by ring
        linarith
    have h7 : T/√((2:ℝ)^p)*√r = T*(phi r*cellMin f (d+p) q) := by
      rw [phi, ite_eq_right h1.not_gt]
      have : cellMin f (d+p) q = √r^2/√((2:ℝ)^p) := by
        rw [sq_sqrt hr, hrdef, level']; field_simp
      rw [this]; field_simp
    calc _ ≤ T/√((2:ℝ)^p)*(√r + K^4/√r^3) := by gcongr
      _ = T/√((2:ℝ)^p)*(K^4/√r^3) + T*(phi r*cellMin f (d+p) q) := by rw [mul_add, h7]; ring
      _ ≤ _ := by gcongr
  · rw [share, ite_eq_right h]
    exact le_add_of_nonneg_right (by positivity)

theorem depth_le (hT : 0 < T) (h : (2:ℝ)^J ≤ T^3) : (J:ℝ) ≤ 10*√T := by
  have h1 : (1+(1/10:ℝ)*J)^6 ≤ (√T)^6 := by
    have h2 : 1+(J:ℝ)*(1/10) ≤ (1+1/10:ℝ)^J := one_add_mul_le_pow (by norm_num) J
    calc (1+(1/10:ℝ)*J)^6 ≤ ((1+1/10:ℝ)^J)^6 := by gcongr; linarith
      _ = ((1+1/10:ℝ)^6)^J := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ 2^J := by gcongr; norm_num
      _ ≤ T^3 := h
      _ = (√T)^6 := by rw [show (√T)^6 = ((√T)^2)^3 by ring, sq_sqrt hT.le]
  have := le_of_pow_le_pow_left₀ (by norm_num) (sqrt_nonneg T) h1
  linarith

end OracleCount
