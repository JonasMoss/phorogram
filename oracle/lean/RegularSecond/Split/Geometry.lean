module
public import RegularSecond.Modulus.Level
public import RegularSecond.Split.LensDef

/-! # The scales in a separating stage

For fixed tolerance and fixed perturbation sizes, the quadratic
background at the nominal count has exponent 3/4. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineFormula LineValues
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

variable {N : ℕ} {A D d η ε T : ℝ}

def excess (A : ℝ) (N : ℕ) (h : ℝ) := lead A N h - A/(4*N^2)
def point (m : ℕ) (z : ℝ) := 1/((m:ℝ)+z)

structure Geometry (N : ℕ) (A D d η ε T : ℝ) : Prop where
  pos : 2 ≤ N
  inner : ∃ S : Finset ℕ, N ∈ S ∧ (N:ℝ)^(3/4-d) ≤ S.card ∧ ∀ m ∈ S, 0 < m ∧
    ∀ z ∈ Icc (0:ℝ) 1, Win N (point m z) ∧ band N η (point m z) ∧ excess A N (point m z) ≤ ε*LineValues.scale N
  outer : ∃ S : Finset ℕ, (S.card:ℝ) ≤ (N:ℝ)^(3/4+d) ∧ ∀ h, Win N h →
    excess A N h ≤ 100*D*LineValues.scale N → band N η h ∧
      ∃ m ∈ S, (m:ℝ) ≤ 1/h ∧ 1/h < m+1
  tiny : ∃ S : Finset ℕ, log S.card ≤ d * log N ∧ ∀ h, Win N h →
    |1/h - N| ≤ T → ∃ m ∈ S, (m:ℝ) ≤ 1/h ∧ 1/h < m+1

private theorem quadratic (hA : 0 < A) (hn : 0 < N) (hw : Win N h) :
    A*(1/h-N)^2/(24*N^4) ≤ excess A N h ∧ excess A N h ≤ A*(1/h-N)^2/N^4 := by
  obtain ⟨hh,_,_,hl,hu⟩ := hw.bounds
  have hN : (0:ℝ) < N := by positivity
  have e : excess A N h = A*(1/h-N)^2/N^4 * (N*h*(N*h+2)/12) := by
    rw [excess,lead_sub hn hh]; field_simp; ring
  have h0 : 0 ≤ A*(1/h-N)^2/N^4 := by positivity
  rw [e]
  constructor
  · rw [show A*(1/h-N)^2/(24*N^4) = A*(1/h-N)^2/N^4 * (1/24) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) h0
  · exact mul_le_of_le_one_right h0 (by nlinarith)

/-- Cells meeting an interval of radius x. -/
private theorem cells (N : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ S : Finset ℕ, (S.card:ℝ) ≤ 2*x+4 ∧ ∀ h, Win N h →
      |1/h-N| ≤ x → ∃ m ∈ S, (m:ℝ) ≤ 1/h ∧ 1/h < m+1 := by
  let k := ⌈x⌉₊
  refine ⟨Finset.Icc (N-k) (N+k),?_,?_⟩
  · rw [Nat.card_Icc]
    have ht : N+k+1-(N-k) ≤ 2*k+1 := by omega
    have hc : (k:ℝ) < x+1 := Nat.ceil_lt_add_one hx.le
    exact (Nat.cast_le.mpr ht).trans (by push_cast; linarith)
  intro h hw hb
  have := hw.1
  obtain ⟨ha,hu⟩ := abs_le.mp hb
  have hk : x ≤ k := Nat.le_ceil _
  refine ⟨⌊1/h⌋₊,Finset.mem_Icc.mpr ⟨?_,?_⟩,Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  · apply Nat.le_floor
    rcases le_total k N with hl|hl
    · rw [Nat.cast_sub hl];linarith
    · rw [Nat.sub_eq_zero_of_le hl,Nat.cast_zero];positivity
  · exact Nat.floor_le_of_le (by push_cast; linarith)

theorem geometry (hA : 0 < A) (hD : 0 < D) (hd : 0 < d) (hd' : d ≤ 1/8)
    (he : 0 < ε) (hk : 0 < η) (hT : 0 < T) :
    ∀ᶠ N : ℕ in atTop, Geometry N A D d η ε T := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hr := (tendsto_rpow_neg_atTop (show 0 < 1-(3/4+d) by linarith)).comp ht
  have hu := (tendsto_rpow_atTop (show 0 < 3/4+d by linarith)).comp ht
  have hl := tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop 2, hu.eventually_ge_atTop 8,
    hr.eventually_le_const (show 0 < min (η/2) (1/20) by positivity),
    (tendsto_sqrt_atTop.comp hl).eventually_ge_atTop (4*A/ε),
    ht.eventually (Modulus.log_small (38400*D/A) (show 0 < 2*d by positivity)),
    hl.eventually_ge_atTop (log (2*T+4)/d)] with N hn hr8 hr' hl' hg ht'
  simp only [Function.comp_apply] at *
  have hn0 : 0 < N := by omega
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' : (0:ℝ) < N := by positivity
  let r := (N:ℝ)^(3/4:ℝ)
  let s := (N:ℝ)^(3/4+d)
  have hr1 : 1 ≤ r := one_le_rpow hn1 (by norm_num)
  have hrs : r ≤ s := rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hs : s ≤ min (η/2) (1/20)*N := by
    have h : s = (N:ℝ)^(-(1-(3/4+d)))*(N:ℝ) := by
      rw [← rpow_add_one hn'.ne', show -(1-(3/4+d))+1 = 3/4+d by ring]
    rw [h];gcongr
  have hη := hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le)
  have h10 := hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le)
  have hr2 : r^2 = N*√(N:ℝ) := by
    unfold r
    rw [← rpow_natCast ((N:ℝ)^_),← rpow_mul hn'.le,sqrt_eq_rpow,
      ← rpow_one_add' hn'.le (by norm_num : 1+(1/2:ℝ) ≠ 0)]
    norm_num
  have hz : LineValues.scale N = √(N:ℝ)*√(log N)/N^3 := by rw [LineValues.scale,sqrt_mul hn'.le]
  refine ⟨hn,?_,?_,?_⟩
  · refine ⟨Finset.Icc N (N+⌊r⌋₊),Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,?_,?_⟩
    · rw [Nat.card_Icc,show N+⌊r⌋₊+1-N = ⌊r⌋₊+1 by omega,Nat.cast_add,Nat.cast_one]
      exact (rpow_le_rpow_of_exponent_le hn1 (show 3/4-d ≤ 3/4 by linarith)).trans
        (Nat.lt_floor_add_one r).le
    intro m hm
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
    refine ⟨by omega, fun z z' => ?_⟩
    have hm1 : (N:ℝ) ≤ m := by exact_mod_cast h1
    have hm2 : (m:ℝ) ≤ N+r :=
      (Nat.cast_le.mpr h2).trans (by rw [Nat.cast_add];gcongr; exact Nat.floor_le (by linarith))
    have hh : 0 < point m z := by unfold point; have := z'.1;have : 0 < m := (by omega);positivity
    have hx : |1/point m z - N| ≤ r+1 := by
      rw [point,one_div_one_div,abs_le]; constructor <;> linarith [z'.1,z'.2]
    have hw : Win N (point m z) := ⟨hh,by linarith⟩
    refine ⟨hw,by unfold band;linarith,(quadratic hA hn0 hw).2.trans ?_⟩
    have hx' : (1/point m z - N)^2 ≤ 4 * r^2 := by
      rw [← sq_abs];exact (pow_le_pow_left₀ (abs_nonneg _) (show |1/point m z - N| ≤ 2*r by linarith) 2).trans_eq (by ring)
    calc
      _ ≤ A*(4*r^2)/N^4 := by gcongr
      _ = (4*A)*√(N:ℝ)/N^3 := by rw [hr2];field_simp
      _ ≤ (ε*√(log (N:ℝ)))*√(N:ℝ)/N^3 := by
        rw [div_le_iff₀ he] at hl';gcongr ?_ * _ / _;linarith
      _ = _ := by rw [hz];ring
  · have hs8 : 8 ≤ s := hr8
    obtain ⟨S,hS,hh⟩ := cells N (show 0 < s/4 by linarith)
    refine ⟨S,hS.trans (show 2*(s/4)+4 ≤ s by linarith),fun h hw hl => ?_⟩
    have hq := (quadratic hA hn0 hw).1.trans hl
    have hb : |1/h-N| ≤ s/4 := by
      apply le_of_sq_le_sq _ (by linarith)
      rw [sq_abs]
      have h : s^2 = r^2*(N:ℝ)^(2*d) := by
        unfold s r; rw [rpow_add hn',mul_pow,← rpow_natCast ((N:ℝ)^d),← rpow_mul hn'.le]
        push_cast;rw [mul_comm d]
      rw [div_pow,h,hr2]
      rw [hz,div_le_iff₀ (by positivity)] at hq
      calc
        _ ≤ 100*D*(√(N:ℝ)*√(log N)/N^3)*(24*(N:ℝ)^4)/A := by
          rw [le_div_iff₀ hA,mul_comm];exact hq
        _ ≤ (N*√(N:ℝ)) * (38400*D/A*√(log N))/4^2 := by
          field_simp;exact le_of_eq (by ring)
        _ ≤ _ := by gcongr
    exact ⟨by unfold band;linarith,hh h hw hb⟩
  · obtain ⟨S,hS,hh⟩ := cells N hT
    refine ⟨S,?_,hh⟩
    rw [div_le_iff₀ hd] at ht'
    rcases Nat.eq_zero_or_pos S.card with h|h
    · rw [h,Nat.cast_zero,log_zero];exact mul_nonneg hd.le (log_nonneg hn1)
    · exact (log_le_log (by positivity) hS).trans (by linarith)

end OracleCount.RegularSecond.Split
