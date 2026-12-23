module

public import PhiFinite.TwinPair
public import PhiFinite.KinkDefs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Pairs of nearly equal maxima are rare

Lemma 8(b) of `oracle/notes/phi-law-finite.md`. For twins i < j at a distance between D and 2D take
cells of about D²/c² length. `twin_pair`: the cells of i and j satisfy `PairEv`. By `pair_prob` and
a count of the pairs of cells such twins exist in a unit interval with probability at most C√D
(`scale_prob`). `twin_rare` is the sum over dyadic D. `calm_rare` bounds the probability of a large
step. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh hiding psum

/-- Twins with w are twins with every smaller w. -/
theorem Twin.mono {δ K w w' : ℝ} (h : w' ≤ w) {g : ℕ → ℝ} {i j : ℕ} (ht : Twin δ K w g i j) :
    Twin δ K w' g i j :=
  ⟨ht.1, h.trans ht.2.1, ht.2.2.1, fun t h1 h2 => ht.2.2.2 t h1 (h2.trans h)⟩

/-- The walks around the cells of two twins. -/
theorem twin_pair {δ K w B₀ : ℝ} {g : ℕ → ℝ} {i j m J J' : ℕ} (hδ : 0 < δ) (hK : 0 < K)
    (hm : 0 < m) (hme : Even m) (hμ : K*√δ*√m ≤ 1) (hB : 0 ≤ B₀)
    (hn : K*√δ*((j:ℝ)-i) ≤ B₀*√m) (hw : δ*(((j:ℝ)-i) + m*((J:ℝ)+4)) ≤ w)
    (hv : m*(j/m) = m*(i/m) + 4*m + m*J') (hJ : J ≤ i/m) (h : Twin δ K w g i j) :
    g ∈ PairEv m (m*(i/m)) (m*(j/m)) J J' (K*√δ*√m) (3*B₀+4) := by
  obtain ⟨hij, -, h1, h2⟩ := h
  have hη : 0 < √δ := Real.sqrt_pos.mpr hδ
  have hηδ : √δ*√δ = δ := Real.mul_self_sqrt hδ.le
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hm'
  have hrm : √(m:ℝ)*√m = m := Real.mul_self_sqrt hm'.le
  have hij' : (i:ℝ) < j := by exact_mod_cast hij
  set a := K*√δ with ha
  have ha0 : 0 < a := by positivity
  set n := (j:ℝ)-i
  have hn0 : 0 < n := sub_pos.mpr hij'
  have ham : a*m = a*√m*√m := by linear_combination (-a)*hrm
  set μ := a*√m
  have hμ0 : 0 ≤ μ := by positivity
  have h1' : |psum g j - psum g i| ≤ B₀*√m := by
    refine le_trans (le_of_mul_le_mul_left ?_ hη) hn
    calc _ ≤ K*(δ*n) := h1
      _ = _ := by rw [ha]; nth_rewrite 1 [← hηδ]; ring
  have h2' (t : ℕ) (ht : Even t) (x : ℝ) (hx : |(t:ℝ)-i| ≤ x) (hxw : δ*x ≤ w) :
      psum g t - psum g i ≤ B₀*√m + a*x := by
    have h3 : psum g t - psum g i ≤ a*n + a*|(t:ℝ)-i| := by
      refine le_of_mul_le_mul_left ?_ hη
      calc _ ≤ K*(δ*n + δ*|(t:ℝ)-i|) := h2 t ht ((by gcongr : δ*|(t:ℝ)-i| ≤ δ*x).trans hxw)
        _ = _ := by rw [ha]; nth_rewrite 1 2 [← hηδ]; ring
    have h4 : a*|(t:ℝ)-i| ≤ a*x := by gcongr
    linarith
  -- the cells
  have ei := Nat.div_add_mod i m
  have ej := Nat.div_add_mod j m
  have li := Nat.mod_lt i hm
  have lj := Nat.mod_lt j hm
  set k := i/m
  set k' := j/m
  have hi1 : m*k ≤ i := by omega
  have hi2 : i ≤ m*k+m := by omega
  have hj1 : m*k' ≤ j := by omega
  have hj2 : j ≤ m*k'+m := by omega
  have hi1' : (m:ℝ)*k ≤ i := by exact_mod_cast hi1
  have hi2' : (i:ℝ) ≤ m*k+m := by exact_mod_cast hi2
  have hj1' : (m:ℝ)*k' ≤ j := by exact_mod_cast hj1
  have hv' : (m:ℝ)*k' = m*k+4*m+m*J' := by exact_mod_cast hv
  set o := cellOsc m (m*k) g
  set o' := cellOsc m (m*k') g
  have ho : 0 ≤ o := cellOsc_nonneg _ _ _
  have ho' : 0 ≤ o' := cellOsc_nonneg _ _ _
  have oi (l : ℕ) (h3 : m*k ≤ l) (h4 : l ≤ m*k+4*m) : |psum g i - psum g l| ≤ o*√m :=
    cellOsc_le hi1 (by omega) h3 h4 hm
  have oj (l : ℕ) (h3 : m*k' ≤ l) (h4 : l ≤ m*k'+4*m) : |psum g j - psum g l| ≤ o'*√m :=
    cellOsc_le hj1 (by omega) h3 h4 hm
  have hmμ : μ*√m ≤ √m := mul_le_of_le_one_left hr.le hμ
  have hB' : 0 ≤ B₀*√m := by positivity
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun x hx => ?_, ?_⟩
  · have hx' := Finset.mem_Icc.mp hx
    have hxJ : (x:ℝ) ≤ J := by exact_mod_cast hx'.2
    have hxk : m*x ≤ m*k := Nat.mul_le_mul_left m (hx'.2.trans hJ)
    have hmx : (m:ℝ)*x ≤ m*J := by gcongr
    have h3 := h2' (m*k-m*x) ((hme.mul_right _).tsub (hme.mul_right _)) (m*x+m) (by
        rw [Nat.cast_sub hxk]; push_cast
        have : 0 ≤ (m:ℝ)*x := by positivity
        rw [abs_le]; constructor <;> linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) hδ.le) hw)
    have h4 := (abs_le.mp (oi (m*k) le_rfl (by omega))).2
    have e : a*(m*x+m) = μ*x*√m + μ*√m := by rw [mul_add, ← mul_assoc, ham]; ring
    rw [leftW, div_le_iff₀ hr]
    rw [e] at h3
    linarith
  · have hx' := Finset.mem_Icc.mp hx
    have hxJ : (x:ℝ) ≤ J := by exact_mod_cast hx'.2
    have hmx : (m:ℝ)*x ≤ m*J := by gcongr
    have hmx0 : 0 ≤ (m:ℝ)*x := by positivity
    have h3 := h2' (m*k'+4*m+m*x)
      (((hme.mul_right _).add (hme.mul_left _)).add (hme.mul_right _)) (n+(4*m+m*x)) (by
        push_cast
        have h5 : (0:ℝ) ≤ m*J' := by positivity
        have h6 : (j:ℝ) = n+i := by simp only [n]; ring
        rw [abs_le]; constructor <;> linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) hδ.le) hw)
    have h4 := (abs_le.mp (oj (m*k'+4*m) (by omega) le_rfl)).2
    have h5 := (abs_le.mp h1').1
    have e : a*(n+(4*m+m*x)) = a*n + (4*(μ*√m) + μ*x*√m) := by
      calc _ = a*n + (4*(a*m) + a*m*x) := by ring
        _ = _ := by rw [ham]; ring
    rw [rightW, div_le_iff₀ hr]
    rw [e] at h3
    linarith
  · have hx' := Finset.mem_Icc.mp hx
    have hxJ : m*x ≤ m*J' := Nat.mul_le_mul_left m hx'.2
    have hle : m*k+4*m+m*x ≤ j := by omega
    have hge : i ≤ m*k+4*m+m*x := by omega
    have hle' : ((m*k+4*m+m*x : ℕ):ℝ) ≤ j := by exact_mod_cast hle
    have hge' : (i:ℝ) ≤ ((m*k+4*m+m*x : ℕ):ℝ) := by exact_mod_cast hge
    have h3 := h2' (m*k+4*m+m*x)
      (((hme.mul_right _).add (hme.mul_left _)).add (hme.mul_right _)) n (by
        rw [abs_of_nonneg (sub_nonneg.mpr hge')]; exact sub_le_sub_right hle' _)
      (le_trans (by
        gcongr
        have : 0 ≤ (m:ℝ)*((J:ℝ)+4) := by positivity
        linarith) hw)
    have h4 := (abs_le.mp (oi (m*k+4*m) (by omega) le_rfl)).2
    have h5 : 0 ≤ o'*√m := by positivity
    rw [rightW, div_le_iff₀ hr]
    linarith
  · have h4 := abs_le.mp (oi (m*k+4*m) (by omega) le_rfl)
    have h5 := abs_le.mp (oj (m*k') le_rfl (by omega))
    have h6 := abs_le.mp h1'
    rw [rightW, ← hv, abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_le]
    constructor <;> linarith

/-- Twins at a distance between D and 2D. -/
theorem scale_prob {K w c : ℝ} (hK : 0 < K) (hw : 0 < w) (hc : 0 < c) (hKw : K^2*w ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ D X : ℝ, 0 < δ → 0 < D → c*√δ ≤ 2*D → D ≤ 1 → D ≤ c^2/100 → D ≤ w/8 →
      gaussLaw {g | ∃ i j : ℕ, X ≤ δ*i ∧ δ*i ≤ X+1 ∧ D ≤ δ*((j:ℝ)-i) ∧ δ*((j:ℝ)-i) ≤ 2*D ∧
        Twin δ K w g i j} ≤ ENNReal.ofReal (C*√D) := by
  obtain ⟨C, hC, hpair⟩ := pair_prob (3*(2*K*c)+4) (by positivity)
  refine ⟨720*C/(w*c), by positivity, fun δ D X hδ hD hcD hD1 hDc hDw => ?_⟩
  have hη : 0 < √δ := Real.sqrt_pos.mpr hδ
  have hηδ : √δ^2 = δ := Real.sq_sqrt hδ.le
  -- the cells
  set z := D^2/c^2 with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ D/100 := by
    rw [hz, div_le_iff₀ (by positivity)]; nlinarith
  have hz2 : δ ≤ 4*z := by
    have h1 : (c*√δ)^2 ≤ (2*D)^2 := by gcongr
    rw [mul_pow, hηδ] at h1
    rw [hz, ← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
  let N := ⌈z/δ⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN1 : z ≤ δ*N := by
    have := Nat.le_ceil (z/δ)
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have hN2 : δ*N ≤ z+δ := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ z/δ)).le
    calc δ*N ≤ δ*(z/δ+1) := by gcongr
      _ = _ := by field_simp
  let m := 2*N
  have hm : 0 < m := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set Δ := δ*m with hΔ
  have hΔ0 : 0 < Δ := by positivity
  have eΔ : Δ = 2*(δ*N) := by simp only [hΔ, m]; push_cast; ring
  have hΔ1 : 2*z ≤ Δ := by linarith
  have hΔ2 : Δ ≤ 10*z := by linarith
  have hΔ3 : Δ ≤ D/10 := by linarith
  let J := ⌊w/(4*Δ)⌋₊
  have hJ1 : Δ*J ≤ w/4 := by
    have := Nat.floor_le (by positivity : 0 ≤ w/(4*Δ))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hJ2 : w/8 ≤ Δ*J := by
    have := (Nat.lt_floor_add_one (w/(4*Δ))).le
    rw [div_le_iff₀ (by positivity)] at this
    change w ≤ ((J:ℝ)+1)*(4*Δ) at this
    linarith
  have hJ0 : (0:ℝ) < J := by
    by_contra! h
    have : Δ*J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΔ0.le h
    linarith
  have hJ : 1 ≤ J := by exact_mod_cast hJ0
  have hsΔ : √δ*√m = √Δ := (Real.sqrt_mul hδ.le _).symm
  have hμJ : K*√δ*√m*√J ≤ 1 := by
    have e : K*√δ*√m*√J = √(K^2*(Δ*J)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK.le, Real.sqrt_mul hΔ0.le, ← hsΔ]; ring
    rw [e]
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    calc _ ≤ K^2*(w/4) := by gcongr
      _ ≤ 1^2 := by linarith
  have hμ : K*√δ*√m ≤ 1 := by
    refine le_trans ?_ hμJ
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (by exact_mod_cast hJ))
  have hDΔ : D ≤ c*√Δ := by
    rw [← div_le_iff₀' hc]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow]; linarith
  -- the pairs of cells
  let k₀ := ⌈X/δ⌉₊/m
  let S₁ := (Finset.range (⌊1/Δ⌋₊+2)).filter fun a => J ≤ k₀+a
  let S₂ := (Finset.range (⌊2*D/Δ⌋₊+1)).filter fun q : ℕ => D/2 ≤ Δ*(q:ℝ)
  let U (a q : ℕ) : Set (ℕ → ℝ) := PairEv m (m*(k₀+a)) (m*(k₀+a)+4*m+m*q) J q (K*√δ*√m)
    (3*(2*K*c)+4)
  have hcov : {g | ∃ i j : ℕ, X ≤ δ*i ∧ δ*i ≤ X+1 ∧ D ≤ δ*((j:ℝ)-i) ∧ δ*((j:ℝ)-i) ≤ 2*D ∧
      Twin δ K w g i j} ⊆ ⋃ a ∈ S₁, ⋃ q ∈ S₂, U a q := by
    rintro g ⟨i, j, h1, h2, h3, h4, h5⟩
    have ei := Nat.div_add_mod i m
    have ej := Nat.div_add_mod j m
    have li := Nat.mod_lt i hm
    have lj := Nat.mod_lt j hm
    have eA : m*k₀ + ⌈X/δ⌉₊%m = ⌈X/δ⌉₊ := Nat.div_add_mod _ m
    have lA := Nat.mod_lt ⌈X/δ⌉₊ hm
    have hA : ⌈X/δ⌉₊ ≤ i := Nat.ceil_le.mpr ((div_le_iff₀ hδ).mpr (by linarith))
    have hA' : X ≤ δ*(⌈X/δ⌉₊:ℝ) := by
      have := Nat.le_ceil (X/δ)
      rwa [div_le_iff₀ hδ, mul_comm] at this
    have hk : k₀ ≤ i/m := Nat.div_le_div_right hA
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    -- in real numbers
    have r1 : Δ*((i/m : ℕ):ℝ) ≤ δ*i := by
      rw [hΔ, mul_assoc]; gcongr; exact_mod_cast (by omega : m*(i/m) ≤ i)
    have r2 : δ*i ≤ Δ*((i/m : ℕ):ℝ)+Δ := by
      calc δ*i ≤ δ*(m*((i/m : ℕ):ℝ)+m) := by
            gcongr; exact_mod_cast (by omega : i ≤ m*(i/m)+m)
        _ = _ := by rw [hΔ]; ring
    have r3 : Δ*((j/m : ℕ):ℝ) ≤ δ*j := by
      rw [hΔ, mul_assoc]; gcongr; exact_mod_cast (by omega : m*(j/m) ≤ j)
    have r4 : δ*j ≤ Δ*((j/m : ℕ):ℝ)+Δ := by
      calc δ*j ≤ δ*(m*((j/m : ℕ):ℝ)+m) := by
            gcongr; exact_mod_cast (by omega : j ≤ m*(j/m)+m)
        _ = _ := by rw [hΔ]; ring
    have r5 : δ*(⌈X/δ⌉₊:ℝ) ≤ Δ*(k₀:ℝ)+Δ := by
      calc δ*(⌈X/δ⌉₊:ℝ) ≤ δ*(m*(k₀:ℝ)+m) := by
            gcongr; exact_mod_cast (by omega : ⌈X/δ⌉₊ ≤ m*k₀+m)
        _ = _ := by rw [hΔ]; ring
    have hkk : i/m+5 ≤ j/m := by
      by_contra! h
      have h6 : ((j/m : ℕ):ℝ) ≤ ((i/m : ℕ):ℝ)+5 := by exact_mod_cast h.le
      have h7 : Δ*((j/m : ℕ):ℝ) ≤ Δ*(((i/m : ℕ):ℝ)+5) := by gcongr
      linarith
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show i/m+4 ≤ j/m by omega)
    have hq' : ((j/m : ℕ):ℝ) = ((i/m : ℕ):ℝ)+4+q := by exact_mod_cast hq
    have ha' : ((i/m : ℕ):ℝ) = (k₀:ℝ)+a := by exact_mod_cast ha
    have hJk : J ≤ i/m := by
      have h6 : Δ*(J:ℝ) ≤ Δ*((i/m : ℕ):ℝ) := by linarith [h5.2.1]
      exact_mod_cast le_of_mul_le_mul_left h6 hΔ0
    have hv : m*(j/m) = m*(i/m)+4*m+m*q := by rw [hq]; ring
    rw [hq'] at r3 r4
    rw [ha'] at r1 r2 r3 r4
    refine mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega⟩,
      mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by linarith⟩, ?_⟩⟩
    · have h6 : (a:ℝ) ≤ 1/Δ+1 := by
        rw [← sub_le_iff_le_add, le_div_iff₀ hΔ0]; linarith
      have h7 := Nat.lt_floor_add_one (1/Δ)
      exact_mod_cast (by linarith : (a:ℝ) < ⌊1/Δ⌋₊+2)
    · have h6 : (q:ℝ) ≤ 2*D/Δ := by rw [le_div_iff₀ hΔ0]; linarith
      exact Nat.lt_succ_of_le (Nat.le_floor h6)
    · have h6 : K*√δ*((j:ℝ)-i) ≤ 2*K*c*√m := by
        refine le_of_mul_le_mul_left ?_ hη
        calc √δ*(K*√δ*((j:ℝ)-i)) = K*(√δ^2*((j:ℝ)-i)) := by ring
          _ ≤ K*(2*(c*√Δ)) := by
              rw [hηδ]; exact mul_le_mul_of_nonneg_left (by linarith) hK.le
          _ = _ := by rw [← hsΔ]; ring
      have h7 := twin_pair (J := J) hδ hK hm (even_two_mul N) hμ (by positivity) h6 (by
        have : δ*(((j:ℝ)-i) + m*((J:ℝ)+4)) = δ*((j:ℝ)-i) + (Δ*J+4*Δ) := by rw [hΔ]; ring
        rw [this]; linarith) hv hJk h5
      rw [hv, ha] at h7
      exact h7
  -- the sum
  set ρ := D/(2*Δ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hU (a : ℕ) (ha : a ∈ S₁) (q : ℕ) (hq : q ∈ S₂) :
      gaussLaw (U a q) ≤ ENNReal.ofReal (C/(w/(8*Δ)*(ρ*√ρ))) := by
    have ha' := (Finset.mem_filter.mp ha).2
    have hq' := (Finset.mem_filter.mp hq).2
    have hq1 : ρ ≤ q := by rw [hρ, div_le_iff₀ (by positivity)]; linarith
    have hq0 : 1 ≤ q := by exact_mod_cast hρ0.trans_le hq1
    have hJ3 : w/(8*Δ) ≤ J := by rw [div_le_iff₀ (by positivity)]; linarith
    refine (hpair m (m*(k₀+a)) _ J q _ hm rfl (Nat.mul_le_mul_left m ha') hJ hq0 (by positivity)
      hμJ).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  have n1 : (S₁.card:ℝ) ≤ 3/Δ := by
    have h1 : (S₁.card:ℝ) ≤ ⌊1/Δ⌋₊+2 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have h2 := Nat.floor_le (by positivity : 0 ≤ 1/Δ)
    have h3 : 1 ≤ 1/Δ := by rw [le_div_iff₀ hΔ0]; linarith
    have e : 3/Δ = 3*(1/Δ) := by ring
    linarith
  have n2 : (S₂.card:ℝ) ≤ 6*ρ := by
    have h1 : (S₂.card:ℝ) ≤ ⌊2*D/Δ⌋₊+1 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have h2 := Nat.floor_le (by positivity : 0 ≤ 2*D/Δ)
    have h3 : 1 ≤ D/Δ := by rw [le_div_iff₀ hΔ0]; linarith
    have e : 6*ρ = 3*(D/Δ) := by rw [hρ]; field_simp; norm_num
    have e2 : 2*D/Δ = 2*(D/Δ) := by ring
    rw [e2] at h1 h2
    linarith
  have hfin : c ≤ 5*(√D*√ρ) := by
    rw [← Real.sqrt_mul hD.le, ← div_le_iff₀' (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : D*ρ = D^2/(2*Δ) := by rw [hρ]; ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : c^2*z = D^2 := by rw [hz]; field_simp
    have h3 : c^2*Δ ≤ c^2*(10*z) := by gcongr
    calc (c/5)^2*(2*Δ) = 2/25*(c^2*Δ) := by ring
      _ ≤ 2/25*(c^2*(10*z)) := by gcongr
      _ = 4/5*D^2 := by rw [← h2]; ring
      _ ≤ _ := by linarith [sq_nonneg D]
  calc _ ≤ ∑ a ∈ S₁, ∑ q ∈ S₂, gaussLaw (U a q) := (measure_mono hcov).trans
        ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun a _ => measure_biUnion_finset_le _ _))
    _ ≤ ∑ _a ∈ S₁, ∑ _q ∈ S₂, ENNReal.ofReal (C/(w/(8*Δ)*(ρ*√ρ))) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun q hq => hU a ha q hq
    _ = ENNReal.ofReal (S₁.card*(S₂.card*(C/(w/(8*Δ)*(ρ*√ρ))))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsρ : 0 < √ρ := Real.sqrt_pos.mpr hρ0
        calc _ ≤ 3/Δ*(6*ρ*(C/(w/(8*Δ)*(ρ*√ρ)))) := by gcongr
          _ = 144*C/(w*√ρ) := by field_simp; norm_num
          _ ≤ 720*C/(w*c)*√D := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
              calc 144*C*(w*c) ≤ 144*C*(w*(5*(√D*√ρ))) := by gcongr
                _ = _ := by ring

/-- Every event for the negative path. -/
theorem neg_event_le (E : Set (ℕ → ℝ)) : gaussLaw {g | (fun l => -g l) ∈ E} ≤ gaussLaw E := by
  have h1 : MeasurableSet (toMeasurable gaussLaw E) := measurableSet_toMeasurable _ _
  have h2 := neg_prob h1
  have h3 : {g : ℕ → ℝ | (fun l => -g l) ∈ E} ⊆
      {g | (fun l => -g l) ∈ toMeasurable gaussLaw E} :=
    fun g hg => subset_toMeasurable gaussLaw E hg
  refine (measure_mono h3).trans_eq ?_
  rw [← measure_toMeasurable E, ← ofReal_measureReal, h2, ofReal_measureReal]

/-- **Lemma 8(b).** d depends on K, w, c, ε and not on δ. The pairs may be as close as c√δ. -/
theorem twin_rare : ∀ K w c ε : ℝ, 0 < K → 0 < w → 0 < c → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ δ X : ℝ, 0 < δ → δ ≤ δ₀ →
      gaussLaw {g | ∃ i j : ℕ, X ≤ δ * i ∧ δ * i ≤ X + 1 ∧ c * √δ ≤ δ * ((j:ℝ) - i) ∧
        δ * ((j:ℝ) - i) ≤ d ∧ Twins δ K w g i j} ≤ ENNReal.ofReal ε := by
  intro K w₀ c ε hK hw₀ hc hε
  let w := min w₀ (1/K^2)
  have hw : 0 < w := lt_min hw₀ (by positivity)
  have hKw : K^2*w ≤ 1 := by
    calc K^2*w ≤ K^2*(1/K^2) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  obtain ⟨C, hC, hscale⟩ := scale_prob hK hw hc hKw
  let d := min (min 1 (c^2/100)) (min (w/8) ((ε/(8*C))^2))
  have hd : 0 < d :=
    lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have d1 : d ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : d ≤ c^2/100 := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : d ≤ w/8 := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : √d ≤ ε/(8*C) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨d, 1, hd, one_pos, fun δ X hδ _ => ?_⟩
  let E : Set (ℕ → ℝ) := {g | ∃ i j : ℕ, X ≤ δ*i ∧ δ*i ≤ X+1 ∧ c*√δ ≤ δ*((j:ℝ)-i) ∧
    δ*((j:ℝ)-i) ≤ d ∧ Twin δ K w g i j}
  let Z (n : ℕ) : Set (ℕ → ℝ) := {g | ∃ i j : ℕ, X ≤ δ*i ∧ δ*i ≤ X+1 ∧ c*√δ ≤ δ*((j:ℝ)-i) ∧
    d*(1/2)^(n+1) ≤ δ*((j:ℝ)-i) ∧ δ*((j:ℝ)-i) ≤ 2*(d*(1/2)^(n+1)) ∧ Twin δ K w g i j}
  have hZ (n : ℕ) : gaussLaw (Z n) ≤ ENNReal.ofReal (C*√d*(3/4)^n) := by
    set D := d*(1/2)^(n+1) with hD
    have hD0 : 0 < D := by positivity
    have hDd : D ≤ d := mul_le_of_le_one_right hd.le (pow_le_one₀ (by norm_num) (by norm_num))
    rcases le_or_gt (c*√δ) (2*D) with h | h
    · refine (measure_mono ?_).trans ((hscale δ D X hδ hD0 h (hDd.trans d1) (hDd.trans d2)
        (hDd.trans d3)).trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro g ⟨i, j, h1, h2, -, h3⟩; exact ⟨i, j, h1, h2, h3⟩
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) hC.le
        rw [mul_pow, Real.sq_sqrt hd.le, hD]
        refine mul_le_mul_of_nonneg_left ?_ hd.le
        calc ((1:ℝ)/2)^(n+1) ≤ (1/2)^n :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ
          _ ≤ ((3/4)^2)^n := by gcongr; norm_num
          _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]
    · have : Z n = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro g ⟨i, j, -, -, h1, -, h2, -⟩
        linarith
      rw [this, measure_empty]; exact bot_le
  have hcov : E ⊆ ⋃ n, Z n := by
    rintro g ⟨i, j, h1, h2, h3, h4, h5⟩
    have h6 : 0 < δ*((j:ℝ)-i) := lt_of_lt_of_le (mul_pos hc (Real.sqrt_pos.mpr hδ)) h3
    obtain ⟨n, h7, h8⟩ := exists_nat_pow_near_of_lt_one (div_pos h6 hd) ((div_le_one hd).mpr h4)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    rw [lt_div_iff₀ hd] at h7
    rw [div_le_iff₀ hd] at h8
    refine mem_iUnion.mpr ⟨n, i, j, h1, h2, h3, by linarith, ?_, h5⟩
    rw [pow_succ]; linarith
  have hE : gaussLaw E ≤ ENNReal.ofReal (ε/2) := by
    have h1 : Summable fun n : ℕ => C*√d*(3/4:ℝ)^n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc _ ≤ ∑' n, gaussLaw (Z n) := (measure_mono hcov).trans (measure_iUnion_le _)
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (C*√d*(3/4)^n) := tsum_le_tsum fun n => hZ n
      _ = ENNReal.ofReal (C*√d*4) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h1, tsum_mul_left,
            tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc C*√d*4 ≤ C*(ε/(8*C))*4 := by gcongr
            _ = _ := by field_simp; norm_num
  have hsub : {g | ∃ i j : ℕ, X ≤ δ * i ∧ δ * i ≤ X + 1 ∧ c * √δ ≤ δ * ((j:ℝ) - i) ∧
      δ * ((j:ℝ) - i) ≤ d ∧ Twins δ K w₀ g i j} ⊆ E ∪ {g | (fun l => -g l) ∈ E} := by
    rintro g ⟨i, j, h1, h2, h3, h4, h5 | h5⟩
    · exact .inl ⟨i, j, h1, h2, h3, h4, h5.mono (min_le_left _ _)⟩
    · exact .inr ⟨i, j, h1, h2, h3, h4, h5.mono (min_le_left _ _)⟩
  calc _ ≤ gaussLaw E + gaussLaw {g | (fun l => -g l) ∈ E} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) :=
        add_le_add hE ((neg_event_le E).trans hE)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- One large step. -/
theorem step_tail {t : ℝ} (ht : 0 < t) (k : ℕ) :
    gaussLaw.real {g | t < |g k|} ≤ fourth/t^4 := by
  have hk (g : ℕ → ℝ) : 0 ≤ g k^4 := (by decide : Even 4).pow_nonneg _
  refine (measureReal_mono fun g hg => ?_).trans
    (markov hk (step_pow_int k 4) (pow_pos ht 4) (step_four k).le)
  change t^4 < g k^4
  rw [← (by decide : Even 4).pow_abs (g k)]
  exact pow_lt_pow_left₀ hg ht.le (by norm_num)

/-- **Large steps are rare.** -/
theorem calm_rare : ∀ s ε : ℝ, 0 < s → 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ X : ℝ, 0 < δ → δ ≤ δ₀ →
    gaussLaw {g | ∃ p : ℕ, X ≤ δ * p ∧ δ * p ≤ X + 1 ∧ ¬ Calm δ s g p} ≤ ENNReal.ofReal ε := by
  intro s ε hs hε
  have hf := fourth_nonneg
  refine ⟨min 1 (ε*s^4/(4*fourth+1)), lt_min one_pos (by positivity), fun δ X hδ hδ₀ => ?_⟩
  have hδ1 : δ ≤ 1 := hδ₀.trans (min_le_left _ _)
  have hδ2 : δ*(4*fourth+1) ≤ ε*s^4 :=
    (le_div_iff₀ (by positivity)).mp (hδ₀.trans (min_le_right _ _))
  have hη : 0 < √δ := Real.sqrt_pos.mpr hδ
  have hηδ : √δ^4 = δ^2 := by rw [show √δ^4 = (√δ^2)^2 by ring, Real.sq_sqrt hδ.le]
  let A := ⌈(X-1)/δ⌉₊
  let S := Finset.range (⌊3/δ⌋₊+1)
  have hsub : {g | ∃ p : ℕ, X ≤ δ * p ∧ δ * p ≤ X + 1 ∧ ¬ Calm δ s g p} ⊆
      ⋃ a ∈ S, {g | s/√δ < |g (A+a)|} := by
    rintro g ⟨p, h1, h2, h3⟩
    unfold Calm at h3
    push Not at h3
    obtain ⟨k, h4, h5⟩ := h3
    have h6 : |δ*((k:ℝ)-p)| ≤ 1 := by rwa [abs_mul, abs_of_pos hδ]
    have h7 := abs_le.mp h6
    rw [mul_sub] at h7
    have hA : A ≤ k := Nat.ceil_le.mpr ((div_le_iff₀ hδ).mpr (by linarith))
    have hA' : X-1 ≤ δ*(A:ℝ) := by
      have := Nat.le_ceil ((X-1)/δ)
      rwa [div_le_iff₀ hδ, mul_comm] at this
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
    push_cast at h7
    refine mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), ?_⟩
    · rw [le_div_iff₀ hδ]; linarith
    · change s/√δ < |g (A+a)|
      rw [div_lt_iff₀ hη]; linarith
  have hstep (a : ℕ) : gaussLaw.real {g | s/√δ < |g (A+a)|} ≤ fourth*δ^2/s^4 := by
    refine (step_tail (by positivity) _).trans_eq ?_
    rw [div_pow, hηδ]; field_simp
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun a _ => hstep a).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : ((⌊3/δ⌋₊+1 : ℕ):ℝ) ≤ 4/δ := by
    have h2 := Nat.floor_le (by positivity : 0 ≤ 3/δ)
    have h3 : 1 ≤ 1/δ := (one_le_div hδ).mpr hδ1
    have e : 4/δ = 3/δ+1/δ := by ring
    push_cast; linarith
  calc _ ≤ 4/δ*(fourth*δ^2/s^4) := by gcongr
    _ = δ*(4*fourth)/s^4 := by field_simp
    _ ≤ ε := by rw [div_le_iff₀ (by positivity)]; linarith

end OracleCount.PhiFinite
