module

public import GridCounts.Seq
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The deterministic bound. In a strict minimizer the integer
k'q - kq' lies strictly between 0 and (n/G^2) q q' (q+q'), so two adjacent
bins together have at least (4G^2/n)^{1/3} grid cells. -/

open Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {m : ℕ} {g : ℕ → ℕ}

/-- The integer inequality for adjacent bins of a minimizer. -/
theorem GridSeq.mergeable (s : GridSeq B G m g) (hB : GridMinimizer X G B) (hn : 0 < n) (hG : 0 < G)
    {i : ℕ} (hi : i+2 ≤ m) :
    let q : ℝ := (g (i+1):ℝ)-g i
    let q' : ℝ := (g (i+2):ℝ)-g (i+1)
    let r : ℝ := ((gridCum X G (g (i+2)):ℝ)-gridCum X G (g (i+1)))*q
      - ((gridCum X G (g (i+1)):ℝ)-gridCum X G (g i))*q'
    0 ≤ r ∧ r ≤ (n:ℝ)/G^2*q*q'*(q+q') :=
  (grid_gain X hn hG (s.lt i (by omega)) (s.lt (i+1) (by omega))).2.mp
    (hB.join_gain (s.mem i (by omega)) (s.mem (i+1) (by omega)))

theorem GridSeq.pair_width (s : GridSeq B G m g) (hn : 0 < n) (hG : 0 < G)
    (hs : ∀ l x r, (l,x) ∈ B → (x,r) ∈ B → 0 < sampleGain X l x r) {i : ℕ} (hi : i+2 ≤ m) :
    4*(G:ℝ)^2/n ≤ ((g (i+2):ℝ)-g i)^3 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h1 := s.lt i (by omega)
  have h2 := s.lt (i+1) (by omega)
  obtain ⟨h3,h4⟩ := (grid_gain X hn hG h1 h2).1.mp
    (hs _ _ _ (s.mem i (by omega)) (s.mem (i+1) (by omega)))
  have h1' : (g i:ℝ) < g (i+1) := by exact_mod_cast h1
  have h2' : (g (i+1):ℝ) < g (i+2) := by exact_mod_cast h2
  have h5 : (1:ℝ) ≤ ((gridCum X G (g (i+2)):ℝ)-gridCum X G (g (i+1)))*((g (i+1):ℝ)-g i)
      - ((gridCum X G (g (i+1)):ℝ)-gridCum X G (g i))*((g (i+2):ℝ)-g (i+1)) := by
    have : (0:ℤ) < ((gridCum X G (g (i+2)):ℤ)-gridCum X G (g (i+1)))*((g (i+1):ℤ)-g i)
      - ((gridCum X G (g (i+1)):ℤ)-gridCum X G (g i))*((g (i+2):ℤ)-g (i+1)) := by exact_mod_cast h3
    exact_mod_cast Int.add_one_le_iff.mpr this
  have h6 := h5.trans h4.le
  set q := (g (i+1):ℝ)-g i
  set q' := (g (i+2):ℝ)-g (i+1)
  have hq : 0 < q := by unfold q; linarith
  have hq' : 0 < q' := by unfold q'; linarith
  have e : (g (i+2):ℝ)-g i = q+q' := by unfold q q'; ring
  rw [e,div_le_iff₀ hn']
  have h7 : (G:ℝ)^2 ≤ n*q*q'*(q+q') := by
    have := mul_le_mul_of_nonneg_right h6 (sq_nonneg (G:ℝ))
    rwa [one_mul,show (n:ℝ)/G^2*q*q'*(q+q')*G^2 = n*q*q'*(q+q') by field_simp] at this
  nlinarith [mul_nonneg (mul_nonneg hn'.le (add_pos hq hq').le) (sq_nonneg (q-q'))]

/-- For every sample some minimizer has at most 2 (nG/4)^{1/3} + 1 occupied bins. -/
theorem gridMinCount_le_cube_root (X : Fin n → ℝ) (hn : 0 < n) (hG : 0 < G) :
    gridMinCount G X ≤ 2*((n:ℝ)*G/4)^(1/3:ℝ) + 1 := by
  obtain ⟨B,hB,hocc,hs⟩ := gridMin_strict X hG
  obtain ⟨m,g,s⟩ := hB.valid.gridSeq hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  rw [hocc]
  have h1 : (occupied X B:ℝ) ≤ m := by exact_mod_cast s.occupied_le X
  refine h1.trans ?_
  set w := (4*(G:ℝ)^2/n)^(1/3:ℝ)
  set c := ((n:ℝ)*G/4)^(1/3:ℝ)
  have hw : 0 < w := by unfold w; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hcw : c*w = G := by
    unfold c w
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (n:ℝ)*G/4*(4*G^2/n) = (G:ℝ)^(3:ℕ) by field_simp,← Real.rpow_natCast,← Real.rpow_mul hG'.le]
    norm_num
  have hpair (i : ℕ) (hi : i+2 ≤ m) : w ≤ (g (i+2):ℝ)-g i := by
    have h := s.pair_width hn hG hs hi
    have h0 : 0 ≤ (g (i+2):ℝ)-g i :=
      sub_nonneg.mpr (by exact_mod_cast s.le_of_le (by omega : i ≤ i+2) hi)
    have h2 := Real.rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ 1/3 by norm_num)
    rwa [← Real.rpow_natCast ((g (i+2):ℝ)-g i) 3,← Real.rpow_mul h0,show ((3:ℕ):ℝ)*(1/3) = 1 by norm_num,Real.rpow_one] at h2
  have hsum (k : ℕ) (hk : 2*k ≤ m) : k*w ≤ g (2*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      have := hpair (2*k) (by omega)
      rw [show 2*(k+1) = 2*k+2 by ring]
      push_cast
      linarith
  have h2 := hsum (m/2) (by omega)
  have h3 : (g (2*(m/2)):ℝ) ≤ G := by
    have := s.le_of_le (by omega : 2*(m/2) ≤ m) le_rfl
    rw [s.last] at this
    exact_mod_cast this
  have h4 : ((m/2:ℕ):ℝ) ≤ c := le_of_mul_le_mul_right (by rw [hcw]; exact h2.trans h3) hw
  have h5 : (m:ℝ) ≤ 2*((m/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : m ≤ 2*(m/2)+1)
  linarith

end OracleCount
