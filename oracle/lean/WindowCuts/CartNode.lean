import WindowCuts.Even

/-! # One cut of the data tree

At the allowed fraction p the noise is κ(p)(mζ + α(p)) with ζ standard normal, and the root of the fall of
the bias is h/κ(p). The data tree takes the p where the difference of the two is largest. If mζ is above h it
takes nearly the largest α, and otherwise nearly the least. So the capped noise min(q, noise²) is, up to terms
of second order, at least what the least α alone would give, plus a gain where mζ > h. By `even_shift` the
least α alone changes the mean only in second order. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts

variable {m h q ρ A η ζ low u v δ z : ℝ} {κ α : ℝ → ℝ} {S : Set ℝ} {i j : ℝ}

/-- The capped square is Lipschitz. -/
theorem cap_lip (hρ : 0 ≤ ρ) (u v : ℝ) : min (ρ^2) (u^2) ≤ min (ρ^2) (v^2) + 2*ρ*|u-v| := by
  wlog hu : 0 ≤ u generalizing u v
  · have := this (-u) (-v) (by linarith)
    rwa [neg_sq, neg_sq, show -u - -v = -(u-v) by ring, abs_neg] at this
  have a0 := abs_nonneg (u-v)
  have p0 : 0 ≤ 2*ρ*|u-v| := by positivity
  rcases le_total (ρ^2) (v^2) with hv | hv
  · rw [min_eq_left hv]; linarith [min_le_left (ρ^2) (u^2)]
  · rw [min_eq_right hv]
    have hv' := abs_le.mp (abs_le_of_sq_le_sq hv hρ)
    rcases le_total u ρ with hu' | hu'
    · refine (min_le_right _ _).trans ?_
      have := le_abs_self (u-v)
      nlinarith [neg_abs_le (u-v), hv'.1, hv'.2]
    · refine (min_le_left _ _).trans ?_
      have := le_abs_self (u-v)
      nlinarith [hv'.1, hv'.2]

theorem cap_mono (h0 : 0 ≤ u) (h : u ≤ v) : min (ρ^2) (u^2) ≤ min (ρ^2) (v^2) :=
  min_le_min_left _ (pow_le_pow_left₀ h0 h 2)

/-- What one node of a tree looks like for a fixed path outside. -/
structure Node (m h A η low : ℝ) (κ α : ℝ → ℝ) (S : Set ℝ) : Prop where
  m1 : |m-1| ≤ 1/2
  h0 : 0 ≤ h
  A0 : 0 ≤ A
  η0 : 0 ≤ η
  η1 : η ≤ 1/2
  k1 : ∀ p ∈ S, 1 ≤ κ p
  k2 : ∀ p ∈ S, κ p ≤ 1+η
  al : ∀ p ∈ S, |α p| ≤ A
  lo : IsGLB (α '' S) low
  ne : S.Nonempty

variable (N : Node m h A η low κ α S)
include N

theorem Node.low_le (hi : i ∈ S) : low ≤ α i := N.lo.1 (mem_image_of_mem _ hi)

theorem Node.low_abs : |low| ≤ A := by
  obtain ⟨p, hp⟩ := N.ne
  refine abs_le.mpr ⟨N.lo.2 ?_, (N.low_le hp).trans (abs_le.mp (N.al p hp)).2⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (abs_le.mp (N.al p hp)).1

/-- The bias term at p. -/
theorem Node.bias (hi : i ∈ S) : h - h*η ≤ h/κ i ∧ h/κ i ≤ h := by
  have k := N.k1 i hi
  have k' := N.k2 i hi
  have h0 := N.h0
  have e0 := N.η0
  constructor
  · rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg h0 e0, mul_nonneg h0 (sub_nonneg.mpr k'), mul_nonneg (mul_nonneg h0 e0) (sub_nonneg.mpr k),
      mul_nonneg h0 (sq_nonneg η)]
  · exact div_le_self h0 k

theorem Node.near (hi : i ∈ S) (y : ℝ) : |κ i*(y+α i) - (y+α i)| ≤ η*(|y|+A) := by
  have k := N.k1 i hi
  have k' := N.k2 i hi
  rw [show κ i*(y+α i) - (y+α i) = (κ i-1)*(y+α i) by ring, abs_mul, abs_of_nonneg (by linarith)]
  have : |y+α i| ≤ |y|+A := (abs_add_le _ _).trans (by linarith [N.al i hi])
  exact mul_le_mul (by linarith) this (abs_nonneg _) N.η0

/-- The pointwise bound for the data tree. -/
theorem Node.data_low (hρ : 0 ≤ ρ) (hj : j ∈ S) (hi : i ∈ S)
    (sel : ∀ p ∈ S, (κ p*(m*ζ+α p) - h/κ p)^2 ≤ (κ i*(m*ζ+α i) - h/κ i)^2) :
    min (ρ^2) ((m*ζ+low)^2) + (if h+A ≤ m*ζ then min (ρ^2) ((m*ζ+α j)^2) - min (ρ^2) ((m*ζ+low)^2) else 0) ≤
      min (ρ^2) ((κ i*(m*ζ+α i))^2) + 2*ρ*(η*(|m*ζ|+A+h)) +
        (if |m*ζ-h| ≤ A+2*η*h then 4*ρ*A else 0) := by
  set y := m*ζ
  have h0 := N.h0
  have A0 := N.A0
  have e0 := N.η0
  have y0 := abs_nonneg y
  have lj := N.low_le hi
  have la := abs_le.mp N.low_abs
  have ai := abs_le.mp (N.al i hi)
  have b := N.bias hi
  have k := N.k1 i hi
  have n := abs_le.mp (N.near hi y)
  have p1 : 0 ≤ η*(|y|+A+h) := by positivity
  have p2 : 0 ≤ η*h := by positivity
  have mid0 : 0 ≤ (if |y-h| ≤ A+2*η*h then 4*ρ*A else 0) := by split_ifs <;> positivity
  rcases le_or_gt (h+A) y with hy | hy
  · rw [ite_eq_left hy]
    have aj := abs_le.mp (N.al j hj)
    have bj := N.bias hj
    have kj := N.k1 j hj
    have s0 : h ≤ κ i*(y+α i) := by nlinarith
    have s1 : y+α j ≤ κ j*(y+α j) := le_mul_of_one_le_left (by linarith) kj
    have s2 := abs_le_of_sq_le_sq' (sel j hj) (by linarith)
    have s3 : y+α j - η*(|y|+A+h) ≤ κ i*(y+α i) := by nlinarith [s2.2, mul_nonneg e0 (add_nonneg y0 A0)]
    have c1 := cap_lip hρ (y+α j) (max (y+α j - η*(|y|+A+h)) 0)
    have c2 : |y+α j - max (y+α j - η*(|y|+A+h)) 0| ≤ η*(|y|+A+h) := by
      rcases max_choice (y+α j - η*(|y|+A+h)) 0 with e | e <;> rw [e, abs_of_nonneg (by linarith)]
      · linarith
      · have := le_max_left (y+α j - η*(|y|+A+h)) 0; rw [e] at this; linarith
    have c3 := cap_mono (ρ := ρ) (le_max_right (y+α j - η*(|y|+A+h)) 0) (max_le s3 (by linarith))
    have c4 : 2*ρ*|y+α j - max (y+α j - η*(|y|+A+h)) 0| ≤ 2*ρ*(η*(|y|+A+h)) := by gcongr
    linarith
  · rw [ite_eq_right (not_le.mpr hy), add_zero]
    by_cases hm : |y-h| ≤ A+2*η*h
    · rw [ite_eq_left hm]
      have c := cap_lip hρ (y+low) (κ i*(y+α i))
      have : |y+low - κ i*(y+α i)| ≤ 2*A + η*(|y|+A+h) := by rw [abs_le]; constructor <;> nlinarith
      have : 2*ρ*|y+low - κ i*(y+α i)| ≤ 2*ρ*(2*A + η*(|y|+A+h)) := by gcongr
      linarith
    · rw [ite_eq_right hm, add_zero]
      have hy' : y ≤ h - A - 2*η*h := by
        rw [abs_le, not_and_or, not_le, not_le] at hm
        rcases hm with hm | hm <;> nlinarith
      have side (p : ℝ) (hp : p ∈ S) : κ p*(y+α p) - h/κ p ≤ 0 := by
        have k := N.k1 p hp
        have k' := N.k2 p hp
        have ap := abs_le.mp (N.al p hp)
        rw [sub_nonpos, le_div_iff₀ (by linarith)]
        have t : y+α p ≤ h-2*η*h := by linarith
        have e1 := N.η1
        rcases le_total (y+α p) 0 with g | g
        · have : κ p*(y+α p)*κ p = (y+α p)*(κ p)^2 := by ring
          nlinarith [sq_nonneg (κ p)]
        · have t2 : 0 ≤ h-2*η*h := by nlinarith
          calc κ p*(y+α p)*κ p ≤ (1+η)*(h-2*η*h)*(1+η) := by gcongr
            _ = h - h*(3*η^2+2*η^3) := by ring
            _ ≤ h := by have : 0 ≤ h*(3*η^2+2*η^3) := by positivity
                        linarith
      have up : κ i*(y+α i) ≤ y+low+η*(|y|+A+h) := by
        have : κ i*(y+α i) - y - η*(|y|+A+h) ≤ low := N.lo.2 (by
          rintro _ ⟨p, hp, rfl⟩
          have s := sel p hp
          rw [← neg_sq, ← neg_sq (κ i*(y+α i) - h/κ i)] at s
          have s2 := abs_le_of_sq_le_sq' s (by linarith [side i hi])
          have np := abs_le.mp (N.near hp y)
          have bp := N.bias hp
          nlinarith [s2.2])
        linarith
      have c := cap_lip hρ (y+low) (κ i*(y+α i))
      have : |y+low - κ i*(y+α i)| ≤ η*(|y|+A+h) := by rw [abs_le]; constructor <;> nlinarith
      have : 2*ρ*|y+low - κ i*(y+α i)| ≤ 2*ρ*(η*(|y|+A+h)) := by gcongr
      linarith

theorem Node.size (hi : i ∈ S) : |κ i*(m*ζ+α i)| ≤ |ζ| + (|m-1| * |ζ| + A + η*(2*|ζ|+A)) := by
  have k := N.k1 i hi
  have mm := abs_le.mp N.m1
  have hm : |m*ζ| ≤ 2*|ζ| := by rw [abs_mul, abs_of_nonneg (by linarith)]; nlinarith [abs_nonneg ζ]
  have hm2 : |m*ζ| ≤ |ζ| + |m-1| * |ζ| := by
    rw [← abs_mul]; refine le_trans (le_of_eq ?_) (abs_add_le _ _); congr 1; ring
  have h1 := N.near hi (m*ζ)
  have h2 : |m*ζ+α i| ≤ |m*ζ|+A := (abs_add_le _ _).trans (by linarith [N.al i hi])
  have h3 : |κ i*(m*ζ+α i)| ≤ |κ i*(m*ζ+α i) - (m*ζ+α i)| + |m*ζ+α i| :=
    le_trans (le_of_eq (by congr 1; ring)) (abs_add_le _ _)
  have h4 : η*(|m*ζ|+A) ≤ η*(2*|ζ|+A) := mul_le_mul_of_nonneg_left (by linarith) N.η0
  linarith

/-- No choice in the window adds more than first order. -/
theorem Node.data_up (hρ : 0 ≤ ρ) (hi : i ∈ S) : min (ρ^2) ((κ i*(m*ζ+α i))^2) ≤ min (ρ^2) (ζ^2) +
    (if |ζ| ≤ ρ then 2*ρ*(|m-1| * ρ + A + η*(2*ρ+A)) else 0) := by
  split_ifs with hz
  · have c := cap_lip hρ |κ i*(m*ζ+α i)| |ζ|
    rw [sq_abs, sq_abs] at c
    have s := N.size (ζ := ζ) hi
    have e0 := N.η0
    have z0 := abs_nonneg ζ
    have m0 := abs_nonneg (m-1)
    have A0 := N.A0
    rcases le_total |κ i*(m*ζ+α i)| |ζ| with g | g
    · have := cap_mono (ρ := ρ) (abs_nonneg _) g
      rw [sq_abs, sq_abs] at this
      have : 0 ≤ 2*ρ*(|m-1| * ρ + A + η*(2*ρ+A)) := by positivity
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr g)] at c
      have : |κ i*(m*ζ+α i)| - |ζ| ≤ |m-1| * ρ + A + η*(2*ρ+A) := by
        have : |m-1| * |ζ| ≤ |m-1| * ρ := by gcongr
        have : η*(2*|ζ|+A) ≤ η*(2*ρ+A) := by gcongr
        linarith
      have : 2*ρ*(|κ i*(m*ζ+α i)| - |ζ|) ≤ 2*ρ*(|m-1| * ρ + A + η*(2*ρ+A)) := by gcongr
      linarith
  · have : ρ^2 ≤ ζ^2 := by rw [← sq_abs ζ]; exact pow_le_pow_left₀ hρ (not_le.mp hz).le 2
    rw [min_eq_left this, add_zero]; exact min_le_left _ _

end OracleCount.RandomCuts.WindowCuts
