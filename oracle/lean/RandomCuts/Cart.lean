import RandomCuts.Rules

/-! # CART with random candidate cuts on a Brownian path

The tree sees only the path x²/2 + w. Every bin gets M fresh candidates and is cut at the one with the
largest gain in the least squares score (`seen`). `pruned` is the least true cost of all prunings.
The rest of the file looks at one bin of length r. In a bin that is not too short the chosen cut is
near the middle or has much noise (`loud_mid`). Seen from the chosen cut the path has a peak
(`loud_peak`), and if the chosen cut has little noise then so have all candidates (`loud_quiet`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)

variable {M : ℕ} {w : ℝ → ℝ} {a c u v l L D : ℝ}

/-- Candidate i has the largest seen gain. -/
def Loud (w : ℝ → ℝ) (a c : ℝ) (U : Fin M → ℝ) (i : Fin M) : Prop :=
  ∀ j, seen w a c (place a c (U j)) ≤ seen w a c (place a c (U i))

/-- The least true cost of all prunings with at most d levels of cuts, of the tree that CART grows on
(a,c). The tree V holds the M candidate fractions of every node. A fixed choice breaks ties. -/
def pruned (w : ℝ → ℝ) : ℕ → Tree (Fin M → ℝ) → ℝ → ℝ → ℝ
  | 0, _, a, c => cost w a c
  | d+1, V, a, c => min (cost w a c) (atBest (Loud w a c (V []))
      (fun i => pruned w d (below false V) a (place a c (V [] i)) +
        pruned w d (below true V) (place a c (V [] i)) c) (cost w a c))

/-- The true cost of the best pruning. -/
def bestPruned (w : ℝ → ℝ) (V : Tree (Fin M → ℝ)) (a c : ℝ) : ℝ := ⨅ d, pruned w d V a c

/-- The length-free size of a cut: (u-a)(c-u)/(c-a). -/
def arch (a c u : ℝ) : ℝ := (u-a)*(c-u)/(c-a)

/-- The path minus its chord. -/
def dev (w : ℝ → ℝ) (a c u : ℝ) : ℝ := w u - w a - (w c - w a)/(c-a)*(u-a)

theorem arch_pos (h1 : a < u) (h2 : u < c) : 0 < arch a c u :=
  div_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) (by linarith)

theorem bump_dev (h1 : a < u) (h2 : u < c) : bump w a c u = dev w a c u^2/arch a c u := by
  have p1 := (sub_pos.mpr h1).ne'
  have p2 := (sub_pos.mpr h2).ne'
  have p3 : c-a ≠ 0 := by linarith [sub_pos.mpr (h1.trans h2)] |> fun h : 0 < c-a => h.ne'
  unfold bump dev arch
  field_simp; ring

theorem seen_dev (h1 : a < u) (h2 : u < c) :
    seen w a c u = (dev w a c u - (c-a)/2*arch a c u)^2/arch a c u := by
  have p3 : c-a ≠ 0 := (sub_pos.mpr (h1.trans h2)).ne'
  rw [seen, bump_dev h1 h2]
  congr 2
  unfold dev arch
  field_simp; ring

theorem seen_le (h1 : a < u) (h2 : u < c) :
    seen w a c u ≤ 2*bump w a c u + (c-a)^2*arch a c u/2 := by
  have h := arch_pos h1 h2
  rw [seen_dev h1 h2, bump_dev h1 h2, div_le_iff₀ h]
  have e : (2*(dev w a c u^2/arch a c u) + (c-a)^2*arch a c u/2)*arch a c u =
      2*dev w a c u^2 + (c-a)^2*arch a c u^2/2 := by field_simp
  rw [e]
  nlinarith [sq_nonneg (dev w a c u + (c-a)/2*arch a c u)]

theorem bump_le (h1 : a < u) (h2 : u < c) :
    bump w a c u ≤ 2*seen w a c u + (c-a)^2*arch a c u/2 := by
  have h := arch_pos h1 h2
  rw [seen_dev h1 h2, bump_dev h1 h2, div_le_iff₀ h]
  have e : (2*((dev w a c u - (c-a)/2*arch a c u)^2/arch a c u) + (c-a)^2*arch a c u/2)*arch a c u =
      2*(dev w a c u - (c-a)/2*arch a c u)^2 + (c-a)^2*arch a c u^2/2 := by field_simp
  rw [e]
  nlinarith [sq_nonneg (dev w a c u - (c-a)*arch a c u)]

theorem arch_le (h1 : a < u) (h2 : u < c) : arch a c u ≤ (c-a)/4 := by
  have p3 : 0 < c-a := by linarith
  rw [arch, div_le_iff₀ p3]; nlinarith [sq_nonneg ((u-a)-(c-u))]

theorem arch_left (h1 : a < u) (h2 : u < c) : arch a c u ≤ u-a := by
  have p3 : 0 < c-a := by linarith
  rw [arch, div_le_iff₀ p3]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem arch_right (h1 : a < u) (h2 : u < c) : arch a c u ≤ c-u := by
  have p3 : 0 < c-a := by linarith
  rw [arch, div_le_iff₀ p3, mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- A candidate at distance D from both ends is on offer, and the path is close to its chord. Then a
chosen cut within D/25 of an end has much noise. -/
theorem loud_mid (hD : 0 < D) (hD4 : D ≤ (c-a)/4) (hu1 : a < u) (hu2 : u < c)
    (hv1 : a+D ≤ v) (hv2 : v ≤ c-D) (h : seen w a c v ≤ seen w a c u)
    (hdev : |dev w a c v| ≤ D*(c-a)/100) (hend : u-a ≤ D/25 ∨ c-u ≤ D/25) :
    D*(c-a)^2/20 ≤ bump w a c u := by
  have p3 : 0 < c-a := by linarith
  have v1 : a < v := by linarith
  have v2 : v < c := by linarith
  have hφv : 3/4*D ≤ arch a c v := by
    rw [arch, le_div_iff₀ p3]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show D ≤ v-a by linarith)) (sub_nonneg.mpr (show D ≤ c-v by linarith))]
  have hφu : arch a c u ≤ D/25 := by
    rcases hend with h | h
    · exact (arch_left hu1 hu2).trans h
    · exact (arch_right hu1 hu2).trans h
  have s1 := seen_le (w := w) hu1 hu2
  set φ := arch a c v
  have hφ : 0 < φ := by linarith
  have s2 : 17/100*(c-a)^2*D ≤ seen w a c v := by
    rw [seen_dev v1 v2, le_div_iff₀ hφ]
    have h1 : 73/150*((c-a)*φ) ≤ (c-a)/2*φ - dev w a c v := by
      have := (abs_le.mp hdev).2
      nlinarith [mul_le_mul_of_nonneg_left hφv p3.le]
    have h2 : (73/150*((c-a)*φ))^2 ≤ ((c-a)/2*φ - dev w a c v)^2 := by gcongr
    have h3 : (c-a)^2*φ*(3/4*D) ≤ (c-a)^2*φ*φ := by gcongr
    have h4 : 0 ≤ (c-a)^2*φ*D := by positivity
    linarith [show ((c-a)/2*φ - dev w a c v)^2 = (dev w a c v - (c-a)/2*φ)^2 by ring]
  have s3 : (c-a)^2*arch a c u/2 ≤ (c-a)^2*(D/25)/2 := by gcongr
  nlinarith [mul_pos (pow_pos p3 2) hD]

/-- Seen from the chosen cut u, no candidate v is much higher on one side of the axis. -/
theorem loud_peak (hL : 0 < L) (hr : c-a ≤ 100*L) (hu1 : a < u) (hu2 : u < c)
    (hv1 : a < v) (hv2 : v < c) (h1 : (c-a)/100 ≤ u-a) (h2 : (c-a)/100 ≤ c-u)
    (h : seen w a c v ≤ seen w a c u) (hdev : |dev w a c u| ≤ L*(c-a)) (hac : |w c - w a| ≤ L*(c-a))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ σ*(dev w a c u - (c-a)/2*arch a c u)) :
    σ*(w v - w u) ≤ 200*L*|v-u| := by
  have p3 : 0 < c-a := by linarith
  have hφ := arch_pos hu1 hu2
  have hψ := arch_pos hv1 hv2
  have hφ1 : (c-a)*99/10000 ≤ arch a c u := by
    rw [arch, le_div_iff₀ p3]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hlip : |arch a c v - arch a c u| ≤ |v-u| := by
    have e : arch a c v - arch a c u = (v-u)*((c+a-u-v)/(c-a)) := by
      unfold arch; field_simp; ring
    rw [e, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_div, abs_of_pos p3, div_le_one p3, abs_le]; constructor <;> linarith
  rw [seen_dev hv1 hv2, seen_dev hu1 hu2, div_le_div_iff₀ hψ hφ] at h
  set φ := arch a c u
  set ψ := arch a c v
  set T := dev w a c u - (c-a)/2*φ with hT
  set S := dev w a c v - (c-a)/2*ψ with hS
  have hσ2 : σ^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- σT is at most 76 L φ
  have hTb : σ*T ≤ 152*L*φ := by
    have e1 : σ*T ≤ |T| := by rw [← one_mul |T|, ← hσa, ← abs_mul]; exact le_abs_self _
    have e2 : |T| ≤ L*(c-a) + (c-a)/2*φ := by
      refine (abs_sub _ _).trans (add_le_add hdev (le_of_eq (abs_of_nonneg (by positivity))))
    have e3 : L*(c-a) ≤ L*(φ*10000/99) := by gcongr; linarith
    have e4 : (c-a)/2*φ ≤ 100*L/2*φ := by gcongr
    linarith [mul_pos hL hφ]
  have hSb : σ*S ≤ σ*T + 76*L*(|v-u|) := by
    have q0 : 0 ≤ σ*T*(ψ+φ)/(2*φ) := by positivity
    have q1 : σ*S ≤ σ*T*(ψ+φ)/(2*φ) := by
      refine abs_le_of_sq_le_sq' ?_ q0 |>.2
      have a1 : (σ*S)^2 = S^2 := by rw [mul_pow, hσ2, one_mul]
      have a2 : (σ*T)^2 = T^2 := by rw [mul_pow, hσ2, one_mul]
      rw [div_pow, le_div_iff₀ (by positivity), mul_pow (σ*T), a1, a2]
      nlinarith [mul_nonneg (sq_nonneg T) (sq_nonneg (ψ-φ)), mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 4*φ)]
    have q2 : σ*T*(ψ+φ)/(2*φ) = σ*T + σ*T/(2*φ)*(ψ-φ) := by field_simp; ring
    have q3 : σ*T/(2*φ) ≤ 76*L := by rw [div_le_iff₀ (by positivity)]; linarith
    have q4 : σ*T/(2*φ)*(ψ-φ) ≤ 76*L*|v-u| := by
      refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlip) (by positivity)).trans ?_
      gcongr
    linarith
  have e : σ*(w v - w u) = σ*S - σ*T + σ*((c-a)/2*(ψ-φ)) + σ*((w c - w a)/(c-a)*(v-u)) := by
    rw [hS, hT]; unfold dev; ring
  have t1 : σ*((c-a)/2*(ψ-φ)) ≤ 50*L*|v-u| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hσa, one_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (c-a)/2)]
    exact mul_le_mul (by linarith) hlip (abs_nonneg _) (by positivity)
  have t2 : σ*((w c - w a)/(c-a)*(v-u)) ≤ L*|v-u| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hσa, one_mul, abs_mul]
    gcongr
    rw [abs_div, abs_of_pos p3, div_le_iff₀ p3]; exact hac
  have := mul_nonneg hL.le (abs_nonneg (v-u))
  rw [e]; linarith

/-- In a short bin, a chosen cut with little noise means little noise at all candidates. -/
theorem loud_quiet (hL : 0 < L) (hr : c-a ≤ L) (hu1 : a < u) (hu2 : u < c)
    (hv1 : a < v) (hv2 : v < c) (h : seen w a c v ≤ seen w a c u) (hq : bump w a c u ≤ L^3/8) :
    bump w a c v ≤ L^3 := by
  have h1 := bump_le (w := w) hv1 hv2
  have h2 := seen_le (w := w) hu1 hu2
  have p3 : 0 < c-a := by linarith
  have cube {x : ℝ} (e1 : a < x) (e2 : x < c) : (c-a)^2*arch a c x/2 ≤ L^3/8 := by
    have := arch_pos e1 e2
    have := arch_le e1 e2
    calc _ ≤ L^2*(L/4)/2 := by gcongr; linarith
      _ = _ := by ring
  linarith [cube hu1 hu2, cube hv1 hv2, pow_pos hL 3]

theorem quiet_left (hq : bump w a c v ≤ L^3) (hv1 : a < v) (hv2 : v < c) {q : ℝ}
    (hac : |w c - w a| ≤ q*(c-a)) : |w v - w a| ≤ √(L^3)*√(v-a) + q*(v-a) := by
  have p3 : 0 < c-a := by linarith
  have hφ := arch_pos hv1 hv2
  rw [bump_dev hv1 hv2, div_le_iff₀ hφ] at hq
  have hL3 : 0 ≤ L^3 := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hq) hφ
  have h1 : |dev w a c v| ≤ √(L^3)*√(v-a) := by
    rw [← Real.sqrt_mul hL3, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hq.trans (mul_le_mul_of_nonneg_left (arch_left hv1 hv2) hL3))
  have e : w v - w a = dev w a c v + (w c - w a)/(c-a)*(v-a) := by unfold dev; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_of_pos (sub_pos.mpr hv1), abs_div, abs_of_pos p3]
  gcongr
  rwa [div_le_iff₀ p3]

theorem quiet_right (hq : bump w a c v ≤ L^3) (hv1 : a < v) (hv2 : v < c) {q : ℝ}
    (hac : |w c - w a| ≤ q*(c-a)) : |w v - w c| ≤ √(L^3)*√(c-v) + q*(c-v) := by
  have p3 : 0 < c-a := by linarith
  have hφ := arch_pos hv1 hv2
  rw [bump_dev hv1 hv2, div_le_iff₀ hφ] at hq
  have hL3 : 0 ≤ L^3 := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hq) hφ
  have h1 : |dev w a c v| ≤ √(L^3)*√(c-v) := by
    rw [← Real.sqrt_mul hL3, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hq.trans (mul_le_mul_of_nonneg_left (arch_right hv1 hv2) hL3))
  have e : w v - w c = dev w a c v - (w c - w a)/(c-a)*(c-v) := by unfold dev; field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_of_pos (sub_pos.mpr hv2), abs_div, abs_of_pos p3]
  gcongr
  rwa [div_le_iff₀ p3]

end OracleCount.RandomCuts
