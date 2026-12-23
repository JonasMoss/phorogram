module

public import CountClt.LowerMean
public import CountClt.WaveOuter
import Mathlib.Tactic

/-! # The lower bound for the variance

Section 7 of `oracle/notes/clt-lean.md`. [0,1] is cut into K windows of equal mass, with K about
n^{1/3}/L. The waves on the windows reduce the mean count by a multiple of n^{2/3} in the sum
(`wave_sum`). With `covariance_bound` the variance of m - βN is at least cn, for every β
(`variance_lower_of`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n L K : ℕ} {b C T : ℝ} {p : ℕ → ℝ}

/-- The cells of window a. -/
def cells (p : ℕ → ℝ) (L a i : ℕ) : ℝ := p (2*L*a+i)

theorem cells_end (p : ℕ → ℝ) (L a : ℕ) : cells p L a (2*L) = cells p L (a+1) 0 := by
  simp only [cells]; congr 1

/-- A grid of K windows with L cells each. -/
structure Grid (f : ℝ → ℝ) (p : ℕ → ℝ) (L K : ℕ) : Prop where
  mono : Monotone p
  zero : p 0 = 0
  one : p (2*L*K) = 1
  cell : ∀ a < K, HalfCells f (cells p L a) L (1/(2*L*K))

namespace Grid

theorem start (h : Grid f p L K) : cells p L 0 0 = 0 := by unfold cells; simpa using h.zero

theorem stop (h : Grid f p L K) : cells p L K 0 = 1 := by unfold cells; simpa using h.one

theorem le (h : Grid f p L K) {a a' : ℕ} (ha : a ≤ a') : cells p L a 0 ≤ cells p L a' 0 :=
  h.mono (by simp only [add_zero]; exact Nat.mul_le_mul_left _ ha)

/-- The windows are long. -/
theorem long (h : Grid f p L K) {lo hi Λ B : ℝ} (hB : Bounds f lo hi Λ) (hf : Continuous f)
    (hL : 0 < L) (hT : 0 < T) (hK : K*(L:ℝ) ≤ T) (hB' : B*hi ≤ L) {a : ℕ} (ha : a < K) :
    B ≤ T*(cells p L (a+1) 0 - cells p L a 0) := by
  have hc := h.cell a ha
  have hK0 : (0:ℝ) < K := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hhi : 0 < hi := hB.lo_pos.trans_le ((hB.low 0 (by simp)).trans (hB.high 0 (by simp)))
  have h1 : ∫ x in cells p L a 0..cells p L a (2*L), f x = 1/K := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals fun i _ => hf.intervalIntegrable _ _,
      Finset.sum_congr rfl fun i hi => hc.mass i (Finset.mem_range.mp hi)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp
  have h2 := (hB.mass hf hc.left (hc.mono (Nat.zero_le _) le_rfl) hc.right).2
  rw [h1, cells_end] at h2
  set d := cells p L (a+1) 0 - cells p L a 0
  have h3 : (L:ℝ) ≤ hi*(T*d) := by
    calc (L:ℝ) = K*L*(1/K) := by field_simp
      _ ≤ T*(1/K) := by gcongr
      _ ≤ T*(hi*d) := by gcongr
      _ = _ := by ring
  have h4 : hi*B ≤ hi*(T*d) := by linarith
  exact le_of_mul_le_mul_left h4 hhi

end Grid

/-- **The waves reduce the mean count.** For suitable R and L the sum of the changes of the mean is
at most -c n^{2/3}. -/
theorem wave_sum (hr : Regular f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hS : ∃ b, 0 < b ∧ SideCuts f b) (hD : ∃ b C, 0 < b ∧ PointDefect f b C) :
    ∃ (c : ℝ) (R L : ℕ), 0 < c ∧ 0 < L ∧
      ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (p : ℕ → ℝ), 0 < K → Grid f p L K →
        K*(L:ℝ) ≤ (n:ℝ)^(1/3:ℝ) → (n:ℝ)^(1/3:ℝ) ≤ 2*L*K → ∀ win, IsWin win →
        ∑ a : Fin K, ((∫ w, win f n 0 1 w ∂poissonSample
            (waveLaw (densLaw f) (wave (cells p L a) L ((R:ℝ)^16/(n:ℝ)^(1/3:ℝ)))) n) -
          ∫ w, win f n 0 1 w ∂poissonSample (densLaw f) n) ≤ -(c*((n:ℝ)^(1/3:ℝ))^2) := by
  have hf := hr.cont
  have hd := hr.h1
  obtain ⟨b, hb, hS⟩ := hS
  obtain ⟨b', C, hb', hD⟩ := hD
  obtain ⟨lo, hi, Λ, hB⟩ := exists_bounds hf hr.pos hr.lip
  obtain ⟨c₀, hc₀, hlow⟩ := poisson_mean_lower hr hne hb' hD
  obtain ⟨C₂, hC₂⟩ := wave_outer hr hb hS
  obtain ⟨R, hR⟩ := exists_nat_ge (4*|C₂|/c₀+1)
  have hR1 : (1:ℝ) ≤ R := le_trans (by linarith [show 0 ≤ 4*|C₂|/c₀ by positivity]) hR
  obtain ⟨G, hG⟩ := hC₂ R (by exact_mod_cast hR1)
  let A := |G| + 3*(1+|C|)
  obtain ⟨L, hL⟩ := exists_nat_ge (max (max (4*A/c₀) (max (b*hi) (b'*hi))) 1)
  have l1 : 4*A/c₀ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have l2 : b*hi ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hL))
  have l3 : b'*hi ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hL))
  have l4 : (1:ℝ) ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by exact_mod_cast l4
  refine ⟨c₀/2, R, L, by positivity, hL0, ?_⟩
  filter_upwards [hlow, hG, mean_split hd hf hb' hD, mean_windows hd hf hb' hD,
    eventually_gt_atTop 0] with n hlow hG hM hW hn K p hK hp k1 k2 win hw
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set T := (n:ℝ)^(1/3:ℝ)
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  let z (a : ℕ) : ℝ := cells p L a 0
  have z0 : z 0 = 0 := hp.start
  have z1 : z K = 1 := hp.stop
  have zm {a a' : ℕ} (ha : a ≤ a') : z a ≤ z a' := hp.le ha
  have long {B : ℝ} (hB' : B*hi ≤ L) (a : ℕ) (ha : a < K) : B ≤ T*(z (a+1) - z a) :=
    hp.long hB hf hL0 hT k1 hB' ha
  have left {B : ℝ} (hB' : B*hi ≤ L) (a : ℕ) (ha : a ≤ K) : 0 = z a ∨ B ≤ T*(z a - 0) := by
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · exact .inl z0.symm
    · right
      obtain ⟨j, rfl⟩ : ∃ j, a = j+1 := ⟨a-1, by omega⟩
      refine (long hB' j (by omega)).trans ?_
      gcongr
      rw [← z0]; exact zm (Nat.zero_le _)
  have right {B : ℝ} (hB' : B*hi ≤ L) (a : ℕ) (ha : a ≤ K) : z a = 1 ∨ B ≤ T*(1 - z a) := by
    rcases ha.eq_or_lt with rfl | h0
    · exact .inl z1
    · right
      refine (long hB' a h0).trans ?_
      gcongr
      rw [← z1]; exact zm h0
  -- one window
  have one (a : ℕ) (ha : a < K) : (∫ w, win f n 0 1 w ∂poissonSample
      (waveLaw (densLaw f) (wave (cells p L a) L ((R:ℝ)^16/T))) n) -
        ∫ w, win f n 0 1 w ∂poissonSample (densLaw f) n ≤
      (|C₂| * (L/R) + A - (1+|C|))*T - segMean win f n (z a) (z (a+1)) := by
    have e1 : (fun w => win f n 0 1 w) = seg win f n 0 1 :=
      funext fun w => (seg_pos zero_lt_one w).symm
    have m1 : 1/2 ≤ T*(1/(2*L*K)) := by
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have m2 : T*(1/(2*L*K)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; exact k2
    have h1 := hG L (cells p L a) _ hL0 (hp.cell a ha) m1 m2 (left l2 a ha.le)
      (by rw [cells_end]; exact right l2 (a+1) ha) win hw
    rw [cells_end] at h1
    have h2 := (abs_le.mp (hM 0 (z (a+1)) 1 le_rfl le_rfl (left l3 _ ha)
      (right l3 _ ha) win hw)).1
    have h3 := (abs_le.mp (hM 0 (z a) (z (a+1)) le_rfl (by rw [← z1]; exact zm ha)
      (left l3 _ ha.le) (.inr (long l3 a ha)) win hw)).1
    have h4 : (C₂*(L/R) + G)*T ≤ (|C₂| * (L/R) + |G|)*T := by
      gcongr
      exacts [le_abs_self _, le_abs_self _]
    rw [e1]
    unfold segMean at h2 h3 ⊢
    simp only [A]
    change _ ≤ (∫ w, seg win f n 0 (z a) w ∂poissonSample (densLaw f) n) +
      (∫ w, seg win f n (z (a+1)) 1 w ∂poissonSample (densLaw f) n) + _ at h1
    linarith
  have h1 := hW K z z0 z1.le (fun a ha => long l3 a ha) win hw
  rw [z1] at h1
  have h2 := hlow win hw
  have h3 := Finset.sum_le_sum fun (a : Fin K) (_ : a ∈ Finset.univ) => one a a.2
  refine h3.trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_range fun a => segMean win f n (z a) (z (a+1))]
  -- the numbers
  have hR0 : (0:ℝ) < R := by linarith
  have hL' : (0:ℝ) < L := by linarith
  have t1 : (K:ℝ)*(|C₂| * (L/R)*T) ≤ c₀/4*T^2 := by
    have r1 : |C₂| ≤ c₀/4*R := by
      have : 4*|C₂|/c₀ ≤ R := by linarith
      rw [div_le_iff₀ hc₀] at this
      linarith
    calc _ = (|C₂|/R)*((K*L)*T) := by ring
      _ ≤ (c₀/4)*(T*T) := by
        have r2 : |C₂|/R ≤ c₀/4 := by rwa [div_le_iff₀ hR0]
        gcongr ?_*(?_*T)
      _ = _ := by ring
  have t2 : (K:ℝ)*(A*T) ≤ c₀/4*T^2 := by
    have r1 : A ≤ c₀/4*L := by rw [div_le_iff₀ hc₀] at l1; linarith
    calc _ ≤ (K:ℝ)*((c₀/4*L)*T) := by gcongr
      _ = (c₀/4)*((K*L)*T) := by ring
      _ ≤ (c₀/4)*(T*T) := by gcongr
      _ = _ := by ring
  linarith

/-- **Proposition 13**, from the cuts in a row and the defect at one point. -/
theorem variance_lower_of (hr : Regular f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hS : ∃ b, 0 < b ∧ SideCuts f b) (hD : ∃ b C, 0 < b ∧ PointDefect f b C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win → ∀ β : ℝ,
        c*n ≤ Var[fun w => win f n 0 1 w - β*(w.1:ℝ); poissonSample (densLaw f) n] := by
  have hf := hr.cont
  have hd := hr.h1
  have := hd.prob
  obtain ⟨lo, hi, Λ, hB⟩ := exists_bounds hf hr.pos hr.lip
  obtain ⟨c, R, L, hc, hL, hsum⟩ := wave_sum hr hne hS hD
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  set S := (R:ℝ)^16
  let E := Real.exp (2*L*S^2)
  have hE : 0 < E := Real.exp_pos _
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨c^2/E, by positivity, ?_⟩
  filter_upwards [hsum, hT.eventually_ge_atTop (2*L:ℝ), hT.eventually_ge_atTop S,
    eventually_gt_atTop 0] with n hsum t1 t2 hn win hw β
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hT0 : 0 < T := Real.rpow_pos_of_pos hn' _
  have e1 : (n:ℝ) = T^3 := by
    rw [hTd, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  -- the windows
  set K := ⌈T/(2*L)⌉₊
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have k2 : T ≤ 2*L*K := by
    have := Nat.le_ceil (T/(2*L)); rwa [div_le_iff₀' (by positivity)] at this
  have k1 : K*(L:ℝ) ≤ T := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ T/(2*L) by positivity)).le
    calc (K:ℝ)*L ≤ (T/(2*L)+1)*L := by gcongr
      _ = T/2 + L := by field_simp
      _ ≤ T := by linarith
  obtain ⟨p, p1, p2, p3, p4⟩ := exists_windows hB hf hd hK hL
  have hp : Grid f p L K := ⟨p1, p2, p3, p4⟩
  have hs := hsum K p hK hp k1 k2 win hw
  have hS0 : 0 ≤ S := by positivity
  have hκ : |S/T| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ t2 hT0.le
  have hL2 : MemLp (win f n 0 1) 2 (poissonSample (densLaw f) n) := by
    have e2 : win f n 0 1 = seg win f n 0 1 := funext fun w => (seg_pos zero_lt_one w).symm
    rw [e2]; exact seg_memLp hw hf hn 0 1 _ _
  have disj (a a' : ℕ) (haa : a < a') (ha' : a' < K) (x : ℝ) :
      wave (cells p L a) L (S/T) x * wave (cells p L a') L (S/T) x = 0 := by
    by_cases hx : x ∈ Ico (cells p L a 0) (cells p L a (2*L))
    · rw [(hp.cell a' ha').wave_out fun hx' => ?_, mul_zero]
      have h1 := hx.2
      rw [cells_end] at h1
      exact (h1.trans_le (hp.le haa)).not_ge hx'.1
    · rw [(hp.cell a (haa.trans ha')).wave_out hx, zero_mul]
  have hcov := covariance_bound (densLaw f) n (h := fun a : Fin K => wave (cells p L a) L (S/T))
    (fun a => wave_meas _ _ _) (fun a x => ((hp.cell a a.2).wave_abs x).trans hκ)
    (fun a => (hp.cell a a.2).wave_mean_zero hf hd) (fun a a' haa x => by
      rcases lt_or_gt_of_ne haa with h1 | h1
      · exact disj a a' h1 a'.2 x
      · rw [mul_comm]; exact disj a' a h1 a.2 x) hL2 β
  set V := Var[fun w => win f n 0 1 w - β*(w.1:ℝ); poissonSample (densLaw f) n]
  have hV : 0 ≤ V := variance_nonneg _ _
  have hen : ∑ a : Fin K, (Real.exp (((n:ℝ≥0):ℝ)*∫ x, wave (cells p L a) L (S/T) x ^ 2
      ∂densLaw f) - 1) ≤ T*E := by
    have h1 (a : Fin K) : Real.exp (((n:ℝ≥0):ℝ)*∫ x, wave (cells p L a) L (S/T) x ^ 2
        ∂densLaw f) - 1 ≤ E := by
      have h2 := (hp.cell a a.2).wave_energy (n := n) hf hd (S := S) hT0 e1 (by
        rw [mul_one_div, div_le_one (by positivity)]; exact k2)
      have h3 := Real.exp_le_exp.mpr h2
      rw [NNReal.coe_natCast]
      simp only [E]
      linarith
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr
    calc (K:ℝ) = K*1 := (mul_one _).symm
      _ ≤ K*L := by gcongr
      _ ≤ T := k1
  have h1 : (c*T^2)^2 ≤ V*(T*E) := by
    refine le_trans ?_ (hcov.trans (mul_le_mul_of_nonneg_left hen hV))
    refine sq_le_sq' ?_ ?_ |>.trans (le_of_eq (neg_sq _))
    all_goals nlinarith [show 0 ≤ c*T^2 by positivity]
  rw [e1, div_mul_eq_mul_div, div_le_iff₀ hE]
  refine le_of_mul_le_mul_right ?_ hT0
  calc c^2*T^3*T = (c*T^2)^2 := by ring
    _ ≤ _ := h1
    _ = _ := by ring

end OracleCount.CLT
