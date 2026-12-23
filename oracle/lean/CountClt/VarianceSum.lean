module

public import CountClt.LowerMean
public import CountClt.WaveOuter
import Mathlib.Tactic

/-! # The lower bound for the variance

Section 7 of `oracle/notes/clt-lean.md`, for a part [u,v] of [0,1]. The part is cut into K windows
of equal mass, with K about n^{1/3}/L. The waves on the windows reduce the mean count of the part by
a multiple of n^{2/3} in the sum (`wave_sum_part`), if this mean count has the order n^{2/3}. With
`covariance_bound` the variance of m[u,v] + Ψ - βN is at least cn, for every β and every statistic Ψ
of the data outside of [u,v) (`variance_lower_add`). The case Ψ = βN' with the number N' of data
outside of [u,v) is the bound for m[u,v] - βN[u,v] (`variance_lower_part_of`). The case Ψ = 0 for
[0,1] is Proposition 13 (`variance_lower_of`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n L K : ℕ} {b C T u v m : ℝ} {p : ℕ → ℝ}

/-- The cells of window a. -/
def cells (p : ℕ → ℝ) (L a i : ℕ) : ℝ := p (2*L*a+i)

theorem cells_end (p : ℕ → ℝ) (L a : ℕ) : cells p L a (2*L) = cells p L (a+1) 0 := by
  simp only [cells]; congr 1

/-- A grid of K windows of [u,v] with 2L half cells of mass m each. -/
structure Grid (f : ℝ → ℝ) (p : ℕ → ℝ) (L K : ℕ) (u v m : ℝ) : Prop where
  mono : Monotone p
  zero : p 0 = u
  one : p (2*L*K) = v
  cell : ∀ a < K, HalfCells f (cells p L a) L m

/-- **The windows of a part.** K windows of [u,v] of the same mass. -/
theorem exists_part_grid {lo hi Λ P : ℝ} (h : Bounds f lo hi Λ) (hf : Continuous f) (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) (hP : (∫ x in u..v, f x) = P) (hK : 0 < K) (hL : 0 < L) :
    ∃ p, Grid f p L K u v (P/(2*L*K)) := by
  have hJ : 0 < 2*L*K := by positivity
  have hJ' : (0:ℝ) < 2*L*K := by exact_mod_cast hJ
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := mass_grid h hf hu huv hv hP hJ
  have hI (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  have hP0 : 0 < P := by
    have := (h.mass hf hu huv.le hv).1
    rw [hP] at this
    exact (mul_pos h.lo_pos (sub_pos.mpr huv)).trans_le this
  have hstep (j : ℕ) (hj : j < 2*L*K) : ∫ x in p j..p (j+1), f x = P/(2*L*K) := by
    rw [← intervalIntegral.integral_interval_sub_left (hI u _) (hI u _), p5 j hj.le, p5 (j+1) hj]
    push_cast; ring
  refine ⟨p, p1, p2, p3 _ le_rfl, fun a ha => ?_⟩
  have hle : 2*L*a + 2*L ≤ 2*L*K := by nlinarith
  refine ⟨hu.trans (p4 _).1, (p4 _).2.trans hv, fun i hi => ?_, fun i hi => hstep _ (by omega)⟩
  refine (p1 (Nat.le_succ _)).lt_of_ne fun h1 => ?_
  have h2 := hstep (2*L*a+i) (by omega)
  have h3 : p (2*L*a+i) = p (2*L*a+i+1) := h1
  rw [← h3, intervalIntegral.integral_same] at h2
  exact (div_pos hP0 hJ').ne h2

namespace Grid

theorem start (h : Grid f p L K u v m) : cells p L 0 0 = u := by unfold cells; simpa using h.zero

theorem stop (h : Grid f p L K u v m) : cells p L K 0 = v := by unfold cells; simpa using h.one

theorem le (h : Grid f p L K u v m) {a a' : ℕ} (ha : a ≤ a') :
    cells p L a 0 ≤ cells p L a' 0 :=
  h.mono (by simp only [add_zero]; exact Nat.mul_le_mul_left _ ha)

/-- The windows are long. -/
theorem long (h : Grid f p L K u v m) {lo hi Λ B : ℝ} (hB : Bounds f lo hi Λ) (hf : Continuous f)
    (hT : 0 < T) (hm : 1/2 ≤ T*m) (hB' : B*hi ≤ L) {a : ℕ} (ha : a < K) :
    B ≤ T*(cells p L (a+1) 0 - cells p L a 0) := by
  have hc := h.cell a ha
  have hhi : 0 < hi := hB.lo_pos.trans_le ((hB.low 0 (by simp)).trans (hB.high 0 (by simp)))
  have h1 : ∫ x in cells p L a 0..cells p L a (2*L), f x = 2*L*m := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals fun i _ => hf.intervalIntegrable _ _,
      Finset.sum_congr rfl fun i hi => hc.mass i (Finset.mem_range.mp hi)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have h2 := (hB.mass hf hc.left (hc.mono (Nat.zero_le _) le_rfl) hc.right).2
  rw [h1, cells_end] at h2
  set d := cells p L (a+1) 0 - cells p L a 0
  have h3 : (L:ℝ) ≤ hi*(T*d) := by
    calc (L:ℝ) = 2*L*(1/2) := by ring
      _ ≤ 2*L*(T*m) := by gcongr
      _ = T*(2*L*m) := by ring
      _ ≤ T*(hi*d) := by gcongr
      _ = _ := by ring
  have h4 : hi*B ≤ hi*(T*d) := by linarith
  exact le_of_mul_le_mul_left h4 hhi

end Grid

/-- **The waves reduce the mean count of a part.** Let the mean count of [u,v) be at least
c₀ n^{2/3}. Then for suitable R and L the sum of the changes of the mean is at most -c₀/2 n^{2/3}.
-/
theorem wave_sum_part (hr : Regular f) (hS : ∃ b, 0 < b ∧ SideCuts f b)
    (hD : ∃ b C, 0 < b ∧ PointDefect f b C) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ R L : ℕ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (p : ℕ → ℝ) (u v m : ℝ), 0 ≤ u → v ≤ 1 →
      Grid f p L K u v m → K*(L:ℝ) ≤ (n:ℝ)^(1/3:ℝ) → 1/2 ≤ (n:ℝ)^(1/3:ℝ)*m →
      (n:ℝ)^(1/3:ℝ)*m ≤ 1 → ∀ win, IsWin win → c₀*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n u v →
        ∑ a : Fin K, ((∫ w, seg win f n u v w ∂poissonSample
            (waveLaw (densLaw f) (wave (cells p L a) L ((R:ℝ)^16/(n:ℝ)^(1/3:ℝ)))) n) -
          segMean win f n u v) ≤ -(c₀/2*((n:ℝ)^(1/3:ℝ))^2) := by
  have hf := hr.cont
  have hd := hr.h1
  obtain ⟨b, hb, hS⟩ := hS
  obtain ⟨b', C, hb', hD⟩ := hD
  obtain ⟨lo, hi, Λ, hB⟩ := exists_bounds hf hr.pos hr.lip
  obtain ⟨C₂, hC₂⟩ := wave_outer_part hr hb hS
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
  refine ⟨R, L, hL0, ?_⟩
  filter_upwards [hG, mean_split hd hf hb' hD, mean_windows hd hf hb' hD,
    eventually_gt_atTop 0] with n hG hM hW hn K p u v m hu hv hp k1 m1 m2 win hw hlow
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set T := (n:ℝ)^(1/3:ℝ)
  let z (a : ℕ) : ℝ := cells p L a 0
  have z0 : z 0 = u := hp.start
  have z1 : z K = v := hp.stop
  have zm {a a' : ℕ} (ha : a ≤ a') : z a ≤ z a' := hp.le ha
  have long {B : ℝ} (hB' : B*hi ≤ L) (a : ℕ) (ha : a < K) : B ≤ T*(z (a+1) - z a) :=
    hp.long hB hf hT m1 hB' ha
  have left {B : ℝ} (hB' : B*hi ≤ L) (a : ℕ) (ha : a ≤ K) : u = z a ∨ B ≤ T*(z a - u) := by
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · exact .inl z0.symm
    · right
      obtain ⟨j, rfl⟩ : ∃ j, a = j+1 := ⟨a-1, by omega⟩
      refine (long hB' j (by omega)).trans ?_
      gcongr
      rw [← z0]; exact zm (Nat.zero_le _)
  have right {B : ℝ} (hB' : B*hi ≤ L) (a : ℕ) (ha : a ≤ K) : z a = v ∨ B ≤ T*(v - z a) := by
    rcases ha.eq_or_lt with rfl | h0
    · exact .inl z1
    · right
      refine (long hB' a h0).trans ?_
      gcongr
      rw [← z1]; exact zm h0
  -- one window
  have one (a : ℕ) (ha : a < K) : (∫ w, seg win f n u v w ∂poissonSample
      (waveLaw (densLaw f) (wave (cells p L a) L ((R:ℝ)^16/T))) n) - segMean win f n u v ≤
      (|C₂| * (L/R) + A - (1+|C|))*T - segMean win f n (z a) (z (a+1)) := by
    have h1 := hG L (cells p L a) _ u v hL0 (hp.cell a ha) m1 m2 hu hv (left l2 a ha.le)
      (by rw [cells_end]; exact right l2 (a+1) ha) win hw
    rw [cells_end] at h1
    have h2 := (abs_le.mp (hM u (z (a+1)) v hu hv (left l3 _ ha)
      (right l3 _ ha) win hw)).1
    have h3 := (abs_le.mp (hM u (z a) (z (a+1)) hu (le_trans (by rw [← z1]; exact zm ha) hv)
      (left l3 _ ha.le) (.inr (long l3 a ha)) win hw)).1
    have h4 : (C₂*(L/R) + G)*T ≤ (|C₂| * (L/R) + |G|)*T := by
      gcongr
      exacts [le_abs_self _, le_abs_self _]
    simp only [A]
    change _ ≤ segMean win f n u (z a) + segMean win f n (z (a+1)) v + _ at h1
    linarith
  have h1 := hW K z (z0 ▸ hu) (z1.le.trans hv) (fun a ha => long l3 a ha) win hw
  rw [z0, z1] at h1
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

/-- **The lower bound from one part.** Let the mean count of [u,v) be at least c₀ n^{2/3}. Then the
variance of m[u,v] + Ψ - βN is at least cn, for each statistic Ψ of the data outside of [u,v) and
each β. -/
theorem variance_lower_add (hr : Regular f) (hS : ∃ b, 0 < b ∧ SideCuts f b)
    (hD : ∃ b C, 0 < b ∧ PointDefect f b C) {c₀ : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hc₀ : 0 < c₀) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      c₀*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n u v → ∀ Ψ : Batch → ℝ,
      Measurable[countField (Ico u v)ᶜ] Ψ → MemLp Ψ 2 (poissonSample (densLaw f) n) → ∀ β : ℝ,
        c*n ≤ Var[fun w => win f n u v w + Ψ w - β*(w.1:ℝ); poissonSample (densLaw f) n] := by
  have hf := hr.cont
  have hd := hr.h1
  have := hd.prob
  obtain ⟨lo, hi, Λ, hB⟩ := exists_bounds hf hr.pos hr.lip
  obtain ⟨R, L, hL, hsum⟩ := wave_sum_part hr hS hD hc₀
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  set S := (R:ℝ)^16
  let E := Real.exp (2*L*S^2)
  have hE : 0 < E := Real.exp_pos _
  -- the mass of the part
  obtain ⟨P, hP⟩ : ∃ P, (∫ x in u..v, f x) = P := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    have := (hB.mass hf hu huv.le hv).1
    rw [hP] at this
    exact (mul_pos hB.lo_pos (sub_pos.mpr huv)).trans_le this
  have hP1 : P ≤ 1 := by
    rw [← hP, ← densLaw_mass hd hu huv.le hv]; exact measureReal_le_one
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨(c₀/2)^2/E, by positivity, ?_⟩
  filter_upwards [hsum, hT.eventually_ge_atTop (2*L/P), hT.eventually_ge_atTop S,
    eventually_gt_atTop 0] with n hsum t1 t2 hn win hw hlow Ψ hΨ hΨ2 β
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hT0 : 0 < T := Real.rpow_pos_of_pos hn' _
  have e1 : (n:ℝ) = T^3 := by
    rw [hTd, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  rw [div_le_iff₀ hP0] at t1
  -- the windows
  set K := ⌈T*P/(2*L)⌉₊
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have k2 : T*P ≤ 2*L*K := by
    have := Nat.le_ceil (T*P/(2*L)); rwa [div_le_iff₀' (by positivity)] at this
  have k0 : K*(L:ℝ) ≤ T*P := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ T*P/(2*L) by positivity)).le
    calc (K:ℝ)*L ≤ (T*P/(2*L)+1)*L := by gcongr
      _ = T*P/2 + L := by field_simp
      _ ≤ T*P := by linarith
  have k1 : K*(L:ℝ) ≤ T := k0.trans (mul_le_of_le_one_right hT0.le hP1)
  have m1 : 1/2 ≤ T*(P/(2*L*K)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have m2 : T*(P/(2*L*K)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]; exact k2
  obtain ⟨p, hp⟩ := exists_part_grid hB hf hu huv hv hP hK hL
  have hs := hsum K p u v _ hu hv hp k1 m1 m2 win hw hlow
  have hS0 : 0 ≤ S := by positivity
  have hκ : |S/T| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ t2 hT0.le
  have hL2 := seg_memLp hw hf hn u v (densLaw f) n
  -- the statistic outside of the part keeps its mean
  have hΨi : Integrable Ψ (poissonSample (densLaw f) n) := hΨ2.integrable one_le_two
  have hΨm : Measurable Ψ := hΨ.mono (countField_le _) le_rfl
  have hA : MeasurableSet (Ico u v)ᶜ := measurableSet_Ico.compl
  have mean (a : Fin K) : (∫ w, (seg win f n u v w + Ψ w) ∂poissonSample
      (waveLaw (densLaw f) (wave (cells p L a) L (S/T))) n) -
        ∫ w, (seg win f n u v w + Ψ w) ∂poissonSample (densLaw f) n =
      (∫ w, seg win f n u v w ∂poissonSample
        (waveLaw (densLaw f) (wave (cells p L a) L (S/T))) n) - segMean win f n u v := by
    have := (hp.cell a a.2).waveLaw_prob hf hd hκ
    have hso := (hp.cell a a.2).waveLaw_same (κ := S/T) (A := (Ico u v)ᶜ)
      (disjoint_compl_left.mono_right (Ico_subset_Ico (hp.start ▸ hp.le (Nat.zero_le _))
        (by rw [cells_end]; exact hp.stop ▸ hp.le a.2)))
    have hi : Integrable Ψ (poissonSample
        (waveLaw (densLaw f) (wave (cells p L a) L (S/T))) n) := by
      have h1 : Integrable id ((poissonSample (densLaw f) n).map Ψ) :=
        (integrable_map_measure aestronglyMeasurable_id hΨm.aemeasurable).mpr hΨi
      rw [← hso.map hA n hΨ] at h1
      exact (integrable_map_measure aestronglyMeasurable_id hΨm.aemeasurable).mp h1
    rw [integral_add (seg_int hw hf hn u v _ n) hi, integral_add (seg_int hw hf hn u v _ n) hΨi,
      hso.mean hA n hΨ]
    unfold segMean; ring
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
      · rw [mul_comm]; exact disj a' a h1 a.2 x)
    (m := fun w => seg win f n u v w + Ψ w) (hL2.add hΨ2) β
  simp only [mean] at hcov
  simp only [seg_pos huv] at hs hcov
  set V := Var[fun w => win f n u v w + Ψ w - β*(w.1:ℝ); poissonSample (densLaw f) n]
  have hV : 0 ≤ V := variance_nonneg _ _
  have hen : ∑ a : Fin K, (Real.exp (((n:ℝ≥0):ℝ)*∫ x, wave (cells p L a) L (S/T) x ^ 2
      ∂densLaw f) - 1) ≤ T*E := by
    have h1 (a : Fin K) : Real.exp (((n:ℝ≥0):ℝ)*∫ x, wave (cells p L a) L (S/T) x ^ 2
        ∂densLaw f) - 1 ≤ E := by
      have h2 := (hp.cell a a.2).wave_energy (n := n) hf hd (S := S) hT0 e1 m2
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
  have h1 : (c₀/2*T^2)^2 ≤ V*(T*E) := by
    refine le_trans ?_ (hcov.trans (mul_le_mul_of_nonneg_left hen hV))
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ c₀/2*T^2) (le_neg_of_le_neg hs) 2
    rwa [neg_sq] at h2
  rw [e1, div_mul_eq_mul_div, div_le_iff₀ hE]
  refine le_of_mul_le_mul_right ?_ hT0
  calc (c₀/2)^2*T^3*T = (c₀/2*T^2)^2 := by ring
    _ ≤ _ := h1
    _ = _ := by ring

/-- **The lower bound on a part.** The count of [u,v) minus a multiple of the number of data in
[u,v). -/
theorem variance_lower_part_of (hr : Regular f) (hS : ∃ b, 0 < b ∧ SideCuts f b)
    (hD : ∃ b C, 0 < b ∧ PointDefect f b C) {c₀ : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hc₀ : 0 < c₀) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      c₀*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n u v → ∀ β : ℝ,
        c*n ≤ Var[fun w => win f n u v w - β*(cnt w u v : ℝ); poissonSample (densLaw f) n] := by
  have := hr.h1.prob
  obtain ⟨c, hc, h⟩ := variance_lower_add hr hS hD hu huv hv hc₀
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with n h win hw hlow β
  have hA : MeasurableSet (Ico u v)ᶜ := measurableSet_Ico.compl
  have h1 : MemLp (fun w => (countIn (Ico u v)ᶜ w : ℝ)) 2 (poissonSample (densLaw f) n) := by
    refine (size_memLp n).mono ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
      (measurable_countIn hA)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_natCast, Real.norm_natCast]
    exact_mod_cast countIn_le _ w
  have h2 : Measurable[countField (Ico u v)ᶜ] fun w => β*(countIn (Ico u v)ᶜ w : ℝ) := by
    let _ : MeasurableSpace Batch := countField (Ico u v)ᶜ
    exact ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
      (countIn_field hA subset_rfl)).const_mul β
  have h3 := h win hw hlow _ h2 (h1.const_mul β) β
  have e (w : Batch) : win f n u v w + β*(countIn (Ico u v)ᶜ w : ℝ) - β*(w.1:ℝ) =
      win f n u v w - β*(cnt w u v : ℝ) := by
    have h4 : countIn (Ico u v) w + countIn (Ico u v)ᶜ w = w.1 := by
      simp only [countIn, ← Finset.sum_add_distrib, mem_compl_iff]
      rw [Finset.sum_congr rfl (g := fun _ => 1) fun i _ => by split_ifs <;> simp_all]
      simp
    have h5 : (w.1:ℝ) = cnt w u v + countIn (Ico u v)ᶜ w := by exact_mod_cast h4.symm
    rw [h5]; ring
  simpa only [e] using h3

/-- **Proposition 13**, from the cuts in a row and the defect at one point. -/
theorem variance_lower_of (hr : Regular f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hS : ∃ b, 0 < b ∧ SideCuts f b) (hD : ∃ b C, 0 < b ∧ PointDefect f b C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win → ∀ β : ℝ,
        c*n ≤ Var[fun w => win f n 0 1 w - β*(w.1:ℝ); poissonSample (densLaw f) n] := by
  have := hr.h1.prob
  obtain ⟨b, C, hb, hD'⟩ := hD
  obtain ⟨c₀, hc₀, hlow⟩ := poisson_mean_lower hr hne hD'
  obtain ⟨c, hc, h⟩ := variance_lower_add hr hS ⟨b, C, hb, hD'⟩ le_rfl zero_lt_one le_rfl hc₀
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, hlow] with n h hlow win hw β
  simpa using h win hw (hlow win hw) (fun _ => 0) measurable_const (memLp_const 0) β

end OracleCount.CLT
