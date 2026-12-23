module

public import GridH1.ZeroNoise
public import GridH1.ZeroShare

/-! # A cheap partition of any grid interval in a shell

Let τ³ = n a ρ. The bins are about ρ/τ long and start at multiples of one number of grid cells. Only
the first and the last bin depend on the interval. On the event `Calm` their cost is at most
C L a with L = 1+log n, and the other bins cost C τ a in mean. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {lo hi u v a ρ τ : ℝ} {n G : ℕ} {X : Fin n → ℝ} {p q : ℕ}

theorem one_noise (s : Shell f g lo hi u v a ρ) (hf : Dens f g) (hG : 0 < G) (hn : 0 < n)
    (hX : Calm f G X) (hpq : p < q) (hu : u ≤ (p:ℝ)/G) (hv : (q:ℝ)/G ≤ v)
    (hL : 1+log n ≤ n*a*((q:ℝ)/G-(p:ℝ)/G)) :
    n*(massErr f X ((p:ℝ)/G) ((q:ℝ)/G)^2/((q:ℝ)/G-(p:ℝ)/G)) ≤ 36*(hi+1)*(1+log n)*a := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  have hq : (q:ℝ)/G ≤ 1 := hv.trans s.right
  have h1 := hX p q hpq.le (by rw [div_le_one hG'] at hq; exact_mod_cast hq)
  have hlt : (p:ℝ)/G < (q:ℝ)/G := div_lt_div_of_pos_right (by exact_mod_cast hpq) hG'
  have h2 := (s.mass hf hu hlt.le hv).2
  have ha := s.a_pos
  have hhi := s.hi_one
  change _ ≤ 36*(1+log n)*(n*(prim f ((q:ℝ)/G) - prim f ((p:ℝ)/G)) + (1+log n)) at h1
  set d := (q:ℝ)/G-(p:ℝ)/G
  have hd : 0 < d := sub_pos.mpr hlt
  rw [mul_div_assoc', div_le_iff₀ hd]
  refine le_of_mul_le_mul_left ?_ hn'
  calc (n:ℝ)*(n*massErr f X ((p:ℝ)/G) ((q:ℝ)/G)^2) =
        (n*massErr f X ((p:ℝ)/G) ((q:ℝ)/G))^2 := by ring
    _ ≤ 36*(1+log n)*(n*(hi*a*d) + n*a*d) := h1.trans (by gcongr)
    _ = _ := by ring

theorem one_bias (s : Shell f g lo hi u v a ρ) (hτ : 0 < τ)
    (hn : (n:ℝ)*a*ρ = τ^3) {l : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 8*ρ/τ) :
    n*(l^2*∫ x in u..v, g x ^ 2) ≤ 64*hi*(τ*a) := by
  have ha := s.a_pos
  have hr := s.rho_pos
  have hhi := s.hi_one
  have h0 : 0 ≤ ∫ x in u..v, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall s.lt.le fun _ => sq_nonneg _
  calc _ ≤ n*((8*ρ/τ)^2*(hi*a^2/ρ)) := by have := s.energy; gcongr
    _ = 64*hi*a*(n*a*ρ)/τ^2 := by field_simp; ring
    _ = _ := by rw [hn]; field_simp

theorem lattice_size (hτ : 0 < τ) (hG : 0 < G) (h : τ ≤ G*ρ) :
    ∃ q : ℕ, 0 < q ∧ ρ/τ ≤ (q:ℝ)/G ∧ (q:ℝ)/G ≤ 2*ρ/τ := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h1 : 1 ≤ G*ρ/τ := (one_le_div hτ).mpr h
  refine ⟨⌈G*ρ/τ⌉₊, Nat.ceil_pos.mpr (by linarith), ?_, ?_⟩
  · rw [le_div_iff₀ hG']
    refine le_trans (le_of_eq (by ring)) (Nat.le_ceil _)
  · rw [div_le_iff₀ hG']
    refine (Nat.ceil_lt_add_one (by linarith)).le.trans ?_
    have : 2*ρ/τ*G = 2*(G*ρ/τ) := by ring
    linarith

/-- The cells of the lattice inside the shell. -/
def latticeCells (u v : ℝ) (G q : ℕ) : Finset ℕ :=
  (Finset.range G).filter fun i => u ≤ ((i*q:ℕ):ℝ)/G ∧ (((i+1)*q:ℕ):ℝ)/G ≤ v

/-- The random part of the cost. -/
def latticeNoise (f : ℝ → ℝ) (u v : ℝ) (G q : ℕ) (X : Fin n → ℝ) : ℝ :=
  ∑ i ∈ latticeCells u v G q, massErr f X (((i*q:ℕ):ℝ)/G) ((((i+1)*q:ℕ):ℝ)/G)^2/((q:ℝ)/G)

theorem latticeNoise_nonneg (X : Fin n → ℝ) (q : ℕ) : 0 ≤ latticeNoise f u v G q X :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem latticeNoise_mean (s : Shell f g lo hi u v a ρ) (hf : Dens f g) (hn : 0 < n) (hG : 0 < G)
    (hq : 0 < q) (hτ : 0 < τ) (h1 : ρ/τ ≤ (q:ℝ)/G) :
    Integrable (latticeNoise (n := n) f u v G q) (iidLaw (densLaw f) n) ∧
      n*∫ X, latticeNoise f u v G q X ∂iidLaw (densLaw f) n ≤ hi*(τ*a) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha := s.a_pos
  have hr := s.rho_pos
  have hhi := s.hi_one
  have hc (i) (hi : i ∈ latticeCells u v G q) := (Finset.mem_filter.mp hi).2
  have hle (i : ℕ) : ((i*q:ℕ):ℝ)/G ≤ (((i+1)*q:ℕ):ℝ)/G :=
    grid_le G (Nat.mul_le_mul_right q (Nat.le_succ i))
  have hv (i) (hi : i ∈ latticeCells u v G q) := hf.mass_var hn (l := ((i*q:ℕ):ℝ)/G)
    (r := (((i+1)*q:ℕ):ℝ)/G) (by positivity) (hle i) ((hc i hi).2.trans s.right)
  refine ⟨integrable_finsetSum _ fun i hi => (hv i hi).1.div_const _, ?_⟩
  unfold latticeNoise
  rw [integral_finsetSum _ fun i hi => (hv i hi).1.div_const _]
  let F (i : ℕ) := prim f (((i*q:ℕ):ℝ)/G)
  have htel : ∑ i ∈ latticeCells u v G q, (F (i+1) - F i) ≤ hi*a*ρ := by
    rcases (latticeCells u v G q).eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.sum_empty]; positivity
    set S := latticeCells u v G q
    set l := S.min' h0
    set r := S.max' h0
    have hl := hc l (S.min'_mem h0)
    have hr' := hc r (S.max'_mem h0)
    have hlr : l ≤ r := S.min'_le_max' h0
    have hFm : Monotone F := fun i j hij => hf.mono (grid_le G (Nat.mul_le_mul_right q hij))
    calc _ ≤ ∑ i ∈ Finset.Ico l (r+1), (F (i+1) - F i) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Ico.mpr
            ⟨S.min'_le i hi, Nat.lt_succ_of_le (S.le_max' i hi)⟩) fun i _ _ =>
            sub_nonneg.mpr (hFm (Nat.le_succ i))
      _ = F (r+1) - F l := Finset.sum_Ico_sub F (by omega)
      _ ≤ hi*a*((((r+1)*q:ℕ):ℝ)/G - ((l*q:ℕ):ℝ)/G) :=
          (s.mass hf hl.1 (grid_le G (Nat.mul_le_mul_right q (by omega))) hr'.2).2
      _ ≤ hi*a*ρ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [s.len, hl.1, hr'.2]
  have h2 : ∑ i ∈ latticeCells u v G q, ∫ X, massErr f X (((i*q:ℕ):ℝ)/G)
      ((((i+1)*q:ℕ):ℝ)/G)^2/((q:ℝ)/G) ∂iidLaw (densLaw f) n ≤ hi*a*ρ/n/(ρ/τ) := by
    calc _ ≤ ∑ i ∈ latticeCells u v G q, (F (i+1) - F i)/n/(ρ/τ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [integral_div]
          have h3 := (hv i hi).2
          have h4 : 0 ≤ F (i+1) - F i := sub_nonneg.mpr (hf.mono (hle i))
          exact div_le_div₀ (by positivity) h3 (by positivity) h1
      _ = (∑ i ∈ latticeCells u v G q, (F (i+1) - F i))/n/(ρ/τ) := by
          rw [Finset.sum_div, Finset.sum_div]
      _ ≤ _ := by gcongr
  refine (mul_le_mul_of_nonneg_left h2 hn'.le).trans (le_of_eq ?_)
  field_simp

/-- **The cheap partition.** -/
theorem shell_cheap (s : Shell f g lo hi u v a ρ) (hf : Dens f g) (hG : 0 < G) (hn : 0 < n)
    (hτ : 1 ≤ τ) (hnτ : (n:ℝ)*a*ρ = τ^3) (hL : 1+log n ≤ τ) {q : ℕ} (hq : 0 < q)
    (h1 : ρ/τ ≤ (q:ℝ)/G) (h2 : (q:ℝ)/G ≤ 2*ρ/τ) (hX : Calm f G X) {x y : ℕ} (hxy : x < y)
    (hu : u ≤ (x:ℝ)/G) (hv : (y:ℝ)/G ≤ v) (hlen : 1+log n ≤ n*a*((y:ℝ)/G-(x:ℝ)/G)) :
    ∃ C, Patch (OnGrid G) ((x:ℝ)/G) ((y:ℝ)/G) C ∧
      n*lossOf f X C ≤ (136*hi+72)*(τ*a) + n*latticeNoise f u v G q X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hτ0 : 0 < τ := by linarith
  have ha := s.a_pos
  have hr := s.rho_pos
  have hhi := s.hi_one
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  have hyG : y ≤ G := by
    have := hv.trans s.right
    rw [div_le_one hG'] at this; exact_mod_cast this
  have hbias {l : ℝ} (h0 : 0 ≤ l) (h : l ≤ 8*ρ/τ) := one_bias s hτ0 hnτ h0 h
  have hend : 36*(hi+1)*(1+log n)*a ≤ 36*(hi+1)*(τ*a) := by
    calc _ = 36*(hi+1)*((1+log n)*a) := by ring
      _ ≤ _ := by gcongr
  have hsing {p r : ℕ} (hpr : p < r) (hr : r ≤ G) :
      Patch (OnGrid G) ((p:ℝ)/G) ((r:ℝ)/G) {((p:ℝ)/G, (r:ℝ)/G)} :=
    Patch.singleton (div_lt_div_of_pos_right (by exact_mod_cast hpr) hG')
      ⟨p, hpr.le.trans hr, rfl⟩ ⟨r, hr, rfl⟩
  have hsl {p r : ℕ} (hpr : p < r) : lossOf f X {((p:ℝ)/G, (r:ℝ)/G)} ≤
      ((r:ℝ)/G-(p:ℝ)/G)^2*(∫ z in (p:ℝ)/G..(r:ℝ)/G, g z ^ 2) +
        massErr f X ((p:ℝ)/G) ((r:ℝ)/G)^2/((r:ℝ)/G-(p:ℝ)/G) := by
    simpa [lossOf] using hf.loss_le (X := X)
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hpr) hG' : (p:ℝ)/G < (r:ℝ)/G)
  have hnoise := mul_nonneg hn'.le (latticeNoise_nonneg (f := f) (u := u) (v := v) (G := G) X q)
  by_cases hshort : y ≤ x + 4*q
  · refine ⟨_, hsing hxy hyG, ?_⟩
    have h3 : (y:ℝ)/G-(x:ℝ)/G ≤ 8*ρ/τ := by
      have h4 : (y:ℝ) ≤ x+4*q := by exact_mod_cast hshort
      rw [← sub_div]
      calc _ ≤ 4*q/(G:ℝ) := by gcongr; linarith
        _ = 4*((q:ℝ)/G) := by ring
        _ ≤ 4*(2*ρ/τ) := by gcongr
        _ = _ := by ring
    have h0 : 0 ≤ (y:ℝ)/G-(x:ℝ)/G := sub_nonneg.mpr (grid_le G hxy.le)
    have h4 := hbias h0 h3
    have h5 := one_noise s hf hG hn hX hxy hu hv hlen
    have h6 : ∫ z in (x:ℝ)/G..(y:ℝ)/G, g z ^ 2 ≤ ∫ z in u..v, g z ^ 2 :=
      intervalIntegral.integral_mono_interval hu (grid_le G hxy.le) hv
        (ae_of_all _ fun _ => sq_nonneg _) (hf.sq u v)
    have h7 := mul_le_mul_of_nonneg_left (hsl hxy) hn'.le
    have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hn'.le (sq_nonneg ((y:ℝ)/G-(x:ℝ)/G)))
    have h9 : 0 ≤ (hi+1)*(τ*a) := by positivity
    rw [mul_add] at h7
    linarith
  push Not at hshort
  have hdx := Nat.div_add_mod x q
  have hmx := Nat.mod_lt x hq
  have hdy := Nat.div_add_mod y q
  have hmy := Nat.mod_lt y hq
  set i₁ := x/q+2 with hi₁
  set j₁ := y/q-1 with hj₁
  have e1 : i₁*q = q*(x/q)+2*q := by rw [hi₁]; ring
  have hyq : 1 ≤ y/q := (Nat.one_le_div_iff hq).mpr (by omega)
  have e2 : j₁*q+q = q*(y/q) := by
    have : j₁+1 = y/q := by omega
    rw [← this]; ring
  have hx1 : x + q ≤ i₁*q := by omega
  have hx2 : i₁*q ≤ x + 2*q := by omega
  have hy1 : j₁*q + q ≤ y := by omega
  have hy2 : y ≤ j₁*q + 2*q := by omega
  have hij : i₁ ≤ j₁ := by
    refine le_of_mul_le_mul_right ?_ hq
    omega
  obtain ⟨C, hC, hCl⟩ := knots_patch (g := g) hf X hG (a := fun i => (i₁+i)*q) (j₁-i₁)
    (fun i _ => Nat.mul_lt_mul_of_pos_right (by omega) hq)
    (fun i hi => (Nat.mul_le_mul_right q (by omega : i₁+i ≤ j₁)).trans (by omega))
  simp only [add_zero, show i₁+(j₁-i₁) = j₁ by omega] at hC
  have hA := hsing (show x < i₁*q by omega) (by
    have := Nat.mul_le_mul_right q hij
    omega)
  have hB := hsing (show j₁*q < y by omega) hyG
  have o1 : (x:ℝ)/G ≤ ((i₁*q:ℕ):ℝ)/G := grid_le G (by omega)
  have o2 : ((i₁*q:ℕ):ℝ)/G ≤ ((j₁*q:ℕ):ℝ)/G := grid_le G (Nat.mul_le_mul_right q hij)
  have o3 : ((j₁*q:ℕ):ℝ)/G ≤ (y:ℝ)/G := grid_le G (by omega)
  refine ⟨_, (hA.append hC o1 o2).append hB (o1.trans o2) o3, ?_⟩
  rw [(hA.append hC o1 o2).lossOf_append hB, hA.lossOf_append hC]
  have hqn : 1+log n ≤ n*a*((q:ℝ)/G) := by
    calc 1+log n ≤ τ := hL
      _ ≤ τ^2 := le_self_pow₀ hτ (by norm_num)
      _ = n*a*(ρ/τ) := by rw [mul_div_assoc', hnτ]; field_simp
      _ ≤ _ := by gcongr
  have w1 : (q:ℝ)/G ≤ ((i₁*q:ℕ):ℝ)/G - (x:ℝ)/G := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hG'.le
    have : ((x+q:ℕ):ℝ) ≤ ((i₁*q:ℕ):ℝ) := by exact_mod_cast hx1
    push_cast at this ⊢; linarith
  have w2 : (q:ℝ)/G ≤ (y:ℝ)/G - ((j₁*q:ℕ):ℝ)/G := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hG'.le
    have : ((j₁*q+q:ℕ):ℝ) ≤ (y:ℝ) := by exact_mod_cast hy1
    push_cast at this ⊢; linarith
  have w3 : ((i₁*q:ℕ):ℝ)/G - (x:ℝ)/G ≤ 2*((q:ℝ)/G) := by
    rw [← sub_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hG'.le
    have : ((i₁*q:ℕ):ℝ) ≤ ((x+2*q:ℕ):ℝ) := by exact_mod_cast hx2
    push_cast at this ⊢; linarith
  have w4 : (y:ℝ)/G - ((j₁*q:ℕ):ℝ)/G ≤ 2*((q:ℝ)/G) := by
    rw [← sub_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hG'.le
    have : (y:ℝ) ≤ ((j₁*q+2*q:ℕ):ℝ) := by exact_mod_cast hy2
    push_cast at this ⊢; linarith
  have hna : (0:ℝ) < n*a := by positivity
  have n1 := one_noise s hf hG hn hX (show x < i₁*q by omega) hu (o2.trans (o3.trans hv))
    (hqn.trans (mul_le_mul_of_nonneg_left w1 hna.le))
  have n2 := one_noise s hf hG hn hX (show j₁*q < y by omega) (hu.trans (o1.trans o2)) hv
    (hqn.trans (mul_le_mul_of_nonneg_left w2 hna.le))
  have hq0 : 0 ≤ (q:ℝ)/G := by positivity
  set l := 2*((q:ℝ)/G)
  have hl : l ≤ 8*ρ/τ := by
    have e : 8*ρ/τ = 4*(2*ρ/τ) := by ring
    have : 0 ≤ 2*ρ/τ := by positivity
    linarith
  have hb := hbias (by positivity) hl
  have g0 {x y : ℝ} (h : x ≤ y) : 0 ≤ ∫ z in x..y, g z ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _
  have b1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hq0.trans w1) w3 2) (g0 o1)
  have b2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hq0.trans w2) w4 2) (g0 o3)
  have hmid : lossOf f X C ≤ l^2*(∫ z in ((i₁*q:ℕ):ℝ)/G..((j₁*q:ℕ):ℝ)/G, g z ^ 2) +
      latticeNoise f u v G q X := by
    refine hCl.trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have e : ∫ z in ((i₁*q:ℕ):ℝ)/G..((j₁*q:ℕ):ℝ)/G, g z ^ 2 = ∑ i ∈ Finset.range (j₁-i₁),
          ∫ z in (((i₁+i)*q:ℕ):ℝ)/G..(((i₁+(i+1))*q:ℕ):ℝ)/G, g z ^ 2 := by
        rw [intervalIntegral.sum_integral_adjacent_intervals
          (a := fun i => (((i₁+i)*q:ℕ):ℝ)/G) fun i _ => hf.sq _ _]
        simp only [add_zero, show i₁+(j₁-i₁) = j₁ by omega]
      rw [e, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h3 : (((i₁+(i+1))*q:ℕ):ℝ)/G - (((i₁+i)*q:ℕ):ℝ)/G = (q:ℝ)/G := by
        push_cast; ring
      rw [h3]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 (by simp only [l]; linarith) 2)
        (g0 (grid_le G (Nat.mul_le_mul_right q (by omega))))
    · have h3 (i : ℕ) : (((i₁+(i+1))*q:ℕ):ℝ)/G - (((i₁+i)*q:ℕ):ℝ)/G = (q:ℝ)/G := by
        push_cast; ring
      simp only [h3]
      simp only [← add_assoc]
      rw [← Finset.sum_Ico_eq_sum_range (fun i => massErr f X (((i*q:ℕ):ℝ)/G)
        ((((i+1)*q:ℕ):ℝ)/G)^2/((q:ℝ)/G))]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => by positivity
      obtain ⟨h4, h5⟩ := Finset.mem_Ico.mp hi
      have h6 := Nat.mul_le_mul_right q (show i+1 ≤ j₁ from h5)
      have h7 : i < G := by
        have h8 : i*1 ≤ i*q := Nat.mul_le_mul_left i hq
        have : (i+1)*q = i*q+q := by ring
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h7,
        hu.trans (o1.trans (grid_le G (Nat.mul_le_mul_right q h4))),
        (grid_le G h6).trans (o3.trans hv)⟩
  have hI : (∫ z in (x:ℝ)/G..((i₁*q:ℕ):ℝ)/G, g z ^ 2) +
      (∫ z in ((i₁*q:ℕ):ℝ)/G..((j₁*q:ℕ):ℝ)/G, g z ^ 2) +
      (∫ z in ((j₁*q:ℕ):ℝ)/G..(y:ℝ)/G, g z ^ 2) ≤ ∫ z in u..v, g z ^ 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.sq _ _) (hf.sq _ _),
      intervalIntegral.integral_add_adjacent_intervals (hf.sq _ _) (hf.sq _ _)]
    exact intervalIntegral.integral_mono_interval hu (o1.trans (o2.trans o3)) hv
      (ae_of_all _ fun _ => sq_nonneg _) (hf.sq u v)
  have hI' := mul_le_mul_of_nonneg_left hI (mul_nonneg hn'.le (sq_nonneg l))
  have s1 := mul_le_mul_of_nonneg_left (hsl (show x < i₁*q by omega)) hn'.le
  have s2 := mul_le_mul_of_nonneg_left (hsl (show j₁*q < y by omega)) hn'.le
  have s3 := mul_le_mul_of_nonneg_left hmid hn'.le
  have t1 := mul_le_mul_of_nonneg_left b1 hn'.le
  have t2 := mul_le_mul_of_nonneg_left b2 hn'.le
  rw [mul_add] at s1 s2 s3
  linarith

end OracleCount.GridH1
