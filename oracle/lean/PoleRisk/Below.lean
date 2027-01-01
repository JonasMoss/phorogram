import PoleRisk.Basic

/-! # The bias of equal bins at a pole, from below

Let f ~ a|x-p|^(-β) on one side of p. The first whole bin on that side has a bias of at least c k^(-(1-2β)): on its
first third f is larger than on its last third, by at least a multiple of k^β (`pole_below`). This is for many bins. It
holds for every number of bins, since finer bins have less bias (`below_all`). -/

open MeasureTheory Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace OracleCount.PoleRisk
open GeneralPilot hiding bias
open SharpRisk SquareRisk.Lower

variable {f : ℝ → ℝ} {k : ℕ} {l r u v p a b c d β γ : ℝ}

/-- A lower bound from a part of the bin. -/
theorem part_ge (h : SDens f) (hlu : l ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (hd : ∀ x ∈ Ioo u v, d ≤ (f x - c)^2) :
    (v-u)*d ≤ ∫ x in l..r, (f x - c)^2 := by
  calc (v-u)*d = ∫ _ in u..v, d := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ x in u..v, (f x - c)^2 := intervalIntegral.integral_mono_on_of_le_Ioo huv
        intervalIntegrable_const (h.sq_int c u v) hd
    _ ≤ _ := intervalIntegral.integral_mono_interval hlu huv hvr (ae_of_all _ fun x => sq_nonneg _)
        (h.sq_int c l r)

/-- **Two levels.** If f is at least b on one part of length w and at most d ≤ b on another, then the bias is at least
w (b-d)²/4. -/
theorem two_levels (h : SDens f) {w u' : ℝ} (hw : 0 ≤ w) (hu : l ≤ u) (hu1 : u+w ≤ r) (hv : l ≤ u')
    (hv1 : u'+w ≤ r) (hdb : d ≤ b) (h1 : ∀ x ∈ Ioo u (u+w), b ≤ f x) (h2 : ∀ x ∈ Ioo u' (u'+w), f x ≤ d) :
    w*((b-d)^2/4) ≤ bias f l r := by
  unfold bias
  set m := (prim f r - prim f l)/(r-l)
  rcases le_total m ((b+d)/2) with hm | hm
  · have := part_ge h (c := m) (d := (b-d)^2/4) hu (by linarith) hu1 fun x hx => by
      have := h1 x hx
      nlinarith
    rwa [add_sub_cancel_left] at this
  · have := part_ge h (c := m) (d := (b-d)^2/4) hv (by linarith) hv1 fun x hx => by
      have := h2 x hx
      nlinarith
    rwa [add_sub_cancel_left] at this

/-- **Finer bins have less bias.** -/
theorem refine_bin (h : SDens f) (hlr : l < r) {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ Finset.range m, bias f (l + (r-l)*(i/m)) (l + (r-l)*((i+1)/m)) ≤ bias f l r := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hw := sub_pos.mpr hlr
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun x => (f x - (prim f r - prim f l)/(r-l))^2) (a := fun i : ℕ => l + (r-l)*((i:ℝ)/m))
    (n := m) fun i _ => h.sq_int _ _ _
  simp only [Nat.cast_zero, zero_div, mul_zero, add_zero, div_self hm'.ne', mul_one, add_sub_cancel] at h1
  rw [bias, ← h1]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Nat.cast_add, Nat.cast_one]
  refine h.bias_le ?_ _
  gcongr; linarith

theorem refine_even (h : SDens f) (hk : 0 < k) {m : ℕ} (hm : 0 < m) : evenBias f (k*m) ≤ evenBias f k := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have e (F : ℕ → ℝ) (j : ℕ) : ∑ i ∈ Finset.range (j*m), F i =
      ∑ i ∈ Finset.range j, ∑ s ∈ Finset.range m, F (i*m+s) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [evenBias, e]
  refine Finset.sum_le_sum fun j _ => ?_
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) (refine_bin h (edge_lt hk j) hm)
  congr 1 <;> push_cast <;> field_simp <;> ring

theorem below_all (h : SDens f) (hc : 0 < c) {K : ℕ}
    (hK : ∀ k : ℕ, K ≤ k → 0 < k → c * (k:ℝ)^(-γ) ≤ evenBias f k) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ k : ℕ, 0 < k → c' * (k:ℝ)^(-γ) ≤ evenBias f k := by
  have hK' : (0:ℝ) < ((K+1:ℕ):ℝ) := by positivity
  refine ⟨c * ((K+1:ℕ):ℝ)^(-γ), by positivity, fun k hk => ?_⟩
  have h1 := hK (k*(K+1)) (by nlinarith) (by positivity)
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) hK'.le] at h1
  refine le_trans (le_of_eq (by ring)) (h1.trans (refine_even h hk K.succ_pos))

/-- The power has two levels on a bin that starts within one length of the pole. -/
theorem power_levels (hβ : 0 < β) (ha : 0 < a) : ∃ ε d : ℝ, 0 < ε ∧ ε < a ∧ 0 < d ∧ ∀ w > 0, ∀ s ∈ Icc (0:ℝ) 1,
    d * w^(-β) ≤ (a-ε)*((s+1/3)*w)^(-β) - (a+ε)*((s+2/3)*w)^(-β) := by
  set q : ℝ := (4/5)^(-β) with hq
  have hq1 : 1 < q := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num) (by linarith)
  have hε : a*(q-1)/(2*(q+1)) < a := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hq0 : 0 < q - 1 := by linarith
  refine ⟨a*(q-1)/(2*(q+1)), a*(q-1)/2*(5/3)^(-β), by positivity, hε, by positivity, fun w hw s hs => ?_⟩
  set ε := a*(q-1)/(2*(q+1)) with he
  have hs0 := hs.1
  have hs1 := hs.2
  have h1 : q * ((s+2/3)*w)^(-β) ≤ ((s+1/3)*w)^(-β) := by
    rw [hq, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  have h2 : (5/3:ℝ)^(-β) * w^(-β) ≤ ((s+2/3)*w)^(-β) := by
    rw [← Real.mul_rpow (by norm_num) hw.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  have h3 : (a-ε)*q - (a+ε) = a*(q-1)/2 := by rw [he]; field_simp; ring
  calc _ = a*(q-1)/2 * ((5/3:ℝ)^(-β) * w^(-β)) := by ring
    _ ≤ a*(q-1)/2 * ((s+2/3)*w)^(-β) := by gcongr
    _ = (a-ε)*(q*((s+2/3)*w)^(-β)) - (a+ε)*((s+2/3)*w)^(-β) := by rw [← h3]; ring
    _ ≤ _ := by gcongr

/-- The bounds that f ~ a|x-p|^(-β) gives. -/
theorem pole_bounds {F : Filter ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε)
    (h : f ~[F] fun x => a*|x-p|^(-β)) :
    ∀ᶠ x in F, (a-ε)*|x-p|^(-β) ≤ f x ∧ f x ≤ (a+ε)*|x-p|^(-β) := by
  filter_upwards [h.isLittleO.def (c := ε/a) (by positivity)] with x hx
  have h0 : 0 ≤ |x-p|^(-β) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ a*|x-p|^(-β)),
    show ε/a*(a*|x-p|^(-β)) = ε*|x-p|^(-β) by field_simp, abs_le] at hx
  simp only [Pi.sub_apply] at hx
  constructor <;> linarith [hx.1, hx.2]

/-- **The bias from below.** One side of one pole is enough. -/
theorem pole_below (h : SDens f) (hβ : 0 < β) (ha : 0 < a)
    (hp : (0 ≤ p ∧ p < 1 ∧ f ~[𝓝[>] p] fun x => a*|x-p|^(-β)) ∨
      (0 < p ∧ p ≤ 1 ∧ f ~[𝓝[<] p] fun x => a*|x-p|^(-β))) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k → c * (k:ℝ)^(-(1-2*β)) ≤ evenBias f k := by
  obtain ⟨ε, d, hε, hεa, hd, hl⟩ := power_levels hβ ha
  refine ⟨d^2/12, by positivity, ?_⟩
  have key (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j < k)
      (hb : d*(1/(k:ℝ))^(-β) ≤ 0 ∨ 1/(k:ℝ)/3*((d*(1/(k:ℝ))^(-β))^2/4) ≤ bias f ((j:ℝ)/k) (((j:ℝ)+1)/k)) :
      d^2/12 * (k:ℝ)^(-(1-2*β)) ≤ evenBias f k := by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have h0 : 0 < d*(1/(k:ℝ))^(-β) := by positivity
    have hb := hb.resolve_left (not_le.mpr h0)
    have h1 : bias f ((j:ℝ)/k) (((j:ℝ)+1)/k) ≤ evenBias f k :=
      Finset.single_le_sum (f := fun j : ℕ => bias f ((j:ℝ)/k) (((j:ℝ)+1)/k))
        (fun i _ => bias_nonneg (edge_lt hk i).le) (Finset.mem_range.mpr hj)
    refine le_trans (le_of_eq ?_) (hb.trans h1)
    have e1 : (1/(k:ℝ))^(-β) = (k:ℝ)^β := by
      rw [one_div, Real.inv_rpow hk'.le, Real.rpow_neg hk'.le, inv_inv]
    have e2 : (k:ℝ)^(-(1-2*β)) = ((k:ℝ)^β)^2 * (1/k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk'.le, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hk']
      congr 1; push_cast; ring
    rw [e1, e2]; ring
  rcases hp with ⟨hp0, hp1, hp⟩ | ⟨hp0, hp1, hp⟩
  · obtain ⟨ρ, hρ, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (pole_bounds ha hε hp)
    have hρ : p < ρ := hρ
    obtain ⟨K, hK⟩ := exists_nat_gt (2/min (ρ-p) (1-p))
    have hμ : 0 < min (ρ-p) (1-p) := lt_min (by linarith) (by linarith)
    refine ⟨K, fun k hkK hk => ?_⟩
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have h2 : 2 < k*min (ρ-p) (1-p) := by
      rw [div_lt_iff₀ hμ] at hK
      have : (K:ℝ) ≤ k := by exact_mod_cast hkK
      nlinarith
    have h3 : 2 < k*(ρ-p) := h2.trans_le (by gcongr; exact min_le_left _ _)
    have h4 : 2 < k*(1-p) := h2.trans_le (by gcongr; exact min_le_right _ _)
    set j := ⌈k*p⌉₊
    have j1 : k*p ≤ j := Nat.le_ceil _
    have j2 : (j:ℝ) < k*p+1 := Nat.ceil_lt_add_one (by positivity)
    have hj : j < k := by
      have : (j:ℝ) < k := by nlinarith
      exact_mod_cast this
    refine key k hk j hj (Or.inr ?_)
    set w := 1/(k:ℝ) with hw
    have hw0 : 0 < w := by positivity
    obtain ⟨s, hs⟩ : ∃ s, s = j - k*p := ⟨_, rfl⟩
    have e0 : (j:ℝ)/k = p + s*w := by rw [hs, hw]; field_simp; ring
    have e1 : ((j:ℝ)+1)/k = p + (s+1)*w := by rw [hs, hw]; field_simp; ring
    have hsI : s ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hρw : p + 2*w < ρ := by
      rw [hw, mul_one_div, ← lt_sub_iff_add_lt', div_lt_iff₀ hk']; linarith
    have hv (x : ℝ) (h1 : p < x) (h2 : x < p+2*w) := hb ⟨h1, h2.trans hρw⟩
    have hsw : 0 ≤ s*w := mul_nonneg hsI.1 hw0.le
    have hsw1 : s*w ≤ w := by nlinarith [hsI.2]
    have hl := hl w hw0 s hsI
    have hdw : 0 < d*w^(-β) := by positivity
    rw [e0, e1]
    refine le_trans ?_ (two_levels h (w := w/3) (u := p+s*w) (u' := p+(s+2/3)*w)
      (b := (a-ε)*((s+1/3)*w)^(-β)) (d := (a+ε)*((s+2/3)*w)^(-β)) (by positivity) le_rfl (by linarith)
      (by linarith) (by linarith) (by linarith) (fun x hx => ?_) (fun x hx => ?_))
    · gcongr
    · have hx0 : p < x := by linarith [hx.1]
      refine le_trans ?_ (hv x hx0 (by linarith [hx.2])).1
      rw [abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hx.2])
        (by linarith)) (by linarith)
    · have hx0 : p < x := by linarith [hx.1]
      refine (hv x hx0 (by linarith [hx.2])).2.trans ?_
      rw [abs_of_pos (by linarith)]
      have : 0 ≤ s := hsI.1
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hx.1])
        (by linarith)) (by linarith)
  · obtain ⟨ρ, hρ, hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (pole_bounds ha hε hp)
    have hρ : ρ < p := hρ
    obtain ⟨K, hK⟩ := exists_nat_gt (2/min (p-ρ) p)
    have hμ : 0 < min (p-ρ) p := lt_min (by linarith) hp0
    refine ⟨K, fun k hkK hk => ?_⟩
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have h2 : 2 < k*min (p-ρ) p := by
      rw [div_lt_iff₀ hμ] at hK
      have : (K:ℝ) ≤ k := by exact_mod_cast hkK
      nlinarith
    have h3 : 2 < k*(p-ρ) := h2.trans_le (by gcongr; exact min_le_left _ _)
    have h4 : 2 < k*p := h2.trans_le (by gcongr; exact min_le_right _ _)
    obtain ⟨j, hj⟩ : ∃ j, ⌊k*p⌋₊ = j+1 :=
      Nat.exists_eq_add_one.mpr (Nat.floor_pos.mpr (by linarith))
    have j1 : (j:ℝ)+1 ≤ k*p := by
      have := Nat.floor_le (show 0 ≤ k*p by linarith)
      rw [hj] at this; exact_mod_cast this
    have j2 : k*p < (j:ℝ)+1+1 := by
      have := Nat.lt_floor_add_one (k*p)
      rw [hj] at this; exact_mod_cast this
    have hjk : j < k := by
      have : (j:ℝ) < k := by nlinarith
      exact_mod_cast this
    refine key k hk j hjk (Or.inr ?_)
    set w := 1/(k:ℝ) with hw
    have hw0 : 0 < w := by positivity
    obtain ⟨s, hs⟩ : ∃ s, s = k*p - (j+1) := ⟨_, rfl⟩
    have e0 : (j:ℝ)/k = p - (s+1)*w := by rw [hs, hw]; field_simp; ring
    have e1 : ((j:ℝ)+1)/k = p - s*w := by rw [hs, hw]; field_simp; ring
    have hsI : s ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hρw : ρ < p - 2*w := by
      rw [hw, mul_one_div, lt_sub_comm, div_lt_iff₀ hk']; linarith
    have hv (x : ℝ) (h1 : p-2*w < x) (h2 : x < p) := hb ⟨hρw.trans h1, h2⟩
    have hsw : 0 ≤ s*w := mul_nonneg hsI.1 hw0.le
    have hsw1 : s*w ≤ w := by nlinarith [hsI.2]
    have hl := hl w hw0 s hsI
    have hdw : 0 < d*w^(-β) := by positivity
    rw [e0, e1]
    refine le_trans ?_ (two_levels h (w := w/3) (u := p-(s+1/3)*w) (u' := p-(s+1)*w)
      (b := (a-ε)*((s+1/3)*w)^(-β)) (d := (a+ε)*((s+2/3)*w)^(-β)) (by positivity) (by linarith) (by linarith)
      le_rfl (by linarith) (by linarith) (fun x hx => ?_) (fun x hx => ?_))
    · gcongr
    · have hx0 : x < p := by linarith [hx.2]
      refine le_trans ?_ (hv x (by linarith [hx.1]) hx0).1
      rw [abs_of_neg (by linarith)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hx.1])
        (by linarith)) (by linarith)
    · have hx0 : x < p := by linarith [hx.2]
      refine (hv x (by linarith [hx.1]) hx0).2.trans ?_
      rw [abs_of_neg (by linarith)]
      have : 0 ≤ s := hsI.1
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hx.2])
        (by linarith)) (by linarith)

end OracleCount.PoleRisk
