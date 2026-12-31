module

public import MenuLower.Mesh
public import MenuLower.Limit

/-! # The least priced value of a Gaussian block

A block pays μ = τ³ for every allowed cell. Either there are many allowed cells, or many windows of
width θ² without one, where θ is the smaller of κ and τ/b^(1/3) in natural units. So the least
priced value exceeds the free constant by a fixed multiple of the smaller of κ (ab)^(2/3) and
τ b^(1/3) a^(2/3) per unit length, if T and k are large. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MenuLower
open SharpRisk

variable {a b τ μ : ℝ} {T k : ℕ}

/-- In natural units, long blocks with fine cells and a price of θ³ for each allowed cell cost at
least C + cθ per unit length, for θ ≤ κ. Three cells are free. -/
def NaturalPrice (κ c : ℝ) : Prop := ∃ L η : ℝ, 0 < η ∧
  ∀ {θ ν d : ℝ} {m : ℕ} {B A : Finset ℕ}, 0 < θ → θ ≤ κ →
    θ^3 ≤ ν → 0 < d → d ≤ η * θ^2 → L ≤ m*d → m ∈ B → B.card ≤ 3 →
    (sharpC + c*θ) * (m*d) ≤ barRisk (B ∪ A) 1 1 d m + ν * A.card

/-- The same for all slopes a and densities b, for blocks of T units and k cells per unit. -/
def ModelGain (κ c : ℝ) : Prop := ∀ {a b τ : ℝ}, 0 < a → 0 < b → 0 < τ →
    ∃ q : ℕ, ∀ T k : ℕ, q ≤ T → q ≤ k →
      T * (sharpC * (b*a)^(2/3:ℝ) +
        c * min (κ * (b*a)^(2/3:ℝ)) (τ * (b^(1/3:ℝ) * a^(2/3:ℝ)))) ≤ modelPrice T k (τ^3) a b

/-- The bound in natural units. -/
theorem natural_price : ∃ κ > 0, ∃ c > 0, NaturalPrice κ c := by
  obtain ⟨μ₀, hμ₀, c₀, hc₀, H⟩ := window_excess
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc₀ one_pos
  refine ⟨min 1 μ₀, lt_min one_pos hμ₀, c/8, by positivity, 178, 1/2, by norm_num,
    fun {θ ν d m B A} hθ hκ hν hd hd2 hL hm hB => ?_⟩
  replace hd2 : 2*d ≤ θ^2 := by linarith
  have hθ1 : θ ≤ 1 := hκ.trans (min_le_left _ _)
  have hθμ : θ^2 ≤ μ₀ := by nlinarith [hκ.trans (min_le_right _ _)]
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hL; norm_num at hL
  have hmA : m ∈ B ∪ A := Finset.mem_union_left _ hm
  have hcard : ((B ∪ A).card : ℝ) ≤ 3 + A.card := by
    exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right hB _)
  -- the window
  have h2 : 2 ≤ θ^2/d := by rwa [le_div_iff₀ hd]
  let h := ⌊θ^2/d⌋₊
  have w1 : (h:ℝ) * d ≤ θ^2 := (le_div_iff₀ hd).1 (Nat.floor_le (by positivity))
  have w2 : θ^2/2 ≤ (h:ℝ) * d := by
    have h3 : θ^2/d < h + 1 := Nat.lt_floor_add_one _
    have h4 : θ^2/d/2 ≤ h := by linarith
    have := mul_le_mul_of_nonneg_right h4 hd.le
    have e : θ^2/d/2*d = θ^2/2 := by field_simp
    linarith
  have hw : 0 < (h:ℝ) * d := lt_of_lt_of_le (by positivity) w2
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw; norm_num at hw
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  let K := ⌈20/((h:ℝ)*d)⌉₊
  have k1 : 20 ≤ K * ((h:ℝ)*d) := (div_le_iff₀ hw).1 (Nat.le_ceil _)
  have k2 : (K:ℝ) ≤ 40/θ^2 + 1 := by
    have h3 : (K:ℝ) < 20/((h:ℝ)*d) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h4 : 20/((h:ℝ)*d) ≤ 20/(θ^2/2) := by gcongr
    have e : 20/(θ^2/2) = 40/θ^2 := by field_simp; norm_num
    linarith
  -- the number of windows
  have n1 : m*d/θ^2 - 1 ≤ ((m/h : ℕ):ℝ) := by
    have h3 : m < h*(m/h+1) := Nat.lt_mul_div_succ m hh
    have h4 : (m:ℝ) ≤ h*(((m/h:ℕ):ℝ)+1) := by exact_mod_cast h3.le
    have h5 := mul_le_mul_of_nonneg_right h4 hd.le
    have h6 : (m:ℝ)*d ≤ (((m/h:ℕ):ℝ)+1)*θ^2 := by
      have := mul_le_mul_of_nonneg_left w1 (by positivity : (0:ℝ) ≤ ((m/h:ℕ):ℝ)+1)
      linarith
    have := (div_le_iff₀ (by positivity : 0 < θ^2)).2 h6
    linarith
  let W := m*d/θ^2 - 80/θ^2 - 9 - 2*(A.card:ℝ)
  have hW : W ≤ (m/h : ℕ) - 2*K - 2*(B ∪ A).card := by
    simp only [W]
    have : 80/θ^2 = 2*(40/θ^2) := by ring
    linarith
  have h0 : sharpC * (m*d) + c/4 * (W*θ^3) ≤ barRisk (B ∪ A) 1 1 d m := by
    rcases le_total W 0 with hW0 | hW0
    · have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ c/4)
        (mul_nonpos_of_nonpos_of_nonneg hW0 (by positivity : 0 ≤ θ^3))
      linarith [sharpC_mul_le hd hm0, modelRisk_le_bar hm0 hmA 1 zero_le_one hd.le]
    · have h3 := H hd hh (w1.trans hθμ) hm0 hmA k1
      have s1 : θ/2 ≤ √(h*d) := Real.le_sqrt_of_sq_le (by nlinarith)
      have s2 : θ^3/4 ≤ h*d*√(h*d) := by
        calc θ^3/4 = θ^2/2*(θ/2) := by ring
          _ ≤ _ := mul_le_mul w2 s1 (by positivity) hw.le
      have s3 : W*(θ^3/4) ≤ ((m/h : ℕ) - 2*K - 2*(B ∪ A).card) * (h*d*√(h*d)) :=
        mul_le_mul hW s2 (by positivity) (hW0.trans hW)
      have s4 := mul_le_mul (min_le_left c₀ 1) s3 (by positivity) hc₀.le
      have e : c/4 * (W*θ^3) = c * (W*(θ^3/4)) := by ring
      rw [e]; linarith
  have e1 : W*θ^3 = (m*d - 80 - 9*θ^2 - 2*A.card*θ^2)*θ := by
    simp only [W]; field_simp
  rw [e1] at h0
  have p1 : c/2 * (A.card * θ^3) ≤ ν * A.card := by
    have h3 : c/2 ≤ 1 := by linarith [min_le_right c₀ 1]
    have h4 : (0:ℝ) ≤ A.card * θ^3 := by positivity
    calc _ ≤ 1 * (A.card * θ^3) := mul_le_mul_of_nonneg_right h3 h4
      _ = θ^3 * A.card := by ring
      _ ≤ _ := by gcongr
  have p2 : (m*d)/2 ≤ m*d - 80 - 9*θ^2 := by nlinarith
  have p3 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ c/4*θ)
  linarith

theorem base_card (T k : ℕ) : (baseCells T k).card ≤ 3 := Finset.card_le_three

theorem barRisk_le {A : Finset ℕ} {δ : ℝ} {m : ℕ} (hm : 0 < m) (hA : m ∈ A) (a : ℝ) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) : barRisk A a b δ m ≤ a^2*(m*δ)^3/12 + b := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine (integral_mono (barModel_int hm hA a hb hδ) (modelCost_integrable a b δ 0 m) fun g =>
    bar_le_one hm hA).trans_eq ?_
  simp only [modelCost]
  rw [integral_add (integrable_const _) (((gaussLaw_sum_sq_integrable _).const_mul _).div_const _),
    integral_div _ fun g : ℕ → ℝ => b * (∑ l ∈ Finset.Ico 0 m, g l)^2,
    integral_const_mul b, gaussLaw_sum_sq]
  simp only [integral_const, probReal_univ, one_smul, Nat.card_Ico, tsub_zero, Nat.cast_zero]
  rw [mul_div_cancel_right₀ _ hm']

theorem unit_len (hk : 0 < k) : ((T*k : ℕ):ℝ) * (1/k) = T := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  push_cast; field_simp

theorem modelPrice_le (hT : 0 < T) (hk : 0 < k) (μ a : ℝ) (hb : 0 ≤ b) :
    modelPrice T k μ a b ≤ a^2*(T:ℝ)^3/12 + b := by
  refine (Finset.inf'_le _ (b := ∅) (by simp)).trans ?_
  rw [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
  have := barRisk_le (Nat.mul_pos hT hk) (last_mem T k ∅) a hb
    (by positivity : (0:ℝ) ≤ 1/k)
  rwa [unit_len hk] at this

/-- Without gain, for all parameters. -/
theorem modelPrice_free (hT : 0 < T) (hk : 0 < k) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    T * (sharpC * (b*a)^(2/3:ℝ)) ≤ modelPrice T k μ a b := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm := Nat.mul_pos hT hk
  refine Finset.le_inf' _ _ fun A _ => ?_
  have h1 := modelRisk_ge ha hb (one_div_pos.mpr hk') hm
  have h2 := modelRisk_le_bar hm (last_mem T k A) a hb (one_div_pos.mpr hk').le
  have h3 : 0 ≤ μ * A.card := by positivity
  rw [unit_len hk, mul_comm a b] at h1
  linarith

/-- With gain, if T and k are large. The threshold depends on the slope, the density and τ. -/
theorem NaturalPrice.model {κ c : ℝ} (hκ : 0 < κ) (h : NaturalPrice κ c) : ModelGain κ c := by
  obtain ⟨L, η, hη, H⟩ := h
  intro a b τ ha hb hτ
  obtain ⟨t, ht, h1, h2⟩ := exists_scale ha hb
  let β := b^(1/3:ℝ)
  have hβ : 0 < β := Real.rpow_pos_of_pos hb _
  have hβ3 : β^3 = b := by
    simp only [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  let θ := min κ (τ/β)
  have hθ : 0 < θ := lt_min hκ (by positivity)
  have hθ3 : θ^3 ≤ τ^3/b := by
    have : θ^3 ≤ (τ/β)^3 := pow_le_pow_left₀ hθ.le (min_le_right _ _) 3
    rwa [div_pow, hβ3] at this
  obtain ⟨q, hq⟩ := exists_nat_ge (max (L/t) (max (t/(η*θ^2)) 1))
  have q1 := (le_max_left _ _).trans hq
  have q2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hq
  have q3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hq
  refine ⟨q, fun T k hT hk => ?_⟩
  have hT' : (q:ℝ) ≤ T := by exact_mod_cast hT
  have hk' : (q:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hlen : ((T*k : ℕ):ℝ) * (t*(1/k)) = t*T := by rw [← unit_len (T := T) hk1]; ring
  have egain : (b*a)^(2/3:ℝ) * θ = min (κ * (b*a)^(2/3:ℝ)) (τ * (β * a^(2/3:ℝ))) := by
    have e1 : (b*a)^(2/3:ℝ) = β^2 * a^(2/3:ℝ) := by
      rw [Real.mul_rpow hb.le ha.le]
      congr 1
      simp only [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
    have h3 : 0 ≤ (b*a)^(2/3:ℝ) := by positivity
    rw [mul_min_of_nonneg _ _ h3]
    congr 1
    · ring
    · rw [e1]; field_simp
  refine Finset.le_inf' _ _ fun A _ => ?_
  have h3 := H (θ := θ) (ν := τ^3/b) (d := t*(1/k)) (m := T*k) (B := baseCells T k) (A := A)
    hθ (min_le_left _ _) hθ3 (by positivity) (by
      have := (div_le_iff₀ (by positivity)).1 (q2.trans hk')
      rw [mul_one_div, div_le_iff₀ hk0]; linarith)
    (by rw [hlen]; have := (div_le_iff₀ ht).1 (q1.trans hT'); linarith)
    (by simp [baseCells]) (base_card T k)
  rw [hlen] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hb.le
  rw [barRisk_scale hb.le h1, ← egain]
  rw [mul_comm a b] at h2
  have e2 : b * (barRisk (baseCells T k ∪ A) 1 1 (t*(1/k)) (T*k) + τ^3/b*A.card) =
      b * barRisk (baseCells T k ∪ A) 1 1 (t*(1/k)) (T*k) + τ^3*A.card := by field_simp
  rw [e2] at h4
  refine le_trans (le_of_eq ?_) h4
  rw [← h2]; ring

end OracleCount.MenuLower
