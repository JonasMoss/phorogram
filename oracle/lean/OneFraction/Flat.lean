import OneFraction.Thin
import OneFraction.Whole
import OneFraction.Mean
import Mathlib.Tactic

/-! # Least squares where the density may be zero

The gain of a cut is at most a payment with mean of order M plus an extra term. The payment is for the
number on the left given the number N in the bin. The extra term is what the cut would gain if that number
were at its mean given N. `extra_total` bounds the mean of all extra terms together. -/
open Real MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised TwoNormal PricedTree PricedTree.Grid Penalised.Extreme.Fast.Bias

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {F : ℝ → ℝ → ℝ} {η l r τ M θ D₀ : ℝ} {t : CutTree}

def payFlat (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (θ D₀ : ℝ) (n : ℕ) (l r : ℝ) (a b : ℕ) : ℝ :=
  if ((0 ≤ l ∧ l < r ∧ r ≤ 1) ∧ D₀ ≤ n*(r-l) ∧ ((a+b:ℕ):ℝ) ≤ n*(r-l)*(avg f (l,r)+θ)) ∧
      |(a:ℝ)-(a+b:ℕ)*share f F l r| ≤ 2*θ*(n*(r-l)) then
    ((a:ℝ)-(a+b:ℕ)*share f F l r)^2/(n*(r-l)*(F l r*(1-F l r))) else 0

def extra (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (x _ y : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < y ∧ y ≤ 1 then
    (num X (Ico x y):ℝ)^2*((share f F x y - F x y)^2/(n*(y-x)*(F x y*(1-F x y)))) else 0

theorem extra_nonneg (hF : Away F η) (X : Fin n → ℝ) (x c y : ℝ) : 0 ≤ extra f F X x c y := by
  unfold extra; split_ifs with h
  · have := hF.proper.pos x y
    have := sub_pos.2 (hF.proper.lt x y)
    have := sub_pos.2 h.2.1
    positivity
  · exact le_rfl

theorem avg_nonneg (hf : Dens f g) (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) : 0 ≤ avg f (l,r) := by
  obtain ⟨z, -, e⟩ := avg_attained hf.cont (e := (l,r)) ⟨h0, hlr, h1⟩
  rw [← e]; exact hf.nonneg z

/-- The share of the left part, in terms of the mean densities. -/
theorem share_mix (hf : Dens f g) (hF : Away F η) (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) :
    share f F l r = F l r*avg f (l,cut F l r)/(F l r*avg f (l,cut F l r)+(1-F l r)*avg f (cut F l r,r)) := by
  rw [share, ite_eq_left ⟨h0, hlr, h1⟩, (change_bias hf.cont hF hlr).2]

theorem share_unit (hf : Dens f g) (hF : Away F η) (l r : ℝ) : 0 ≤ share f F l r ∧ share f F l r ≤ 1 := by
  by_cases h : 0 ≤ l ∧ l < r ∧ r ≤ 1
  · obtain ⟨h0, hlr, h1⟩ := h
    obtain ⟨k1, k2, -⟩ := hF.halves hlr
    rw [share_mix hf hF h0 hlr h1]
    exact mix_range (hF.proper.pos l r).le (hF.proper.lt l r).le (avg_nonneg hf h0 k1 (k2.le.trans h1))
      (avg_nonneg hf (h0.trans k1.le) k2 h1)
  · rw [share, ite_eq_right h]; norm_num

/-- The share times the mean density of the bin. It also holds when both are zero. -/
theorem share_avg (hf : Dens f g) (hF : Away F η) (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) :
    share f F l r*avg f (l,r) = F l r*avg f (l,cut F l r) := by
  obtain ⟨k1, k2, -⟩ := hF.halves hlr
  have e := (change_bias hf.cont hF hlr).2
  have a := mul_nonneg (hF.proper.pos l r).le (avg_nonneg hf h0 k1 (k2.le.trans h1))
  have b := mul_nonneg (sub_pos.2 (hF.proper.lt l r)).le (avg_nonneg hf (h0.trans k1.le) k2 h1)
  rw [share, ite_eq_left ⟨h0, hlr, h1⟩]
  rcases (avg_nonneg hf h0 hlr h1).eq_or_lt with Z0 | Z0
  · rw [← Z0] at e ⊢; linarith
  · field_simp

/-- **One cut on a calm sample.** -/
theorem flat_cut {ω : ℝ} (hf : Dens f g) (hF : Away F η) (hω : 0 < ω) (hn : 0 < n) (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1)
    (hD : D₀ ≤ n*(r-l)) (T : Tidy f X θ l r) (T1 : Tidy f X θ l (cut F l r)) :
    n*change (part .squares X) l (cut F l r) r ≤
      (1+ω)*payFlat f F θ D₀ n l r (num X (Ico l (cut F l r))) (num X (Ico (cut F l r) r)) +
        (1+1/ω)*extra f F X l (cut F l r) r := by
  obtain ⟨k1, k2, -⟩ := hF.halves hlr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have w := sub_pos.2 hlr
  have hN := num_split X k1 k2
  obtain ⟨ch, cz⟩ := change_part .squares X hF hlr
  have hq := share_avg hf hF h0 hlr h1
  obtain ⟨q0, q1⟩ := share_unit hf hF l r
  have tz := tidy_height T hlr
  have tu := tidy_height T1 k1
  have p0 := hF.proper.pos l r
  have p1 := sub_pos.2 (hF.proper.lt l r)
  have cN : (num X (Ico l r):ℝ) = n*(r-l)*sampleHeight X l r := by
    have := mass_num X l r
    rw [mass_height X hlr, eq_div_iff hn'.ne'] at this; linarith
  have ca : (num X (Ico l (cut F l r)):ℝ) = n*(r-l)*(F l r*sampleHeight X l (cut F l r)) := by
    have := mass_num X l (cut F l r)
    rw [mass_height X k1, show cut F l r-l = F l r*(r-l) by simp only [cut]; ring, eq_div_iff hn'.ne'] at this
    linarith
  rw [ch, payFlat, extra, ← hN, ite_eq_left (⟨h0, hlr, h1⟩ : 0 ≤ l ∧ l < r ∧ r ≤ 1)]
  set p := F l r
  set q := share f F l r
  set z := sampleHeight X l r
  set u := sampleHeight X l (cut F l r)
  set v := sampleHeight X (cut F l r) r
  set Z := avg f (l,r)
  set U := avg f (l,cut F l r)
  set D := n*(r-l)
  have D0 : 0 < D := mul_pos hn' w
  have c1 : (num X (Ico l r):ℝ) ≤ D*(Z+θ) := by
    rw [cN]; exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 tz).2]) D0.le
  have c2 : |(num X (Ico l (cut F l r)):ℝ)-num X (Ico l r)*q| ≤ 2*θ*D := by
    have e : (num X (Ico l (cut F l r)):ℝ)-num X (Ico l r)*q = D*(p*(u-U) - q*(z-Z)) := by
      rw [ca, cN]; linear_combination (-D)*hq
    have b : |p*(u-U) - q*(z-Z)| ≤ 2*θ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos p0, abs_of_nonneg q0]
      have a1 := mul_le_mul (show p ≤ 1 by linarith) tu (abs_nonneg _) zero_le_one
      have a2 := mul_le_mul q1 tz (abs_nonneg _) zero_le_one
      linarith
    rw [e, abs_mul, abs_of_pos D0]
    nlinarith
  rw [ite_eq_left ⟨⟨⟨h0, hlr, h1⟩, hD, c1⟩, c2⟩]
  set N := (num X (Ico l r):ℝ)
  set x := (num X (Ico l (cut F l r)):ℝ)-N*q
  have k : x + N*(q-p) = D*(p*(1-p)*(u-v)) := by
    simp only [x]; linear_combination ca - p*cN - D*p*cz
  have pp : 0 < p*(1-p) := mul_pos p0 p1
  have e : n*((r-l)*rise .squares p u v) = (x + N*(q-p))^2/(D*(p*(1-p))) := by
    rw [k]; simp only [rise]; field_simp; simp only [D]; ring
  have sq : (x+N*(q-p))^2 ≤ (1+ω)*x^2 + (1+1/ω)*(N*(q-p))^2 := by
    have : (1+ω)*x^2 + (1+1/ω)*(N*(q-p))^2 - (x+N*(q-p))^2 = (ω*x-N*(q-p))^2/ω := by field_simp; ring
    have : 0 ≤ (ω*x-N*(q-p))^2/ω := by positivity
    linarith
  rw [e]
  refine (div_le_div_of_nonneg_right sq (by positivity)).trans (le_of_eq ?_)
  ring

/-- The mean of the squared number of observations. -/
theorem num_sq_mean (hf : Dens f g) (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) :
    ∫ X, (num X (Ico l r):ℝ)^2 ∂iidLaw (densLaw f) n ≤ n*(r-l)*avg f (l,r) + (n*(r-l)*avg f (l,r))^2 := by
  have := hf.prob
  have h := card_mean (μ := densLaw f) (measurableSet_Ico (a := l) (b := r)) (fun a => ((a:ℝ))^2) n
  change ∫ X, (num X (Ico l r):ℝ)^2 ∂iidLaw (densLaw f) n = _ at h
  have hp : (densLaw f).real (Ico l r) = (r-l)*avg f (l,r) := by
    rw [densLaw_Ico hf h0 hlr.le h1]; simp only [avg]; field_simp [(sub_pos.2 hlr).ne']
  set q := (densLaw f).real (Ico l r)
  have e : (fun a : ℕ => (a:ℝ)^2) = fun a : ℕ => (((a:ℝ)-n*q)^2 + (2*(n*q))•(a:ℝ)) + -(n*q)^2 := by
    funext a; rw [smul_eq_mul]; ring
  rw [h, e, binMean_add, binMean_add, bin_var, binMean_smul, bin_mean, binMean_const, smul_eq_mul]
  have q0 : 0 ≤ q := measureReal_nonneg
  have : n*(r-l)*avg f (l,r) = n*q := by rw [hp]; ring
  rw [this]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg q)]

theorem extra_int (hf : Dens f g) (x c y : ℝ) : Integrable (fun X : Fin n → ℝ => extra f F X x c y) (iidLaw (densLaw f) n) := by
  have := hf.prob
  unfold extra; split_ifs
  · exact seen_int (F := F) (n := n) 0 x y fun k : ℕ =>
      (k:ℝ)^2*((share f F x y - F x y)^2/(n*(y-x)*(F x y*(1-F x y))))
  · exact integrable_zero _ _ _

/-- The mean of one extra term: the change of the density in the bin, plus the bias that the cut removes. -/
theorem extra_mean (hf : Dens f g) (hF : Away F η) (hn : 0 < n) (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) (c : ℝ) :
    ∫ X, extra f F X l c r ∂iidLaw (densLaw f) n ≤
      2*swing g l r + n*-change (fun e => bias f e.1 e.2) l (cut F l r) r := by
  obtain ⟨k1, k2, -⟩ := hF.halves hlr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have w := sub_pos.2 hlr
  have hq := share_avg hf hF h0 hlr h1
  obtain ⟨q0, q1⟩ := share_unit hf hF l r
  obtain ⟨cb, cZ⟩ := change_bias hf.cont hF hlr
  have sw := swing_avg hf h0 k1 k2 h1
  have hN := num_sq_mean (n := n) hf h0 hlr h1
  have p0 := hF.proper.pos l r
  have p1 := sub_pos.2 (hF.proper.lt l r)
  have Z0 := avg_nonneg hf h0 hlr h1
  simp only [extra, (⟨h0, hlr, h1⟩ : 0 ≤ l ∧ l < r ∧ r ≤ 1), and_self, ite_true]
  rw [integral_mul_const, cb]
  set p := F l r
  set q := share f F l r
  set Z := avg f (l,r)
  set U := avg f (l,cut F l r)
  set V := avg f (cut F l r,r)
  set D := n*(r-l)
  have D0 : 0 < D := mul_pos hn' w
  have pp : 0 < p*(1-p) := mul_pos p0 p1
  have k : (q-p)*Z = p*(1-p)*(U-V) := by rw [sub_mul, hq, cZ]; ring
  refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
  have e : (D*Z+(D*Z)^2)*((q-p)^2/(D*(p*(1-p)))) = (q-p)*((q-p)*Z)/(p*(1-p)) + D*((q-p)*Z)^2/(p*(1-p)) := by
    field_simp
  rw [e, k]
  have e1 : (q-p)*(p*(1-p)*(U-V))/(p*(1-p)) = (q-p)*(U-V) := by field_simp
  have e2 : D*(p*(1-p)*(U-V))^2/(p*(1-p)) = n*((r-l)*(p*(1-p)*(U-V)^2)) := by field_simp; simp only [D]; ring
  rw [e1, e2]
  refine add_le_add_left ?_ _
  have a : |q-p| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc (q-p)*(U-V) ≤ |(q-p)*(U-V)| := le_abs_self _
    _ = |q-p| * |U-V| := abs_mul _ _
    _ ≤ 1*(2*swing g l r) := mul_le_mul a sw (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem cell_in (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) {x y : ℝ} (h : Cell t l r (x,y)) : l ≤ x ∧ x < y ∧ y ≤ r := by
  obtain ⟨s, h1, h2⟩ := cell_prune h
  exact (bins_facts hη (h1.balanced ht) hlr).1 _ h2

/-- **All extra terms together.** The sum is over the narrow cuts down to depth J. -/
theorem extra_total (hf : Dens f g) (hF : Away F η) (hn : 0 < n) (τ : ℝ) (J : ℕ) :
    Integrable (fun X : Fin n → ℝ => lowSum τ (extra f F X) (whole F J 0 1) 0 1) (iidLaw (densLaw f) n) ∧
    ∫ X, lowSum τ (extra f F X) (whole F J 0 1) 0 1 ∂iidLaw (densLaw f) n ≤
      2*(J*swing g 0 1) + n*(τ^2*slopeEnergy g) := by
  have h := lowSum_int (P := iidLaw (densLaw f) n) (G := fun X : Fin n → ℝ => extra f F X) (fun x c y => extra_int hf x c y)
    τ (whole F J 0 1) 0 1
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have hu := whole_uses F J 0 1
  have hb := hu.balanced hF.one
  have m := lowSum_mono (φ := fun x c y => ∫ X, extra f F X x c y ∂iidLaw (densLaw f) n)
    (ψ := fun x c y => 2*swing g x y + n*-change (fun e => bias f e.1 e.2) x c y) (τ := τ) (S := one F)
    (t := whole F J 0 1) (l := 0) (r := 1) (fun x p y a _ _ d _ => by
      have hp : p = F x y := d
      subst hp
      obtain ⟨x0, xy, y1⟩ := cell_in hF.pos hb one_pos a
      exact extra_mean hf hF hn x0 xy y1 _) hF.one hF.pos hu one_pos
  refine m.trans ?_
  rw [lowSum_add (φ := fun x _ y => swing g x y) (ψ := fun x c y => -change (fun e => bias f e.1 e.2) x c y)]
  have a := swing_whole (τ := τ) (j := J) hf hF one_pos
  have b : lowSum τ (fun x c y => -change (fun e => bias f e.1 e.2) x c y) (whole F J 0 1) 0 1 ≤ τ^2*slopeEnergy g :=
    low_bias hf hF.pos hb one_pos
  exact add_le_add (mul_le_mul_of_nonneg_left a two_pos.le) (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n))

theorem gainY_scale {c : ℝ} (hc : 0 ≤ c) (v : ℝ) (j : ℕ) (Z : Field) :
    gainY (fun z => c*z^2) (c*v) j Z = c*PricedTree.gain v j Z := by
  induction j generalizing Z with
  | zero => simp [gainY, PricedTree.gain]
  | succ j ih =>
    simp only [gainY, PricedTree.gain, ih]
    rw [mul_max_of_nonneg _ _ hc, mul_zero]; congr 1; ring

/-- In every bin the mean best gain is at most the mean gain of pure noise. -/
theorem flat_mean {ω v : ℝ} (hf : Dens f g) (hF : Away F η) (hfM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM : 0 < M) (hω : 0 < ω)
    (hcut : ∀ D ≥ D₀, ∀ p U V : ℝ, η ≤ p → p ≤ 1-η → 0 ≤ U → U ≤ M → 0 ≤ V → V ≤ M → ∀ N : ℕ,
      (N:ℝ) ≤ D*(p*U+(1-p)*V+θ) → ∀ ψ, Grid.Convex ψ →
      binMean (p*U/(p*U+(1-p)*V)) N (fun a => ψ (if |(a:ℝ)-N*(p*U/(p*U+(1-p)*V))| ≤ 2*θ*D then
        ((a:ℝ)-N*(p*U/(p*U+(1-p)*V)))^2/(D*(p*(1-p))) else 0)) ≤ ∫ z, ψ ((1+ω)*M*z^2) ∂gaussianReal 0 1)
    (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) (J : ℕ) :
    ∫ X, best F (payFlat f F θ D₀ n) ((1+ω)*M*v) J l r (seen F X J l r) ∂iidLaw (densLaw f) n ≤ (1+ω)*M*meanGain v J := by
  have := hf.prob
  have hq := share_unit hf hF
  have c0 : 0 ≤ (1+ω)*M := by positivity
  have id : Grid.Convex fun u => u := ⟨monotone_id, LipschitzWith.id, convexOn_id convex_univ⟩
  rw [seen_mean hF.proper J hlr h0 h1 (share_mass hf hF) hq n]
  have a := fun N => best_le (F := F) (E := payFlat f F θ D₀ n) (t := (1+ω)*M*v) (y := fun z => (1+ω)*M*z^2) hq
    (by fun_prop) (sq_int.const_mul _) (fun l r N ψ hψ => by
      by_cases hc : (0 ≤ l ∧ l < r ∧ r ≤ 1) ∧ D₀ ≤ n*(r-l) ∧ (N:ℝ) ≤ n*(r-l)*(avg f (l,r)+θ)
      · obtain ⟨⟨h0, hlr, h1⟩, hD, hN⟩ := hc
        obtain ⟨k1, k2, -⟩ := hF.halves hlr
        have e := share_mix hf hF h0 hlr h1
        rw [(change_bias hf.cont hF hlr).2] at hN
        have h := hcut _ hD (F l r) (avg f (l,cut F l r)) (avg f (cut F l r,r)) (hF.low l r) (hF.high l r)
          (avg_nonneg hf h0 k1 (k2.le.trans h1)) (avg_range hf.cont (fun x _ => hf.nonneg x) hfM h0 k1 (k2.le.trans h1)).2
          (avg_nonneg hf (h0.trans k1.le) k2 h1) (avg_range hf.cont (fun x _ => hf.nonneg x) hfM (h0.trans k1.le) k2 h1).2 N hN ψ hψ
        rw [← e] at h
        refine le_of_eq_of_le (binMean_congr (hq l r).1 (hq l r).2 N fun a ha => ?_) h
        simp only [payFlat, Nat.add_sub_cancel' ha]
        rw [← (change_bias hf.cont hF hlr).2] at hN
        simp only [(⟨⟨h0, hlr, h1⟩, hD, hN⟩ : (0 ≤ l ∧ l < r ∧ r ≤ 1) ∧ D₀ ≤ n*(r-l) ∧ (N:ℝ) ≤ n*(r-l)*(avg f (l,r)+θ)), true_and]
      · have e : binMean (share f F l r) N (fun a => ψ (payFlat f F θ D₀ n l r a (N-a))) = ψ 0 := by
          rw [← binMean_const (E := ℝ) (share f F l r) N (ψ 0)]
          refine binMean_congr (hq l r).1 (hq l r).2 N fun a ha => ?_
          simp only [payFlat, Nat.add_sub_cancel' ha]
          rw [ite_eq_right fun h => hc h.1]
        rw [e]
        have := integral_mono (integrable_const (ψ 0)) (lip_int hψ.2.1 (sq_int.const_mul ((1+ω)*M))) fun z =>
          hψ.1 (mul_nonneg c0 (sq_nonneg z))
        simpa using this) J l r N id
  have p0 : 0 ≤ (densLaw f).real (Ico l r) := measureReal_nonneg
  have p1 : (densLaw f).real (Ico l r) ≤ 1 := measureReal_le_one
  refine (binMean_mono p0 p1 n fun N _ => a N).trans (le_of_eq ?_)
  rw [binMean_const]
  simp only [gainY_scale c0]
  exact integral_const_mul _ _
end OracleCount.OneFraction
