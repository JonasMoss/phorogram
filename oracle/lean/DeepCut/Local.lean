import DeepCut.Score
import DeepCut.Trees
import Mathlib.Tactic

/-! # CART in blocks costs at least 3.020 at any depth, in the local model

The local model is that of `MiddleCut.local_blocks`: slope one, and a bin (a,c) costs
(c-a)³/12 + (W c - W a)²/(c-a). Blocks of length L with L³ = 48 cost 3 when cut in two equal bins. CART makes
the first cut of every block and the cuts of its two parts. Below that any cuts are allowed.

The theorem has one hypothesis, `Charges`: the means of three explicit functions of one Brownian path are at most
0.024, 1.371 and 0.585. These bounds are computed outside Lean, see oracle/notes/cart-two.md, sections 2
and 3. Lean does not prove them. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace DeepCut
open OracleCount
open OracleCount.Penalised.Local (Path wiener wiener_brownian)
open OracleCount.RandomCuts (arch dev bump bump_dev seen seen_dev cost arch_pos bump_nonneg)
open MiddleCut (turned turned_law turned_eq)

/-- **The numerical input.** For almost every path V of Brownian motion the numbers S V, R V and C V
cover the three savings (see `Charged`), and their means are at most 0.024, 1.371 and 0.585. -/
def Charges : Prop := ∃ S R C : Path → ℝ, Integrable S wiener ∧ Integrable R wiener ∧ Integrable C wiener ∧
  ∫ V, S V ∂wiener ≤ 0.024 ∧ ∫ V, R V ∂wiener ≤ 1.371 ∧ ∫ V, C V ∂wiener ≤ 0.585 ∧
  ∀ᵐ V : Path ∂wiener, Charged V (S V) (R V) (C V)

/-- The two generations of a block pay at least K, apart from the noise of the whole block. -/
theorem Charges.two (h : Charges) : ∃ K : Path → ℝ, Integrable K wiener ∧ 2.020 ≤ ∫ V, K V ∂wiener ∧
    ∀ V : Path, K V ≤ 4 ∧ ∀ p u v, Best V 0 1 p → Best V 0 p u → Best V p 1 v →
      K V ≤ noise V 0 1 p^2 + min (4*p^3) (noise V 0 p u^2) + min (4*(1-p)^3) (noise V p 1 v^2) := by
  obtain ⟨S, R, C, iS, iR, iC, mS, mR, mC, hc⟩ := h
  set N := toMeasurable wiener {V | ¬Charged V (S V) (R V) (C V)}
  have N0 : wiener N = 0 := by rw [measure_toMeasurable]; exact hc
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have i : Integrable (fun V => 4 - (S V + R V + C V)) wiener := (integrable_const _).sub ((iS.add iR).add iC)
  refine ⟨Nᶜ.indicator fun V => 4 - (S V + R V + C V), i.indicator hN.compl, ?_, fun V => ?_⟩
  · have e : ∫ V, Nᶜ.indicator (fun V => 4 - (S V + R V + C V)) V ∂wiener = ∫ V, (4 - (S V + R V + C V)) ∂wiener :=
      integral_congr_ae (indicator_ae_eq_of_ae_eq_set (ae_eq_univ.2 (by rwa [compl_compl])) |>.trans (by simp))
    have a1 : ∫ V, (4 - (S V + R V + C V)) ∂wiener = ∫ _ : Path, (4:ℝ) ∂wiener - ∫ V, (S V + R V + C V) ∂wiener :=
      integral_sub (integrable_const _) ((iS.add iR).add iC)
    have a2 : ∫ V, (S V + R V + C V) ∂wiener = ∫ V, (S V + R V) ∂wiener + ∫ V, C V ∂wiener := integral_add (iS.add iR) iC
    rw [e, a1, a2, integral_add iS iR]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · by_cases hV : V ∈ N
    · rw [indicator_of_notMem (by simpa using hV)]
      refine ⟨by norm_num, fun p u v hp _ _ => ?_⟩
      obtain ⟨p0, p1⟩ := mid_in one_pos hp.1
      have := sub_pos.2 p1
      positivity
    · rw [indicator_of_mem (by simpa using hV)]
      have h : Charged V (S V) (R V) (C V) := by
        by_contra h; exact hV (subset_toMeasurable _ _ h)
      refine ⟨by linarith [h.small0, h.root0, h.parts0], fun p u v hp hu hv => charged_pays ?_ h hp hu hv⟩
      have cV : Continuous fun x : ℝ => V x := V.continuous
      intro x hx
      obtain ⟨h1, h2⟩ := mid_in one_pos hx
      have a := (Real.sqrt_pos.2 (arch_pos h1 h2)).ne'
      have ca : Continuous fun x : ℝ => √(arch 0 1 x) := by unfold arch; fun_prop
      have cd : Continuous fun x : ℝ => dev V 0 1 x := by unfold dev; fun_prop
      exact ((continuous_const.mul ca).continuousAt.add (cd.continuousAt.div ca.continuousAt a)).continuousWithinAt

/-- CART cuts (l,r) at x: no cut in the middle half has a larger gain in the data. -/
def Cart (W : ℝ → ℝ) (l r x : ℝ) : Prop := x ∈ mid l r ∧ ∀ y ∈ mid l r, seen W l r y ≤ seen W l r x

variable {W : Path} {a L l r x : ℝ}

theorem turned_dev (hL : 0 < L) (hl : 0 ≤ l) (hlr : l < r) (hx : 0 ≤ x) :
    dev W (a+L*l) (a+L*r) (a+L*x) = -√L*dev (turned a L W) l r x ∧ arch (a+L*l) (a+L*r) (a+L*x) = L*arch l r x := by
  have w := (sub_pos.2 hlr).ne'
  have s := (Real.sqrt_pos.2 hL).ne'
  constructor
  · unfold dev
    rw [turned_eq hl, turned_eq hx, turned_eq (hl.trans hlr.le)]
    have e : a+L*r-(a+L*l) = L*(r-l) := by ring
    have e2 : a+L*x-(a+L*l) = L*(x-l) := by ring
    rw [e, e2]; field_simp; ring
  · unfold arch
    have e : a+L*r-(a+L*l) = L*(r-l) := by ring
    rw [e]; field_simp; ring

theorem turned_bump (hL : 0 < L) (hl : 0 ≤ l) (h1 : l < x) (h2 : x < r) :
    bump W (a+L*l) (a+L*r) (a+L*x) = noise (turned a L W) l r x^2 := by
  obtain ⟨e1, e2⟩ := turned_dev (W := W) (a := a) hL hl (h1.trans h2) (hl.trans h1.le)
  rw [bump_dev (by nlinarith) (by nlinarith), e1, e2, noise, div_pow, Real.sq_sqrt (arch_pos h1 h2).le, mul_pow,
    neg_sq, Real.sq_sqrt hL.le, mul_div_mul_left _ _ hL.ne']

theorem turned_seen (hL : 0 < L) (h48 : L^3 = 48) (hl : 0 ≤ l) (h1 : l < x) (h2 : x < r) :
    seen W (a+L*l) (a+L*r) (a+L*x) = score (turned a L W) l r x^2 := by
  obtain ⟨e1, e2⟩ := turned_dev (W := W) (a := a) hL hl (h1.trans h2) (hl.trans h1.le)
  have A := arch_pos h1 h2
  have sA := Real.sq_sqrt A.le
  have A0 := (Real.sqrt_pos.2 A).ne'
  have sL := Real.sq_sqrt hL.le
  have L0 := Real.sqrt_pos.2 hL
  have s12 : √12 = √L^3/2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have : √L^3/2*(√L^3/2) = (√L^2)^3/4 := by ring
    rw [this, sL, h48]; norm_num
  rw [seen_dev (by nlinarith) (by nlinarith), e1, e2, score, signal, noise, s12]
  have e : a+L*r-(a+L*l) = L*(r-l) := by ring
  rw [e]
  set d := dev (turned a L W) l r x
  set t := √(arch l r x)
  rw [← sA]
  set y := √L
  rw [← sL]
  field_simp; ring

theorem mid_scale (hL : 0 < L) : a+L*x ∈ mid (a+L*l) (a+L*r) ↔ x ∈ mid l r := by
  have e1 : a+L*l+(a+L*r-(a+L*l))/4 = a+L*(l+(r-l)/4) := by ring
  have e2 : a+L*l+3*(a+L*r-(a+L*l))/4 = a+L*(l+3*(r-l)/4) := by ring
  unfold mid
  rw [e1, e2, mem_Icc, mem_Icc, add_le_add_iff_left, add_le_add_iff_left, mul_le_mul_iff_right₀ hL, mul_le_mul_iff_right₀ hL]

theorem Cart.best (hL : 0 < L) (h48 : L^3 = 48) (hl : 0 ≤ l) (hlr : l < r)
    (h : Cart W (a+L*l) (a+L*r) (a+L*x)) : Best (turned a L W) l r x := by
  have hx := (mid_scale hL).1 h.1
  refine ⟨hx, fun y hy => ?_⟩
  obtain ⟨x1, x2⟩ := mid_in hlr hx
  obtain ⟨y1, y2⟩ := mid_in hlr hy
  have := h.2 _ ((mid_scale hL).2 hy)
  rw [turned_seen hL h48 hl y1 y2, turned_seen hL h48 hl x1 x2] at this
  exact sq_le_sq.1 this

/-- One block that keeps its first cut. -/
theorem block_least (hL : 0 < L) (h48 : L^3 = 48) {c u v : ℝ} (hc : Cart W a (a+L) c) (hu : Cart W a c u)
    (hv : Cart W c (a+L) v) {K : ℝ} (hK : ∀ p u v, Best (turned a L W) 0 1 p → Best (turned a L W) 0 p u →
      Best (turned a L W) p 1 v → K ≤ noise (turned a L W) 0 1 p^2 + min (4*p^3) (noise (turned a L W) 0 p u^2) +
        min (4*(1-p)^3) (noise (turned a L W) p 1 v^2)) :
    turned a L W 1^2 + K ≤ least (fun e => (e.2-e.1)^3/12) W a (a+L) c u v := by
  have co (x : ℝ) : x = a+L*((x-a)/L) := by field_simp; ring
  set p := (c-a)/L
  set s := (u-a)/L
  set t := (v-a)/L
  have e0 : a = a+L*0 := by ring
  have e1 : a+L = a+L*1 := by ring
  rw [co c] at hc hu hv ⊢
  rw [co u] at hu ⊢
  rw [co v] at hv ⊢
  change Cart W a (a+L) (a+L*p) at hc
  change Cart W a (a+L*p) (a+L*s) at hu
  change Cart W (a+L*p) (a+L) (a+L*t) at hv
  change _ ≤ least _ W a (a+L) (a+L*p) (a+L*s) (a+L*t)
  have bp : Best (turned a L W) 0 1 p := by
    refine Cart.best hL h48 le_rfl one_pos ?_
    rwa [← e0, ← e1]
  obtain ⟨p0, p1⟩ := mid_in one_pos bp.1
  have bs : Best (turned a L W) 0 p s := by
    refine Cart.best hL h48 le_rfl p0 ?_
    rwa [← e0]
  have bt : Best (turned a L W) p 1 t := by
    refine Cart.best hL h48 p0.le p1 ?_
    rwa [← e1]
  obtain ⟨s0, s1⟩ := mid_in p0 bs.1
  obtain ⟨t0, t1⟩ := mid_in p1 bt.1
  have k := hK p s t bp bs bt
  have b1 := turned_bump (W := W) (a := a) hL le_rfl p0 p1
  have b2 := turned_bump (W := W) (a := a) hL le_rfl s0 s1
  have b3 := turned_bump (W := W) (a := a) hL p0.le t0 t1
  rw [← e0] at b1 b2
  rw [← e1] at b1 b3
  unfold least
  rw [b1, b2, b3]
  have c1 : (a+L*p-a)^3/12 = 4*p^3 := by
    have : (a+L*p-a)^3 = L^3*p^3 := by ring
    rw [this, h48]; ring
  have c2 : (a+L-(a+L*p))^3/12 = 4*(1-p)^3 := by
    have : (a+L-(a+L*p))^3 = L^3*(1-p)^3 := by ring
    rw [this, h48]; ring
  have c3 : pull W (a,a+L) = turned a L W 1^2 := by
    rw [turned_eq zero_le_one, mul_one, neg_sq, div_pow, Real.sq_sqrt hL.le]
    simp [pull]
  simp only [c1, c2, c3]
  linarith

/-- The noise of a whole block, cut off at 12 or not. -/
theorem whole_noise : Integrable (fun V : Path => V 1^2) wiener ∧ ∫ V : Path, V 1^2 ∂wiener = 1 ∧
    Integrable (fun V : Path => min 12 (V 1^2)) wiener ∧ 0.995 < ∫ V : Path, min 12 (V 1^2) ∂wiener := by
  have law : HasLaw (fun V : Path => V 1) (gaussianReal 0 1) wiener := by
    simpa using wiener_brownian.toIsPreBrownianReal.hasLaw_eval 1
  have i1 : Integrable (fun V : Path => V 1^2) wiener :=
    (wiener_brownian.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two.integrable_sq
  refine ⟨i1, ?_, ?_, ?_⟩
  · have e := law.integral_comp (f := fun x : ℝ => x^2) (by fun_prop)
    exact e.trans OracleCount.Cart.second
  · exact i1.inf (integrable_const (12:ℝ)) |>.congr (ae_of_all _ fun V => min_comm _ _)
  · have e := law.integral_comp (f := fun x : ℝ => min 12 (x^2)) (by fun_prop)
    exact OracleCount.Cart.clipped.trans_eq e.symm

/-- Both forms at once: with joined blocks the constant is 3.015, without them it is 3.020. -/
theorem deep_blocks (h : Charges) (hL : 0 < L) (h48 : L^3 = 48) (joined : Prop) (m : ℝ)
    (hm : m = 3.020 ∧ ¬joined ∨ m = 3.015) (k : ℕ) :
    ∃ B : Path → ℝ, Integrable B wiener ∧ m*k ≤ ∫ W, B W ∂wiener ∧ ∀ (W : Path) (c u v : ℕ → ℝ),
      (∀ i < k, Cart W (i*L) (i*L+L) (c i) ∧ Cart W (i*L) (c i) (u i) ∧ Cart W (c i) (i*L+L) (v i)) →
      ∀ P, Deep joined (fun i => i*L) c u v 0 k P → B W ≤ ∑ e ∈ P, cost W e.1 e.2 := by
  obtain ⟨K, iK, mK, hK⟩ := h.two
  obtain ⟨j1, n1, j2, n2⟩ := whole_noise
  -- the charge of one block
  obtain ⟨q, iq, mq, q1, q2⟩ : ∃ q : Path → ℝ, Integrable q wiener ∧ m ≤ ∫ V, q V ∂wiener ∧
      (∀ V, q V ≤ V 1^2 + K V) ∧ (joined → ∀ V, q V ≤ 16) := by
    rcases hm with ⟨rfl, hj⟩ | rfl
    · exact ⟨fun V => V 1^2 + K V, j1.add iK, by rw [integral_add j1 iK, n1]; linarith, fun _ => le_rfl, fun h => absurd h hj⟩
    · exact ⟨fun V => min 12 (V 1^2) + K V, j2.add iK, by rw [integral_add j2 iK]; linarith,
        fun V => add_le_add_left (min_le_right _ _) _, fun _ V => by linarith [min_le_left 12 (V 1^2), (hK V).1]⟩
  have mp (i : ℕ) : MeasurePreserving (turned (i*L) L) wiener wiener := turned_law (by positivity) hL
  have ii (i : ℕ) : Integrable (fun W => q (turned (i*L) L W)) wiener := (mp i).integrable_comp_of_integrable iq
  refine ⟨fun W => ∑ i ∈ Finset.Ico 0 k, q (turned (i*L) L W), integrable_finsetSum _ fun i _ => ii i, ?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => ii i]
    have (i : ℕ) : m ≤ ∫ W, q (turned (i*L) L W) ∂wiener := by
      rw [Penalised.Extreme.Fast.WienerClock.avg (mp i) iq]; exact mq
    calc m*(k:ℝ) = ∑ _i ∈ Finset.Ico 0 k, m := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => this i
  · intro W c u v hc P hP
    have next (i : ℕ) : ((i+1:ℕ):ℝ)*L = i*L+L := by push_cast; ring
    refine hP.charge (K := fun e => cost W e.1 e.2) (β := fun e => (e.2-e.1)^3/12) (w := W) (k := k)
      (q := fun i => q (turned (i*L) L W)) (fun i hi => ?_) (fun i j hij _ => ?_)
      (fun e he => by have := sub_pos.2 he; positivity) (fun e _ => rfl) (fun i hi => ?_) (fun i hi => ?_) (fun hj i j hij _ => ?_) le_rfl
    · have := mid_in (by linarith) (hc i hi).1.1
      simp only [next]; exact this
    · have : (i:ℝ) < j := by exact_mod_cast hij
      exact mul_lt_mul_of_pos_right this hL
    · have h1 := q1 (turned (i*L) L W)
      have h2 := (hK (turned (i*L) L W)).1
      have e : turned (i*L) L W 1^2 = (W (i*L+L) - W (i*L))^2/L := by
        rw [turned_eq zero_le_one, mul_one, neg_sq, div_pow, Real.sq_sqrt hL.le]
      simp only [next, cost]
      rw [add_sub_cancel_left, h48, ← e]; linarith
    · obtain ⟨a1, a2, a3⟩ := hc i hi
      simp only [next]
      exact (q1 _).trans (block_least hL h48 a1 a2 a3 fun p u v => (hK _).2 p u v)
    · have hm : (2:ℝ) ≤ (j:ℝ)-i := by
        have : ((i+2:ℕ):ℝ) ≤ j := by exact_mod_cast hij
        push_cast at this; linarith
      calc ∑ l ∈ Finset.Ico i j, q (turned (l*L) L W) ≤ ∑ _l ∈ Finset.Ico i j, (16:ℝ) :=
            Finset.sum_le_sum fun l _ => q2 hj _
        _ = 16*((j:ℝ)-i) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega)]; ring
        _ ≤ 4*((j:ℝ)-i)^3 := by nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-i by linarith) (show 0 ≤ ((j:ℝ)-i)^2-4 by nlinarith)]
        _ = (j*L-i*L)^3/12 := by rw [← sub_mul, mul_pow, h48]; ring
        _ ≤ _ := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by rw [← sub_mul]; exact mul_nonneg (by linarith) hL.le))

/-- **CART in blocks, at any depth, costs at least 3.020 per block.** Let L³ = 48, so that two equal bins per
block cost 3 on average, the least possible. CART cuts every block and both of its parts, each time at the
largest gain in the data in the middle half. Below that any cuts are allowed. Then one random variable B
with mean at least 3.020 k is below the true cost of every pruning of the k trees. The numerical input
`Charges` is a hypothesis. -/
theorem any_depth (h : Charges) (hL : 0 < L) (h48 : L^3 = 48) (k : ℕ) :
    ∃ B : Path → ℝ, Integrable B wiener ∧ 3.020*k ≤ ∫ W, B W ∂wiener ∧ ∀ (W : Path) (c u v : ℕ → ℝ),
      (∀ i < k, Cart W (i*L) (i*L+L) (c i) ∧ Cart W (i*L) (c i) (u i) ∧ Cart W (c i) (i*L+L) (v i)) →
      ∀ P, Deep False (fun i => i*L) c u v 0 k P → B W ≤ ∑ e ∈ P, cost W e.1 e.2 :=
  deep_blocks h hL h48 False _ (.inl ⟨rfl, id⟩) k

/-- The same if neighbouring blocks may also be joined to one bin, with 3.015. -/
theorem any_depth_joined (h : Charges) (hL : 0 < L) (h48 : L^3 = 48) (k : ℕ) :
    ∃ B : Path → ℝ, Integrable B wiener ∧ 3.015*k ≤ ∫ W, B W ∂wiener ∧ ∀ (W : Path) (c u v : ℕ → ℝ),
      (∀ i < k, Cart W (i*L) (i*L+L) (c i) ∧ Cart W (i*L) (c i) (u i) ∧ Cart W (c i) (i*L+L) (v i)) →
      ∀ P, Deep True (fun i => i*L) c u v 0 k P → B W ≤ ∑ e ∈ P, cost W e.1 e.2 :=
  deep_blocks h hL h48 True _ (.inr rfl) k
end DeepCut
