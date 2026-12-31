import RandomCuts.Prune
import RandomCuts.Rule
import Halving.Profile

/-! # High moments of the best pruning grow almost linearly

The cost of the best pruning is at most the cost of the two pieces, whichever candidate was taken. A
high moment sees both pieces of a cut as much smaller than the whole, even after a sum over the
candidates. So the moments of order n of the cost on [0,l] are at most (C l^a)^n, for any a > 1 and
all large n. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
open Penalised.Extreme.Fast (WienerClock.look WienerClock.law)
open BrownianRange (Lin)
variable {m n : ℕ} {l x r a c u A : ℝ}

instance cutLaw_sfinite (M : ℕ) : SFinite (cutLaw M) := by
  have : IsProbabilityMeasure (cutLaw M) := inferInstance
  infer_instance

/-- The n-th moment of the cost on [0,l]. -/
def mom (m n : ℕ) (l : ℝ) : ℝ≥0∞ :=
  ∫⁻ V, ∫⁻ W : Path, ENNReal.ofReal (pruned W V 0 l)^n ∂wiener ∂cutLaw (m+1)

theorem mom_in_meas (m n : ℕ) : Measurable fun q : (ℝ × Tree (Fin (m+1) → ℝ)) × Path =>
    ENNReal.ofReal (pruned q.2 q.1.2 0 q.1.1)^n :=
  (pruned_meas measurable_snd (measurable_snd.comp measurable_fst) measurable_const
    (measurable_fst.comp measurable_fst)).ennreal_ofReal.pow_const n

theorem mom_meas (m n : ℕ) : Measurable (mom m n) :=
  (mom_in_meas m n).lintegral_prod_right'.lintegral_prod_right'

/-- The normalized increment is standard normal. -/
theorem inc_law (hx : 0 ≤ x) (hl : 0 < l) : wiener.map (fun W : Path => (W (x+l) - W x)/√l) = gaussianReal 0 1 := by
  have hL : Lin fun W : Path => (W (x+l) - W x)/√l := by
    have e : (fun W : Path => (W (x+l) - W x)/√l) = fun W : Path => (1/√l)*W (x+l) + (-1/√l)*W x := by ext W; ring
    rw [e]
    exact ((Lin.eval (by linarith)).mul _).add ((Lin.eval hx).mul _)
  have h := inc_sq hx (show x < x+l by linarith)
  rw [hL.law]
  have e : (fun W : Path => (W (x+l) - W x)/√l * ((W (x+l) - W x)/√l)) = fun W : Path => (W (x+l) - W x)^2/(x+l-x) := by
    ext W; rw [add_sub_cancel_left, ← pow_two, div_pow, Real.sq_sqrt hl.le]
  rw [e, h.2, Real.toNNReal_one]

/-- A bound for the n-th moment of A + Z². -/
def momBound (n : ℕ) (A : ℝ) : ℝ := 2*(8/3)^n*n.factorial*Real.exp (3*A/8)

theorem momBound_mono {A' : ℝ} (h : A ≤ A') : momBound n A ≤ momBound n A' := by
  unfold momBound; gcongr

theorem normal_mom (hA : 0 ≤ A) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal ((A+z^2)^n) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (momBound n A) := by
  obtain ⟨i, e⟩ := Halving.exp_sq
  have h (z : ℝ) : (A+z^2)^n ≤ ((8/3)^n*n.factorial*Real.exp (3*A/8)) * Real.exp (3*z^2/8) := by
    have h0 : 0 ≤ 3*(A+z^2)/8 := by positivity
    have h1 := Real.pow_div_factorial_le_exp _ h0 n
    rw [div_le_iff₀ (by positivity), show 3*(A+z^2)/8 = 3*A/8+3*z^2/8 by ring, Real.exp_add] at h1
    have h2 : (A+z^2)^n = (8/3)^n*(3*A/8+3*z^2/8)^n := by rw [← mul_pow]; congr 1; ring
    rw [h2]
    calc _ ≤ (8/3)^n*(Real.exp (3*A/8)*Real.exp (3*z^2/8)*n.factorial) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (((8/3)^n*n.factorial*Real.exp (3*A/8)) * Real.exp (3*z^2/8)) ∂gaussianReal 0 1 :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (h z)
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (ae_of_all _ fun z => by positivity),
          integral_const_mul, e, momBound]
        congr 1; ring

theorem mom_bound (hl : 0 < l) (n : ℕ) : mom m n l ≤ ENNReal.ofReal (momBound n (l^3/12)) := by
  have hY : Measurable fun W : Path => (W (0+l) - W 0)/√l :=
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).div_const _
  have step : ∀ᵐ V ∂cutLaw (m+1), ∫⁻ W : Path, ENNReal.ofReal (pruned W V 0 l)^n ∂wiener ≤
      ENNReal.ofReal (momBound n (l^3/12)) := by
    filter_upwards [inside_ae] with V hV
    refine le_trans ?_ (normal_mom (A := l^3/12) (by positivity) n)
    rw [← inc_law le_rfl hl, lintegral_map (by fun_prop) hY]
    refine lintegral_mono fun W => ?_
    dsimp only
    rw [← ENNReal.ofReal_pow (pruned_nonneg hV hl)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (pruned_nonneg hV hl) ((pruned_le hV hl).trans_eq ?_) n)
    rw [cost, div_pow, Real.sq_sqrt hl.le, zero_add, sub_zero]
  exact (lintegral_mono_ae step).trans (by simp)

/-- The path started afresh at x has the same law. -/
theorem mom_shift {V : Tree (Fin (m+1) → ℝ)} (hV : Inside V) (hx : 0 ≤ x) (hr : 0 < r) :
    ∫⁻ W : Path, ENNReal.ofReal (pruned W V x (x+r))^n ∂wiener = ∫⁻ W : Path, ENNReal.ofReal (pruned W V 0 r)^n ∂wiener := by
  have hm : Measurable fun W : Path => ENNReal.ofReal (pruned W V 0 r)^n :=
    (pruned_meas measurable_id measurable_const measurable_const measurable_const).ennreal_ofReal.pow_const n
  have h := (WienerClock.law hx one_pos).lintegral_comp hm
  rw [← h]
  refine lintegral_congr fun W => ?_
  rw [pruned_move (w := W) (w' := WienerClock.look x 1 W) (x := x) (k := W x) hV hr fun t ht => ?_, add_zero]
  simp [WienerClock.look, max_eq_left ht.1]

/-- The cost is at most that of the two pieces of some candidate. -/
theorem pruned_pieces {w : ℝ → ℝ} {V : Tree (Fin (m+1) → ℝ)} (hV : Inside V) (hl : 0 < l) :
    ENNReal.ofReal (pruned w V 0 l)^n ≤ ∑ j, (ENNReal.ofReal (pruned w (below false V) 0 (place 0 l (V [] j))) +
      ENNReal.ofReal (pruned w (below true V) (place 0 l (V [] j)) l))^n := by
  rcases atBest_cases (Top w 0 l (V [])) with ⟨j, _, e⟩ | ⟨hn, _⟩
  · have hp := place_mem hl (hV [] j)
    have h := pruned_step (w := w) hV hl
    rw [e] at h
    have h1 := h.trans_le (min_le_right _ _)
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => (ENNReal.ofReal (pruned w (below false V) 0 (place 0 l (V [] j))) +
      ENNReal.ofReal (pruned w (below true V) (place 0 l (V [] j)) l))^n) (fun _ _ => zero_le) (Finset.mem_univ j))
    rw [← ENNReal.ofReal_add (pruned_nonneg (hV.below _) hp.1) (pruned_nonneg (hV.below _) hp.2)]
    exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal h1) n
  · obtain ⟨j, hj⟩ := exists_top (Nat.succ_pos m) w 0 l (V [])
    exact absurd hj (hn j)

/-- The n-th root of the moment. -/
def nrm (m n : ℕ) (l : ℝ) : ℝ≥0∞ := (mom m n l)^(1/(n:ℝ))

/-- The two pieces of one candidate, by the inequality of Minkowski. -/
theorem piece_norm (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hl : 0 < l) :
    ∫⁻ V : Tree (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ), ∫⁻ W : Path,
      (ENNReal.ofReal (pruned W V.1 0 (place 0 l p)) + ENNReal.ofReal (pruned W V.2 (place 0 l p) l))^n
      ∂wiener ∂(cutLaw (m+1)).prod (cutLaw (m+1)) ≤ (nrm m n (p*l) + nrm m n ((1-p)*l))^n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  set X := fun q : (Tree (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ)) × Path => ENNReal.ofReal (pruned q.2 q.1.1 0 (place 0 l p))
  set Y := fun q : (Tree (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ)) × Path => ENNReal.ofReal (pruned q.2 q.1.2 (place 0 l p) l)
  have mX : Measurable X := (pruned_meas measurable_snd (measurable_fst.comp measurable_fst) measurable_const
    measurable_const).ennreal_ofReal
  have mY : Measurable Y := (pruned_meas measurable_snd (measurable_snd.comp measurable_fst) measurable_const
    measurable_const).ennreal_ofReal
  have eX : ∫⁻ q, X q^n ∂((cutLaw (m+1)).prod (cutLaw (m+1))).prod wiener = mom m n (p*l) := by
    rw [lintegral_prod _ (mX.pow_const n).aemeasurable]
    have := (measurePreserving_fst (μ := cutLaw (m+1)) (ν := cutLaw (m+1))).lintegral_comp
      (f := fun V : Tree (Fin (m+1) → ℝ) => ∫⁻ W : Path, ENNReal.ofReal (pruned W V 0 (place 0 l p))^n ∂wiener)
      (((pruned_meas measurable_snd measurable_fst measurable_const measurable_const).ennreal_ofReal.pow_const n).lintegral_prod_right')
    refine this.trans ?_
    rw [place_zero]; rfl
  have eY : ∫⁻ q, Y q^n ∂((cutLaw (m+1)).prod (cutLaw (m+1))).prod wiener = mom m n ((1-p)*l) := by
    rw [lintegral_prod _ (mY.pow_const n).aemeasurable]
    have := (measurePreserving_snd (μ := cutLaw (m+1)) (ν := cutLaw (m+1))).lintegral_comp
      (f := fun V : Tree (Fin (m+1) → ℝ) => ∫⁻ W : Path, ENNReal.ofReal (pruned W V (place 0 l p) l)^n ∂wiener)
      (((pruned_meas measurable_snd measurable_fst measurable_const measurable_const).ennreal_ofReal.pow_const n).lintegral_prod_right')
    refine this.trans (lintegral_congr_ae (inside_ae.mono fun V hV => ?_))
    have h := mom_shift (n := n) hV (x := p*l) (r := (1-p)*l) (mul_pos hp.1 hl).le (mul_pos (sub_pos.mpr hp.2) hl)
    rw [show p*l+(1-p)*l = l by ring] at h
    simp only [place_zero]; exact h
  have h := ENNReal.lintegral_Lp_add_le (μ := ((cutLaw (m+1)).prod (cutLaw (m+1))).prod wiener) mX.aemeasurable mY.aemeasurable hn'
  simp only [ENNReal.rpow_natCast, Pi.add_apply] at h
  rw [eX, eY] at h
  have h2 := pow_le_pow_left₀ zero_le h n
  have mS : Measurable fun q => (X q + Y q)^n := (mX.add mY).pow_const n
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hn0, ENNReal.rpow_one,
    lintegral_prod _ mS.aemeasurable] at h2
  exact h2

/-- A quantity that is at most the sum over the candidates of the powers for their two pieces. -/
theorem sum_step (hn : 1 ≤ n) (hl : 0 < l) {H : Tree (Fin (m+1) → ℝ) → Path → ℝ≥0∞}
    (hH : ∀ V, Inside V → ∀ W, H V W ≤ ∑ j, (ENNReal.ofReal (pruned W (below false V) 0 (place 0 l (V [] j))) +
      ENNReal.ofReal (pruned W (below true V) (place 0 l (V [] j)) l))^n) :
    ∫⁻ V, ∫⁻ W, H V W ∂wiener ∂cutLaw (m+1) ≤ (m+1) * ∫⁻ p, (nrm m n (p*l) + nrm m n ((1-p)*l))^n ∂uniform := by
  set G := fun (p : ℝ) (q : (Tree (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ)) × Path) =>
    (ENNReal.ofReal (pruned q.2 q.1.1 0 (place 0 l p)) + ENNReal.ofReal (pruned q.2 q.1.2 (place 0 l p) l))^n
  have mG {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℝ} {V V' : Ω → Tree (Fin (m+1) → ℝ)} {W : Ω → Path} (hf : Measurable f)
      (hV : Measurable V) (hV' : Measurable V') (hW : Measurable W) : Measurable fun o => G (f o) ((V o, V' o), W o) := by
    have hp : Measurable fun o => place 0 l (f o) := by unfold place; fun_prop
    exact ((pruned_meas hW hV measurable_const hp).ennreal_ofReal.add
      (pruned_meas hW hV' hp measurable_const).ennreal_ofReal).pow_const n
  have ev (j : Fin (m+1)) : Measurable fun V : Tree (Fin (m+1) → ℝ) => V [] j :=
    (measurable_pi_apply j).comp (measurable_pi_apply [])
  have h1 : ∫⁻ V, ∫⁻ W, H V W ∂wiener ∂cutLaw (m+1) ≤ ∑ j, ∫⁻ V, ∫⁻ W : Path, G (V [] j) ((below false V, below true V), W) ∂wiener ∂cutLaw (m+1) := by
    have mj (j : Fin (m+1)) : Measurable fun q : Tree (Fin (m+1) → ℝ) × Path =>
        G (q.1 [] j) ((below false q.1, below true q.1), q.2) :=
      mG ((ev j).comp measurable_fst) ((below_meas _).comp measurable_fst) ((below_meas _).comp measurable_fst) measurable_snd
    rw [← lintegral_finsetSum _ fun j _ => (mj j).lintegral_prod_right']
    refine lintegral_mono_ae (inside_ae.mono fun V hV => ?_)
    have h3 := lintegral_finsetSum (μ := wiener) Finset.univ
      (f := fun j (W : Path) => G (V [] j) ((below false V, below true V), W)) fun j _ =>
        mG measurable_const measurable_const measurable_const measurable_id
    refine le_of_le_of_eq ?_ h3
    exact lintegral_mono fun W => hH V hV W
  refine h1.trans ?_
  have h2 (j : Fin (m+1)) : ∫⁻ V, ∫⁻ W : Path, G (V [] j) ((below false V, below true V), W) ∂wiener ∂cutLaw (m+1) ≤
      ∫⁻ p, (nrm m n (p*l) + nrm m n ((1-p)*l))^n ∂uniform := by
    have mQ : Measurable fun V : Tree (Fin (m+1) → ℝ) => ∫⁻ W : Path, G (V [] j) ((below false V, below true V), W) ∂wiener :=
      (mG ((ev j).comp measurable_fst) ((below_meas _).comp measurable_fst)
        ((below_meas _).comp measurable_fst) measurable_snd : Measurable fun q : Tree (Fin (m+1) → ℝ) × Path =>
          G (q.1 [] j) ((below false q.1, below true q.1), q.2)).lintegral_prod_right'
    have e := (split (fracs m)).lintegral_comp mQ
    have mR : Measurable fun p : ℝ => (nrm m n (p*l) + nrm m n ((1-p)*l))^n := by
      have := mom_meas m n
      unfold nrm; fun_prop
    refine e.symm.trans_le ?_
    have hj := lintegral_prod (μ := fracs m) (ν := (treeLaw (fracs m)).prod (treeLaw (fracs m))) _
      (mQ.comp join_meas).aemeasurable
    simp only [Function.comp_def] at hj
    rw [hj, ← (measurePreserving_eval (fun _ : Fin (m+1) => uniform) j).lintegral_comp mR]
    refine lintegral_mono_ae (root_ae.mono fun U hU => ?_)
    exact piece_norm (m := m) hn (hU j) hl
  refine (Finset.sum_le_sum fun j _ => h2 j).trans_eq ?_
  simp

/-- The recursion for the moments. -/
theorem mom_step (hn : 1 ≤ n) (hl : 0 < l) :
    mom m n l ≤ (m+1) * ∫⁻ p, (nrm m n (p*l) + nrm m n ((1-p)*l))^n ∂uniform :=
  sum_step hn hl fun _ hV _ => pruned_pieces hV hl

end OracleCount.RandomCuts
