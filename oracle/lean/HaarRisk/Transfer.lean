module
public import HaarRisk.Field
public import Information.Threshold
public import Information.Expectation
import Mathlib.Tactic

/-! Transfer a deterministic Haar score bound to data-selected balanced trees.
The transmitted object specifies the geometry. Pruning remains unrestricted.
To handle arbitrary finite trees, extend every terminal interval by enough
midpoint refinements and retain the original pruning. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information

variable {f g : ℝ → ℝ} {η C l r m a b M : ℝ} {T U : Tree}

/-- The deterministic one-band lower bound, for sufficiently refined trees. -/
def FineFloor (f : ℝ → ℝ) (η C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∀ T : Tree, T.Valid η 0 1 → T.Fine (widthScale n) (1/b) 0 1 →
      C-ε ≤ ∫ X, T.score f (widthScale n) (1/b) b (b^5) X 0 1 / widthScale n
        ∂iidLaw (densLaw f) n

def bisect : ℕ → ℝ → ℝ → Tree
  | 0, _, _ => .leaf
  | d+1, l, r => .split ((l+r)/2) (bisect d l ((l+r)/2)) (bisect d ((l+r)/2) r)

def complete (d : ℕ) (l r : ℝ) : Tree → Tree
  | .leaf => bisect d l r
  | .split t L R => .split t (complete d l t L) (complete d t r R)

theorem complete_prunes (hp : Prunes U T) (d : ℕ) (l r : ℝ) :
    Prunes U (complete d l r T) := by
  induction hp generalizing l r with
  | stop _ => exact Prunes.stop _
  | keep t _ _ ih jh =>
    rw [complete]
    exact Prunes.keep t (ih _ _) (jh _ _)

theorem complete_valid (hv : T.Valid η l r) (hη : η ≤ 1/2) (d : ℕ) :
    (complete d l r T).Valid η l r := by
  induction T generalizing l r with
  | leaf =>
    rw [Tree.Valid] at hv
    rw [complete]
    induction d generalizing l r with
    | zero => exact hv
    | succ d ih =>
      rw [bisect, Tree.Valid]
      have h := mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hv.le)
      exact ⟨by linarith, by linarith, by linarith, by linarith, ih (by linarith), ih (by linarith)⟩
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    rw [complete, Tree.Valid]
    obtain ⟨hl,hr,h1,h2,hL,hR⟩ := hv
    exact ⟨hl,hr,h1,h2,ih hL,jh hR⟩

theorem complete_fine (hv : T.Valid η l r) (hm : 0 < m) {d : ℕ}
    (hd : m*(r-l) ≤ 2^d*a) : (complete d l r T).Fine m a l r := by
  induction T generalizing l r with
  | leaf =>
    rw [complete]
    clear hv
    induction d generalizing l r with
    | zero => simpa [bisect, Tree.Fine] using hd
    | succ d ih =>
      rw [bisect, Tree.Fine]
      rw [pow_succ] at hd
      exact ⟨ih (by linarith), ih (by linarith)⟩
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    rw [complete, Tree.Fine]
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    exact ⟨ih hL ((mul_le_mul_of_nonneg_left (by linarith) hm.le).trans hd),
      jh hR ((mul_le_mul_of_nonneg_left (by linarith) hm.le).trans hd)⟩

def bandConst (η a b M : ℝ) := 4 * Real.sqrt M * Real.sqrt (2/(η*a)) * (b/(η*a))

theorem band_change {n : ℕ} {X Y : Fin n → ℝ} (hv : T.Valid η 0 1)
    (hη : 0 < η) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M)
    (hscale : m^3 = n) (i : Fin n) (hXY : ∀ j, j ≠ i → X j = Y j) :
    |T.score f m a b M X 0 1 / m - T.score f m a b M Y 0 1 / m| ≤ bandConst η a b M * m / n := by
  rw [← sub_div, abs_div, abs_of_pos hm]
  have ht (x : ℝ) : hit x 0 1 ≤ 1 := by unfold hit; split <;> norm_num
  refine (div_le_div_of_nonneg_right
    ((HaarRisk.score_change (f := f) hv hη hm ha hb hM hscale i hXY).trans
      (mul_le_mul_of_nonneg_left (add_le_add (ht _) (ht _)) (by positivity))) hm.le).trans_eq ?_
  rw [← hscale, bandConst]
  field_simp
  ring

private theorem transfer_core (hD : Dens f g) (hη : 0 < η) (hη' : η ≤ 1/2) (floor : FineFloor f η C)
    {Y : ℕ → Type} [∀ n, MeasurableSpace (Y n)]
    {ρ : ∀ n, Measure ((Fin n → ℝ) × Y n)} [∀ n, IsProbabilityMeasure (ρ n)]
    (hx : ∀ n, (ρ n).fst = iidLaw (densLaw f) n)
    {T : ∀ n, Y n → Tree} (hv : ∀ n y, (T n y).Valid η 0 1)
    (loss : ∀ n, ((Fin n → ℝ) × Y n) → ℝ)
    (hloss : ∀ n : ℕ, 0 < n → ∀ d : ℕ, ∀ b : ℝ, 0 < b → ∀ z : (Fin n → ℝ) × Y n,
      (complete d 0 1 (T n z.2)).score f (widthScale n) (1/b) b (b^5) z.1 0 1 ≤ n * loss n z)
    (hs : ∀ n d b, 0 < b → Measurable (fun z : (Fin n → ℝ) × Y n =>
      (complete d 0 1 (T n z.2)).score f (widthScale n) (1/b) b (b^5) z.1 0 1))
    (hint : ∀ n, Integrable (fun z => loss n z) (ρ n))
    (hfin : ∀ᶠ n in atTop, mutualInfo (ρ n) ≠ ⊤)
    (hi : Tendsto (fun n => (mutualInfo (ρ n)).toReal / widthScale n) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, C-ε ≤ widthScale n ^ 2 * ∫ z, loss n z ∂ρ n := by
  have := hD.prob
  obtain ⟨b,hb,hband⟩ := floor (ε/2) (half_pos he)
  let c := bandConst η (1/b) b (b^5)
  have hc : 0 < c := by unfold c bandConst; positivity
  have ha : 0 < 1/b := by positivity
  have hM : 0 ≤ b^5 := by positivity
  have hcost : Tendsto (fun n => c * Real.sqrt ((mutualInfo (ρ n)).toReal /
      (2*widthScale n))) atTop (𝓝 0) := by
    have lim := ((hi.div_const 2).sqrt).const_mul c
    rw [zero_div, Real.sqrt_zero, mul_zero] at lim
    exact lim.congr fun n => by congr 2; ring
  filter_upwards [hband,hfin,hcost.eventually (gt_mem_nhds (half_pos he)),
    eventually_gt_atTop 0] with n hfloor hk hcost' hn
  let m := widthScale n
  have hm : 0 < m := by unfold m widthScale; positivity
  have hm3 : m^3 = n := scale_cube _
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (m*b) (by norm_num : (1:ℝ)<2)
  let W (y : Y n) := complete d 0 1 (T n y)
  have hw (y) : (W y).Valid η 0 1 := complete_valid (hv _ _) hη' d
  have hfine (y) : (W y).Fine m (1/b) 0 1 := by
    apply complete_fine (hv n y) hm
    rw [sub_zero,mul_one,← mul_div_assoc,mul_one]
    exact (le_div_iff₀ hb).mpr hd.le
  let S := fun z : (Fin n → ℝ) × Y n => (W z.2).score f m (1/b) b (b^5) z.1 0 1 / m
  have hs' : Measurable S := (hs n d b hb).div_const _
  let B := b^5 * (m*(1-0)/(η*(1/b))) / m
  have hB (z) : |S z| ≤ B := by
    unfold S
    rw [abs_of_nonneg (div_nonneg (HaarRisk.score_nonneg hD.cont (hw _) hM) hm.le)]
    exact div_le_div_of_nonneg_right (score_upper (hw _) hη hm ha hM) hm.le
  have hiS : Integrable S (ρ n) :=
    Integrable.of_bound hs'.aestronglyMeasurable B (ae_of_all _ fun z => hB z)
  have ht := iid_selection_expectation (μ := densLaw f) (hx n) hk hs' hB hc hm hm3
    (fun y i _ _ h => band_change (hw y) hη hm ha hb hM hm3 i h)
    (fun y => hfloor _ (hw y) (hfine y))
  refine le_trans ?_ (ht.trans ?_)
  · change c * Real.sqrt ((mutualInfo (ρ n)).toReal / (2*m)) < ε/2 at hcost'
    linarith
  rw [← integral_const_mul]
  refine integral_mono hiS ((hint n).const_mul _) fun z => ?_
  change (W z.2).score f m (1/b) b (b^5) z.1 0 1 / m ≤ m^2 * loss n z
  rw [div_le_iff₀ hm, mul_right_comm (m^2), ← pow_succ, hm3]
  exact hloss n hn d b hb z

/-- Arbitrary pruning of a learned finite tree. The code Y need only encode the
tree. Neither the pruning nor its sample dependence enters the information term. -/
theorem transfer (hD : Dens f g) (hη : 0 < η) (hη' : η ≤ 1/2) (floor : FineFloor f η C)
    {Y : ℕ → Type} [∀ n, MeasurableSpace (Y n)]
    {ρ : ∀ n, Measure ((Fin n → ℝ) × Y n)} [∀ n, IsProbabilityMeasure (ρ n)]
    (hx : ∀ n, (ρ n).fst = iidLaw (densLaw f) n)
    {T : ∀ n, Y n → Tree} (hv : ∀ n y, (T n y).Valid η 0 1)
    {U : ∀ n, ((Fin n → ℝ) × Y n) → Tree} (hp : ∀ n z, Prunes (U n z) (T n z.2))
    (hs : ∀ n d b, 0 < b → Measurable (fun z : (Fin n → ℝ) × Y n =>
      (complete d 0 1 (T n z.2)).score f (widthScale n) (1/b) b (b^5) z.1 0 1))
    (hint : ∀ n, Integrable (fun z => (U n z).loss f z.1 0 1) (ρ n))
    (hfin : ∀ᶠ n in atTop, mutualInfo (ρ n) ≠ ⊤)
    (hi : Tendsto (fun n => (mutualInfo (ρ n)).toReal / widthScale n) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, C-ε ≤ widthScale n ^ 2 * ∫ z, (U n z).loss f z.1 0 1 ∂ρ n := by
  refine transfer_core hD hη hη' floor hx hv (fun n z => (U n z).loss f z.1 0 1)
    ?_ hs hint hfin hi ε he
  intro n _ d _ _ z
  exact HaarRisk.score_le_loss hD.cont (complete_valid (hv _ _) hη' d)
    (complete_prunes (hp n z) d 0 1)

open SharpRisk

/-- Squared error in orthogonal coordinates. The root mean is estimated,
each split contrast is kept or discarded independently of ancestry, and the
unresolved detail on the original leaves contributes its entire bias. -/
def Tree.contrastLoss (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (keep : ℝ → ℝ → ℝ → Bool)
    (l r : ℝ) (T : Tree) :=
  (massErr f X l r)^2/(r-l) +
    T.fold (fun u t v => (if keep u t v then noiseEnergy f X u t v
      else trueEnergy f n u t v) / n) (bias f) l r

private theorem score_le_bias {n : ℕ} {X : Fin n → ℝ} (hf : Continuous f)
    (hv : T.Valid η l r) : T.score f m a b M X l r ≤ n * bias f l r := by
  refine le_trans ?_ (fold_le_bias (X := X) (m := m) (a := a) (b := b) (M := M) hf hv)
  unfold Tree.score
  induction T generalizing l r with
  | leaf =>
    rw [Tree.fold, Tree.fold]
    exact mul_nonneg (Nat.cast_nonneg n) (bias_nonneg hv.lt.le)
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨_,_,_,_,hL,hR⟩ := hv
    rw [Tree.fold, Tree.fold]
    exact add_le_add (add_le_add le_rfl (ih hL)) (jh hR)

theorem score_le_contrasts {n : ℕ} {X : Fin n → ℝ} (hf : Continuous f)
    (hv : T.Valid η l r) (hη : η ≤ 1/2) (hn : 0 < n)
    (keep : ℝ → ℝ → ℝ → Bool) (d : ℕ) :
    (complete d l r T).score f m a b M X l r ≤ n * T.contrastLoss f X keep l r := by
  unfold Tree.contrastLoss Tree.score
  rw [mul_add]
  refine le_trans ?_ (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg n) (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hv.lt.le))))
  induction T generalizing l r with
  | leaf =>
    rw [Tree.fold]
    exact score_le_bias hf (complete_valid hv hη d)
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    rw [complete, Tree.fold, Tree.fold, mul_add, mul_add]
    refine add_le_add (add_le_add ?_ (ih hL)) (jh hR)
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    unfold nodeScore
    split
    · split
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact min_le_left _ _
    · split
      · exact noiseEnergy_nonneg _ _ hl hr
      · exact trueEnergy_nonneg hf _ hl hr

/-- The tree code also suffices for arbitrary sample-dependent keep/kill
decisions on individual coefficients, even when ancestors are discarded. -/
theorem transfer_contrasts (hD : Dens f g) (hη : 0 < η) (hη' : η ≤ 1/2) (floor : FineFloor f η C)
    {Y : ℕ → Type} [∀ n, MeasurableSpace (Y n)]
    {ρ : ∀ n, Measure ((Fin n → ℝ) × Y n)} [∀ n, IsProbabilityMeasure (ρ n)]
    (hx : ∀ n, (ρ n).fst = iidLaw (densLaw f) n)
    {T : ∀ n, Y n → Tree} (hv : ∀ n y, (T n y).Valid η 0 1)
    (keep : ∀ n, ((Fin n → ℝ) × Y n) → ℝ → ℝ → ℝ → Bool)
    (hs : ∀ n d b, 0 < b → Measurable (fun z : (Fin n → ℝ) × Y n =>
      (complete d 0 1 (T n z.2)).score f (widthScale n) (1/b) b (b^5) z.1 0 1))
    (hint : ∀ n, Integrable (fun z => (T n z.2).contrastLoss f z.1 (keep n z) 0 1) (ρ n))
    (hfin : ∀ᶠ n in atTop, mutualInfo (ρ n) ≠ ⊤)
    (hi : Tendsto (fun n => (mutualInfo (ρ n)).toReal / widthScale n) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, C-ε ≤ widthScale n ^ 2 * ∫ z, (T n z.2).contrastLoss f z.1 (keep n z) 0 1 ∂ρ n := by
  refine transfer_core hD hη hη' floor hx hv
    (fun n z => (T n z.2).contrastLoss f z.1 (keep n z) 0 1) ?_ hs hint hfin hi ε he
  intro n hn d _ _ z
  exact score_le_contrasts hD.cont (hv _ _) hη' hn (keep n z) d

end OracleCount.HaarRisk
