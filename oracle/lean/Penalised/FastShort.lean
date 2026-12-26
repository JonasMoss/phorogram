module
public import Penalised.FastGrid
import Mathlib.Tactic

/-! Simultaneous squared-score excess for disjoint real bins. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme
open MeasureTheory Set Real Filter
open scoped Classical

private theorem pack {D : Finset Cell} {w u K : ℝ} (hw : 0 < w)
    (hv : ∀ z ∈ D, z.valid w u K)
    (hc : ∀ l r : ℝ, 0 ≤ l → r ≤ 1 → w ≤ r-l → r-l ≤ u → ∃ z ∈ D, z.covers l r)
    (R : Cell → ℝ) (hR : ∀ z ∈ D, 0 ≤ R z)
    (F : ℝ → ℝ → ℝ) (hF : ∀ z ∈ D, ∀ l r, z.covers l r → F l r ≤ R z)
    (S : Finset (ℝ × ℝ))
    (hs : ∀ e ∈ S, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ w ≤ e.2-e.1 ∧ e.2-e.1 ≤ u)
    (hd : (↑S : Set (ℝ × ℝ)).PairwiseDisjoint (fun e => Ico e.1 e.2)) :
    ∑ e ∈ S, F e.1 e.2 ≤ ∑ z ∈ D, R z := by
  have he (e) (h : e ∈ S) := hc e.1 e.2 (hs e h).1 (hs e h).2.1
    (hs e h).2.2.1 (hs e h).2.2.2
  let : Nonempty Cell := ⟨⟨0,0,0,0⟩⟩
  choose! J hj hcov using he
  have hm (e) (h : e ∈ S) : (J e).a ∈ Ico e.1 e.2 := by
    have hlen := (hv _ (hj e h)).2.2.2.2.1
    exact ⟨(hcov e h).2.1, lt_of_lt_of_le (by linarith) (hcov e h).2.2.1⟩
  have hinj : InjOn J ↑S := by
    intro e h k hk heq
    by_contra hne
    have h1 := hm e h
    rw [heq] at h1
    exact Set.disjoint_left.mp (hd h hk hne) h1 (hm k hk)
  have hsub : S.image J ⊆ D := Finset.image_subset_iff.mpr hj
  refine (Finset.sum_le_sum (fun e h => hF _ (hj e h) _ _ (hcov e h))).trans ?_
  rw [← Finset.sum_image (f := R) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z hz _ => hR z hz

def shift (v ρ x : ℝ) := 4 * (√(ρ + 1/v) * √(2*x) + 2*x/3 / √v)

theorem strip {m s v ρ x : ℝ} (hv : 0 < v) (hm : v ≤ m)
    (hx : 1 ≤ x) (hs : s ≤ ρ*m) :
    radius s x ≤ shift v ρ x / 2 * √m := by
  have hp := hv.trans_le hm
  have hx0 : 0 < x := by linarith
  have h1 : s+1 ≤ (ρ+1/v)*m := by
    have hh := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1/v)
    rw [one_div_mul_cancel hv.ne'] at hh
    linarith
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul' _ hp.le] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (2*x))
  have h4 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm)
    (show 0 ≤ 2*x/3 / √v by positivity)
  rw [div_mul_cancel₀ _ (by positivity : √v ≠ 0)] at h4
  unfold shift radius
  linarith

/-- Mass bounds on the unit interval, stated directly for CDF increments. -/
def Slopes (f : ℝ → ℝ) (α β : ℝ) :=
  ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 →
    α*(r-l) ≤ prim f r - prim f l ∧ prim f r - prim f l ≤ β*(r-l)

theorem mass_eq {f g : ℝ → ℝ} (hd : Dens f g) {n : ℕ} (hn : 2 ≤ n)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    mean (densLaw f) n (Ico l r) = n*(prim f r - prim f l) := by
  let X : Fin n → ℝ := fun _ => 0
  have h := centered_eq hd (by omega : 0 < n) X hl hlr hr
  rw [centered, massErr, ← count_Ico, mul_sub, mul_div_cancel₀ _ (by
    have : 0 < n := by omega
    positivity)] at h
  linarith

theorem geometry {f g : ℝ → ℝ} {n : ℕ} {α β w u K : ℝ} {z : Cell}
    (hd : Dens f g) (hn : 2 ≤ n) (hf : Slopes f α β)
    (ha : 0 < α) (hb : 0 < β) (hw : 0 < w) (hk : 0 < K)
    (hu : 3*β*u ≤ 1/2) (hv : 1 ≤ n*α*w/2) (hz : z.valid w u K) :
    let m := mean (densLaw f) n (Ico z.a z.b)
    prim f z.q - prim f z.p ≤ 1/2 ∧ n*α*w/2 ≤ m ∧
    n*(prim f z.a - prim f z.p) ≤ 2*β/(K*α)*m ∧
    n*(prim f z.q - prim f z.b) ≤ 2*β/(K*α)*m ∧
    n*(prim f z.q - prim f z.p)+1 ≤ (4*β/α+1)*m := by
  obtain ⟨hp,hpa,hbq,hq,hlen,hu',hr,hl,ht⟩ := hz
  have hab : z.a ≤ z.b := by linarith
  have hlow := (hf _ _ (hp.trans hpa) hab (hbq.trans hq)).1
  have hbig := (hf _ _ hp (by linarith) hq).2
  dsimp only
  rw [mass_eq hd hn (hp.trans hpa) hab (hbq.trans hq)]
  have hm : n*α*w/2 ≤ n*(prim f z.b-prim f z.a) := by
    rw [show n*α*w/2 = n*(α*(w/2)) by ring]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (by linarith : w/2 ≤ z.b-z.a) ha.le).trans hlow) (by positivity)
  have aux (y t : ℝ) (hy : y ≤ β*t) (ht' : K*t ≤ 2*(z.b-z.a)) :
      n*y ≤ 2*β/(K*α)*(n*(prim f z.b-prim f z.a)) := by
    rw [show 2*β/(K*α)*(n*(prim f z.b-prim f z.a)) =
      n*(2*β/(K*α)*(prim f z.b-prim f z.a)) by ring]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    refine hy.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2*β/(K*α))))
    field_simp
    linarith
  refine ⟨by linarith [mul_le_mul_of_nonneg_left hu' hb.le],hm,
    aux _ _ (hf _ _ hp hpa (by linarith)).2 hl,
    aux _ _ (hf _ _ (by linarith) hbq hq).2 ht, ?_⟩
  rw [add_mul, one_mul]
  refine add_le_add ?_ (hv.trans hm)
  rw [← mul_assoc, mul_comm (4*β/α), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  refine hbig.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 4*β/α)))
  field_simp
  linarith

def cost (B α β b c δ x : ℝ) :=
  (1+δ/b)*(4*exp (-(1-c)*b^2/2)) + B*(4*β/α+1)*exp (-x/2)

set_option maxHeartbeats 800000 in
/-- One integrable bound on all disjoint selections of short real intervals. -/
theorem short_bins :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n K : ℕ} {α β w u x b c : ℝ},
    Dens f g → 2 ≤ n → Slopes f α β → 0 < α → 0 < β → 0 < w → u ≤ 1 →
    4 ≤ K → 3*β*u ≤ 1/2 → 1 ≤ x → 1 ≤ b → 0 ≤ c → c ≤ 1 →
    1 ≤ n*α*w/2 → b / √(n*α*w/2) ≤ c →
    let δ := shift (n*α*w/2) (2*β/(K*α)) x
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) n) ∧
      (∫ X, R X ∂law (densLaw f) n) ≤ 12*K^2/w * cost B α β b c δ x ∧
      ∀ᵐ X ∂law (densLaw f) n, ∀ S : Finset (ℝ × ℝ),
        (∀ e ∈ S, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ w ≤ e.2-e.1 ∧ e.2-e.1 ≤ u) →
        (↑S : Set (ℝ × ℝ)).PairwiseDisjoint (fun e => Ico e.1 e.2) →
        ∑ e ∈ S, excess (densLaw f) (b+δ) (Ico e.1 e.2) X ≤ R X := by
  obtain ⟨B,hB,round⟩ := rounding_cell
  refine ⟨B,hB,?_⟩
  intro f g n K α β w u x b c hd hn hf ha hβ hw hu hk hsmall hx hb hc hc' hv htilt δ
  have := hd.prob
  have hk' : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : 0 < b := by linarith
  have hv' : 0 < n*α*w/2 := by linarith
  have hx' : 0 < x := by linarith
  have hδ : 0 ≤ δ := by unfold δ shift; positivity
  obtain ⟨D,hdc,hval,hcov⟩ := dyadic_grid hw hu hk
  let Q := densLaw f
  have localBound (z : Cell) (hz : z ∈ D) :
      ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (law Q n) ∧
        (∫ X, Y X ∂law Q n) ≤ cost B α β b c δ x ∧
        ∀ᵐ X ∂law Q n, ∀ l r, z.covers l r → excess Q (b+δ) (Ico l r) X ≤ Y X := by
    obtain ⟨hhalf,hmin,hleft,hright,hmax⟩ :=
      geometry hd hn hf ha hβ hw hk' hsmall hv (hval z hz)
    obtain ⟨hp,hpa,hbq,hq,hlen,_⟩ := hval z hz
    have hab : z.a ≤ z.b := by linarith
    let J := Ico z.a z.b
    let m := mean Q n J
    have hm : 0 < m := hv'.trans_le hmin
    obtain ⟨R,hr,hi,he,hgood⟩ := round f g hd n hn z.p z.a z.b z.q hp hpa hab hbq hq hhalf x hx
    obtain ⟨hi',he'⟩ := single measurableSet_Ico hm hb hc hc'
      ((div_le_div_of_nonneg_left hb'.le (sqrt_pos.mpr hv') (sqrt_le_sqrt hmin)).trans htilt)
    let A := 1+δ/b
    have hA : 0 ≤ A := by unfold A; positivity
    have hpos (X : Fin n → ℝ) : 0 ≤ A * excess Q b J X :=
      mul_nonneg hA (le_max_right _ _)
    refine ⟨fun X => A * excess Q b J X + R X / m,
      fun X => add_nonneg (hpos X) (div_nonneg (hr X) hm.le),
      (hi'.const_mul A).add (hi.div_const m), ?_, ?_⟩
    · rw [integral_add (hi'.const_mul A) (hi.div_const m), integral_const_mul, integral_div]
      refine add_le_add (mul_le_mul_of_nonneg_left he' hA) ?_
      rw [div_le_iff₀ hm]
      refine he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax
        (by linarith : 0 ≤ B)) (exp_pos _).le).trans_eq ?_)
      change B * ((4*β/α+1)*m) * _ = _
      ring
    filter_upwards [hgood] with X hX l r h
    obtain ⟨hl,hla,hbr,hrq⟩ := h
    have hsub : J ⊆ Ico l r := Ico_subset_Ico hla hbr
    have hle : m ≤ mean Q n (Ico l r) :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Nat.cast_nonneg n)
    have hr0 := div_nonneg (hr X) hm.le
    refine max_le ?_ (add_nonneg (hpos X) hr0)
    rcases hX l r hl hla hbr hrq with h1|h1
    · have h2 := add_le_add (strip hv' hmin hx hleft) (strip hv' hmin hx hright)
      have h3 : |centered Q X l r - centered Q X z.a z.b| ≤ δ * √(mean Q n (Ico l r)) := by
        refine (h1.trans h2).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hle) hδ))
        change δ/2*√m + δ/2*√m ≤ δ*√m
        exact le_of_eq (by ring)
      have ht := perturb hb' hδ (core hsub hm h3)
      exact (sub_le_iff_le_add'.mpr ht).trans (le_add_of_nonneg_right hr0)
    · have hI := hm.trans_le hle
      have h2 : score Q (Ico l r) X ^ 2 ≤ R X / m := by
        rw [score, div_pow, sq_sqrt hI.le]
        exact (div_le_div_of_nonneg_right h1 hI.le).trans
          (div_le_div_of_nonneg_left (hr X) hm hle)
      exact ((sub_le_self _ (sq_nonneg _)).trans h2).trans (le_add_of_nonneg_left (hpos X))
  choose! Y hp hi he hall using localBound
  refine ⟨fun X => ∑ z ∈ D, Y z X, fun X => Finset.sum_nonneg fun z hz => hp z hz X,
    integrable_finsetSum _ hi, ?_, ?_⟩
  · rw [integral_finsetSum _ hi]
    refine (Finset.sum_le_sum he).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    have hB' : 0 < B := by linarith
    exact mul_le_mul_of_nonneg_right hdc (by unfold cost; positivity)
  have ha' := D.finite_toSet.eventually_all.mpr hall
  filter_upwards [ha'] with X hX S hs hdis
  exact pack hw hval hcov (fun z => Y z X) (fun z hz => hp z hz X)
    (fun l r => excess Q (b+δ) (Ico l r) X) hX S hs hdis

def level (L H : ℝ) := L + 2*log H + 2*log L

/-- Calibrate both exponential errors at the same level. The conclusion
includes a Markov bound for the common remainder. -/
theorem calibrated_short :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n K : ℕ} {α β w u L H d c : ℝ},
    Dens f g → 2 ≤ n → Slopes f α β → 0 < α → 0 < β → 0 < w → u ≤ 1 →
    4 ≤ K → 3*β*u ≤ 1/2 → 1 ≤ L → 1 ≤ H → 0 < d → 0 ≤ c → c < 1 →
    12*(K:ℝ)^2/w ≤ d*exp (L/2)*H →
    let v := n*α*w/2
    let b := cutoff L H c
    let δ := shift v (2*β/(K*α)) (level L H)
    let C := 8+B*(4*β/α+1)
    1 ≤ v → b / √v ≤ c → δ ≤ b →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) n) ∧
      (∫ X, R X ∂law (densLaw f) n) ≤ C*d/L ∧
      (∀ ε : ℝ, 0 < ε → (law (densLaw f) n).real {X | ε*d ≤ R X} ≤ C/(ε*L)) ∧
      ∀ᵐ X ∂law (densLaw f) n, ∀ S : Finset (ℝ × ℝ),
        (∀ e ∈ S, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ w ≤ e.2-e.1 ∧ e.2-e.1 ≤ u) →
        (↑S : Set (ℝ × ℝ)).PairwiseDisjoint (fun e => Ico e.1 e.2) →
        ∑ e ∈ S, excess (densLaw f) (b+δ) (Ico e.1 e.2) X ≤ R X := by
  obtain ⟨B,hB,h⟩ := short_bins
  refine ⟨B,hB,?_⟩
  intro f g n K α β w u L H d c hd hn hf ha hβ hw hu hk hs hL hH hd' hc hc' hcard
    v b δ C hv ht hδ
  have := hd.prob
  have hx : 1 ≤ level L H := by
    unfold level
    linarith [log_nonneg hL,log_nonneg hH]
  obtain ⟨hb,he⟩ := cutoff_spec hL hH hc hc'
  obtain ⟨R,hp,hi,hm,hall⟩ := h hd hn hf ha hβ hw hu hk hs hx hb hc hc'.le hv ht
  have hl : 0 < L := by linarith
  have hh : 0 < H := by linarith
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hB' : 0 < B := by linarith
  have heq : -(1-c)*b^2/2 = -level L H/2 := by
    unfold b level
    rw [he, neg_mul, mul_div_cancel₀ _ (by linarith : 1-c ≠ 0)]
  have hcost : cost B α β b c δ (level L H) ≤ C * exp (-level L H/2) := by
    unfold cost C
    rw [heq,add_mul (8:ℝ)]
    apply add_le_add _ le_rfl
    have hr : 1+δ/b ≤ 2 := by linarith [(div_le_one hb').mpr hδ]
    exact (mul_le_mul_of_nonneg_right hr (by positivity :
      0 ≤ 4*exp (-level L H/2))).trans_eq (by ring)
  have hm' : (∫ X, R X ∂law (densLaw f) n) ≤ C*d/L := by
    have hC : 0 ≤ C := by unfold C; positivity
    refine hm.trans ((mul_le_mul_of_nonneg_left hcost (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_))
    rw [show -level L H/2 = -(L/2 + log H + log L) by unfold level; ring,
      exp_neg, exp_add, exp_add, exp_log hh, exp_log hl]
    apply le_of_eq
    field_simp
  refine ⟨R,hp,hi,hm',?_,hall⟩
  intro ε hε
  apply le_of_mul_le_mul_left _ (show 0 < ε*d by positivity)
  have hp' : 0 ≤ᵐ[law (densLaw f) n] R := Eventually.of_forall hp
  refine (mul_meas_ge_le_integral_of_nonneg hp' hi _).trans (hm'.trans ?_)
  apply le_of_eq
  field_simp

/-- Weights may be chosen after observing the data. -/
theorem weighted_short {n : ℕ} {Q : Measure ℝ} {X : Fin n → ℝ}
    {S : Finset (ℝ × ℝ)} {b M R : ℝ}
    (h : ∑ e ∈ S, excess Q b (Ico e.1 e.2) X ≤ R)
    (a : ℝ × ℝ → ℝ) (hM : 0 ≤ M) (ha : ∀ e ∈ S, 0 ≤ a e ∧ a e ≤ M) :
    ∑ e ∈ S, a e * score Q (Ico e.1 e.2) X ^ 2 ≤
      (∑ e ∈ S, a e) * b^2 + M*R := by
  calc
    _ ≤ ∑ e ∈ S, (a e*b^2 + M*excess Q b (Ico e.1 e.2) X) := by
      refine Finset.sum_le_sum fun e he => ?_
      rw [← sub_le_iff_le_add', ← mul_sub]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (ha e he).1).trans
        (mul_le_mul_of_nonneg_right (ha e he).2 (le_max_right _ _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hM)

end OracleCount.Penalised.Extreme
