module
public import Penalised.FastPair
public import Penalised.FastPairGrid
import Mathlib.Tactic

/-! A single price for both scores of a touching pair. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme
open MeasureTheory Set Real Filter
open scoped Classical

def Cell.bin (z : Cell) := Ico z.a z.b

private theorem young_shift {b δ x y : ℝ} (hb : 0 < b) (hd : 0 ≤ δ)
    (h : |x| ≤ |y|+δ) :
    x^2 ≤ (1+δ/b)*y^2 + δ*(b+δ) := by
  have h1 : x^2 ≤ (|y|+δ)^2 := by rw [← sq_abs x]; gcongr
  refine h1.trans ?_
  rw [← sq_abs y]
  field_simp
  nlinarith [mul_nonneg hd (sq_nonneg (|y|-b))]

private theorem cell_transfer :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n K : ℕ} {α β w u x b : ℝ},
    Dens f g → 2 ≤ n → Slopes f α β → 0 < α → 0 < β → 0 < w →
    4 ≤ K → 3*β*u ≤ 1/2 → 1 ≤ x → 0 < b → 1 ≤ n*α*w/2 →
    ∀ z : Cell, z.valid w u K →
    let δ := shift (n*α*w/2) (2*β/(K*α)) x
    n*α*w/2 ≤ mean (densLaw f) n z.bin ∧
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) n) ∧
      (∫ X, R X ∂law (densLaw f) n) ≤ B*(4*β/α+1)*exp (-x/2) ∧
      ∀ᵐ X ∂law (densLaw f) n, ∀ l r, z.covers l r →
        score (densLaw f) (Ico l r) X ^ 2 ≤ (1+δ/b)*score (densLaw f) z.bin X ^ 2 +
          δ*(b+δ) + R X := by
  obtain ⟨B,hB,round⟩ := rounding_cell
  refine ⟨B,hB,?_⟩
  intro f g n K α β w u x b hd hn hf ha hβ hw hk hsmall hx hb' hv z hz δ
  let Q := densLaw f
  have := hd.prob
  have hk' : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hv' : 0 < n*α*w/2 := by linarith
  have hx' : 0 < x := by linarith
  have hδ : 0 ≤ δ := by unfold δ shift; positivity
  obtain ⟨hhalf,hmin,hleft,hright,hmax⟩ :=
    geometry hd hn hf ha hβ hw hk' hsmall hv hz
  obtain ⟨hp,hpa,hbq,hq,hlen,_⟩ := hz
  have hab : z.a ≤ z.b := by linarith
  let J := Ico z.a z.b
  let m := mean Q n J
  have hm : 0 < m := hv'.trans_le hmin
  obtain ⟨R,hr,hi,he,hgood⟩ := round f g hd n hn z.p z.a z.b z.q hp hpa hab hbq hq hhalf x hx

  have hA : 0 ≤ 1+δ/b := by positivity
  refine ⟨hmin,fun X => R X / m,fun X => div_nonneg (hr X) hm.le,hi.div_const m,?_,?_⟩
  · rw [integral_div, div_le_iff₀ hm]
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
  rcases hX l r hl hla hbr hrq with h1|h1
  · have h2 := add_le_add (strip hv' hmin hx hleft) (strip hv' hmin hx hright)
    have h3 : |centered Q X l r - centered Q X z.a z.b| ≤ δ * √(mean Q n (Ico l r)) := by
      refine (h1.trans h2).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hle) hδ))
      change δ/2*√m + δ/2*√m ≤ δ*√m
      exact le_of_eq (by ring)
    have ht := young_shift hb' hδ (core hsub hm h3)
    exact ht.trans (le_add_of_nonneg_right hr0)
  · have hI := hm.trans_le hle
    have h2 : score Q (Ico l r) X ^ 2 ≤ R X / m := by
      rw [score, div_pow, sq_sqrt hI.le]
      exact (div_le_div_of_nonneg_right h1 hI.le).trans
        (div_le_div_of_nonneg_left (hr X) hm hle)
    exact h2.trans (le_add_of_nonneg_left (by positivity))

def pairScore (Q : Measure ℝ) (e : Cuts) {n : ℕ} (X : Fin n → ℝ) :=
  score Q (Ico e.1 e.2.1) X ^ 2 + score Q (Ico e.2.1 e.2.2) X ^ 2

def pairExcess (Q : Measure ℝ) (t : ℝ) (e : Cuts) {n : ℕ} (X : Fin n → ℝ) :=
  max (pairScore Q e X - t) 0

def separated (S : Finset Cuts) :=
  (↑S : Set Cuts).PairwiseDisjoint (fun e => Ico e.1 e.2.2)

private theorem pack_pairs {p q : ℝ} {D : Finset Duo} {w u K : ℝ} (hw : 0 < w)
    (hv : ∀ z ∈ D, z.1.valid w u K ∧ z.2.valid w u K ∧ z.1.b ≤ z.2.a)
    (hc : ∀ e, short w u e → e.2.1 ∈ Icc p q → ∃ z ∈ D, fits z e)
    (R : Duo → ℝ) (hR : ∀ z ∈ D, 0 ≤ R z)
    (F : Cuts → ℝ) (hF : ∀ z ∈ D, ∀ e, fits z e → F e ≤ R z)
    (S : Finset Cuts) (hs : ∀ e ∈ S, short w u e ∧ e.2.1 ∈ Icc p q) (hd : separated S) :
    ∑ e ∈ S, F e ≤ ∑ z ∈ D, R z := by
  have he (e) (h : e ∈ S) := hc e (hs e h).1 (hs e h).2
  let : Nonempty Cell := ⟨⟨0,0,0,0⟩⟩
  choose! J hj hcov using he
  have hm (e) (h : e ∈ S) : (J e).1.a ∈ Ico e.1 e.2.2 := by
    have hlen := (hv _ (hj e h)).1.2.2.2.2.1
    have h1 := (hcov e h).1.2.2.1
    have h2 := (hs e h).1.2.2.2.2.1
    exact ⟨(hcov e h).1.2.1,by linarith⟩
  have hinj : InjOn J ↑S := by
    intro e h k hk heq
    by_contra hne
    have h1 := hm e h
    rw [heq] at h1
    exact Set.disjoint_left.mp (hd h hk hne) h1 (hm k hk)
  have hsub : S.image J ⊆ D := Finset.image_subset_iff.mpr hj
  refine (Finset.sum_le_sum (fun e h => hF _ (hj e h) _ (hcov e h))).trans ?_
  rw [← Finset.sum_image (f := R) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z hz _ => hR z hz

private theorem price {b δ : ℝ} (hb : 0 < b) (hd : 0 ≤ δ) :
    (1+δ/b)*b^2 + 2*(δ*(b+δ)) ≤ (b+2*δ)^2 := by
  rw [add_mul,div_mul_eq_mul_div,show δ*b^2/b = δ*b by field_simp]
  nlinarith

set_option maxHeartbeats 1200000 in
/-- Only pairs with their shared knot in [p,q] enter the local catalogue.
The same integrable remainder controls every disjoint selection. -/
theorem touching_pairs_local :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n K N : ℕ} {α β w u L H d c p q : ℝ},
    Dens f g → 2 ≤ n → Slopes f α β → 0 < α → 0 < β → 0 < w → w ≤ 1 →
    4 ≤ K → u < 2^N*w → 3*β*u ≤ 1/2 → 2 ≤ L → 1 ≤ H → 0 < d → 0 ≤ c → c < 1 →
    0 ≤ p → p ≤ q → q ≤ 1 →
    let v := n*α*w/2
    let b := cutoff L H c
    let δ := shift v (2*β/(K*α)) (level L H)
    let C := 32*exp 4+2*B*(4*β/α+1)
    (4*(N:ℝ)^2*K^3*((q-p)/w+1))*b^2 ≤ d*exp (L/2)*H →
    1 ≤ v → b / √v ≤ c → δ ≤ b →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) n) ∧
      (∫ X, R X ∂law (densLaw f) n) ≤ C*d/L ∧
      (∀ ε : ℝ, 0 < ε → (law (densLaw f) n).real {X | ε*d ≤ R X} ≤ C/(ε*L)) ∧
      ∀ᵐ X ∂law (densLaw f) n, ∀ S : Finset Cuts,
        (∀ e ∈ S, short w u e ∧ e.2.1 ∈ Icc p q) → separated S →
        ∑ e ∈ S, pairExcess (densLaw f) ((b+2*δ)^2) e X ≤ R X := by
  obtain ⟨B,hB,hcell⟩ := cell_transfer
  refine ⟨B,hB,?_⟩
  intro f g n K N α β w u L H d c p q hd hn hf ha hβ hw _hw1 hk hu hs hL hH hd' hc hc' hp₀ hpq _hq
    v b δ C hcard hv ht hδ
  have := hd.prob
  let Q := densLaw f
  let x := level L H
  let A := 1+δ/b
  have hl : 1 ≤ L := by linarith
  have hx : 2 ≤ x := by unfold x level; linarith [log_nonneg hl,log_nonneg hH]
  have hx' : 1 ≤ x := by linarith
  obtain ⟨hb,he⟩ := cutoff_spec hl hH hc hc'
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have heq : (1-c)*b^2 = x := by
    unfold b x level
    rw [he,mul_div_cancel₀ _ (by linarith : 1-c ≠ 0)]
  have hb2 : 2 ≤ b^2 := by nlinarith [mul_nonneg hc (sq_nonneg b)]
  have hv' : 0 < v := by linarith
  have hδ' : 0 ≤ δ := by unfold δ shift; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hA' : A ≤ 2 := by unfold A; linarith [(div_le_one hb').mpr hδ]
  have hB' : 0 < B := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨D,hdc,hval,hcov⟩ := pair_grid_local hw hk hu hp₀ hpq
  have localBound (z : Duo) (hz : z ∈ D) :
      ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (law Q n) ∧
        (∫ X, Y X ∂law Q n) ≤ b^2*C*exp (-x/2) ∧
        ∀ᵐ X ∂law Q n, ∀ e, fits z e → pairExcess Q ((b+2*δ)^2) e X ≤ Y X := by
    obtain ⟨h1,h2,h3⟩ := hval z hz
    obtain ⟨hm,Y,hy,iy,ey,gy⟩ := hcell hd hn hf ha hβ hw hk hs hx' hb' hv z.1 h1
    obtain ⟨hm',Z,hz',iz,ez,gz⟩ := hcell hd hn hf ha hβ hw hk hs hx' hb' hv z.2 h2
    have hj : Disjoint z.1.bin z.2.bin :=
      Set.disjoint_left.mpr fun _ h h' => (not_lt.mpr (h3.trans h'.1)) h.2
    have ht1 : √(b^2)/√(mean Q n z.1.bin) ≤ c := by
      rw [sqrt_sq hb'.le]
      exact (div_le_div_of_nonneg_left hb'.le (sqrt_pos.mpr hv') (sqrt_le_sqrt hm)).trans ht
    have ht2 : √(b^2)/√(mean Q n z.2.bin) ≤ c := by
      rw [sqrt_sq hb'.le]
      exact (div_le_div_of_nonneg_left hb'.le (sqrt_pos.mpr hv') (sqrt_le_sqrt hm')).trans ht
    obtain ⟨P,hp,ip,ep,gp⟩ := pair_envelope measurableSet_Ico measurableSet_Ico hj
      (hv'.trans_le hm) (hv'.trans_le hm') hc hc'.le hb2 ht1 ht2
    have hpos (X) := add_nonneg (add_nonneg (mul_nonneg hA (hp X)) (hy X)) (hz' X)
    have i1 : Integrable (fun X => A*P X + Y X) (law Q n) := (ip.const_mul A).add iy
    refine ⟨fun X => A*P X + Y X + Z X,hpos,i1.add iz,?_,?_⟩
    · rw [integral_add i1 iz, integral_add (ip.const_mul A) iy, integral_const_mul]
      rw [neg_mul,heq] at ep
      refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ep hA) ey) ez).trans ?_
      refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hA'
        (by positivity : 0 ≤ 16*exp 4*b^2*exp (-x/2))) le_rfl) le_rfl).trans ?_
      unfold C
      nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ b^2 by linarith)
        (show 0 ≤ B*(4*β/α+1)*exp (-x/2) by positivity)]
    filter_upwards [gy,gz] with X hY hZ e he'
    have hy' := hY _ _ he'.1
    have hz'' := hZ _ _ he'.2
    have hp' := mul_le_mul_of_nonneg_left (gp X) hA
    refine max_le ?_ (hpos X)
    unfold pairScore
    unfold A at hp' ⊢
    change _ ≤ (1+δ/b)*score Q z.1.bin X ^ 2 + δ*(b+δ) + Y X at hy'
    change _ ≤ (1+δ/b)*score Q z.2.bin X ^ 2 + δ*(b+δ) + Z X at hz''
    unfold Cell.bin at hy' hz''
    unfold Q at hy' hz'' ⊢
    linarith only [hy',hz'',hp',price hb' hδ']
  choose! Y hp hi he' hall using localBound
  let R := fun X => ∑ z ∈ D, Y z X
  have hp' (X) : 0 ≤ R X := Finset.sum_nonneg fun z hz => hp z hz X
  have hi' : Integrable R (law Q n) := integrable_finsetSum _ hi
  have hl' : 0 < L := by linarith
  have hh : 0 < H := by linarith
  have hm : (∫ X, R X ∂law Q n) ≤ C*d/L := by
    unfold R
    rw [integral_finsetSum _ hi]
    refine (Finset.sum_le_sum he').trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc]
    have hdc' := (mul_le_mul_of_nonneg_right hdc (sq_nonneg b)).trans hcard
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdc' hC)
      (exp_pos _).le).trans_eq ?_
    rw [show -x/2 = -(L/2+log H+log L) by unfold x level; ring,
      exp_neg,exp_add,exp_add,exp_log hh,exp_log hl']
    field_simp
  refine ⟨R,hp',hi',hm,?_,?_⟩
  · intro ε hε
    apply le_of_mul_le_mul_left _ (show 0 < ε*d by positivity)
    have hpos : 0 ≤ᵐ[law Q n] R := Eventually.of_forall hp'
    refine (mul_meas_ge_le_integral_of_nonneg hpos hi' _).trans (hm.trans ?_)
    apply le_of_eq
    field_simp
  have ha' := D.finite_toSet.eventually_all.mpr hall
  filter_upwards [ha'] with X hX S hs' hdis
  exact pack_pairs hw hval hcov (fun z => Y z X) (fun z hz => hp z hz X)
    (fun e => pairExcess Q ((b+2*δ)^2) e X) hX S hs' hdis

/-- One squared threshold per touching pair, simultaneously over all
collections with disjoint supports, with a common integrable remainder. -/
theorem touching_pairs :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n K N : ℕ} {α β w u L H d c : ℝ},
    Dens f g → 2 ≤ n → Slopes f α β → 0 < α → 0 < β → 0 < w → w ≤ 1 →
    4 ≤ K → u < 2^N*w → 3*β*u ≤ 1/2 → 2 ≤ L → 1 ≤ H → 0 < d → 0 ≤ c → c < 1 →
    let v := n*α*w/2
    let b := cutoff L H c
    let δ := shift v (2*β/(K*α)) (level L H)
    let C := 32*exp 4+2*B*(4*β/α+1)
    (8*(N:ℝ)^2*K^3/w)*b^2 ≤ d*exp (L/2)*H →
    1 ≤ v → b / √v ≤ c → δ ≤ b →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) n) ∧
      (∫ X, R X ∂law (densLaw f) n) ≤ C*d/L ∧
      (∀ ε : ℝ, 0 < ε → (law (densLaw f) n).real {X | ε*d ≤ R X} ≤ C/(ε*L)) ∧
      ∀ᵐ X ∂law (densLaw f) n, ∀ S : Finset Cuts,
        (∀ e ∈ S, short w u e) → separated S →
        ∑ e ∈ S, pairExcess (densLaw f) ((b+2*δ)^2) e X ≤ R X := by
  obtain ⟨B,hB,h⟩ := touching_pairs_local
  refine ⟨B,hB,?_⟩
  intro f g n K N α β w u L H d c hd hn hf ha hβ hw hw1 hk hu hs hL hH hd' hc hc'
    v b δ C hcard hv ht hδ
  have hcard' := (mul_le_mul_of_nonneg_right (pair_card_unit hw hw1 N K) (sq_nonneg b)).trans hcard
  obtain ⟨R,hr,hi,he,hp,hall⟩ := h hd hn hf ha hβ hw hw1 hk hu hs hL hH hd' hc hc'
    (le_refl 0) zero_le_one le_rfl hcard' hv ht hδ
  refine ⟨R,hr,hi,he,hp,?_⟩
  filter_upwards [hall] with X hX S hs' hdis
  refine hX S (fun e he => ⟨hs' e he,?_⟩) hdis
  obtain ⟨hl,hr,h₁,_,h₂,_⟩ := hs' e he
  constructor <;> linarith

/-- Unequal weights cost half their absolute difference above the average. -/
theorem weighted_pairs {n : ℕ} {Q : Measure ℝ} {X : Fin n → ℝ} {S : Finset Cuts}
    {T R M : ℝ} (h : ∑ e ∈ S, pairExcess Q T e X ≤ R)
    (a b : Cuts → ℝ) (hM : 0 ≤ M)
    (ha : ∀ e ∈ S, 0 ≤ a e ∧ a e ≤ M) (hb : ∀ e ∈ S, 0 ≤ b e ∧ b e ≤ M) :
    ∑ e ∈ S, (a e * score Q (Ico e.1 e.2.1) X ^ 2 +
      b e * score Q (Ico e.2.1 e.2.2) X ^ 2) ≤
      (∑ e ∈ S, (a e + b e + |a e-b e|)/2) * T + M*R := by
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h hM))
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have heq : (a e+b e+|a e-b e|)/2 = max (a e) (b e) := by
    rcases le_total (a e) (b e) with h'|h'
    · rw [max_eq_right h',abs_of_nonpos (sub_nonpos.mpr h')]; ring
    rw [max_eq_left h',abs_of_nonneg (sub_nonneg.mpr h')]; ring
  rw [heq]
  refine (add_le_add (mul_le_mul_of_nonneg_right (le_max_left (a e) (b e)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right (a e) (b e)) (sq_nonneg _))).trans ?_
  rw [← mul_add,← sub_le_iff_le_add',← mul_sub]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ 0)
    ((ha e he).1.trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_right (max_le (ha e he).2 (hb e he).2) (le_max_right _ _))

end OracleCount.Penalised.Extreme
