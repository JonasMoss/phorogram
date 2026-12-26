module
public import Penalised.FastShort
import Mathlib.Tactic

/-! Uniform noise bounds for long bins with arbitrary real endpoints. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme
open MeasureTheory Set Real Filter
open scoped Classical

private theorem radius_sq {m x : ℝ} (hm : 0 ≤ m) (hx : 1 ≤ x) :
    radius m x ^ 2 ≤ 16*(m+1+x)*x := by
  have h : (√(m+1)*√(2*x))^2 = (m+1)*(2*x) := by
    rw [mul_pow,sq_sqrt (by linarith),sq_sqrt (by linarith)]
  unfold radius
  nlinarith only [h,sq_nonneg (√(m+1)*√(2*x)-2*x/3),sq_nonneg x]

private theorem half_window :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n : ℕ} {p q x : ℝ},
    Dens f g → 2 ≤ n → 0 ≤ p → p ≤ q → q ≤ 1 →
    prim f q - prim f p ≤ 1/2 → 1 ≤ x →
    let m := n*(prim f q - prim f p)
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) n) ∧
      (∫ X, R X ∂law (densLaw f) n) ≤ B*(m+1)*exp (-x/2) ∧
      ∀ᵐ X ∂law (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        (n * massErr f X l r)^2 ≤ 16*(m+1+x)*x + R X := by
  obtain ⟨C,hC,h⟩ := local_modulus
  obtain ⟨M,hM,h'⟩ := rare_window
  refine ⟨M+C,by linarith,?_⟩
  intro f g n p q x hd hn hp hpq hq hm hx m
  have := hd.prob
  obtain ⟨E,he,hp',ha⟩ := h f g hd n hn p q hp hpq hq hm x hx
  obtain ⟨R,hr,hi,hu,hb⟩ := h' f g hd n hn p q hp hpq hq hm E he C x hp'
  refine ⟨R,hr,hi,hu,?_⟩
  have hm' : 0 ≤ m := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (hd.mono hpq))
  have hx' : 0 < x := by linarith
  filter_upwards [ha,hb] with X hX hY l r hl hlr hrq
  by_cases hbad : X ∈ E
  · exact (hY hbad l r hl hlr hrq).trans (le_add_of_nonneg_left (by positivity))
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hX hbad l r hl hlr hrq) 2).trans
    ((radius_sq hm' hx).trans (le_add_of_nonneg_right (hr X)))

/-- Split at half the window's own probability mass. The window can
include the entire support and its mass can also be zero. -/
theorem full_window :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n : ℕ} {p q x : ℝ},
    Dens f g → 2 ≤ n → 0 ≤ p → p ≤ q → q ≤ 1 → 1 ≤ x →
    let m := n*(prim f q - prim f p)
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) n) ∧
      (∫ X, R X ∂law (densLaw f) n) ≤ B*(m+1)*exp (-x/2) ∧
      ∀ᵐ X ∂law (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        (n * massErr f X l r)^2 ≤ 64*(m+1+x)*x + R X := by
  obtain ⟨B,hB,h⟩ := half_window
  refine ⟨4*B,by linarith,?_⟩
  intro f g n p q x hd hn hp hpq hq hx m
  have := hd.prob
  have hf := hd.mono hpq
  have h0 : 0 ≤ prim f p := prim_zero.symm.trans_le (hd.mono hp)
  have h1 : prim f q ≤ 1 := (hd.mono hq).trans_eq hd.prim_one
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hpq (prim_cont hd.cont).continuousOn
    (show (prim f p+prim f q)/2 ∈ Icc (prim f p) (prim f q) from ⟨by linarith,by linarith⟩)
  obtain ⟨Y,hy,iy,ey,ay⟩ := h hd hn hp ht.1 (ht.2.trans hq) (by linarith) hx
  obtain ⟨Z,hz,iz,ez,az⟩ := h hd hn (hp.trans ht.1) ht.2 hq (by linarith) hx
  have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hf)
  have hL : n*(prim f t-prim f p) ≤ m :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
  have hR : n*(prim f q-prim f t) ≤ m :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
  have hx' : 0 < x := by linarith
  have hB' : 0 < B := by linarith
  refine ⟨fun X => 2*(Y X+Z X),fun X => mul_nonneg (by norm_num) (add_nonneg (hy X) (hz X)),
    (iy.add iz).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_add iy iz]
    have aux (y : ℝ) (hy : y ≤ m) : B*(y+1)*exp (-x/2) ≤ B*(m+1)*exp (-x/2) := by gcongr
    linarith only [ey.trans (aux _ hL),ez.trans (aux _ hR)]
  filter_upwards [ay,az] with X hY hZ l r hl hlr hr
  have hpos : 0 ≤ (m+1+x)*x := by positivity
  have yl := mul_le_mul_of_nonneg_right hL hx'.le
  have zr := mul_le_mul_of_nonneg_right hR hx'.le
  rcases le_total r t with hrt|htr
  · linarith only [hY l r hl hlr hrt,yl,hpos,hy X,hz X]
  rcases le_total t l with htl|hlt
  · linarith only [hZ l r htl hlr hr,zr,hpos,hy X,hz X]
  have hs : n * massErr f X l r = n * massErr f X l t + n * massErr f X t r := by
    unfold massErr
    rw [sampleMass_eq X hlr,sampleMass_eq X hlt,sampleMass_eq X htr]
    ring
  rw [hs]
  linarith only [hY l t hl hlt le_rfl,hZ t r le_rfl htr hr,yl,zr,
    sq_nonneg (n * massErr f X l t - n * massErr f X t r)]

def longPrice (α β x : ℝ) := 64*(4*β/α+2)*x

/-- One charge per selected bin controls every prefix, using the
expected count of the whole bin as denominator. -/
def PrefixBudget {n : ℕ} (Q : Measure ℝ) (X : Fin n → ℝ) (w T R : ℝ) :=
  ∀ S : Finset (ℝ × ℝ),
    (∀ e ∈ S, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ w ≤ e.2-e.1) →
    (↑S : Set (ℝ × ℝ)).PairwiseDisjoint (fun e => Ico e.1 e.2) →
    ∃ Y : ℝ × ℝ → ℝ, (∀ e ∈ S, 0 ≤ Y e) ∧ (∑ e ∈ S, Y e) ≤ R ∧
      ∀ e ∈ S, ∀ t ∈ Icc e.1 e.2, (centered Q X e.1 t)^2 ≤
        (T + Y e)*mean Q n (Ico e.1 e.2)

set_option maxHeartbeats 700000 in
/-- One charge per dyadic cell. No upper bound on the bin length
other than containment in [0,1]. -/
theorem prefix_bins :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n : ℕ} {α β w x : ℝ},
    Dens f g → 2 ≤ n → Slopes f α β → 0 < α → 0 < β → 0 < w →
    1 ≤ x → x ≤ n*α*w/2 →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) n) ∧
      (∫ X, R X ∂law (densLaw f) n) ≤ 192/w * (B*(4*β/α+1)*exp (-x/2)) ∧
      ∀ᵐ X ∂law (densLaw f) n, PrefixBudget (densLaw f) X w (longPrice α β x) (R X) := by
  obtain ⟨B,hB,h⟩ := full_window
  refine ⟨B,hB,?_⟩
  intro f g n α β w x hd hn hf ha hb hw hx hv
  have := hd.prob
  let Q := densLaw f
  have hx' : 0 < x := by linarith
  have hB' : 0 < B := by linarith
  have ht : 0 ≤ longPrice α β x := by unfold longPrice; positivity
  obtain ⟨D,hcard,hval,hcov⟩ := dyadic_grid (K := 4) hw (le_refl 1) le_rfl
  have localBound (z : Cell) (hz : z ∈ D) :
      ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (law Q n) ∧
        (∫ X, Y X ∂law Q n) ≤ B*(4*β/α+1)*exp (-x/2) ∧
        ∀ᵐ X ∂law Q n, ∀ l r, z.covers l r →
          ∀ t ∈ Icc l r, (centered Q X l t)^2 ≤
            (longPrice α β x + Y X)*mean Q n (Ico l r) := by
    obtain ⟨hp,hpa,hbq,hq,hlen,_,hr,_⟩ := hval z hz
    have hab : z.a ≤ z.b := by linarith
    have hpq := hpa.trans (hab.trans hbq)
    let m := mean Q n (Ico z.a z.b)
    let W := n*(prim f z.q-prim f z.p)
    have hm : n*(α*(z.b-z.a)) ≤ m := by
      unfold m Q
      rw [mass_eq hd hn (hp.trans hpa) hab (hbq.trans hq)]
      exact mul_le_mul_of_nonneg_left (hf _ _ (hp.trans hpa) hab (hbq.trans hq)).1
        (Nat.cast_nonneg n)
    have hxm : x ≤ m := by
      refine hv.trans (le_trans ?_ hm)
      rw [show n*α*w/2 = n*(α*(w/2)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ha.le)
        (Nat.cast_nonneg n)
    have hm' := hx'.trans_le hxm
    have hW : W ≤ 4*β/α*m := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*β/α))
      rw [← mul_assoc,mul_comm (4*β/α),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      refine (hf _ _ hp hpq hq).2.trans ?_
      field_simp
      linarith
    obtain ⟨R,hp',hi,he,hall⟩ := h hd hn hp hpq hq hx
    refine ⟨fun X => R X/m,fun X => div_nonneg (hp' X) hm'.le,hi.div_const m,?_,?_⟩
    · rw [integral_div,div_le_iff₀ hm']
      have h1 : W+1 ≤ (4*β/α+1)*m := by linarith
      refine he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hB'.le)
        (exp_pos _).le).trans_eq ?_)
      ring
    filter_upwards [hall] with X hX l r hc
    obtain ⟨hl,hla,hbr,hrq⟩ := hc
    have hlr := hla.trans (hab.trans hbr)
    have hle : m ≤ mean Q n (Ico l r) :=
      mul_le_mul_of_nonneg_left (measureReal_mono (Ico_subset_Ico hla hbr)) (Nat.cast_nonneg n)
    intro t ht'
    have hsq : (centered Q X l t)^2 ≤ 64*(W+1+x)*x + R X := by
      unfold Q
      rw [centered_eq hd (by omega) X (hp.trans hl) ht'.1 (ht'.2.trans (hrq.trans hq))]
      exact hX l t hl ht'.1 (ht'.2.trans hrq)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (add_nonneg ht (div_nonneg (hp' X) hm'.le)))
    rw [add_mul,div_mul_cancel₀ _ hm'.ne']
    refine hsq.trans ?_
    unfold longPrice
    linarith only [mul_le_mul_of_nonneg_right
      (show W+1+x ≤ (4*β/α+2)*m by linarith) hx'.le]
  choose! Y hp hi he hall using localBound
  refine ⟨fun X => ∑ z ∈ D, Y z X,fun X => Finset.sum_nonneg fun z hz => hp z hz X,
    integrable_finsetSum _ hi,?_,?_⟩
  · rw [integral_finsetSum _ hi]
    refine (Finset.sum_le_sum he).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    norm_num at hcard
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have ha' := D.finite_toSet.eventually_all.mpr hall
  filter_upwards [ha'] with X hX S hs hdis
  have covers (l r : ℝ) (he : (l,r) ∈ S) : ∃ z ∈ D, z.covers l r := by
    obtain ⟨a,b,c⟩ := hs (l,r) he
    exact hcov l r a b c (by change 0 ≤ l at a; change r ≤ 1 at b; linarith)
  let : Nonempty Cell := ⟨⟨0,0,0,0⟩⟩
  choose! J hj hJ using covers
  let F := fun l r => Y (J l r) X
  refine ⟨fun e => F e.1 e.2, fun e he => hp _ (hj _ _ he) _,?_,
    fun e he => hX _ (hj _ _ he) _ _ (hJ _ _ he)⟩
  have hinj : InjOn (fun e : ℝ × ℝ => J e.1 e.2) ↑S := by
    have inside (e : ℝ × ℝ) (he : e ∈ S) : (J e.1 e.2).a ∈ Ico e.1 e.2 := by
      have hlen := (hval _ (hj e.1 e.2 he)).2.2.2.2.1
      exact ⟨(hJ _ _ he).2.1,lt_of_lt_of_le (by linarith) (hJ _ _ he).2.2.1⟩
    intro e he f hf heq
    by_contra hne
    have h' := inside e he
    change J e.1 e.2 = J f.1 f.2 at heq
    rw [heq] at h'
    exact Set.disjoint_left.mp (hdis he hf hne) h' (inside f hf)
  have hsub : S.image (fun e => J e.1 e.2) ⊆ D :=
    Finset.image_subset_iff.mpr fun e he => hj _ _ he
  simpa only [Finset.sum_image hinj] using
    (Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => Y z X) hsub (fun z hz _ => hp z hz X))

set_option maxHeartbeats 700000 in
/-- One charge per dyadic cell. No upper bound on the bin length
other than containment in [0,1]. -/
theorem long_bins :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n : ℕ} {α β w x : ℝ},
    Dens f g → 2 ≤ n → Slopes f α β → 0 < α → 0 < β → 0 < w →
    1 ≤ x → x ≤ n*α*w/2 →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) n) ∧
      (∫ X, R X ∂law (densLaw f) n) ≤ 192/w * (B*(4*β/α+1)*exp (-x/2)) ∧
      ∀ᵐ X ∂law (densLaw f) n, ∀ S : Finset (ℝ × ℝ),
        (∀ e ∈ S, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ w ≤ e.2-e.1) →
        (↑S : Set (ℝ × ℝ)).PairwiseDisjoint (fun e => Ico e.1 e.2) →
        ∑ e ∈ S, excess (densLaw f) (√(longPrice α β x)) (Ico e.1 e.2) X ≤ R X := by
  obtain ⟨B,hB,h⟩ := prefix_bins
  refine ⟨B,hB,?_⟩
  intro f g n α β w x hd hn hf ha hb hw hx hv
  obtain ⟨R,hp,hi,he,hall⟩ := h hd hn hf ha hb hw hx hv
  refine ⟨R,hp,hi,he,?_⟩
  filter_upwards [hall] with X hX S hs hdis
  obtain ⟨Y,hy,hY,hbound⟩ := hX S hs hdis
  refine le_trans (Finset.sum_le_sum ?_) hY
  intro e he
  obtain ⟨hl,hr,hw'⟩ := hs e he
  have hlr := sub_pos.mp (hw.trans_le hw')
  have hm : 0 < mean (densLaw f) n (Ico e.1 e.2) := by
    rw [mass_eq hd hn hl hlr.le hr]
    exact mul_pos (by exact_mod_cast (by omega : 0 < n))
      ((mul_pos ha (sub_pos.mpr hlr)).trans_le (hf _ _ hl hlr.le hr).1)
  have hx' : 0 < x := by linarith
  apply max_le _ (hy _ he)
  rw [sq_sqrt (by unfold longPrice; positivity : 0 ≤ longPrice α β x),sub_le_iff_le_add',
    score,div_pow,sq_sqrt hm.le,div_le_iff₀ hm]
  exact hbound e he _ (right_mem_Icc.mpr hlr.le)

/-- At the draft's width 1/(d L^6), the expected remainder is O(d/L).
The bound holds simultaneously for arbitrary bounded nonnegative weights. -/
theorem calibrated_long :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n : ℕ} {α β d L : ℝ},
    Dens f g → 2 ≤ n → Slopes f α β → 0 < α → 0 < β → 0 < d → 0 < L →
    let w := 1/(d*L^6)
    let x := 14*log L
    let C := 192*B*(4*β/α+1)
    1 ≤ x → x ≤ n*α*w/2 →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) n) ∧
      (∫ X, R X ∂law (densLaw f) n) ≤ C*d/L ∧
      (∀ ε : ℝ, 0 < ε → (law (densLaw f) n).real {X | ε*d ≤ R X} ≤ C/(ε*L)) ∧
      ∀ᵐ X ∂law (densLaw f) n, ∀ S : Finset (ℝ × ℝ),
        (∀ e ∈ S, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ w ≤ e.2-e.1) →
        (↑S : Set (ℝ × ℝ)).PairwiseDisjoint (fun e => Ico e.1 e.2) →
        ∀ (a : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M → (∀ e ∈ S, 0 ≤ a e ∧ a e ≤ M) →
        ∑ e ∈ S, a e * score (densLaw f) (Ico e.1 e.2) X ^ 2 ≤
          (∑ e ∈ S, a e) * longPrice α β x + M*R X := by
  obtain ⟨B,hB,h⟩ := long_bins
  refine ⟨B,hB,?_⟩
  intro f g n α β d L hd hn hf ha hb hd' hl w x C hx hv
  have := hd.prob
  have hw : 0 < w := by unfold w; positivity
  have hx' : 0 < x := by linarith
  obtain ⟨R,hp,hi,he,hall⟩ := h hd hn hf ha hb hw hx hv
  have hexp : exp (-x/2) = (L^7)⁻¹ := by
    rw [show -x/2 = -((7:ℕ)*log L) by unfold x; push_cast; ring,
      exp_neg,exp_natCast_mul,exp_log hl]
  have hm : (∫ X, R X ∂law (densLaw f) n) ≤ C*d/L := by
    refine he.trans_eq ?_
    rw [hexp]
    unfold w C
    field_simp
  refine ⟨R,hp,hi,hm,?_,?_⟩
  · intro ε hε
    apply le_of_mul_le_mul_left _ (show 0 < ε*d by positivity)
    have hp' : 0 ≤ᵐ[law (densLaw f) n] R := Eventually.of_forall hp
    refine (mul_meas_ge_le_integral_of_nonneg hp' hi _).trans (hm.trans ?_)
    apply le_of_eq
    field_simp
  filter_upwards [hall] with X hX S hs hdis a M hM hw'
  have hbound := weighted_short (hX S hs hdis) a hM hw'
  rwa [sq_sqrt (by unfold longPrice; positivity : 0 ≤ longPrice α β x)] at hbound

end OracleCount.Penalised.Extreme
