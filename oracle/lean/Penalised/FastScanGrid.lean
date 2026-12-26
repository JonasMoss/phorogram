module
public import Penalised.FastScanPair
import Mathlib.Tactic

/-! Rounding a simultaneous exceedance inwards on a single fine grid. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanGrid
open MeasureTheory ProbabilityTheory Set Real TauCeti.Probability
open OracleCount.Penalised.Local ScanReflection ScanCovariance
open scoped NNReal

variable {a b c d H h u p q δ : ℝ}

def bad (a h u : ℝ) : Set Path :=
  {W | ∃ x ∈ Icc a (a+h), ∃ y ∈ Icc a (a+h), 1/u < W y - W x}

theorem bad_prob (ha : 0 ≤ a) (hh : 0 < h) (hu : 0 < u)
    (hs : 4*u^2*√h ≤ 1) :
    wiener.real (bad a h u) ≤ 4 * exp (-(2*u^2)) := by
  let A : ℝ≥0 := ⟨a,ha⟩
  let t : ℝ≥0 := ⟨h,hh.le⟩
  let B := fun x : ℝ≥0 => fun W : Path => W (a+x) - W a
  have hb : IsPreBrownianReal B wiener := wiener_brownian.toIsPreBrownianReal.shift A
  have hm (x) : StronglyMeasurable (B x) :=
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).stronglyMeasurable
  have hc (W : Path) : Continuous (B · W) := by unfold B; fun_prop
  obtain ⟨hi,hp⟩ := strip_moment (hb.isFilteredPreBrownianReal_natural hm)
    hc (fun W => by simp [B]) (T := t) hh u
  have hle : bad a h u ⊆ {W | exp (4*u^2) ≤ exp (strip B t u W)} := by
    rintro W ⟨x,hx,y,hy,hw⟩
    let X : ℝ≥0 := ⟨x-a,sub_nonneg.mpr hx.1⟩
    let Y : ℝ≥0 := ⟨y-a,sub_nonneg.mpr hy.1⟩
    have hX : X ≤ t := (show x-a ≤ h by linarith [hx.2])
    have hY : Y ≤ t := (show y-a ≤ h by linarith [hy.2])
    have he := strip_controls hc hX hY W
    change W (a+(y-a)) - W a - (W (a+(x-a)) - W a) ≤ _ at he
    rw [add_sub_cancel,add_sub_cancel,sub_sub_sub_cancel_right] at he
    apply exp_le_exp.mpr
    unfold strip
    rw [← mul_div_assoc, le_div_iff₀ (show 0 < √(t:ℝ) from sqrt_pos.mpr hh)]
    exact hs.trans (by linarith [(div_lt_iff₀ hu).mp (hw.trans_le he)])
  refine (measureReal_mono hle).trans ?_
  apply le_of_mul_le_mul_left _ (exp_pos (4*u^2))
  refine (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le) hi _).trans (hp.trans_eq ?_)
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

abbrev Index (H h : ℝ) := Fin (⌊H/h⌋₊ + 1)

def lo (H h : ℝ) (i : Index H h) := i.val*h

def failure (H h u : ℝ) := ⋃ i : Index H h, bad (lo H h i) h u

theorem failure_bound (hh : 0 < h) (hu : 0 < u) (hs : 4*u^2*√h ≤ 1) (H : ℝ) :
    wiener.real (failure H h u) ≤ (Fintype.card (Index H h) : ℝ)*(4 * exp (-(2*u^2))) := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    bad_prob (show 0 ≤ lo H h i by unfold lo; positivity) hh hu hs)).trans_eq ?_
  simp

private theorem cell (hh : 0 < h) (ha : a ∈ Icc (0:ℝ) H) :
    ∃ i : Index H h, a ∈ Icc (lo H h i) (lo H h i+h) := by
  refine ⟨⟨⌊a/h⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right ha.2 hh.le))⟩,?_,?_⟩
  · exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ha.1 hh.le))
  unfold lo
  dsimp
  linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (a/h))]

theorem rounded (hh : 0 < h) (hs : h ≤ 1/4) (hu : 0 < u) (hp : p^2 = 1)
    {W : Path} (hw : W ∉ failure H h u) (ha : 0 ≤ a) (hb : b ≤ H)
    (hl : 1 ≤ b-a) (he : u*√(b-a) < p*(W b-W a)) :
    ∃ i j : Index H h, let x := lo H h i + h
                       let y := lo H h j
                       a ≤ x ∧ x ≤ a+h ∧ y ≤ b ∧ b ≤ y+h ∧
                       1/2 ≤ y-x ∧ u-4/u ≤ p*Z x y W := by
  obtain ⟨i,hai⟩ := cell hh (show a ∈ Icc 0 H from ⟨ha,by linarith⟩)
  obtain ⟨j,hbj⟩ := cell hh (show b ∈ Icc 0 H from ⟨by linarith,hb⟩)
  let x := lo H h i+h
  let y := lo H h j
  have hx : x ∈ Icc (lo H h i) (lo H h i+h) := ⟨by unfold x; linarith,le_rfl⟩
  have hy : y ∈ Icc (lo H h j) (lo H h j+h) := ⟨le_rfl,by unfold y; linarith⟩
  have hxa : a ≤ x := hai.2
  have hxb : x ≤ a+h := add_le_add_left hai.1 _
  have hya : y ≤ b := hbj.1
  have hyb : b ≤ y+h := hbj.2
  have hxy : 1/2 ≤ y-x := by linarith
  refine ⟨i,j,hxa,hxb,hya,hyb,hxy,?_⟩
  have aux (k : Index H h) {s t : ℝ} (hs' : s ∈ Icc (lo H h k) (lo H h k+h))
      (ht' : t ∈ Icc (lo H h k) (lo H h k+h)) : p*(W s-W t) ≤ 1/u := by
    have e := sq_eq_one_iff.mp hp
    rcases e with rfl|rfl
    · rw [one_mul]
      exact le_of_not_gt fun hg => hw (mem_iUnion.mpr ⟨k,t,ht',s,hs',hg⟩)
    rw [neg_one_mul,neg_sub]
    exact le_of_not_gt fun hg => hw (mem_iUnion.mpr ⟨k,s,hs',t,ht',hg⟩)
  have hr : 1/2 ≤ √(y-x) := by
    exact (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  change u-4/u ≤ p*((√(y-x))⁻¹ * (W y - W x))
  rw [inv_mul_eq_div,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < √(y-x))]
  have hdiff := sqrt_le_sqrt (show y-x ≤ b-a by linarith)
  have hl' := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4/u)
  linarith [aux i hx hai,aux j hbj hy,mul_le_mul_of_nonneg_left hdiff hu.le,
    show 4/u = 4*(1/u) by ring]


/-- Both signs are allowed. For opposite signs the separation condition
is automatic. In the same-sign case g is a distance in endpoint space. -/
def collision (H u p q g : ℝ) : Set Path :=
  {W | ∃ a b c d : ℝ, 0 ≤ a ∧ b ≤ H ∧ 1 ≤ b-a ∧ 0 ≤ c ∧ d ≤ H ∧ 1 ≤ d-c ∧
    (p*q ≤ 0 ∨ g ≤ |c-a| + |d-b|) ∧
    u*√(b-a) < p*(W b-W a) ∧ u*√(d-c) < q*(W d-W c)}

private abbrev Quad (H h : ℝ) := (Index H h × Index H h) × (Index H h × Index H h)

theorem collision_bound (hh : 0 < h) (hs : h ≤ 1/4) (hu : 0 < u)
    (ht : 4*u^2*√h ≤ 1) (hp : p^2 = 1) (hq : q^2 = 1) (hδ : δ ≤ 1) (H : ℝ) :
    let N := (Fintype.card (Index H h) : ℝ)
    wiener.real (collision H u p q (4*H*δ + 4*h)) ≤
      N*(4 * exp (-(2*u^2))) + N^4 * exp (-(u^2)/2+4-δ*u^2/4) := by
  intro N
  let left := fun i => lo H h i + h
  let right := lo H h
  let valid := fun i j => 0 ≤ left i ∧ right j ≤ H ∧ left i < right j
  let E := fun k : Quad H h => {W : Path | valid k.1.1 k.1.2 ∧ valid k.2.1 k.2.2 ∧
    (p*q ≤ 0 ∨ 4*H*δ ≤ |left k.2.1 - left k.1.1| + |right k.2.2 - right k.1.2|) ∧
    u-4/u ≤ p * Z (left k.1.1) (right k.1.2) W ∧
    u-4/u ≤ q * Z (left k.2.1) (right k.2.2) W}
  have bound (k : Quad H h) : wiener.real (E k) ≤ exp (-(u^2)/2+4-δ*u^2/4) := by
    rcases (E k).eq_empty_or_nonempty with he | ⟨W,hx,hy,he,_⟩
    · rw [he,measureReal_empty]
      exact (exp_pos _).le
    exact (measureReal_mono (fun W (hw : W ∈ E k) => hw.2.2.2)).trans
      (separated_pair hx.1 hy.1 hx.2.2 hy.2.2 hp hq hu
        ((sub_le_self _ hx.1).trans hx.2.1) ((sub_le_self _ hy.1).trans hy.2.1) hδ he)
  have cover : collision H u p q (4*H*δ+4*h) ⊆ failure H h u ∪ ⋃ k, E k := by
    rintro W ⟨a,b,c,d,ha,hb,hab,hc,hd,hcd,hsep,h₁,h₂⟩
    by_cases hw : W ∈ failure H h u
    · exact Or.inl hw
    obtain ⟨i,j,hx,hx',hy,hy',hl,hp'⟩ := rounded hh hs hu hp hw ha hb hab h₁
    obtain ⟨k,l,hz,hz',ht₁,ht₂,hl',hq'⟩ := rounded hh hs hu hq hw hc hd hcd h₂
    refine Or.inr (mem_iUnion.mpr ⟨((i,j),(k,l)),⟨ha.trans hx,hy.trans hb,
      sub_pos.mp (lt_of_lt_of_le (by norm_num) hl)⟩,⟨hc.trans hz,ht₁.trans hd,
      sub_pos.mp (lt_of_lt_of_le (by norm_num) hl')⟩,?_,hp',hq'⟩)
    rcases hsep with h|h
    · exact Or.inl h
    right
    change 4*H*δ ≤ |(lo H _ k + _) - (lo H _ i + _)| + |lo H _ l - lo H _ j|
    have e₁ := le_abs_self (left k-left i)
    have e₂ := neg_le_abs (left k-left i)
    have e₃ := le_abs_self (right l-right j)
    have e₄ := neg_le_abs (right l-right j)
    dsimp [left,right] at e₁ e₂ e₃ e₄
    rcases le_total a c with h₁|h₁ <;> rcases le_total b d with h₂|h₂ <;>
      first | rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at h | rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at h
    all_goals
      first | rw [abs_of_nonneg (sub_nonneg.mpr h₂)] at h | rw [abs_of_nonpos (sub_nonpos.mpr h₂)] at h
      linarith
  refine (measureReal_mono cover).trans ((measureReal_union_le _ _).trans
    (add_le_add (failure_bound hh hu ht H) ((measureReal_iUnion_fintype_le E).trans ?_)))
  refine (Finset.sum_le_sum (fun i _ => bound i)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Quad,Fintype.card_prod,Nat.cast_mul,N]
  ring

end OracleCount.Penalised.Extreme.Fast.ScanGrid
