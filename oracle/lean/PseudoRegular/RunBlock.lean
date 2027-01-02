module

public import PseudoRegular.RunCell
public import PseudoRegular.Subdivision
public import AlmostSure.Cut
public import SharpRisk.GridStep
import Mathlib.Tactic

/-! A common refinement preserves every bounded subdivision count. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk AlmostSure

-- The telescoping argument from CountClt.EnvelopeCurve only needs AlmostSure.Cut.
theorem block_telescope {a b : ℝ} {P : Bins} (φ : ℝ → ℝ)
    (hP : PartOn a b P) (hab : a ≤ b) :
    ∑ e ∈ P, (φ e.2 - φ e.1) = φ b - φ a := by
  induction hk : P.card using Nat.strong_induction_on generalizing a P with
  | _ k ih =>
    rcases hab.eq_or_lt with rfl | h
    · rw [sub_self, Finset.sum_eq_zero]
      intro e he
      have := hP.proper e he
      linarith
    · obtain ⟨e, he, h1⟩ := hP.covers a ⟨le_rfl, h⟩
      have h2 := hP.proper e he
      have h3 : e.1 = a := le_antisymm h1.1 h2.1
      have h4 : P.filter (fun d => d.2 ≤ e.1) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun d hd h5 => ?_
        have := hP.proper d hd
        linarith
      have h5 : (P.filter fun d => e.2 ≤ d.1).card < k := by
        rw [← hk]
        refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨e, he, ?_⟩)
        linarith
      rw [hP.sum_three he, h4, Finset.sum_empty, ih _ h5 (hP.right_of he) h2.2.2 rfl, h3]
      ring

def runStride (K : ℕ) (p : ℝ → ℕ) (e : ℝ × ℝ) (q : ℕ) : ℕ :=
  (p e.2 - p e.1) * (K.factorial / q)

def runNode (K : ℕ) (p : ℝ → ℕ) (e : ℝ × ℝ) (q j : ℕ) :=
  p e.1 * K.factorial + j * runStride K p e q

theorem runNode_last {K q : ℕ} {p : ℝ → ℕ} {e : ℝ × ℝ} (hp : p e.1 ≤ p e.2)
    (hq : 0 < q) (hk : q ≤ K) :
    runNode K p e q q = p e.2 * K.factorial := by
  unfold runNode runStride
  rw [mul_left_comm q, Nat.mul_div_cancel' (Nat.dvd_factorial hq hk),← Nat.add_mul,
    Nat.add_sub_of_le hp]

theorem runNode_mono {K q : ℕ} {p : ℝ → ℕ} {e : ℝ × ℝ} (hp : p e.1 < p e.2)
    (hq : 0 < q) (hk : q ≤ K) : StrictMono (runNode K p e q) := by
  have hv := Nat.le_of_dvd (Nat.factorial_pos K) (Nat.dvd_factorial hq hk)
  have hw : 0 < runStride K p e q :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp) (Nat.div_pos hv hq)
  intro i j hij
  unfold runNode
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hw) _

theorem run_block_opt (c : ℕ → ℕ → ℝ) (t : ℝ) {l r : ℝ} {P : Bins} (hP : PartOn l r P)
    (hlr : l ≤ r) {k K : ℕ} {p : ℝ → ℕ} (hl : p l = 0) (hr : p r = k)
    (hp : ∀ e ∈ P, p e.1 < p e.2) {q : ℝ × ℝ → ℕ}
    (hq : ∀ e ∈ P, 0 < q e ∧ q e ≤ K) :
    opt (fun i j => runEdge c i j + t) (k*K.factorial) ≤
      (∑ e ∈ P, ∑ j ∈ Finset.range (q e),
        c (runNode K p e (q e) j) (runNode K p e (q e) (j+1))) + t * P.card := by
  let V (x : ℝ) := opt (fun i j => runEdge c i j + t) (p x*K.factorial)
  have hsum : ∑ e ∈ P, (V e.2 - V e.1) ≤ ∑ e ∈ P,
      (stretch c (p e.1*K.factorial) (runStride K p e (q e)) (q e) + t) := by
    refine Finset.sum_le_sum fun e he => ?_
    have h := Nat.mul_lt_mul_of_pos_right (hp e he) (Nat.factorial_pos K)
    have hstep : 0 < runStride K p e (q e) := by
      have hh := runNode_mono (hp e he) (hq e he).1 (hq e he).2 (Nat.zero_lt_one)
      simpa [runNode] using hh
    rw [sub_le_iff_le_add,add_comm _ (V _)]
    exact (opt_le _ h).trans (add_le_add le_rfl
      (add_le_add (runEdge_le c hstep (hq e he).1
        (runNode_last (hp e he).le (hq e he).1 (hq e he).2)) le_rfl))
  rw [block_telescope V hP hlr,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm _ t] at hsum
  simpa only [stretch,runNode,V,hl,hr,zero_mul,opt_zero,sub_zero] using hsum

/-- The refined nodes interpolate the coarse endpoints without accumulating error. -/
theorem runNode_error {K q k N J : ℕ} {p : ℝ → ℕ} {e : ℝ × ℝ} {h : ℝ}
    (hp : p e.1 ≤ p e.2) (hq : 0 < q) (hk : q ≤ K)
    (hl : e.1 - node N k J (p e.1) ∈ Icc (0:ℝ) h)
    (hr : e.2 - node N k J (p e.2) ∈ Icc (0:ℝ) h) {j : ℕ} (hj : j ≤ q) :
    e.1 + j*rateWidth e q - node N (k*K.factorial) J (runNode K p e q j) ∈ Icc (0:ℝ) h := by
  let y i := node N (k*K.factorial) J (runNode K p e q i)
  have base (i : ℕ) : node N (k*K.factorial) J (i*K.factorial) = node N k J i := by
    simp only [node,Nat.cast_mul,← mul_assoc]
    rw [mul_div_mul_right _ _ (show (K.factorial:ℝ) ≠ 0 by positivity)]
  have y0 : y 0 = node N k J (p e.1) := by simp [y,runNode,base]
  have yq : y q = node N k J (p e.2) := by unfold y; rw [runNode_last hp hq hk,base]
  have affine : (q:ℝ)*y j = ((q:ℝ)-j)*y 0 + j*y q := by
    simp only [y,node,runNode,Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
    ring
  rw [y0,yq] at affine
  let l := e.1 - node N k J (p e.1)
  let r := e.2 - node N k J (p e.2)
  have hq' : (0:ℝ) < q := by positivity
  have heq : e.1 + j*rateWidth e q - y j = (((q:ℝ)-j)*l + j*r)/q := by
    unfold rateWidth l r
    field_simp
    linarith
  rw [heq]
  have hw : 0 ≤ (q:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hj)
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hw hl.1)
    (mul_nonneg (Nat.cast_nonneg j) hr.1)) hq'.le,(div_le_iff₀ hq').mpr ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hl.2 hw)
    (mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg j))).trans_eq (by ring)

open GeneralPilot

/-- A charge per unit of original length, valid also when snapped knots lie
in different fine mesh cells from the original knots. -/
theorem move_bin_charge {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {a b l r u v h D ε ω : ℝ}
    (hf : Dens f g) (he : 0 < ε) (he' : ε ≤ 1/3) (hd : 0 < D) (hh : h ≤ ε*D)
    (ha : a ≤ u) (hb : r ≤ b) (hw : D ≤ r-l)
    (hl : l-u ∈ Icc (0:ℝ) h) (hr : r-v ∈ Icc (0:ℝ) h)
    (h1 : massErr f X u l ^ 2 ≤ ω) (h2 : massErr f X v r ^ 2 ≤ ω) :
    binLossOf f X u v ≤ (1+3*ε) * binLossOf f X l r +
      (2*h*en g a b + 8*ω/(ε*D^2)) * (r-l) := by
  have hp := hd.trans_le hw
  have hu := sub_nonneg.mp hl.1
  have hur := hu.trans (sub_nonneg.mp hp.le)
  have hw' : r-u ≤ 2*(r-l) := by nlinarith [hl.2]
  have hm : 0 ≤ h := hl.1.trans hl.2
  have hw0 : 0 ≤ ω := (sq_nonneg _).trans h1
  have hc := round_bin hf he he' hu (sub_nonneg.mp hr.1) hl.2 hr.2 hd hw hh (X := X)
  have h3 : h*(r-u)*en g u r ≤ 2*h*en g a b * (r-l) := by
    have hn := en_nonneg (g := g) hur
    calc
      _ ≤ h*(2*(r-l))*en g a b :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw' hm) (en_mono hf ha hur hb) hn (by positivity)
      _ = _ := by ring
  have h4 : 4/(ε*D) * (massErr f X u l ^ 2 + massErr f X v r ^ 2) ≤
      8*ω/(ε*D^2)*(r-l) := by
    calc
      _ ≤ 4/(ε*D) * (ω + ω) := by gcongr
      _ = 8*ω/(ε*D^2)*D := by field_simp; ring
      _ ≤ _ := by gcongr
  unfold en at *
  linarith only [hc,h3,h4]

/-- The true knots x can be unequal, for instance after pooling consecutive bins.
They are compared with exactly equal subdivisions on the refined grid. -/
theorem blockU_move {f g : ℝ → ℝ} {n N J k K : ℕ} (X : Fin n → ℝ) (t : ℝ)
    {a b h D ε ω : ℝ} {P : Bins} (hP : PartOn a b P) (hab : a ≤ b)
    (hf : Dens f g) (he : 0 < ε) (he' : ε ≤ 1/3) (hd : 0 < D) (hh : h ≤ ε*D)
    {p : ℝ → ℕ} (hl : p a = 0) (hr : p b = k) (hp : ∀ e ∈ P, p e.1 < p e.2)
    {q : ℝ × ℝ → ℕ} (hq : ∀ e ∈ P, 0 < q e ∧ q e ≤ K)
    (x : ℝ × ℝ → ℕ → ℝ)
    (hx : ∀ e ∈ P, x e 0 = e.1 ∧ x e (q e) = e.2)
    (hw : ∀ e ∈ P, ∀ i < q e, D ≤ x e (i+1) - x e i)
    (hs : ∀ e ∈ P, ∀ i ≤ q e,
      x e i - node N (k*K.factorial) J (runNode K p e (q e) i) ∈ Icc (0:ℝ) h)
    (ha : node N (k*K.factorial) J 0 = a)
    (ho : ∀ u v, a ≤ u → v ≤ b → v-u ∈ Icc (0:ℝ) h → massErr f X u v ^ 2 ≤ ω) :
    blockU t f X N (k*K.factorial) J ≤ (1+3*ε) *
      (n * ∑ e ∈ P, ∑ j ∈ Finset.range (q e), binLossOf f X (x e j) (x e (j+1))) +
      n * (2*h*en g a b + 8*ω/(ε*D^2)) * (b-a) + t * P.card := by
  let C := 2*h*en g a b + 8*ω/(ε*D^2)
  let y e i := node N (k*K.factorial) J (runNode K p e (q e) i)
  have hy (e) (i) : a ≤ y e i := by
    rw [← ha]
    unfold y node
    gcongr
    exact Nat.zero_le _
  have step (e) (hE : e ∈ P) :
      ∑ j ∈ Finset.range (q e), blockCost f X N (k*K.factorial) J
        (runNode K p e (q e) j) (runNode K p e (q e) (j+1)) ≤
      (1+3*ε)*(n * ∑ j ∈ Finset.range (q e), binLossOf f X (x e j) (x e (j+1))) +
      n*C*(e.2-e.1) := by
    have hx' (i) (hi : i ≤ q e) : x e i ≤ b := by
      have hmono : MonotoneOn (x e) (Iic (q e)) := by
        intro u hu v hv huv
        induction v, huv using Nat.le_induction with
        | base => exact le_rfl
        | succ v _ ih =>
          exact (ih ((Nat.le_succ v).trans hv)).trans
            (sub_nonneg.mp (hd.le.trans (hw e hE v hv)))
      exact (hmono hi (mem_Iic.mpr le_rfl) hi).trans ((hx e hE).2.trans_le (hP.proper _ hE).2.2)
    have hn (i) (hi : i ≤ q e) := ho _ _ (hy e i) (hx' i hi) (hs e hE i hi)
    have hsum : ∑ j ∈ Finset.range (q e), (x e (j+1) - x e j) = e.2-e.1 := by
      rw [Finset.sum_range_sub,(hx e hE).1,(hx e hE).2]
    rw [← hsum, Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hlt := Finset.mem_range.mp hi
    have hmove := move_bin_charge hf he he' hd hh (hy e i) (hx' _ hlt) (hw _ hE i hlt)
      (hs e hE i hlt.le) (hs e hE (i+1) hlt) (hn i hlt.le) (hn _ hlt)
    change (n:ℝ) * binLossOf f X (y e i) (y e (i+1)) ≤ _
    unfold C
    linarith only [mul_le_mul_of_nonneg_left hmove (Nat.cast_nonneg n)]
  have hb := Finset.sum_le_sum step
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    block_telescope (fun x => x) hP hab] at hb
  exact (run_block_opt _ t hP hab hl hr hp hq).trans (add_le_add hb le_rfl)

/-- The block comparison for equal subdivisions with a positive width cutoff.
Only the two endpoints of a region are snapped to the coarse mesh. -/
theorem blockU_subdivisions {f g : ℝ → ℝ} {n N J k K : ℕ} (X : Fin n → ℝ) (t : ℝ)
    {D ε ω : ℝ} {P : Bins} (hP : PartOn ((J:ℝ)/N) (((J:ℝ)+1)/N) P)
    (hN : 0 < N) (hk : 0 < k)
    (hf : Dens f g) (he : 0 < ε) (he' : ε ≤ 1/3) (hd : 0 < D)
    (hh : 1/((N:ℝ)*k) ≤ ε*D)
    {q : ℝ × ℝ → ℕ} (hq : ∀ e ∈ P, 0 < q e ∧ q e ≤ K)
    (hw : ∀ e ∈ P, D ≤ rateWidth e (q e))
    (ho : ∀ u v, (J:ℝ)/N ≤ u → v ≤ ((J:ℝ)+1)/N →
      v-u ∈ Icc (0:ℝ) (1/((N:ℝ)*k)) → massErr f X u v ^ 2 ≤ ω) :
    blockU t f X N (k*K.factorial) J ≤ (1+3*ε) *
      (n * ∑ e ∈ P, ∑ j ∈ Finset.range (q e),
        binLossOf f X (e.1 + j*rateWidth e (q e)) (e.1 + (j+1:ℕ)*rateWidth e (q e))) +
      n * (2*(1/((N:ℝ)*k))*en g ((J:ℝ)/N) (((J:ℝ)+1)/N) + 8*ω/(ε*D^2)) *
        (1/(N:ℝ)) + t * P.card := by
  let p (x : ℝ) := ⌊(x - (J:ℝ)/N) * ((N:ℝ)*k)⌋₊
  have hpos : 0 < (N:ℝ)*k := by positivity
  have hdiff : ((J:ℝ)+1)/N - (J:ℝ)/N = 1/(N:ℝ) := by ring
  have hl : p ((J:ℝ)/N) = 0 := by simp [p]
  have hr : p (((J:ℝ)+1)/N) = k := by
    unfold p
    rw [hdiff,show 1/(N:ℝ)*(N*k) = k by field_simp,Nat.floor_natCast]
  have hab : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := sub_nonneg.mp (hdiff.symm ▸ (by positivity : 0 ≤ 1/(N:ℝ)))
  have hs (x : ℝ) (hx : (J:ℝ)/N ≤ x) :
      x - node N k J (p x) ∈ Icc (0:ℝ) (1/((N:ℝ)*k)) := by
    unfold node
    rw [sub_add_eq_sub_sub]
    constructor
    · exact sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hx) hpos.le)))
    · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hpos,add_comm]
      exact (Nat.lt_floor_add_one _).le
  have hp (e) (h : e ∈ P) : p e.1 < p e.2 := by
    obtain ⟨ha,hb,_⟩ := hP.proper e h
    have hq' : (1:ℝ) ≤ q e := by exact_mod_cast (hq e h).1
    have hlen := (le_div_iff₀ (zero_lt_one.trans_le hq')).mp (hw e h)
    by_contra! hn
    have hm : node N k J (p e.2) ≤ node N k J (p e.1) := by unfold node; gcongr
    nlinarith [(hs _ ha).1,(hs _ (ha.trans hb.le)).2]
  let x (e : ℝ × ℝ) (i : ℕ) := e.1 + i*rateWidth e (q e)
  rw [← hdiff]
  refine blockU_move X t hP hab hf he he' hd hh hl hr hp hq x ?_ ?_ ?_ ?_ ho
  · intro e h
    have hq0 := (hq _ h).1
    simp [x,rateWidth,mul_div_cancel₀ _ (show (q e:ℝ) ≠ 0 by positivity)]
  · intro e h i _
    unfold x
    push_cast
    linarith [hw e h]
  · intro e h i hi
    obtain ⟨ha,hb,_⟩ := hP.proper e h
    exact runNode_error (hp e h).le (hq e h).1 (hq e h).2 (hs _ ha)
      (hs _ (ha.trans hb.le)) hi
  · simp [node]

end OracleCount.PseudoRegular
