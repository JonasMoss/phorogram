module

public import GridH1.StrictLattice

/-! Strict merging removes the length condition in the continuation estimate.
Only the local integral of the squared derivative enters. -/
open MeasureTheory Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {n G : ℕ} {lam c : ℝ} {P Q R : Pt}

def StrictPair (f : ℝ → ℝ) (n G : ℕ) (P Q R : Pt) : Prop :=
  0 < detCount P Q R * (2*(n*((R.1:ℝ)-P.1))*
    chordDev f ((P.1:ℝ)/G) ((Q.1:ℝ)/G) ((R.1:ℝ)/G) - detCount P Q R)

def strictLev (g : ℝ → ℝ) (lam c : ℝ) (n G a b : ℕ) :=
  level g (c*lam/(G^2*n)) 1 G a b

private theorem strip_bound (hf : Dens f g) (hg : 0 < G) (hp : P.1 < Q.1) (hr : Q.1 < R.1)
    (h : StrictPair f n G P Q R) {e : ℕ} (he : R.1 ≤ e) :
    0 < |detCount P Q R| ∧ |detCount P Q R| <
      (2*n/G*√(gridLen G P.1 e * gridE g G P.1 e))*((Q.1:ℝ)-P.1)*((R.1:ℝ)-Q.1) := by
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  have hq : 0 < (Q.1:ℝ)-P.1 := sub_pos.mpr (by exact_mod_cast hp)
  have hd : 0 < (R.1:ℝ)-Q.1 := sub_pos.mpr (by exact_mod_cast hr)
  have hs : 0 < (R.1:ℝ)-P.1 := by linarith
  let D := chordDev f ((P.1:ℝ)/G) ((Q.1:ℝ)/G) ((R.1:ℝ)/G)
  let W := 2*(n*((R.1:ℝ)-P.1))*D
  change 0 < detCount P Q R*(W-detCount P Q R) at h
  have key : 0 < |detCount P Q R| ∧ |detCount P Q R| < |W| := by
    rcases mul_pos_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [abs_of_pos h1,abs_of_pos (by linarith : 0 < W)]; constructor <;> linarith
    rw [abs_of_neg h1,abs_of_neg (by linarith : W < 0)]; constructor <;> linarith
  refine ⟨key.1,key.2.trans_le ?_⟩
  have bound := chordDev_le hf (div_lt_div_of_pos_right (Nat.cast_lt (α := ℝ).mpr hp) hg')
    (div_lt_div_of_pos_right (Nat.cast_lt (α := ℝ).mpr hr) hg')
  simp only [← sub_div] at bound
  unfold W D
  rw [abs_mul,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans ?_
  have h1 := gridLen_mono (G := G) (le_refl P.1) he
  have h2 := gridE_mono (G := G) hf.sq (le_refl P.1) (hp.trans hr).le he
  have h3 : 0 ≤ gridE g G P.1 R.1 := gridE_nonneg (hp.trans hr).le
  have h4 : 0 ≤ gridLen G P.1 R.1 := gridLen_nonneg (hp.trans hr).le
  refine le_trans (b := (2*n/G*√(gridLen G P.1 R.1 * gridE g G P.1 R.1))*
    ((Q.1:ℝ)-P.1)*((R.1:ℝ)-Q.1)) ?_ (by gcongr; exact h4.trans h1)
  unfold gridLen gridE
  field_simp
  exact le_rfl

private theorem group_weight (hf : Dens f g) (hg : 0 < G) (hp : P.1 < Q.1)
    {u : ℝ} (hu : 0 < u) (k : ℕ) (S : Finset Pt)
    (h : ∀ R ∈ S, Q.1 < R.1 ∧ StrictPair f n G P Q R ∧ level g u 1 G P.1 R.1 = k) :
    ∑ R ∈ S, 1/√(gridLen G Q.1 R.1) ≤ 56*n*G*√(u*32^k) := by
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,Finset.sum_empty]; positivity
  obtain ⟨r,hr,hm⟩ := Finset.exists_max_image S Prod.fst he
  obtain ⟨hr1,_,hr2⟩ := h r hr
  have fit : Fits g u 1 G k P.1 r.1 := hr2 ▸ level_fits hu one_pos _ _
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  let L := gridLen G P.1 r.1
  let E := gridE g G P.1 r.1
  have hL : 0 ≤ L := gridLen_nonneg (hp.trans hr1).le
  have hE : 0 ≤ E := gridE_nonneg (hp.trans hr1).le
  have eq : G*L = (r.1:ℝ)-P.1 := by unfold L gridLen; field_simp
  have hl : 1 ≤ G*L := by
    rw [eq,le_sub_iff_add_le,add_comm]; exact_mod_cast hp.trans hr1
  have hlat := lattice_weight hp (W := 2*n/G*√(L*E)) (by positivity) hl S (by
    intro R hR
    obtain ⟨h1,h2,_⟩ := h R hR
    exact ⟨h1,by rw [eq]; gcongr; exact hm R hR,strip_bound hf hg hp h1 h2 (hm R hR)⟩)
  have fact : L*(√L*√(L*E)) = √(L^4*E) := by
    rw [sqrt_mul hL,sqrt_mul (by positivity),show L^4 = (L^2)^2 by ring,
      sqrt_sq (sq_nonneg _)]
    rw [← mul_assoc (√L),mul_self_sqrt hL]; ring
  calc _ = √G * ∑ R ∈ S, 1/√((R.1:ℝ)-Q.1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun R hR => ?_
          have hd : 0 < (R.1:ℝ)-Q.1 := sub_pos.mpr (by exact_mod_cast (h R hR).1)
          rw [gridLen,sqrt_div hd.le]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlat (sqrt_nonneg _)
    _ = 56*n*G*√(L^4*E) := by
      rw [sqrt_mul hg'.le,← fact]
      field_simp
      nlinarith only [congrArg (fun x => x * (56*n*L*√L*√(L*E))) (mul_self_sqrt hg'.le)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt fit.1) (by positivity)

theorem strict_total (hf : PosDens f g lam) (hn : 0 < n) (hg : 0 < G) {C : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c) (P Q : Pt) (hp : P.1 < Q.1) :
    ∑ R ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
        (fun R => Q.1 < R.1 ∧ StrictPair f n G P Q R),
      (1/16:ℝ)^(strictLev g lam c n G P.1 R.1) *
        (C/(√(n*lam)*√(gridLen G Q.1 R.1))) ≤ 112*C*√c := by
  have hlam := hf.pos
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let S := (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
    (fun R => Q.1 < R.1 ∧ StrictPair f n G P Q R)
  let i (R : Pt) := strictLev g lam c n G P.1 R.1
  have hm : ∀ R ∈ S, i R ∈ Finset.range (S.sup i+1) :=
    fun R hr => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := i) hr))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  have key (k : ℕ) : ∑ R ∈ S.filter (fun R => i R = k),
      (1/16:ℝ)^(i R)*(C/(√(n*lam)*√(gridLen G Q.1 R.1))) ≤ 56*C*√c*(1/2)^k := by
    have hw := group_weight hf.toDens hg hp (u := c*lam/(G^2*n)) (by positivity) k
      (S.filter (fun R => i R = k)) (by
        intro R hr
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hr
        exact ⟨(Finset.mem_filter.mp h1).2.1,(Finset.mem_filter.mp h1).2.2,h2⟩)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ (1/16:ℝ)^k*(C/√(n*lam)))).trans ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun R hr => ?_
      rw [(Finset.mem_filter.mp hr).2]; ring
    have eq : √(c*lam/(G^2*n)) = √c*√(n*lam)/(G*n) := by
      rw [show c*lam/(G^2*n) = c*(n*lam)/(G*n)^2 by field_simp, sqrt_div (by positivity),
        sqrt_sq (by positivity), sqrt_mul hc.le]
    rw [sqrt_mul (by positivity : 0 ≤ c*lam/(G^2*n)),eq]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (sqrt_scale (r := 32) (by norm_num) (by norm_num) k) (by positivity))
    field_simp
  refine (Finset.sum_le_sum fun k _ => key k).trans ?_
  rw [← Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.range (S.sup i+1), (1/2:ℝ)^k ≤ 2 := by
    rw [geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
    linarith [show 0 ≤ (1/2:ℝ)^(S.sup i+1) by positivity]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end OracleCount.GridH1
