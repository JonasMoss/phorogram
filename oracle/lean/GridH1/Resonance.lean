module

public import GridH1.VariationBands

/-! A dyadic count for all resonances in the arithmetic walk. -/
open Set MeasureTheory Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

def resonanceCost (f g : ℝ → ℝ) (n G Q : ℕ) (l r h R L : ℝ) : ℝ :=
  let ν := (n:ℝ)/G
  let V := ∫ z in l..r, |g z|
  2*G*(r-l)/L + 2*(ν*L^2)*(V-|f r-f l|) +
    (1+16*(ν*R^2)*V)*(1+ν*L^2*(64/(ν*R^2*(h*Q))))

variable {f g : ℝ → ℝ} {n G m Q J : ℕ} {X : Fin n → ℝ} {P : Bins}
  {s : ℕ → ℕ} {l r h : ℝ} {L : ℕ → ℝ}

theorem resonant_count (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (strict : Unmergeable f X P) (hf : Dens f g)
    (hn : 0 < n) (hg : 0 < G) (hlr : l ≤ r) (hh : 0 < h) (hq : 512 ≤ h*Q)
    (cut : 4/h < (2:ℝ)^J) (hl : ∀ j < J, 0 < L j)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i < m ∧ l ≤ (s i:ℝ)/G ∧ (s (i+1):ℝ)/G ≤ r ∧
      BadHeight h Q (binRate X G (s i) (s (i+1)))) :
    (S.card:ℝ) ≤ ∑ j ∈ Finset.range J, resonanceCost f g n G Q l r h (2^j) (L j) := by
  let ν := (n:ℝ)/G
  have hν : 0 < ν := by unfold ν; positivity
  have hQ : 0 < Q := Nat.pos_of_ne_zero fun e => by norm_num [e] at hq
  let v (R : ℝ) := 64/(ν*R^2*(h*Q))
  let F (j : ℕ) := S.filter fun i => band ν (2^j) (v (2^j)) (binHeight X G s i)
  have sub : S ⊆ (Finset.range J).biUnion F := by
    intro i hi
    obtain ⟨j,hj,hb⟩ := bad_band hh hν hQ (hs i hi).2.2.2
    have ht : j < J := by
      by_contra! he
      exact (hj.trans_lt cut).not_ge (pow_le_pow_right₀ (by norm_num) he)
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr ht,Finset.mem_filter.mpr ⟨hi,hb⟩⟩
  refine (Nat.cast_le.mpr ((Finset.card_le_card sub).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  let R := (2:ℝ)^j
  have hr : 0 < R := by unfold R; positivity
  have thin : v R ≤ 1/(ν*R^2)/8 := by
    unfold v
    calc
      _ ≤ 64/(ν*R^2*512) := by gcongr
      _ = _ := by ring
  apply variation_band_count seq fit strict hf hn hg hlr
    (by unfold v; positivity : 0 ≤ v R) hr (hl j (Finset.mem_range.mp hj)) thin
  intro i hi
  obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
  exact ⟨(hs i hi).1,(hs i hi).2.1,(hs i hi).2.2.1,hb⟩

variable {d : Walker} {a b U : ℝ}

/-- Sites in resonant bins carrying strictly more than U slope sites. -/
def heavyResonance (d : Walker) (X : Fin d.n → ℝ) (P : Bins) (g : ℝ → ℝ)
    (l r a : ℝ) (m : ℕ) (s : ℕ → ℕ) (b U : ℝ) : ℝ :=
  let N (i : ℕ) := ((slopeSites X P g l r a d.G (s i) (s (i+1)) d.Q b).card:ℝ)
  ∑ i ∈ (fullIndices X d.G m s).filter (fun i =>
    BadHeight d.h d.Q (binRate X d.G (s i) (s (i+1))) ∧ U < N i), N i

theorem resonant_sites_le {X : Fin d.n → ℝ}
    (seq : GridSeq P d.G m s) (fit : GridFit f X d.G P)
    (strict : Unmergeable f X P) (hf : Dens f g)
    (hn : 0 < d.n) (hg : 0 < d.G) (hlr : l ≤ r) (hh : 0 < d.h) (hq : 512 ≤ d.h*d.Q)
    (cut : 4/d.h < (2:ℝ)^J) (hl : ∀ j < J, 0 < L j) (hu : 0 ≤ U) :
    resonantSites d X P g l r a m s b ≤ heavyResonance d X P g l r a m s b U +
      U * ∑ j ∈ Finset.range J, resonanceCost f g d.n d.G d.Q l r d.h (2^j) (L j) := by
  let F (i : ℕ) := slopeSites X P g l r a d.G (s i) (s (i+1)) d.Q b
  let N (i : ℕ) := ((F i).card:ℝ)
  let bad (i : ℕ) := BadHeight d.h d.Q (binRate X d.G (s i) (s (i+1)))
  let S := (fullIndices X d.G m s).filter fun i => bad i ∧ 0 < N i ∧ N i ≤ U
  have cnt := resonant_count seq fit strict hf hn hg hlr hh hq cut hl S (by
    intro i hi
    obtain ⟨hi,hbad,hpos,_⟩ := Finset.mem_filter.mp hi
    have h : 0 < (F i).card := Nat.cast_pos.mp hpos
    obtain ⟨j,hj⟩ := Finset.card_pos.mp h
    obtain ⟨_,_,h1,h2,_⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1,h1,h2,hbad⟩)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left cnt hu))
  change (∑ i ∈ (fullIndices X d.G m s).filter bad, N i) ≤
    (∑ i ∈ (fullIndices X d.G m s).filter (fun i => bad i ∧ U < N i), N i) + U*S.card
  rw [mul_comm U,← nsmul_eq_mul,← Finset.sum_const]
  unfold S
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> simp_all only [not_and,not_lt,not_le] <;> grind

/-- Limitation of this bound, independent of the walk width. At the slope
test scale, even one band's cost times a Q-site allowance is of order
at least G on any fixed interval of positive variation. -/
theorem resonanceCost_floor {R w C : ℝ} (hf : Dens f g)
    (hn : 0 < n) (hg : 0 < G) (hlr : l ≤ r) (hr : 0 < R) (hw : 0 < w)
    (hh : 0 < h) (hq : 0 < Q) (hc : 0 < C)
    (slope : h ≤ C*(n/(G:ℝ)^2*(Q:ℝ)^2)) :
    27*1024*(G:ℝ)^3*(r-l)^2*(∫ z in l..r, |g z|) ≤
      C*((Q:ℝ)*resonanceCost f g n G Q l r h R w)^3 := by
  let ν := (n:ℝ)/G
  let V := ∫ z in l..r, |g z|
  have hv : 0 ≤ V := intervalIntegral.integral_nonneg hlr (fun _ _ => abs_nonneg _)
  have he : 0 ≤ V-|f r-f l| := by
    rw [hf.ftc]
    exact sub_nonneg.mpr (intervalIntegral.abs_integral_le_integral_abs hlr)
  have hν : 0 < ν := by unfold ν; positivity
  have hd := sub_nonneg.mpr hlr
  let x := (G:ℝ)*(r-l)/w
  let y := 1024*ν*w^2*V/(h*Q)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have cost : 2*x+y ≤ resonanceCost f g n G Q l r h R w := by
    have eq : y = 16*(ν*R^2)*V*(ν*w^2*(64/(ν*R^2*(h*Q)))) := by
      unfold y
      field_simp
      ring
    rw [eq,show 2*x = 2*G*(r-l)/w by unfold x; ring]
    apply add_le_add
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) he)
    · exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)
  have am : 27*x^2*y ≤ (2*x+y)^3 := by
    linarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 8*x+y by positivity)]
  have hs : h*(G:ℝ)^2 ≤ C*n*(Q:ℝ)^2 := by
    field_simp at slope
    linarith only [slope]
  calc
    _ = 27*x^2*y * (h*G^2*Q/n) := by
      unfold x y ν V
      field_simp
    _ ≤ 27*x^2*y * (C*n*Q^2*Q/n) := by gcongr
    _ = C*(Q:ℝ)^3*(27*x^2*y) := by field_simp
    _ ≤ C*(Q:ℝ)^3*(2*x+y)^3 := by gcongr
    _ ≤ C*(Q:ℝ)^3*resonanceCost f g n G Q l r h R w^3 := by gcongr
    _ = _ := by rw [mul_pow,mul_assoc]

end OracleCount.GridH1
