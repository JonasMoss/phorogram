module

public import JumpRisk.Line.Near
public import JumpRisk.Line.Move
public import LineRisk.Lower

/-! # Comparison of a fit on the line with mesh partitions

The fit has finitely many bins, but there is no bound for their ends. So the comparison is made at
the scale of a second window, which contains all bins of the fit. The scale is an odd multiple of
the first scale. Then the blocks of the first window are blocks of the second window as well. All
terms of the comparison have the same factor, and the scale drops out. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine
open GeneralPilot hiding bias
open LineRisk SharpRisk

variable {f v φ ψ : ℝ → ℝ} {M V o W α β l r R θ ω ρ ε η Λ Q : ℝ} {n N T k J q m : ℕ}
  {X Y Z : Fin n → ℝ} {B : Bins}

/-- Count errors in a window are count errors on the line. -/
theorem win_massErr (w : Win f o W α β) (h : LineV f M v V) (hs : Same o W α β X Y) (hl : α ≤ l)
    (hlr : l ≤ r) (hr : r ≤ β) : massErr (emb f o W α β) Y l r =
      sampleMass X (o+W*l) (o+W*r) - (below f (o+W*r) - below f (o+W*l)) := by
  obtain ⟨-, hF, -⟩ := w.prim_emb h
  rw [massErr, hs l r hl hlr hr, hF l ⟨hl, hlr.trans hr⟩, hF r ⟨hl.trans hlr, hr⟩]

/-- An affine image of the sample has the same counts. -/
theorem same_affine (hΛ : 0 < Λ) (α β : ℝ) (X : Fin n → ℝ) :
    Same (-(2*Λ)) (4*Λ) α β X fun i => (X i+2*Λ)/(4*Λ) := by
  intro l r _ _ _
  rw [sampleMass_card, sampleMass_card]
  congr 2
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  rw [mem_Ico, mem_Ico, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The same block at a coarser scale. -/
theorem node_scale (hN : 0 < N) (hQ : Q = 2*q+1) (i : ℕ) :
    node (N*(2*q+1)) m (J+q*N) i = (node N m J i + q)/Q := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hQ' : (0:ℝ) < Q := by rw [hQ]; positivity
  rw [node, node]
  push_cast
  rw [← hQ]
  field_simp
  ring

/-- Two pairs of density and sample that agree on one block up to the scale. -/
structure Scaled (φ ψ : ℝ → ℝ) (Y Z : Fin n → ℝ) (s e q Q : ℝ) : Prop where
  mass : ∀ l r, s ≤ l → l ≤ r → r ≤ e → massErr ψ Z ((l+q)/Q) ((r+q)/Q) = massErr φ Y l r
  bin : ∀ l r, s ≤ l → l < r → r ≤ e →
    binLossOf ψ Z ((l+q)/Q) ((r+q)/Q) = Q * binLossOf φ Y l r

theorem Scaled.bounds (h : Scaled φ ψ Y Z ((J:ℝ)/N) (((J:ℝ)+1)/N) q Q) (hN : 0 < N)
    (hm : 0 < T*k) (hQ : Q = 2*q+1) (hb : BlockBounds φ Y N T k J ω ρ) :
    BlockBounds ψ Z (N*(2*q+1)) T k (J+q*N) (Q*ω) (Q*ρ) := by
  have hQ' : (0:ℝ) < Q := by rw [hQ]; positivity
  have hNQ : ((N*(2*q+1) : ℕ):ℝ) = N*Q := by rw [hQ]; push_cast; ring
  constructor
  · intro i hi y hy
    rw [node_scale hN hQ, node_scale hN hQ] at hy
    have hy' : Q*y - q ∈ Icc (node N (T*k) J i) (node N (T*k) J (i+1)) := by
      have h1 := (div_le_iff₀ hQ').mp hy.1
      have h2 := (le_div_iff₀ hQ').mp hy.2
      constructor <;> linarith
    have h1 := h.mass _ _ (node_ge_first _ _ _ i) hy'.1 (hy'.2.trans (node_le_last hm hi _ _))
    rw [show (Q*y - q + q)/Q = y by field_simp; ring] at h1
    rw [node_scale hN hQ, h1, hNQ]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hb.cell i hi _ hy') hQ'.le)
    ring
  · intro b hbm i hi j hj hij hik
    have h1 := h.mass _ _ (node_ge_first _ _ _ i) (node_mono N (T*k) J (show i ≤ j by omega))
      (node_le_last hm hj _ _)
    rw [node_scale hN hQ, node_scale hN hQ, h1, hNQ]
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left (hb.base b hbm i hi j hj hij hik)
      hQ'.le).trans_eq (by ring))
    ring

theorem Scaled.opt (h : Scaled φ ψ Y Z ((J:ℝ)/N) (((J:ℝ)+1)/N) q Q) (hN : 0 < N) (hm : 0 < m)
    (hQ : Q = 2*q+1) : blockOpt ψ Z (N*(2*q+1)) m (J+q*N) = Q * blockOpt φ Y N m J := by
  have hQ' : (0:ℝ) < Q := by rw [hQ]; positivity
  rw [blockOpt, blockOpt, ← opt_smul _ hQ'.le]
  refine opt_congr fun i j hij hj => ?_
  rw [blockCost, blockCost, node_scale hN hQ, node_scale hN hQ, h.bin _ _ (node_ge_first _ _ _ i)
    (node_strict hN hm J hij) (node_le_last hm hj _ _)]
  ring

theorem Scaled.near {b a : ℝ} (hQ : Q = 2*q+1) (hN : 0 < N) (ha : |a| ≤ R)
    (hab : ∀ y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), |φ y - (b + a*y)| ≤ θ/N)
    (hψ : ∀ y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), ψ ((y+q)/Q) = Q*φ y) :
    NearLine ψ (N*(2*q+1)) (J+q*N) (Q^2*R) (Q^2*θ) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hQ' : (0:ℝ) < Q := by rw [hQ]; positivity
  have hNQ : ((N*(2*q+1) : ℕ):ℝ) = N*Q := by rw [hQ]; push_cast; ring
  refine ⟨Q*(b - a*q), Q^2*a, by rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr,
    fun y hy => ?_⟩
  rw [hNQ] at hy ⊢
  push_cast at hy
  have hy' : Q*y - q ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N) := by
    have h1 := (div_le_iff₀ (by positivity)).mp hy.1
    have h2 := (le_div_iff₀ (by positivity)).mp hy.2
    constructor
    · rw [div_le_iff₀ hN']; linarith
    · rw [le_div_iff₀ hN']; linarith
  have h1 := hψ _ hy'
  rw [show (Q*y - q + q)/Q = y by field_simp; ring] at h1
  rw [h1, show Q*φ (Q*y-q) - (Q*(b - a*q) + Q^2*a*y) = Q*(φ (Q*y-q) - (b + a*(Q*y-q))) by ring,
    abs_mul, abs_of_pos hQ']
  exact (mul_le_mul_of_nonneg_left (hab _ hy') hQ'.le).trans_eq (by field_simp)

/-- **One block.** B is any fit on the line. -/
theorem line_block (h : LineV f M v V) (w : Win f (-(W/2)) W α β)
    (hs : Same (-(W/2)) W α β X Y) (hB : LineFit X B) (hJ1 : α ≤ (J:ℝ)/N)
    (hJ2 : ((J:ℝ)+1)/N ≤ β) (hθ : 0 ≤ θ) (hL : NearLine (emb f (-(W/2)) W α β) N J R θ)
    (hn : 0 < n) (hT : 5 ≤ T) (hk : 0 < k) (hN2 : 2 ≤ N) (hN : 3*(16+W*M+θ) < N)
    (hb : BlockBounds (emb f (-(W/2)) W α β) Y N T k J ω ρ) (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη0 : 0 < η) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) :
    blockOpt (emb f (-(W/2)) W α β) Y N (T*k) J ≤ (1+ε)^2*(1+3*ε) *
        (n * (W * sqErr f X B (-(W/2)+W*((J:ℝ)/N)) (-(W/2)+W*(((J:ℝ)+1)/N)))) +
      4*(8*T/(ε*η^2))*ω + 4*ρ + goodErr T R θ ε η * (n/(N:ℝ)^3) := by
  have hW := w.hW
  have hN0 : 0 < N := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have hm : 0 < T*k := Nat.mul_pos (by omega) hk
  obtain ⟨q, hq⟩ := exists_nat_ge (4*reach B/W + 1)
  have hr0 := reach_nonneg B
  have hq1 : (1:ℝ) ≤ q := by linarith [(by positivity : 0 ≤ 4*reach B/W)]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2*q+1 := ⟨_, rfl⟩
  have hQ3 : 3 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hNQ : ((N*(2*q+1) : ℕ):ℝ) = N*Q := by rw [hQ]; push_cast; ring
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = W*Q/4 := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hΛ4 : 4*Λ = W*Q := by rw [hΛ]; ring
  have hreach : reach B ≤ Λ := by
    have h1 : 4*reach B/W ≤ Q := by linarith
    rw [div_le_iff₀ hW] at h1
    linarith
  obtain ⟨P, hP, hhist⟩ := exists_unit_fit hB hΛ0 hreach
  let Z : Fin n → ℝ := fun i => (X i+2*Λ)/(4*Λ)
  have w' : Win f (-(2*Λ)) (4*Λ) (1/8) (7/8) :=
    ⟨by positivity, by norm_num, by norm_num, by norm_num, fun h0 => by norm_num at h0⟩
  have hs' : Same (-(2*Λ)) (4*Λ) (1/8) (7/8) X Z := same_affine hΛ0 _ _ X
  have hpt (y : ℝ) : -(2*Λ)+4*Λ*((y+q)/Q) = -(W/2)+W*y := by
    rw [show 2*Λ = 4*Λ/2 by ring, hΛ4, hQ]; field_simp; ring
  have hJw : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
  have hin {y : ℝ} (hy : y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N)) :
      (y+q)/Q ∈ Icc (1/8:ℝ) (7/8) := by
    have h1 := w.hα.trans (hJ1.trans hy.1)
    have h2 := (hy.2.trans hJ2).trans w.hβ.le
    rw [mem_Icc, le_div_iff₀ hQ0, div_le_iff₀ hQ0]
    constructor <;> linarith
  set φ := emb f (-(W/2)) W α β
  set ψ := emb f (-(2*Λ)) (4*Λ) (1/8) (7/8)
  have hS : Scaled φ ψ Y Z ((J:ℝ)/N) (((J:ℝ)+1)/N) q Q := by
    constructor
    · intro l r h1 h2 h3
      rw [win_massErr w' h hs' (hin ⟨h1, h2.trans h3⟩).1 (by gcongr) (hin ⟨h1.trans h2, h3⟩).2,
        win_massErr w h hs (hJ1.trans h1) h2 (h3.trans hJ2), hpt, hpt]
    · intro l r h1 h2 h3
      rw [hs'.bin w'.hW (hin ⟨h1, h2.le.trans h3⟩).1 (by gcongr) (hin ⟨h1.trans h2.le, h3⟩).2,
        hs.bin hW (hJ1.trans h1) h2 (h3.trans hJ2), hpt, hpt, hΛ4]
      ring
  have hψ : ∀ y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), ψ ((y+q)/Q) = Q*φ y := fun y hy => by
    rw [show ψ ((y+q)/Q) = 4*Λ*f (-(2*Λ)+4*Λ*((y+q)/Q)) from emb_mid (hin hy),
      show φ y = W*f (-(W/2)+W*y) from emb_mid ⟨hJ1.trans hy.1, hy.2.trans hJ2⟩, hpt, hΛ4]
    ring
  obtain ⟨b, a, ha, hab⟩ := hL
  have hθ0 : θ/N ≤ θ := div_le_self hθ (by exact_mod_cast hN0)
  have hM := h.M_nonneg
  have key := near_compare (R := Q^2*R) (θ := Q^2*θ) (w'.emb_bdens h) (by positivity)
    (Scaled.near hQ hN0 ha hab hψ) hn (X := Z) (fun i => ?_) hP hT hk
    (by have := (div_le_one hN').mp (hJ2.trans w.hβ.le)
        have : J+1 ≤ N := by exact_mod_cast this
        nlinarith)
    (by nlinarith) ?_ (hS.bounds hN0 hm hQ hb) hε hε1 hη0 hη hkη
  · rw [hS.opt hN0 hm hQ, hNQ] at key
    have e1 : ∫ x in ((J+q*N:ℕ):ℝ)/(N*Q)..(((J+q*N:ℕ):ℝ)+1)/(N*Q), (histogram Z P x - ψ x)^2 =
        Q*(W*sqErr f X B (-(W/2)+W*((J:ℝ)/N)) (-(W/2)+W*(((J:ℝ)+1)/N))) := by
      have e2 : ((J+q*N:ℕ):ℝ)/(N*Q) = ((J:ℝ)/N+q)/Q := by push_cast; field_simp
      have e3 : (((J+q*N:ℕ):ℝ)+1)/(N*Q) = (((J:ℝ)+1)/N+q)/Q := by push_cast; field_simp; ring
      have h1 := copy_integral (W := 4*Λ) (-(2*Λ)) (fun x => (histogram X B x - f x)^2)
        (((J:ℝ)/N+q)/Q) ((((J:ℝ)+1)/N+q)/Q)
      rw [hpt, hpt] at h1
      rw [e2, e3, sqErr, ← h1, ← mul_assoc, ← mul_assoc, mul_comm Q W, ← hΛ4,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by gcongr)] at hy
      have h2 := (hin (left_mem_Icc.mpr hJw)).1.trans hy.1
      have h3 := hy.2.trans (hin (right_mem_Icc.mpr hJw)).2
      rw [hhist y ⟨by linarith, by linarith⟩,
        show ψ y = 4*Λ*f (-(2*Λ)+4*Λ*y) from emb_mid ⟨h2, h3⟩]
      ring
    rw [e1] at key
    refine le_of_mul_le_mul_left (key.trans_eq ?_) hQ0
    simp only [goodErr]
    field_simp
  · obtain ⟨e, he, hk⟩ := hB.covers i
    have := (reach_bins he).1
    refine div_nonneg ?_ (by positivity)
    linarith [hk.1]
  · have h1 := (h.below_mem (-(2*Λ)+4*Λ*(1/8))).2
    have h2 := (h.below_mem (-(2*Λ)+4*Λ*(7/8))).1
    have h3 : embBound f M (-(2*Λ)) (4*Λ) (1/8) (7/8) ≤ 16 + W*M*Q := by
      unfold embBound
      rw [hΛ4] at h1 h2 ⊢
      generalize below f _ = a at h1 ⊢
      generalize below f _ = b at h2 ⊢
      have : a/(1/8) + W*Q*M + (1-b)/(1-7/8) = 8*a + W*M*Q + 8*(1-b) := by ring
      linarith
    have h4 : Q^2*θ/((N*(2*q+1) : ℕ):ℝ) = Q*(θ/N) := by rw [hNQ]; field_simp
    rw [h4, hNQ]
    calc _ ≤ 3*(16*Q + W*M*Q + Q*θ) := by gcongr; linarith
      _ = (3*(16+W*M+θ))*Q := by ring
      _ < _ := by gcongr

end OracleCount.JumpRisk.OnLine
