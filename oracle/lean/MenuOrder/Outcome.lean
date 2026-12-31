import MenuOrder.Good
import MenuOrder.Near

/-! # What happens on a good block

On a good block with a histogram of least loss among those with knots in S, one more knot between two
knots gains, or a point of S in the block is a nearly lowest place of the noise (`Good.outcome`). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {P : Bins} {S O : Set ℝ}
  {a lo hi A B w R H K ζ μ ε η κ L d T Q c s m z : ℝ}

theorem Good.knot (h : Good f g X a A B hi O H K μ ε κ L d T Q c z)
    (C : Consts a lo hi w R H K ζ μ ε η κ L d) (hD : Dens f g) (hX : Reg f X)
    (hn : (n:ℝ) = T^3) (sp : Spot f lo hi A B) (N : Large f a lo hi A B R μ ε T m S)
    (hc : Calm g a A B O) (hP : Best f X S P)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    {q : ℝ} (hq : T*prim f c - R + 1 ≤ q) (hq' : q + 2*w ≤ T*prim f c + R - 1) :
    ∃ y, SharpRisk.IsKnot P y ∧ q < T*prim f y ∧ T*prim f y < q+2*w := by
  obtain ⟨hT, hcm, hv1, hv2, hv, hk, hk'⟩ := h.basic sp N
  obtain ⟨hw, hR⟩ := C.R2
  have hd := C.d_eq
  have hL := C.L1
  have hlo := sp.pos
  have hhi := sp.hi_pos
  have hAB := sp.lt
  have hμ := C.sizes.μ1
  norm_num at hμ
  have mo {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have s0 := h.start
  have s1 := h.stop
  obtain ⟨y, hy, hyt⟩ := time_onto (T := T) (t := q+w) hD.cont
    (show A+(B-A)/4 ≤ B-(B-A)/4 by linarith) ⟨by linarith, by linarith⟩
  have hm1 : m ≤ (B-A)/4 := by
    have h1 := N.room
    have h2 := N.fine
    have h3 : 1 ≤ R/lo*hi := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlo]; nlinarith
    have h4 : hi*T*m ≤ hi*T*((B-A)/4) := by nlinarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  obtain ⟨x, hx, hx1, hx2⟩ := N.mesh y (by linarith [sp.left, hy.1]) (by linarith [sp.right, hy.2])
  have t1 := (sp.time hD.cont hT.le (by linarith [hy.1]) hx1 (by linarith [hy.2])).2
  have t2 : hi*(T*(x-y)) ≤ μ := by
    refine le_trans ?_ N.fine
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t3 := mo hx1
  have hx3 : x ≤ B-(B-A)/4 := by
    by_contra! hlt
    linarith [mo hlt.le]
  have hxA : A+(B-A)/4 ≤ x := hy.1.trans hx1
  refine hP.force hD sp C.wide hT hx (by linarith [sp.left]) (by linarith [sp.right])
    (by linarith) (by linarith) (fun e he hxe => hin e he x ⟨hxA, hx3⟩ hxe) ?_ ?_ (c := z)
  · intro l r hl hlr hr h1 h2
    exact h.kept.near hD sp hc hT (by linarith) hl hlr hr h1 h2 (by linarith) (by linarith)
  · intro y' hy'
    have := h.grow C hD hX hn sp N (t := T*prim f x)
      (by rw [abs_le]; constructor <;> linarith) hy'
    linarith

theorem Good.fit (h : Good f g X a A B hi O H K μ ε κ L d T Q c z)
    (C : Consts a lo hi w R H K ζ μ ε η κ L d) (hD : Dens f g) (hX : Reg f X)
    (hn : (n:ℝ) = T^3) (sp : Spot f lo hi A B) (N : Large f a lo hi A B R μ ε T m S)
    (hc : Calm g a A B O) (hP : Best f X S P)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B) :
    Fit (SharpRisk.bias (shape f c (f c) a (len f T c))) (noise f X T c (f c) a (len f T c))
      (knotsAt P c (len f T c) R) (menuAt S c (len f T c))
      (costAt f X P c (f c) a (len f T c)) R μ := by
  obtain ⟨hT, hcm, hv1, hv2, hv, hk, hk'⟩ := h.basic sp N
  obtain ⟨hw, hR⟩ := C.R2
  have hRe := C.R_eq
  have hμ := C.sizes.μ1
  have hμ0 := C.sizes.μ0
  norm_num at hμ
  set k := len f T c with hkd
  have mo {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have lt_of {x y : ℝ} (h : T*prim f x < T*prim f y) : x < y :=
    lt_of_not_ge fun hle => (mo hle).not_gt h
  have at' (y : ℝ) : c + k*((y-c)/k) = y := by field_simp; ring
  have tm (s : ℝ) (hs : |s| ≤ R) := abs_le.1 (h.time C hD sp N hs)
  have aR : |R| ≤ R := by rw [abs_of_nonneg (by linarith)]
  have aR' : |-R| ≤ R := by rw [abs_neg]; exact aR
  have i1 := h.inside sp N aR
  have i2 := h.inside sp N aR'
  refine hP.fit hD (fun i => (hX.mem i).1.le) hT hn hv C.wide.slope rfl
    (by have := i2.1; have := sp.left; linarith) (by have := i1.2; have := sp.right; linarith)
    ?_ ?_ ?_
  · intro x hx1 hx2
    have hm : m ≤ k*μ := by
      have h1 : hi*T*m ≤ hi*T*(μ/(f c*T)) := by
        refine N.fine.trans ?_
        have : 1 ≤ hi/f c := (one_le_div hv).2 hv2
        have e : hi*T*(μ/(f c*T)) = hi/f c*μ := by field_simp
        rw [e]; nlinarith
      have h2 := le_of_mul_le_mul_left h1 (by have := sp.hi_pos; positivity)
      refine h2.trans_eq ?_
      rw [hkd, len]; ring
    have m1 := mul_le_mul_of_nonneg_left hx1 hk.le
    have m2 := mul_le_mul_of_nonneg_left hx2 hk.le
    have j1 := i1.2
    have j2 := i2.1
    obtain ⟨t, ht, t1, t2⟩ := N.mesh (c+k*x) (by linarith [sp.left]) (by linarith [sp.right])
    refine ⟨(t-c)/k, by rwa [at'], ?_, ?_⟩
    · rw [le_div_iff₀ hk]; linarith
    · rw [div_le_iff₀ hk]; linarith
  · obtain ⟨y, hy, y1, y2⟩ := h.knot C hD hX hn sp N hc hP hin (q := T*prim f c - R + 1) (by linarith)
      (by linarith)
    have t1 := tm (-R) aR'
    have t2 := tm (-2) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; linarith)
    have o1 : c + k*(-R) < y := lt_of (by linarith)
    have o2 : y < c + k*(-2) := lt_of (by linarith)
    have o3 : -R ≤ (y-c)/k := by rw [le_div_iff₀ hk]; linarith
    have o4 : (y-c)/k ≤ -2 := by rw [div_le_iff₀ hk]; linarith
    exact ⟨(y-c)/k, ⟨⟨o3, by linarith⟩, by rwa [at']⟩, o4⟩
  · obtain ⟨y, hy, y1, y2⟩ := h.knot C hD hX hn sp N hc hP hin
      (q := T*prim f c + R - 1 - 2*w) (by linarith) (by linarith)
    have t1 := tm R aR
    have t2 := tm 2 (by rw [abs_of_nonneg (by norm_num)]; linarith)
    have o1 : y < c + k*R := lt_of (by linarith)
    have o2 : c + k*2 < y := lt_of (by linarith)
    have o3 : (y-c)/k ≤ R := by rw [div_le_iff₀ hk]; linarith
    have o4 : 2 ≤ (y-c)/k := by rw [le_div_iff₀ hk]; linarith
    exact ⟨(y-c)/k, ⟨⟨by linarith, o3⟩, by rwa [at']⟩, o4⟩

/-- The noise in time is at least the noise in place, with equality away from observations. -/
theorem batch_ge (hD : Dens f g) (hT : 0 < T) (hn : (n:ℝ) = T^3) {x : ℝ} (hp : 0 < f x) :
    discr f X T x ≤ batchZ n T (times f X) (T*prim f x) ∧
      ((∀ i, X i ≠ x) → batchZ n T (times f X) (T*prim f x) = discr f X T x) := by
  have he (i : Fin n) : (if (times f X).2 i ≤ T*prim f x/T then (1:ℝ) else 0) =
      if X i ≤ x then 1 else 0 := by
    have : (times f X).2 i ≤ T*prim f x/T ↔ X i ≤ x := by
      rw [mul_div_cancel_left₀ _ hT.ne']
      change prim f (X i) ≤ _ ↔ _
      rw [← not_lt, hD.lt_iff' hp, not_lt]
    simp only [this]
  have e1 : batchZ n T (times f X) (T*prim f x) =
      T^2*((∑ i : Fin n, if X i ≤ x then (1:ℝ) else 0)/n - prim f x) := by
    unfold batchZ
    change ((∑ i : Fin n, if (times f X).2 i ≤ T*prim f x/T then (1:ℝ) else 0) - _)/T = _
    simp_rw [he]
    rw [hn]; field_simp
  have e2 : discr f X T x = T^2*((∑ i : Fin n, if X i < x then (1:ℝ) else 0)/n - prim f x) := by
    rw [discr, leftCDF, Finset.sum_boole]
  constructor
  · rw [e1, e2]
    gcongr with i
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd h1.le h2
  · intro hno
    rw [e1, e2]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lt_iff_le_and_ne, hno i, ne_eq, not_false_eq_true, and_true]

end OracleCount.MenuOrder
