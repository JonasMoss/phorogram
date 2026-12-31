import MenuOrder.Units
import SharpRisk.Interior
import SharpRisk.KnotStep
import H1Counts.Local
import Count.BufferPatch

/-! # A histogram near a place

The place s in the block around c is c + k s with k = 1/(vT) and v = f(c), so that about T² s
observations lie between c and c + k s. In these units the loss is β²/v³ times the cost of
`Frame.lean` divided by n (`loss_place`). The knots of a histogram with least loss among those with knots
in S satisfy `Fit` (`Best.fit`). -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {S : Set ℝ} {P C : Bins} {l r c v β k T R μ : ℝ}

/-- A histogram with least loss among those with knots in S. -/
structure Best (f : ℝ → ℝ) (X : Fin n → ℝ) (S : Set ℝ) (P : Bins) : Prop where
  valid : PartitionOn (· ∈ S) P
  bound : ∀ C, PartitionOn (· ∈ S) C → lossOf f X P ≤ lossOf f X C

theorem Best.replace (h : Best f X S P) (hf : Continuous f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hk : SharpRisk.IsKnot P l) (hk' : SharpRisk.IsKnot P r) (hp : Patch (· ∈ S) l r C) :
    sqErr f X P l r ≤ lossOf f X C := by
  have hk := hk.sep h.valid.free
  have hk' := hk'.sep h.valid.free
  let L := insideBins P 0 l
  let M := insideBins P l r
  let R := insideBins P r 1
  have h0 : OracleCount.IsKnot P 0 := fun e he ht => (ht.not_ge (h.valid.proper _ he).1).elim
  have h1 : OracleCount.IsKnot P 1 := fun e he _ => (h.valid.proper _ he).2.2
  have hL := h.valid.inside_patch le_rfl (hlr.le.trans hr) h0 hk
  have hM := h.valid.inside_patch hl hr hk hk'
  have hR := h.valid.inside_patch (hl.trans hlr.le) le_rfl hk' h1
  have heq : L ∪ M ∪ R = P := by
    ext e
    simp only [L, M, R, insideBins, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h'|h')|h') <;> exact h'.1
    · intro he
      rcases lt_or_ge e.1 l with ht | ht
      · exact Or.inl (Or.inl ⟨he, (h.valid.proper _ he).1, hk e he ht⟩)
      rcases lt_or_ge e.1 r with ht' | ht'
      · exact Or.inl (Or.inr ⟨he, ht, hk' e he ht'⟩)
      · exact Or.inr ⟨he, ht', (h.valid.proper _ he).2.2⟩
  have hLM := hL.append hM hl hlr.le
  have hLC := hL.append hp hl hlr.le
  have hnew := hLC.append hR (hl.trans hlr.le) hr
  have hb := h.bound (L ∪ C ∪ R) ⟨hnew.proper, hnew.knots, hnew.sep, hnew.covers⟩
  rw [← heq, hLM.lossOf_append hR, hLC.lossOf_append hR, hL.lossOf_append hM,
    hL.lossOf_append hp] at hb
  rw [sqErr, ← h.valid.inside_lossOf hf X hl hlr hr hk hk']
  change lossOf f X M ≤ _
  linarith only [hb]

/-- The density in the units of the block. -/
def shape (f : ℝ → ℝ) (c v β k s : ℝ) : ℝ := (f (c+k*s) - v)/(β*k)

/-- The noise in the units of the block. -/
def noise (f : ℝ → ℝ) (X : Fin n → ℝ) (T c v β k s : ℝ) : ℝ := v^2/|β| * discr f X T (c+k*s)

theorem bias_place (hf : Continuous f) (hk : 0 < k) (hβ : β ≠ 0) {u w : ℝ} (h : u < w) :
    bias f (c+k*u) (c+k*w) = k*(β*k)^2*bias (shape f c v β k) u w := by
  have hA : β*k ≠ 0 := mul_ne_zero hβ hk.ne'
  have hs : Continuous (shape f c v β k) := by unfold shape; fun_prop
  have hlt : c+k*u < c+k*w := by have := mul_lt_mul_of_pos_left h hk; linarith
  have sub (F : ℝ → ℝ) : ∫ x in c+k*u..c+k*w, F x = k*∫ s in u..w, F (c+k*s) := by
    rw [intervalIntegral.integral_comp_add_mul _ hk.ne', smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hk.ne', one_mul]
  have e (s : ℝ) : f (c+k*s) = v + (β*k)*shape f c v β k s := by unfold shape; field_simp; ring
  obtain ⟨y, hy, hm⟩ := mean_point hs h
  have hw : 0 < w-u := sub_pos.2 h
  have m1 : (prim f (c+k*w) - prim f (c+k*u))/(c+k*w-(c+k*u)) = v + (β*k)*shape f c v β k y := by
    rw [prim_sub hf, sub, ← hm]
    have i1 : ∫ s in u..w, f (c+k*s) = v*(w-u) + (β*k)*∫ s in u..w, shape f c v β k s := by
      simp only [e]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hs.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, smul_eq_mul, mul_comm (w-u)]
    rw [i1, show c+k*w-(c+k*u) = k*(w-u) by ring]
    field_simp
  have m2 : (prim (shape f c v β k) w - prim (shape f c v β k) u)/(w-u) = shape f c v β k y := by
    rw [prim_sub hs, hm]
  unfold bias
  rw [m1, m2, sub, mul_assoc k, ← intervalIntegral.integral_const_mul ((β*k)^2)]
  congr 2
  ext s
  rw [e]; ring

theorem noise_sq (hβ : β ≠ 0) {u w : ℝ} (h : c+k*u ≤ c+k*w) :
    (noise f X T c v β k w - noise f X T c v β k u)^2 =
      v^4/β^2*T^4*massErr f X (c+k*u) (c+k*w)^2 := by
  have e := discr_mass (f := f) (X := X) (T := T) h
  unfold noise
  rw [← mul_sub, ← e, mul_pow, div_pow, sq_abs]
  field_simp

/-- The loss of a bin in the units of the block. -/
theorem loss_place (hf : Continuous f) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hv : 0 < v) (hβ : β ≠ 0)
    (hk : k = 1/(v*T)) {u w : ℝ} (h : u < w) :
    n*binLossOf f X (c+k*u) (c+k*w) =
      β^2/v^3*cost (bias (shape f c v β k)) (noise f X T c v β k) u w := by
  have hk0 : 0 < k := hk ▸ by positivity
  have hlt : c+k*u < c+k*w := by have := mul_lt_mul_of_pos_left h hk0; linarith
  have hw : 0 < w-u := sub_pos.2 h
  rw [binLossOf_bias hf X hlt, bias_place (v := v) hf hk0 hβ h, cost, noise_sq hβ hlt.le,
    show c+k*w-(c+k*u) = k*(w-u) by ring, hn]
  generalize massErr f X _ _ = z
  subst hk
  field_simp

/-- The knots, the menu and the cost in the units of the block. -/
def knotsAt (P : Bins) (c k R : ℝ) : Set ℝ := {s | s ∈ Icc (-R) R ∧ SharpRisk.IsKnot P (c+k*s)}
def menuAt (S : Set ℝ) (c k : ℝ) : Set ℝ := {s | c+k*s ∈ S}
def costAt (f : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (c v β k u w : ℝ) : ℝ :=
  v^3/β^2*(n*sqErr f X P (c+k*u) (c+k*w))

theorem knot_menu (h : PartitionOn (· ∈ S) P) {x : ℝ} (hx : SharpRisk.IsKnot P x) : x ∈ S := by
  obtain ⟨e, he, rfl | rfl⟩ := hx
  exacts [(h.knots e he).1, (h.knots e he).2]

theorem can_patch (hf : Continuous f) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hv : 0 < v) (hβ : β ≠ 0)
    (hk : k = 1/(v*T)) {u w x : ℝ} (h : Can (menuAt S c k)
      (cost (bias (shape f c v β k)) (noise f X T c v β k)) u w x) :
    u < w ∧ ∃ C, Patch (· ∈ S) (c+k*u) (c+k*w) C ∧ n*lossOf f X C = β^2/v^3*x := by
  have hk0 : 0 < k := hk ▸ by positivity
  induction h with
  | @bin u w hu hw huw =>
    have := mul_lt_mul_of_pos_left huw hk0
    refine ⟨huw, {(c+k*u, c+k*w)}, Patch.singleton (by linarith) hu hw, ?_⟩
    rw [lossOf, Finset.sum_singleton]
    exact loss_place hf hT hn hv hβ hk huw
  | join _ _ h1 h2 =>
    obtain ⟨h1, C, hC, e1⟩ := h1
    obtain ⟨h2, D, hD, e2⟩ := h2
    have := mul_lt_mul_of_pos_left h1 hk0
    have := mul_lt_mul_of_pos_left h2 hk0
    refine ⟨h1.trans h2, C ∪ D, hC.append hD (by linarith) (by linarith), ?_⟩
    rw [hC.lossOf_append hD, mul_add, e1, e2, mul_add]

theorem Best.fit (h : Best f X S P) (hD : Dens f g) (hX : ∀ i, 0 ≤ X i) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hv : 0 < v) (hβ : β ≠ 0) (hk : k = 1/(v*T)) (h0 : 0 ≤ c-k*R)
    (h1 : c+k*R ≤ 1) (mesh : ∀ x, -R ≤ x → x+μ ≤ R → ∃ t, c+k*t ∈ S ∧ x ≤ t ∧ t ≤ x+μ)
    (first : ∃ a ∈ knotsAt P c k R, a ≤ -2) (last : ∃ a ∈ knotsAt P c k R, 2 ≤ a) :
    Fit (bias (shape f c v β k)) (noise f X T c v β k) (knotsAt P c k R) (menuAt S c k)
      (costAt f X P c v β k) R μ := by
  have hf := hD.cont
  have hk0 : 0 < k := hk ▸ by positivity
  have hP := h.valid.free
  have hn0 : 0 < n := by have : (0:ℝ) < n := hn ▸ by positivity
                         exact_mod_cast this
  have hb2 : 0 < β^2 := by positivity
  have hq : 0 < v^3/β^2 := by positivity
  have inside {s : ℝ} (hs : s ∈ Icc (-R) R) : 0 ≤ c+k*s ∧ c+k*s ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hs.1 hk0.le
    have := mul_le_mul_of_nonneg_left hs.2 hk0.le
    constructor <;> linarith
  have mon {a b : ℝ} (h : a < b) : c+k*a < c+k*b := by
    have := mul_lt_mul_of_pos_left h hk0; linarith
  have mon' {a b : ℝ} (h : a ≤ b) : c+k*a ≤ c+k*b := by
    have := mul_le_mul_of_nonneg_left h hk0.le; linarith
  refine ⟨?_, fun s hs => knot_menu h.valid hs.2, fun s hs => hs.1, mesh, ?_, ?_, ?_, first, last⟩
  · have hinj : Function.Injective fun s : ℝ => c+k*s := fun a b hab =>
      mul_left_cancel₀ hk0.ne' (add_left_cancel hab)
    exact ((finite_knots P).preimage hinj.injOn).subset fun s hs => hs.2
  · intro u hu w hw z hz huw hwz
    unfold costAt
    rw [← sqErr_add hf hP (inside hu.1).1 (mon huw).le (mon hwz).le (inside hz.1).2]; ring
  · intro u hu w hw huw p q hp hpq hq' hno
    have hlt := mon huw
    have iu := inside hu.1
    have iw := inside hw.1
    obtain ⟨m, hm⟩ := const_of_no_knot X hP (p := c+k*p) (q := c+k*q)
      (iu.1.trans (mon' hp)) ((mon' hq').trans iw.2) (fun x hx hxk => by
        have e : c+k*((x-c)/k) = x := by field_simp; ring
        have h1 : p < (x-c)/k := by rw [lt_div_iff₀ hk0]; linarith [hx.1]
        have h2 : (x-c)/k < q := by rw [div_lt_iff₀ hk0]; linarith [hx.2]
        have := hno _ ⟨⟨by linarith [hu.1.1], by linarith [hw.1.2]⟩, by rwa [e]⟩ h1
        linarith)
    have := split_square hf hlt (mon' hp) (mon' hpq) (mon' hq') (hist_int X hP iu.1 hlt.le iw.2)
      (hist_sq_int X hP iu.1 hlt.le iw.2) hm
    rw [knot_integral hD hn0 hX hP hlt.le hu.2 hw.2] at this
    have h5 := mul_le_mul_of_nonneg_left this (show 0 ≤ v^3/β^2*n by positivity)
    unfold costAt sqErr
    rw [← mul_assoc]
    refine le_trans (le_of_eq ?_) h5
    rcases hpq.eq_or_lt with rfl | hpq
    · rw [bias_self, bias_self, noise_sq hβ hlt.le,
        show c+k*w-(c+k*u) = k*(w-u) by ring, hn]
      generalize massErr f X _ _ = z
      have : 0 < w-u := sub_pos.2 huw
      subst hk
      field_simp
      ring
    · rw [bias_place (v := v) hf hk0 hβ hpq, noise_sq hβ hlt.le,
        show c+k*w-(c+k*u) = k*(w-u) by ring, hn]
      generalize massErr f X _ _ = z
      have : 0 < w-u := sub_pos.2 huw
      subst hk
      field_simp
  · intro u hu w hw x huw hx
    obtain ⟨-, C, hC, e⟩ := can_patch hf hT hn hv hβ hk hx
    have := h.replace hf (inside hu.1).1 (mon huw) (inside hw.1).2 hu.2 hw.2 hC
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)) hq.le
    unfold costAt
    refine h5.trans_eq ?_
    rw [e]
    field_simp

end OracleCount.MenuOrder
