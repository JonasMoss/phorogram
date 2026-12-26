module
public import Penalised.FastModulus
import Mathlib.Tactic

/-! A dyadic inward cover of short real bins. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme
open Set Real
open scoped Classical

structure Cell where
  p : ℝ
  a : ℝ
  b : ℝ
  q : ℝ

def Cell.covers (z : Cell) (l r : ℝ) :=
  z.p ≤ l ∧ l ≤ z.a ∧ z.b ≤ r ∧ r ≤ z.q

def Cell.valid (z : Cell) (w u K : ℝ) :=
  0 ≤ z.p ∧ z.p ≤ z.a ∧ z.b ≤ z.q ∧ z.q ≤ 1 ∧
  w ≤ 2*(z.b-z.a) ∧ z.q-z.p ≤ 3*u ∧ z.q-z.p ≤ 4*(z.b-z.a) ∧
  K*(z.a-z.p) ≤ 2*(z.b-z.a) ∧ K*(z.q-z.b) ≤ 2*(z.b-z.a)

private def gridCell (s : ℝ) (v : ℕ × ℕ) : Cell :=
  let p := v.1*s
  let b := ((v.1+v.2 : ℕ):ℝ)*s
  ⟨p,p+s,b,min 1 (b+s)⟩

variable {w u l r : ℝ} {K : ℕ}

private theorem layer (hw : 0 < w) (hu : w ≤ u) (hu1 : u ≤ 1) (hk : 4 ≤ K) :
    ∃ D : Finset Cell, (D.card : ℝ) ≤ 6*K^2/w ∧
      (∀ z ∈ D, z.valid w u K) ∧
      ∀ l r : ℝ, 0 ≤ l → r ≤ 1 → w ≤ r-l → r-l < 2*w →
        ∃ z ∈ D, z.covers l r := by
  have hk' : (4:ℝ) ≤ K := by exact_mod_cast hk
  have hkp : 0 < (K:ℝ) := by linarith
  let s := w/K
  have hs : 0 < s := by unfold s; positivity
  have hks : K*s = w := mul_div_cancel₀ _ hkp.ne'
  have hs4 : 4*s ≤ w := by nlinarith
  let A := Finset.range ⌈1/s⌉₊ ×ˢ Finset.range (2*K+1)
  refine ⟨(A.image (gridCell s)).filter (fun z => z.valid w u K), ?_,
    fun z hz => (Finset.mem_filter.mp hz).2, ?_⟩
  · have hcard := (Finset.card_filter_le (s := A.image (gridCell s))
        (fun z => z.valid w u K)).trans Finset.card_image_le
    refine (Nat.cast_le.mpr hcard).trans ?_
    unfold A
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
    push_cast
    have hceil : (⌈1/s⌉₊:ℝ) ≤ 2/s := by
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/s)).le.trans ?_
      field_simp
      linarith
    refine (mul_le_mul hceil (show 2*(K:ℝ)+1 ≤ 3*K by linarith)
      (by positivity) (by positivity)).trans ?_
    unfold s
    apply le_of_eq
    field_simp
    ring
  intro l r hl hr hd he
  let i := ⌊l/s⌋₊
  let j := ⌊r/s⌋₊
  have hi : i*s ≤ l := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  have hj : j*s ≤ r := (le_div_iff₀ hs).mp (Nat.floor_le
    (div_nonneg (by linarith) hs.le))
  have hi' : l < ((i:ℝ)+1)*s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  have hj' : r < ((j:ℝ)+1)*s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  have hij : i ≤ j := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hs.le)
  have him : i < ⌈1/s⌉₊ := Nat.lt_ceil.mpr ((lt_div_iff₀ hs).mpr (by linarith))
  have hjm : j < i + 2*K + 1 := by
    have : (j:ℝ) < i + 2*(K:ℝ) + 1 := by
      apply lt_of_mul_lt_mul_right _ hs.le
      linarith
    exact_mod_cast this
  have hm : (i,j-i) ∈ A := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr him,Finset.mem_range.mpr (by omega)⟩
  refine ⟨gridCell s (i,j-i), Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm, ?_⟩, ?_⟩
  · simp only [Cell.valid, gridCell, Nat.add_sub_of_le hij]
    have hmin := min_le_right (1:ℝ) (j*s+s)
    refine ⟨by positivity, by linarith, le_min (by linarith) (by linarith),
      min_le_left _ _, by linarith, by linarith, by linarith, by linarith, ?_⟩
    linarith [mul_le_mul_of_nonneg_left hmin hkp.le]
  · simp only [Cell.covers, gridCell, Nat.add_sub_of_le hij]
    exact ⟨hi, by linarith, hj, le_min hr (by linarith)⟩

/-- No factor depending on the number of dyadic scales. -/
theorem dyadic_grid (hw : 0 < w) (hu : u ≤ 1) (hk : 4 ≤ K) :
    ∃ D : Finset Cell, (D.card : ℝ) ≤ 12*K^2/w ∧
      (∀ z ∈ D, z.valid w u K) ∧
      ∀ l r : ℝ, 0 ≤ l → r ≤ 1 → w ≤ r-l → r-l ≤ u →
        ∃ z ∈ D, z.covers l r := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (u/w) (by norm_num : (1:ℝ) < 2)
  induction N generalizing w with
  | zero =>
    rw [pow_zero,div_lt_one hw] at hN
    exact ⟨∅,by simp; positivity,by simp,fun l r _ _ h h' => by linarith⟩
  | succ N ih =>
    by_cases h : w ≤ u
    · obtain ⟨A,ha,hav,hac⟩ := layer hw h hu hk
      have ht : u/(2*w) < 2^N := by
        rw [pow_succ, div_lt_iff₀ hw] at hN
        rw [div_lt_iff₀ (by positivity : 0 < 2*w)]
        linarith
      obtain ⟨B,hb,hbv,hbc⟩ := ih (by positivity : 0 < 2*w) ht
      refine ⟨A ∪ B, ?_, ?_, ?_⟩
      · have hc := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_union_le A B)
        rw [Nat.cast_add] at hc
        exact hc.trans ((add_le_add ha hb).trans_eq (by ring))
      · intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · exact hav z hz
        obtain ⟨a,b,c,d,e,f⟩ := hbv z hz
        exact ⟨a,b,c,d,by linarith,f⟩
      · intro l r hl hr hd he
        rcases lt_or_ge (r-l) (2*w) with h'|h'
        · obtain ⟨z,hz,hc⟩ := hac l r hl hr hd h'
          exact ⟨z,Finset.mem_union_left _ hz,hc⟩
        obtain ⟨z,hz,hc⟩ := hbc l r hl hr h' he
        exact ⟨z,Finset.mem_union_right _ hz,hc⟩
    · exact ⟨∅,by simp; positivity,by simp,fun l r _ _ h' h'' => by linarith⟩

end OracleCount.Penalised.Extreme
