module
public import GridCounts.StableTollMiddle
import Mathlib.Tactic

/-! # A rate gap forces savings on both sides of a common cut

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the count law on the first half and the full window. Subtraction
controls the signed suffix lengths, even for the random cut.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}
variable {u h ε q L t : ℝ} {k K : ℕ} {p : Path × Path}

theorem stable_toll_split (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u →
      ∀ h : ℝ, 0 < h → h < 1 →
      16*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
      let n := m*k
      let L := (n:ℝ)*u
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*(n+n:ℕ)) x j →
          BestPath S (fee (linePath p) id 0) x j →
          ∃ i, 0 < i ∧ i < j ∧
            v*(4*ε*L*t) < tollLocal S (linePath p) x 0 i (-v) + tollLocal S (linePath p) x 0 i v ∧
            v*(4*ε*L*t) < tollLocal S (linePath p) x i j (-v) + tollLocal S (linePath p) x i j v := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨M,_,hm⟩ := stable_toll_middle hε hq'
  filter_upwards [stable_bridge_uniform hε hq',eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)] with m he hm' hM
  filter_upwards [he,hm,self_mem_nhdsWithin] with u he hm hu k hl h hh hh' hd n L t S v
  change 0 < u at hu
  have hk : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left ((Nat.cast_pos.mpr hm').trans_le hl) hu.le)
  have hn : 0 < n := Nat.mul_pos hm' hk
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := by unfold L; positivity
  have hM' : M ≤ L := by
    have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
    unfold L n
    rw [Nat.cast_mul,mul_assoc]
    exact hM.trans (le_mul_of_one_le_right (by positivity) (hm₁.trans hl))
  have hl' : (m:ℝ) ≤ ((k+k:ℕ):ℝ)*u := by
    rw [Nat.cast_add,add_mul]
    exact hl.trans (le_add_of_nonneg_right (by positivity))
  have hsmall : |h| < 1 := (abs_of_pos hh).trans_lt hh'
  obtain ⟨E,hE,h₁⟩ := he k hl
  obtain ⟨F,hF,h₂⟩ := he (k+k) hl'
  simp only [Nat.mul_add,Nat.cast_add,add_mul] at h₂
  obtain ⟨G,hG,h₃⟩ := hm n hM' h hsmall.le
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans
    ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp₁,hp'⟩ := not_or.mp hp
  obtain ⟨hp₂,hp₃⟩ := not_or.mp hp'
  obtain ⟨z,hy,hz,hx'⟩ := h₃ p hp₃
  obtain ⟨i,hi,hij,hxi⟩ := hx' hx ox
  obtain ⟨y,hy,oy,c,hc,hyc,hy'⟩ := hy
  obtain ⟨w,hw,ow,d,hd',hwd,hw'⟩ := hz
  have hgap (β : ℝ) (hβ : |β| < 1) (a : ℕ) (ha : a ≤ lineBins (n+n) u β p)
      (hc : |(a:ℝ) - lineBins n u β p| ≤ ε*L*t) :
      |(a:ℝ) - bridgeRate u β*L*t| ≤ 2*ε*L*t ∧
      |(↑(lineBins (n+n) u β p - a):ℝ) - bridgeRate u β*L*t| ≤ 4*ε*L*t := by
    obtain ⟨_,hb⟩ := bridgeOpt_attained hn hu β p
    obtain ⟨_,hb'⟩ := bridgeOpt_attained (Nat.add_pos_left hn n) hu β p
    have he₁ := abs_le.mp (h₁ p hp₁ hb hβ)
    have he₂ := abs_le.mp (h₂ p hp₂ hb' hβ)
    rw [Nat.cast_sub ha]
    have hc' := abs_le.mp hc
    unfold t L n at *
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [he₁,he₂,hc']
  obtain ⟨hy₁,hy₂⟩ := hgap (-h) (by rwa [abs_neg]) c hc hy'
  obtain ⟨hw₁,hw₂⟩ := hgap h hsmall d hd' hw'
  rw [mul_sub] at hd
  change 16*ε < bridgeRate u (-h) - bridgeRate u h at hd
  have hbig := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hd hL) ht
  have h₄ : 8*ε*L*t < (c:ℝ) - d := by
    linarith only [hbig,(abs_le.mp hy₁).1,(abs_le.mp hw₁).2,mul_pos (mul_pos hε hL) ht]
  have h₅ : 8*ε*L*t < (↑(lineBins (n+n) u (-h) p - c):ℝ) - ↑(lineBins (n+n) u h p - d) := by
    linarith only [hbig,(abs_le.mp hy₂).1,(abs_le.mp hw₂).2]
  have hv : 0 < linePrice u h := by unfold linePrice; positivity
  have hf := sampleSites_finite 0 0 (u*(n+n:ℕ)) hu
  rw [show linePrice u (-h) = -linePrice u h by unfold linePrice; ring] at oy
  have hxy := hyc.trans hxi.symm
  have hxw := hwd.trans hxi.symm
  have hprice : v = 2*linePrice u h := by unfold v linePrice; ring
  refine ⟨i,hi,hij,?_,?_⟩ <;> rw [hprice]
  · have he := hx.toll_segment_gap hf hy hw oy ow (Nat.zero_le i) hij.le (Nat.zero_le c) hc
      (hy.left.trans hx.left.symm) hxy (Nat.zero_le d) hd' (hw.left.trans hx.left.symm) hxw
    rw [Nat.sub_zero,Nat.sub_zero] at he
    exact lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_left h₄ hv]) he
  · exact lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_left h₅ hv])
      (hx.toll_segment_gap hf hy hw oy ow hij.le le_rfl hc le_rfl
        hxy (hy.right.trans hx.right.symm) hd' le_rfl hxw (hw.right.trans hx.right.symm))

end OracleCount.GridCone
