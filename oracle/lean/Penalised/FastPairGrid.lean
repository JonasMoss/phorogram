module
public import Penalised.FastGrid
import Mathlib.Tactic

/-! A common fine grid for shared knots and independent dyadic length grids. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme
open Set Real
open scoped Classical

abbrev Duo := Cell × Cell
abbrev Cuts := ℝ × ℝ × ℝ

def fits (z : Duo) (e : Cuts) :=
  z.1.covers e.1 e.2.1 ∧ z.2.covers e.2.1 e.2.2

def short (w u : ℝ) (e : Cuts) :=
  0 ≤ e.1 ∧ e.2.2 ≤ 1 ∧ w ≤ e.2.1-e.1 ∧ e.2.1-e.1 ≤ u ∧
    w ≤ e.2.2-e.2.1 ∧ e.2.2-e.2.1 ≤ u

variable {w u : ℝ} {K N : ℕ}

private theorem scale {d : ℝ} (hl : w ≤ d) (hh : d < 2^N*w) :
    ∃ i < N, 2^i*w ≤ d ∧ d < 2^(i+1)*w := by
  induction N with
  | zero => simp at hh; linarith
  | succ N ih =>
    rcases lt_or_ge d (2^N*w) with h|h
    · obtain ⟨i,hi,ha,hb⟩ := ih h
      exact ⟨i,by omega,ha,hb⟩
    exact ⟨N,by omega,h,hh⟩

private def step (w : ℝ) (K i : ℕ) := 2^i*w/K
private def len (w : ℝ) (K : ℕ) (v : ℕ × ℕ) := v.2 * step w K v.1
private def sides (N K : ℕ) := Finset.range N ×ˢ Finset.range (2*K)

private theorem side (hw : 0 < w) (hk : 4 ≤ K) (hu : u < 2^N*w)
    {d y : ℝ} (hl : w ≤ d) (hh : d ≤ u) (hy : y ≤ d) (hy' : d ≤ y+w/K) :
    ∃ v ∈ sides N K, let s := step w K v.1
                     let t := len w K v
                     t ≤ y ∧ y ≤ t+s ∧ w ≤ 2*t ∧ t ≤ u ∧ w/K ≤ s ∧ K*s ≤ 2*t := by
  obtain ⟨i,hi,h1,h2⟩ := scale hl (hh.trans_lt hu)
  have hK : (4:ℝ) ≤ K := by exact_mod_cast hk
  have hkp : 0 < (K:ℝ) := by linarith
  let s := step w K i
  have hs : 0 < s := by unfold s step; positivity
  have he : K*s = 2^i*w := mul_div_cancel₀ _ hkp.ne'
  have hw' : w ≤ 2^i*w := le_mul_of_one_le_left hw.le (one_le_pow₀ (by norm_num))
  have hs' : w/K ≤ s := (div_le_iff₀ hkp).mpr (by linarith)
  have hs4 : 4*s ≤ 2^i*w := by nlinarith
  let j := ⌊y/s⌋₊
  have hj : j*s ≤ y := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg (by linarith) hs.le))
  have hj' := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (y/s))
  change y < ((j:ℝ)+1)*s at hj'
  rw [pow_succ] at h2
  have hjk : j < 2*K := by
    have : (j:ℝ) < 2*K := by apply lt_of_mul_lt_mul_right _ hs.le; linarith
    exact_mod_cast this
  refine ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hjk⟩,
    hj,?_,?_,hj.trans (hy.trans hh),hs',?_⟩
  all_goals simp only [len]; unfold s at *; linarith

private def make (p₀ w : ℝ) (K : ℕ) (v : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) : Duo :=
  let p := p₀+v.1*(w/K)
  let q := p+w/K
  let a := p-len w K v.2.1
  let b := q+len w K v.2.2
  (⟨max 0 (a-step w K v.2.1.1),a,p,q⟩,⟨p,q,b,min 1 (b+step w K v.2.2.1)⟩)

private theorem valid_of {z : Cell} {s : ℝ} (hk : 4 ≤ K)
    (hp : 0 ≤ z.p) (ha : z.p ≤ z.a) (hb : z.b ≤ z.q) (hq : z.q ≤ 1)
    (hw : w ≤ 2*(z.b-z.a)) (hu : z.b-z.a ≤ u)
    (hs : z.a-z.p ≤ s) (ht : z.q-z.b ≤ s) (he : K*s ≤ 2*(z.b-z.a)) :
    z.valid w u K := by
  have hK : (4:ℝ) ≤ K := by exact_mod_cast hk
  have hs0 : 0 ≤ s := by linarith
  have h4 : 4*s ≤ 2*(z.b-z.a) := by nlinarith
  exact ⟨hp,ha,hb,hq,hw,by linarith,by linarith,
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg K)).trans he,
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg K)).trans he⟩

set_option maxHeartbeats 600000 in
/-- Offset the shared-knot grid at the start of the target window.
The two outer endpoints can still range outside the window. -/
theorem pair_grid_local {p₀ q₀ : ℝ} (hw : 0 < w) (hk : 4 ≤ K) (hu : u < 2^N*w)
    (hp₀ : 0 ≤ p₀) (hpq : p₀ ≤ q₀) :
    ∃ D : Finset Duo, (D.card : ℝ) ≤ 4*N^2*K^3*((q₀-p₀)/w+1) ∧
      (∀ z ∈ D, z.1.valid w u K ∧ z.2.valid w u K ∧ z.1.b ≤ z.2.a) ∧
      ∀ e, short w u e → e.2.1 ∈ Icc p₀ q₀ → ∃ z ∈ D, fits z e := by
  let A := Finset.range (⌊(q₀-p₀)/(w/K)⌋₊+1) ×ˢ sides N K ×ˢ sides N K
  let P := fun z : Duo => z.1.valid w u K ∧ z.2.valid w u K ∧ z.1.b ≤ z.2.a
  have hK : (4:ℝ) ≤ K := by exact_mod_cast hk
  have hkp : 0 < (K:ℝ) := by linarith
  let s := w/(K:ℝ)
  have hs : 0 < s := by unfold s; positivity
  have hlen := sub_nonneg.mpr hpq
  refine ⟨(A.image (make p₀ w K)).filter P,?_,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  · refine (Nat.cast_le.mpr ((Finset.card_filter_le _ P).trans Finset.card_image_le)).trans ?_
    have hc : ((⌊(q₀-p₀)/s⌋₊:ℝ)+1) ≤ K*((q₀-p₀)/w+1) := by
      have hf := Nat.floor_le (show 0 ≤ (q₀-p₀)/s by positivity)
      rw [show (q₀-p₀)/s = K*((q₀-p₀)/w) by unfold s; field_simp] at hf ⊢
      linarith
    unfold A sides
    simp only [Finset.card_product,Finset.card_range,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    ring
  rintro ⟨l,t,r⟩ ⟨hl,hr,hl1,hl2,hr1,hr2⟩ ht
  dsimp only at *
  let i := ⌊(t-p₀)/s⌋₊
  let p := p₀+i*s
  have h0 : 0 ≤ p := add_nonneg hp₀ (mul_nonneg (Nat.cast_nonneg _) hs.le)
  let q := p+s
  have hp : p ≤ t := by
    have h : (i:ℝ)*s ≤ t-p₀ := (le_div_iff₀ hs).mp
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hs.le))
    unfold p
    linarith
  have hq : t ≤ q := by
    have h : t-p₀ < ((i:ℝ)+1)*s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
    unfold q p
    linarith
  have hi : i < ⌊(q₀-p₀)/s⌋₊+1 := Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub ht.2 le_rfl) hs.le))
  have he : q = p+w/K := rfl
  obtain ⟨v,hv,hv'⟩ := side hw hk hu hl1 hl2 (y := p-l) (by linarith) (by linarith)
  obtain ⟨u',hu',hu''⟩ := side hw hk hu hr1 hr2 (y := r-q) (by linarith) (by linarith)
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := hv'
  obtain ⟨u1,u2,u3,u4,u5,u6⟩ := hu''
  let a := p-len w K v
  let b := q+len w K u'
  have ha : p-a = len w K v := by unfold a; ring
  have hb : b-q = len w K u' := by unfold b; ring
  have hL : max 0 (a-step w K v.1) ≤ l := max_le hl (by linarith)
  have hR : r ≤ min 1 (b+step w K u'.1) := le_min hr (by linarith)
  have hmem : (i,v,u') ∈ A := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hi,Finset.mem_product.mpr ⟨hv,hu'⟩⟩
  refine ⟨make p₀ w K (i,v,u'),Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hmem,?_⟩,?_⟩
  · let L : Cell := ⟨max 0 (a-step w K v.1),a,p,q⟩
    let R : Cell := ⟨p,q,b,min 1 (b+step w K u'.1)⟩
    refine ⟨valid_of (z := L) (s := step w K v.1) hk (le_max_left _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      valid_of (z := R) (s := step w K u'.1) hk ?_ ?_ ?_ (min_le_left _ _) ?_ ?_ ?_ ?_ ?_,hp.trans hq⟩
    all_goals dsimp only [L,R]; linarith [le_max_right (0:ℝ) (a-step w K v.1),
      min_le_right (1:ℝ) (b+step w K u'.1),h0]
  · exact ⟨⟨hL,show l ≤ a by linarith,hp,hq⟩,⟨hp,hq,show b ≤ r by linarith,hR⟩⟩

theorem pair_card_unit (hw : 0 < w) (hw1 : w ≤ 1) (N K : ℕ) :
    4*(N:ℝ)^2*K^3*(((1:ℝ)-0)/w+1) ≤ 8*(N:ℝ)^2*K^3/w := by
  rw [sub_zero,le_div_iff₀ hw,mul_assoc (4*(N:ℝ)^2*K^3),add_mul,div_mul_cancel₀ _ hw.ne']
  have h := mul_le_mul_of_nonneg_left hw1 (show 0 ≤ 4*(N:ℝ)^2*K^3 by positivity)
  linarith only [h]

theorem pair_grid (hw : 0 < w) (hw1 : w ≤ 1) (hk : 4 ≤ K) (hu : u < 2^N*w) :
    ∃ D : Finset Duo, (D.card : ℝ) ≤ 8*N^2*K^3/w ∧
      (∀ z ∈ D, z.1.valid w u K ∧ z.2.valid w u K ∧ z.1.b ≤ z.2.a) ∧
      ∀ e, short w u e → ∃ z ∈ D, fits z e := by
  obtain ⟨D,hd,hv,hc⟩ := pair_grid_local hw hk hu (le_refl (0:ℝ)) zero_le_one
  refine ⟨D,hd.trans ?_,hv,fun e he => hc e he ?_⟩
  · exact pair_card_unit hw hw1 N K
  · obtain ⟨hl,hr,h₁,_,h₂,_⟩ := he
    constructor <;> linarith

end OracleCount.Penalised.Extreme
