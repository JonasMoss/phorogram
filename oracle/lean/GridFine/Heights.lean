module

public import GridFine.Comb
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Lemma D2(a). The multiples of v meet the strip (0,h) modulo one with the
expected frequency h, unless v is very close to a fraction with denominator
at most 4/h. -/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- The hits of a comb with r teeth in K rounds. Either the comb is finer than
the strip, or it moves by at least four teeth. -/
theorem comb_hits {v h θ : ℝ} {p r : ℤ} (a : ℤ) {K : ℕ} (hh0 : 0 < h) (hh : h ≤ 1/4) (hr : 0 < r)
    (hpr : IsCoprime p r) (hv : v*r = p+θ) (hθ : |θ| ≤ h/4)
    (hc : 1 ≤ r*h/2 ∨ 4 ≤ r*K*|θ|) : r*K*h/32 ≤ ((hits h v a (r*K)).card:ℝ) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hh1 : h ≤ 1 := by linarith
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  rcases le_or_gt 1 (r*h/2) with hf|hf
  · -- every round has at least r h/4 hits
    let A (k : ℤ) : Finset ℤ := Ico ⌈r*(h/4-v*a-θ*k)⌉ ⌈r*(h/4-v*a-θ*k)+r*h/2⌉
    let S := ((Ico (0:ℤ) K).sigma A).image fun x => (x.2,x.1)
    have hS : S.card = ∑ k ∈ Ico (0:ℤ) K, (A k).card := by
      rw [card_image_of_injective,card_sigma]
      rintro ⟨x,y⟩ ⟨x',y'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      rfl
    have h1 := card_pairs_le (K := K) (a := a) hr hpr hv hh1 S (by
      intro s hs
      obtain ⟨⟨k,m⟩,hx,rfl⟩ := mem_image.mp hs
      obtain ⟨hk,hm⟩ := mem_sigma.mp hx
      obtain ⟨hk0,hk1⟩ := mem_Ico.mp hk
      refine ⟨hk0,hk1,fun t ht ht' => ?_⟩
      obtain ⟨h2,h3⟩ := mem_ints hm
      simp only at h2 h3 ht ht' ⊢
      have h4 : h/4-v*a-θ*k ≤ m/r := by rw [le_div_iff₀ hr']; linarith
      have h5 : (m:ℝ)/r < h/4-v*a-θ*k+h/2 := by rw [div_lt_iff₀ hr']; linarith
      have h6 : |θ*(t-k)| < h/4 := by
        rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ t-k)]
        calc _ ≤ h/4*(t-k) := mul_le_mul_of_nonneg_right hθ (by linarith)
          _ < h/4*1 := mul_lt_mul_of_pos_left (by linarith) (by linarith)
          _ = _ := mul_one _
      have h7 := abs_lt.mp h6
      constructor <;> linarith [h7.1,h7.2])
    refine le_trans ?_ (Nat.cast_le.mpr h1)
    rw [hS]
    push_cast
    have h2 : ∑ _ ∈ Ico (0:ℤ) K, r*h/4 ≤ ∑ k ∈ Ico (0:ℤ) K, ((A k).card:ℝ) :=
      sum_le_sum fun k _ => (by linarith [card_ints (a := r*(h/4-v*a-θ*k)) hf])
    rw [sum_const,Int.card_Ico,nsmul_eq_mul] at h2
    simp only [sub_zero,Int.toNat_natCast] at h2
    refine le_trans ?_ h2
    have : 0 ≤ (K:ℝ)*(r*h) := by positivity
    linarith
  · have hm4 := hc.resolve_left (not_le.mpr hf)
    set δ := |θ| with hδ
    have hδ0 : 0 < δ := by
      refine (abs_nonneg θ).lt_of_ne fun h0 => ?_
      rw [← hδ] at h0
      rw [← h0,mul_zero] at hm4
      linarith
    have hθ0 : θ ≠ 0 := abs_pos.mp hδ0
    let b := r*(h/2-v*a) - max θ 0*(r*K/2)
    let t (m : ℤ) : ℝ := (h/2-v*a-m/r)/θ
    let L := h/(2*δ)-1
    have hu : 2 ≤ h/(2*δ) := by rw [le_div_iff₀ (by positivity)]; linarith
    let M := Ico ⌈b⌉ ⌈b+r*K*δ/2⌉
    let A (m : ℤ) : Finset ℤ := Ico ⌈t m⌉ ⌈t m+L⌉
    have ht (m) (hm : m ∈ M) : 0 ≤ t m ∧ t m ≤ K/2 := by
      obtain ⟨h2,h3⟩ := mem_ints hm
      have e : r*(h/2-v*a-m/r) = r*(h/2-v*a) - m := by field_simp
      unfold t
      rcases lt_or_gt_of_ne hθ0 with hn|hp
      · have hb : b = r*(h/2-v*a) := by simp only [b]; rw [max_eq_right hn.le]; ring
        have hδn : δ = -θ := abs_of_neg hn
        rw [hb] at h2 h3
        constructor
        · apply div_nonneg_of_nonpos _ hn.le
          by_contra! hc
          have := mul_pos hr' hc
          linarith
        · rw [div_le_iff_of_neg hn]
          refine le_of_mul_le_mul_left ?_ hr'
          rw [e]
          rw [hδn] at h3
          linarith
      · have hδp : δ = θ := abs_of_pos hp
        have hb : b = r*(h/2-v*a) - r*K*δ/2 := by simp only [b]; rw [max_eq_left hp.le,hδp]; ring
        rw [hb] at h2 h3
        constructor
        · apply div_nonneg _ hp.le
          by_contra! hc
          have := mul_neg_of_pos_of_neg hr' hc
          linarith
        · rw [div_le_iff₀ hp]
          refine le_of_mul_le_mul_left ?_ hr'
          rw [e]
          rw [hδp] at h2
          linarith
    let S := (M.sigma A).image fun x => (x.1,x.2)
    have hS : S.card = ∑ m ∈ M, (A m).card := by
      rw [card_image_of_injective,card_sigma]
      rintro ⟨x,y⟩ ⟨x',y'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      rfl
    have hKδ : h/(2*δ) ≤ K/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : 4*h ≤ r*h*(K*δ) := by
        calc 4*h ≤ r*K*δ*h := mul_le_mul_of_nonneg_right hm4 hh0.le
          _ = _ := by ring
      have h3 : r*h*(K*δ) ≤ 2*(K*δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h1 := card_pairs_le (K := K) (a := a) hr hpr hv hh1 S (by
      intro s hs
      obtain ⟨⟨m,k⟩,hx,rfl⟩ := mem_image.mp hs
      obtain ⟨hm,hk⟩ := mem_sigma.mp hx
      obtain ⟨h2,h3⟩ := mem_ints hk
      obtain ⟨h4,h5⟩ := ht m hm
      simp only at h2 h3 h4 h5 ⊢
      refine ⟨?_,?_,fun x hx hx' => ?_⟩
      · have : (0:ℝ) ≤ k := h4.trans h2
        exact_mod_cast this
      · have : (k:ℝ) < K := by linarith
        exact_mod_cast this
      · have e : v*a+m/r+θ*x = h/2+θ*(x-t m) := by
          have : θ*t m = h/2-v*a-m/r := by unfold t; field_simp
          linarith
        have h6 : |θ*(x-t m)| < h/2 := by
          rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ x-t m)]
          calc _ < δ*(h/(2*δ)) := mul_lt_mul_of_pos_left (by linarith) hδ0
            _ = _ := by field_simp
        have h7 := abs_lt.mp h6
        rw [e]
        constructor <;> linarith [h7.1,h7.2])
    refine le_trans ?_ (Nat.cast_le.mpr h1)
    rw [hS]
    push_cast
    have h2 : ∑ _ ∈ M, h/(8*δ) ≤ ∑ m ∈ M, ((A m).card:ℝ) := sum_le_sum fun m _ => by
      have h3 := card_ints (a := t m) (x := L) (by linarith)
      have e : h/(8*δ) = h/(2*δ)/4 := by field_simp; norm_num
      rw [e]
      linarith
    rw [sum_const,nsmul_eq_mul] at h2
    refine le_trans ?_ h2
    have h3 := card_ints (a := b) (x := r*K*δ/2) (by linarith)
    calc _ = r*K*δ/2/2*(h/(8*δ)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

/-- A height is bad when it is close to a fraction with small denominator. -/
def BadHeight (h W v : ℝ) : Prop :=
  ∃ r p : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ 4/h ∧ 1 ≤ p ∧ |v*r-p| < 32/(r*(h*W))

/-- Lemma D2(a), for multiples of v and of -v. The conditions h W ≥ 32 and
v W ≥ 16 are the ones called "h W ≥ C, ν W ≥ C" in the note. -/
theorem height_hits {h W v : ℝ} (hh0 : 0 < h) (hh : h ≤ 1/4) (hW : 32 ≤ h*W) (hvW : 16 ≤ v*W)
    (hb : ¬ BadHeight h W v) (a : ℤ) {N : ℕ} (hN : W ≤ 2*N) :
    h*W/100 ≤ ((hits h v a N).card:ℝ) ∧ h*W/100 ≤ ((hits h (-v) a N).card:ℝ) := by
  have hW0 : 0 < W := by by_contra! hc; nlinarith
  have hv0 : 0 < v := by by_contra! hc; nlinarith
  have h4h : 1 ≤ 4/h := by rw [le_div_iff₀ hh0]; linarith
  have hn0 : 0 < ⌊4/h⌋₊ := Nat.floor_pos.mpr h4h
  obtain ⟨q,hq,hqd⟩ := Real.exists_rat_abs_sub_le_and_den_le v hn0
  set r := q.den with hr
  have hr0 : 0 < r := q.den_pos
  have hr' : (0:ℝ) < r := by exact_mod_cast hr0
  have hr4 : (r:ℝ) ≤ 4/h := (Nat.cast_le.mpr hqd).trans (Nat.floor_le (by positivity))
  have hrh : (r:ℝ)*h ≤ 4 := (le_div_iff₀ hh0).mp hr4
  let θ := v*r-q.num
  have hqr : (q:ℝ)*r = q.num := by
    exact_mod_cast Rat.mul_den_eq_num q
  have hθ : |θ| ≤ h/4 := by
    have h1 : θ = (v-q)*r := by unfold θ; rw [sub_mul,hqr]
    rw [h1,abs_mul,abs_of_pos hr']
    have h2 : 4/h < (⌊4/h⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
    calc _ ≤ 1/(((⌊4/h⌋₊:ℝ)+1)*r)*r := mul_le_mul_of_nonneg_right hq hr'.le
      _ = 1/((⌊4/h⌋₊:ℝ)+1) := by field_simp
      _ ≤ 1/(4/h) := one_div_le_one_div_of_le (by positivity) h2.le
      _ = _ := by field_simp
  have hcop : IsCoprime q.num (r:ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
  let K := N/r
  have hKN : r*K ≤ N := Nat.mul_div_le N r
  have hK : (N:ℝ)-r ≤ r*K := by
    have h1 := Nat.lt_mul_div_succ N hr0
    have h2 : (N:ℝ) < r*(K+1) := by exact_mod_cast h1
    linarith
  have hrW : (r:ℝ) ≤ W/8 := by
    refine hr4.trans ?_
    rw [div_le_iff₀ hh0]; linarith
  have hK2 : 3*W/8 ≤ r*K := by linarith
  have hc : 1 ≤ ((r:ℤ):ℝ)*h/2 ∨ 4 ≤ ((r:ℤ):ℝ)*K*|θ| := by
    rw [Int.cast_natCast]
    rcases le_or_gt 1 ((r:ℝ)*h/2) with h1|h1
    · exact .inl h1
    right
    have hδ : 16/W ≤ |θ| := by
      have hnum : 0 ≤ q.num := by
        by_contra! hneg
        have h2 : (q.num:ℝ) ≤ -1 := by exact_mod_cast (by omega : q.num ≤ -1)
        have h3 := (abs_le.mp hθ).2
        have h4 : 0 < v*r := by positivity
        unfold θ at h3
        linarith
      rcases hnum.eq_or_lt with h0|hpos
      · have hq0 : q = 0 := Rat.zero_of_num_zero h0.symm
        have hr1 : r = 1 := by rw [hr,hq0]; rfl
        have : θ = v := by unfold θ; rw [hr1,← h0]; simp
        rw [this,abs_of_pos hv0,div_le_iff₀ hW0]; exact hvW
      · by_contra! hlt
        refine hb ⟨r,q.num.toNat,hr0,hr4,by omega,?_⟩
        have e : ((q.num.toNat:ℕ):ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hnum
        rw [e]
        refine hlt.trans_le ?_
        rw [div_le_div_iff₀ hW0 (by positivity)]
        calc 16*(r*(h*W)) = 16*W*(r*h) := by ring
          _ ≤ 16*W*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
    calc (4:ℝ) ≤ 3*W/8*(16/W) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul hK2 hδ (by positivity) (by positivity)
  have hfin {u : ℝ} (h1 : ((r:ℤ):ℝ)*K*h/32 ≤ ((hits h u a (r*K)).card:ℝ)) :
      h*W/100 ≤ ((hits h u a N).card:ℝ) := by
    refine le_trans ?_ (h1.trans (Nat.cast_le.mpr (card_le_card
        (hits_mono (by exact_mod_cast hKN)))))
    rw [Int.cast_natCast]
    have h2 := mul_le_mul_of_nonneg_right hK2 hh0.le
    have : 0 < h*W := by positivity
    linarith
  constructor
  · exact hfin (comb_hits (θ := θ) a hh0 hh (by exact_mod_cast hr0) hcop
      (by unfold θ; push_cast; ring) hθ hc)
  · refine hfin (comb_hits (p := -q.num) (θ := -θ) a hh0 hh (by exact_mod_cast hr0) hcop.neg_left
      (by unfold θ; push_cast; ring) (by rwa [abs_neg]) (by rwa [abs_neg]))

end OracleCount.GridFine
