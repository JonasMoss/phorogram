module

public import GridFine.Heights
public import GridCounts.Hit

/-! Lemma D2(b). The r at most W with v r within h of an integer, weighted by
(ν r)^{-1/2}, have total weight at most of order μ = h (W/ν)^{1/2}, unless v is
bad. These r come in runs with a common step. -/

open Finset Real
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- The multiple v r is within h of an integer. -/
def Close (h v : ℝ) (r : ℕ) : Prop := ∃ m : ℤ, |v*r-m| < h

variable {h v ν : ℝ} {W : ℕ}

theorem Close.sub {r a : ℕ} (hr : Close h v r) (ha : Close h v a) (har : a ≤ r) :
    Close (2*h) v (r-a) := by
  obtain ⟨m,hm⟩ := hr
  obtain ⟨k,hk⟩ := ha
  refine ⟨m-k,?_⟩
  rw [Nat.cast_sub har]
  push_cast
  have e : v*((r:ℝ)-a)-(m-k) = (v*r-m)-(v*a-k) := by ring
  rw [e]
  exact (abs_sub _ _).trans_lt (by linarith)

theorem root_sum_Icc (ν : ℝ) (J : ℕ) : ∑ j ∈ Icc 1 J, 1/√(ν*j) ≤ 2*√(J:ℝ)/√ν := by
  have h1 : ∑ j ∈ Icc 1 J, 1/√(ν*j) = (∑ j ∈ range J, 1/√((j:ℝ)+1))/√ν := by
    rw [sum_div,sum_bij (fun j _ => j-1) (t := range J) (g := fun j : ℕ => 1/√((j:ℝ)+1)/√ν)]
    · intro j hj; have := mem_Icc.mp hj; exact mem_range.mpr (by omega)
    · intro j hj j' hj' he; have := mem_Icc.mp hj; have := mem_Icc.mp hj'; omega
    · intro j hj; have := mem_range.mp hj
      exact ⟨j+1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro j hj
      have h2 : ((j-1:ℕ):ℝ)+1 = j := by
        have := (mem_Icc.mp hj).1
        rw [Nat.cast_sub this]; push_cast; ring
      rw [h2,mul_comm ν,sqrt_mul (Nat.cast_nonneg _),div_div]
  rw [h1]
  exact div_le_div_of_nonneg_right (root_sum J) (sqrt_nonneg _)

/-- Points with mutual distance at least q. -/
theorem spaced_sum (hν : 0 < ν) {q : ℕ} (hq : 0 < q) (S : Finset ℕ)
    (hS : ∀ r ∈ S, q ≤ r ∧ r ≤ W) (hsep : ∀ r ∈ S, ∀ a ∈ S, a < r → q ≤ r-a) :
    ∑ r ∈ S, 1/√(ν*r) ≤ 2*√((W:ℝ)/ν)/q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hinj : Set.InjOn (fun r => r/q) (S : Set ℕ) := by
    intro r hr a ha he
    simp only at he
    by_contra hne
    have key {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : y < x) (he : x/q = y/q) : False := by
      have h1 := hsep x hx y hy hxy
      have h2 := Nat.div_le_div_right (c := q) (show y+q ≤ x by omega)
      rw [Nat.add_div_right _ hq] at h2
      omega
    rcases Nat.lt_or_gt_of_ne hne with h1|h1
    · exact key ha hr h1 he.symm
    · exact key hr ha h1 he
  calc ∑ r ∈ S, 1/√(ν*r) ≤ ∑ r ∈ S, 1/√((ν*q)*((r/q:ℕ):ℝ)) := by
        refine sum_le_sum fun r hr => ?_
        have h1 : 1 ≤ r/q := (Nat.one_le_div_iff hq).mpr (hS r hr).1
        have h2 : (1:ℝ) ≤ ((r/q:ℕ):ℝ) := by exact_mod_cast h1
        have h3 : (q:ℝ)*((r/q:ℕ):ℝ) ≤ r := by exact_mod_cast Nat.mul_div_le r q
        refine one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 hν.le
    _ = ∑ j ∈ S.image fun r => r/q, 1/√((ν*q)*j) :=
        (sum_image (f := fun j : ℕ => 1/√((ν*q)*j)) hinj).symm
    _ ≤ ∑ j ∈ Icc 1 (W/q), 1/√((ν*q)*j) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro j hj
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
        exact mem_Icc.mpr ⟨(Nat.one_le_div_iff hq).mpr (hS r hr).1,Nat.div_le_div_right (hS r hr).2⟩
    _ ≤ 2*√((W/q:ℕ):ℝ)/√(ν*q) := root_sum_Icc _ _
    _ ≤ 2*√((W:ℝ)/q)/√(ν*q) := by
        gcongr
        exact Nat.cast_div_le
    _ = _ := by
        rw [sqrt_div (Nat.cast_nonneg _),sqrt_div (Nat.cast_nonneg _),sqrt_mul hν.le]
        have h1 : √(q:ℝ)*√(q:ℝ) = q := mul_self_sqrt hq'.le
        have h2 : 0 < √(q:ℝ) := sqrt_pos.mpr hq'
        have h3 : 0 < √ν := sqrt_pos.mpr hν
        rw [show 2*(√(W:ℝ)/√ν)/(q:ℝ) = 2*(√(W:ℝ)/√ν)/(√(q:ℝ)*√(q:ℝ)) by rw [h1]]
        field_simp

/-- Two elements of a run differ by a multiple k q of the step, with k δ < 2 h. -/
theorem run_step {q : ℕ} {p : ℤ} {θ κ : ℝ} (hq : 0 < q) (hcop : IsCoprime p (q:ℤ))
    (hv : v*q = p+θ) (hκ : κ ≤ 2*h) (hqh : 12*h*q < 1) {D : ℕ} (hD : 4*|θ| * D < 1)
    (hc : Close κ v D) : ∃ k : ℕ, D = k*q ∧ k*|θ| < κ := by
  obtain ⟨m,hm⟩ := hc
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h1 : (p:ℝ)*D-m*q = (v*D-m)*q-θ*D := by linear_combination -(D:ℝ)*hv
  have h2 : |(p:ℝ)*D-m*q| < 1 := by
    rw [h1]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_pos hq',abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)]
    have h3 : |v*D-m| * q ≤ 2*h*q := mul_le_mul_of_nonneg_right (hm.le.trans hκ) hq'.le
    linarith
  have h3 : p*D-m*q = 0 := by
    have : |p*D-m*q| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.mp this
  have h4 : (q:ℤ) ∣ D := hcop.symm.dvd_of_dvd_mul_left ⟨m,by linear_combination h3⟩
  obtain ⟨k,hk⟩ := Int.natCast_dvd_natCast.mp h4
  refine ⟨k,by rw [hk,mul_comm],?_⟩
  have h5 : m = p*k := by
    rw [hk] at h3
    push_cast at h3
    have h6 : (q:ℤ)*(p*k-m) = 0 := by linear_combination h3
    have := (mul_eq_zero.mp h6).resolve_left (by exact_mod_cast hq.ne')
    omega
  have h6 : v*D-m = k*θ := by
    rw [hk,h5]; push_cast; linear_combination (k:ℝ)*hv
  rwa [h6,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at hm

open scoped Classical in
/-- The part of the sum beyond 1/(4 |θ|): windows of that length contain one run each. -/
theorem far_sum {q : ℕ} {p : ℤ} {θ : ℝ} (hh : 0 < h) (hν : 0 < ν) (hq : 0 < q)
    (hcop : IsCoprime p (q:ℤ)) (hv : v*q = p+θ) (hθ0 : 0 < |θ|) (hθ : |θ| < 2*h)
    (hqh : 12*h*q < 1) :
    ∑ r ∈ (Icc 1 W).filter (fun r => Close h v r ∧ 1 ≤ 4*|θ| * r), 1/√(ν*r) ≤ 32*(h*√((W:ℝ)/ν)) :=
        by
  set δ := |θ|
  let E := (Icc 1 W).filter (fun r => Close h v r ∧ 1 ≤ 4*δ*r)
  let i (r : ℕ) := ⌊4*δ*r⌋₊
  let J := ⌊4*δ*W⌋₊
  have hmap : ∀ r ∈ E, i r ∈ Icc 1 J := by
    intro r hr
    obtain ⟨h1,_,h3⟩ := mem_filter.mp hr
    have h4 : (r:ℝ) ≤ W := by exact_mod_cast (mem_Icc.mp h1).2
    exact mem_Icc.mpr ⟨Nat.le_floor (by exact_mod_cast h3),Nat.floor_le_floor (by gcongr)⟩
  have hfib (j : ℕ) (hj : j ∈ Icc 1 J) :
      ∑ r ∈ E.filter (fun r => i r = j), 1/√(ν*r) ≤ 4*h/δ*(1/√(ν/(4*δ)*j)) := by
    let F := E.filter (fun r => i r = j)
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    have hF {r} (hr : r ∈ F) : Close h v r ∧ (j:ℝ) ≤ 4*δ*r ∧ 4*δ*r < j+1 := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hr
      have h4 : (0:ℝ) ≤ 4*δ*r := by positivity
      refine ⟨(mem_filter.mp h1).2.1,?_,?_⟩
      · rw [← h2]; exact Nat.floor_le h4
      · rw [← h2]; exact Nat.lt_floor_add_one _
    have hcard : (F.card:ℝ) ≤ 4*h/δ := by
      by_cases hne : F.Nonempty
      · obtain ⟨a,ha,hmin⟩ := exists_min_image F id hne
        have hsub : F ⊆ (range (⌊2*h/δ⌋₊+1)).image fun k => a+k*q := by
          intro r hr
          have har : a ≤ r := hmin r hr
          obtain ⟨c1,c2,c3⟩ := hF hr
          obtain ⟨d1,d2,d3⟩ := hF ha
          obtain ⟨k,hk,hk'⟩ := run_step hq hcop hv le_rfl hqh (D := r-a)
            (by rw [Nat.cast_sub har]; linarith) (c1.sub d1 har)
          refine mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),by omega⟩
          rw [le_div_iff₀ hθ0]; exact hk'.le
        have h1 := (card_le_card hsub).trans card_image_le
        rw [card_range] at h1
        have h2 : (F.card:ℝ) ≤ (⌊2*h/δ⌋₊:ℝ)+1 := by exact_mod_cast h1
        have h3 : (⌊2*h/δ⌋₊:ℝ) ≤ 2*h/δ := Nat.floor_le (by positivity)
        have h4 : 1 ≤ 2*h/δ := by rw [le_div_iff₀ hθ0]; linarith
        have e : 4*h/δ = 2*h/δ+2*h/δ := by ring
        linarith
      · rw [not_nonempty_iff_eq_empty.mp hne]; simp; positivity
    calc _ ≤ ∑ r ∈ F, 1/√(ν/(4*δ)*j) := by
          refine sum_le_sum fun r hr => one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt ?_)
          rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
          calc ν*j ≤ ν*(4*δ*r) := mul_le_mul_of_nonneg_left (hF hr).2.1 hν.le
            _ = _ := by ring
      _ = F.card*(1/√(ν/(4*δ)*j)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  change ∑ r ∈ E, 1/√(ν*r) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_sum hfib).trans ?_
  rw [← mul_sum]
  have h1 : (J:ℝ) ≤ 4*δ*W := Nat.floor_le (by positivity)
  calc _ ≤ 4*h/δ*(2*√(J:ℝ)/√(ν/(4*δ))) :=
        mul_le_mul_of_nonneg_left (root_sum_Icc _ _) (by positivity)
    _ ≤ 4*h/δ*(2*√(4*δ*W)/√(ν/(4*δ))) := by gcongr
    _ = _ := by
      have e1 : √(4*δ*W) = 2*√δ*√(W:ℝ) := by
        rw [sqrt_mul (by positivity),sqrt_mul (by norm_num),show (4:ℝ) = 2^2 by norm_num,
          sqrt_sq (by norm_num)]
      have e2 : √(ν/(4*δ)) = √ν/(2*√δ) := by
        rw [sqrt_div hν.le,sqrt_mul (by norm_num),show (4:ℝ) = 2^2 by norm_num,
            sqrt_sq (by norm_num)]
      have e3 : √δ*√δ = δ := mul_self_sqrt hθ0.le
      have e4 : 0 < √δ := sqrt_pos.mpr hθ0
      have e5 : 0 < √ν := sqrt_pos.mpr hν
      rw [e1,e2,sqrt_div (Nat.cast_nonneg _)]
      rw [show 4*h/δ = 4*h/(√δ*√δ) by rw [e3]]
      field_simp
      ring

open scoped Classical in
/-- Lemma D2(b). -/
theorem height_sum (hh0 : 0 < h) (hh : h ≤ 1/4) (hν : 0 < ν) (hv0 : 0 < v)
    (hμ : 1 ≤ h*√((W:ℝ)/ν)) (hb : ¬ BadHeight h W v) (hsmall : v ≤ h/4 → h/v ≤ h*√((W:ℝ)/ν)) :
    ∑ r ∈ (Icc 1 W).filter (Close h v), min 1 (1/√(ν*r)) ≤ 40*(h*√((W:ℝ)/ν)) := by
  let μ := h*√((W:ℝ)/ν)
  change _ ≤ 40*μ
  have hμ0 : 1 ≤ μ := hμ
  let E := (Icc 1 W).filter (Close h v)
  by_cases hne : ∃ r : ℕ, 0 < r ∧ Close (2*h) v r
  swap
  · have : E = ∅ := by
      refine eq_empty_of_forall_notMem fun r hr => hne ⟨r,(mem_Icc.mp (mem_filter.mp hr).1).1,?_⟩
      obtain ⟨m,hm⟩ := (mem_filter.mp hr).2
      exact ⟨m,by linarith⟩
    change ∑ r ∈ E, _ ≤ _
    rw [this,sum_empty]; linarith
  let q := Nat.find hne
  obtain ⟨hq,p,hp⟩ := Nat.find_spec hne
  change 0 < q at hq
  change |v*q-p| < 2*h at hp
  have hmin {r : ℕ} (hr : 0 < r) (hc : Close (2*h) v r) : q ≤ r := Nat.find_min' hne ⟨hr,hc⟩
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hE {r} (hr : r ∈ E) : 0 < r ∧ r ≤ W ∧ Close h v r :=
    ⟨(mem_Icc.mp (mem_filter.mp hr).1).1,(mem_Icc.mp (mem_filter.mp hr).1).2,(mem_filter.mp hr).2⟩
  have hW0 : 0 < W := Nat.pos_of_ne_zero fun h0 => by
    have : μ = 0 := by unfold μ; rw [h0]; simp
    linarith
  have hW' : (0:ℝ) < W := by exact_mod_cast hW0
  rcases le_or_gt 1 (12*h*q) with hbig|hbig
  · have h1 := spaced_sum (W := W) hν hq E
      (fun r hr => ⟨hmin (hE hr).1 (by obtain ⟨m,hm⟩ := (hE hr).2.2; exact ⟨m,by linarith⟩),
          (hE hr).2.1⟩)
      (fun r hr a ha hlt => hmin (by omega) ((hE hr).2.2.sub (hE ha).2.2 hlt.le))
    refine (sum_le_sum fun r _ => min_le_right _ _).trans (h1.trans ?_)
    rw [div_le_iff₀ hq']
    have h2 : 0 ≤ √((W:ℝ)/ν) := sqrt_nonneg _
    have h3 := mul_le_mul_of_nonneg_right hbig h2
    unfold μ
    nlinarith
  let θ := v*q-p
  have hv : v*q = p+θ := by unfold θ; ring
  have hqh : (q:ℝ)*h < 1/12 := by linarith
  have hcop : IsCoprime p (q:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set g := Int.gcd p q
    have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hq.ne')
    obtain ⟨p',hp'⟩ : (g:ℤ) ∣ p := Int.gcd_dvd_left _ _
    obtain ⟨q',hq1⟩ : g ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
    have hq0 : 0 < q' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hq1; omega
    have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg0
    have h1 := hmin hq0 ⟨p',by
      have e : v*q-p = g*(v*q'-p') := by
        have e1 : (q:ℝ) = g*q' := by exact_mod_cast hq1
        have e2 : (p:ℝ) = g*p' := by exact_mod_cast hp'
        rw [e1,e2]; ring
      rw [e,abs_mul,abs_of_pos (by linarith : (0:ℝ) < g)] at hp
      exact (le_mul_of_one_le_left (abs_nonneg _) hg1).trans_lt hp⟩
    have h2 : g*q' ≤ 1*q' := by omega
    have := Nat.le_of_mul_le_mul_right h2 hq0
    omega
  have hθlt : |θ| < 1/2 := by unfold θ; linarith
  have hp0 : 0 ≤ p := by
    by_contra! hneg
    have h1 : (p:ℝ) ≤ -1 := by exact_mod_cast (by omega : p ≤ -1)
    have h2 : 0 < v*q := by positivity
    have h3 := (abs_lt.mp hθlt).2
    linarith
  have hq4 : (q:ℝ) ≤ 4/h := by rw [le_div_iff₀ hh0]; linarith
  have hδ : (1 ≤ p ∧ 32/(q*(h*W)) ≤ |θ|) ∨ (p = 0 ∧ q = 1 ∧ θ = v) := by
    rcases hp0.eq_or_lt with h0|h1
    · right
      have h2 : q = 1 := by
        have h3 : IsCoprime (0:ℤ) q := by rw [h0]; exact hcop
        have h4 := Int.isUnit_iff.mp (isCoprime_zero_left.mp h3)
        omega
      exact ⟨h0.symm,h2,by unfold θ; rw [h2,← h0]; simp⟩
    · left
      refine ⟨h1,?_⟩
      by_contra! hlt
      refine hb ⟨q,p.toNat,hq,hq4,by omega,?_⟩
      have e : ((p.toNat:ℕ):ℝ) = p := by exact_mod_cast Int.toNat_of_nonneg hp0
      rw [e]; exact hlt
  have hθ0 : 0 < |θ| := by
    rcases hδ with ⟨_,h1⟩|⟨_,_,h1⟩
    · exact lt_of_lt_of_le (by positivity) h1
    · rw [h1,abs_of_pos hv0]; exact hv0
  have hfar := far_sum (W := W) hh0 hν hq hcop hv hθ0 hp hbig
  -- the first run consists of multiples k q with k |θ| < h
  let F := (Icc 1 W).filter fun r => Close h v r ∧ ¬ 1 ≤ 4*|θ| * r
  let N := ⌊h/|θ|⌋₊
  have hN : (N:ℝ) ≤ h/|θ| := Nat.floor_le (by positivity)
  have hF : F ⊆ (Icc 1 N).image fun k => k*q := by
    intro r hr
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hr
    obtain ⟨k,hk,hk'⟩ := run_step hq hcop hv (by linarith) hbig (not_le.mp h3) h2
    refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,Nat.le_floor ?_⟩,hk.symm⟩
    · refine Nat.pos_of_ne_zero fun h0 => ?_
      have := (mem_Icc.mp h1).1
      rw [hk,h0] at this; omega
    · rw [le_div_iff₀ hθ0]; exact hk'.le
  have hfirst : ∑ r ∈ F, min 1 (1/√(ν*r)) ≤ 4*μ := by
    have hsum : ∑ r ∈ F, min 1 (1/√(ν*r)) ≤ ∑ k ∈ Icc 1 N, min 1 (1/√(ν*q*k)) := by
      refine (sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => by positivity).trans (le_of_eq ?_)
      rw [sum_image fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hq hab]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      rw [show ν*((k:ℝ)*q) = ν*q*k by ring]
    refine hsum.trans ?_
    rcases hδ with ⟨_,h1⟩|⟨_,_,h1⟩
    · refine (sum_le_sum fun k _ => min_le_right _ _).trans ((root_sum_Icc (ν*q) N).trans ?_)
      have h2 : √(N:ℝ) ≤ √(ν*q)*μ := by
        rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
        refine hN.trans ?_
        rw [div_le_iff₀ hθ0]
        unfold μ
        rw [mul_pow,sq_sqrt (by positivity)]
        calc h ≤ 32*h := by linarith
          _ = ν*q*(h^2*(W/ν))*(32/(q*(h*W))) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sqrt_nonneg (ν*q)) (zero_le_one.trans hμ0)]
    · refine (sum_le_sum fun k _ => min_le_left _ _).trans ?_
      rw [sum_const,Nat.card_Icc,nsmul_eq_mul,mul_one,Nat.add_sub_cancel]
      refine hN.trans ?_
      rw [h1,abs_of_pos hv0]
      rcases le_or_gt v (h/4) with h2|h2
      · exact (hsmall h2).trans (by linarith)
      · rw [div_le_iff₀ hv0]; nlinarith
  have hsplit : ∑ r ∈ E, min 1 (1/√(ν*r)) =
      ∑ r ∈ (Icc 1 W).filter (fun r => Close h v r ∧ 1 ≤ 4*|θ| * r), min 1 (1/√(ν*r)) +
        ∑ r ∈ F, min 1 (1/√(ν*r)) := by
    unfold E F
    rw [← filter_filter,← filter_filter]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  change ∑ r ∈ E, _ ≤ _
  rw [hsplit]
  have h1 := (sum_le_sum fun r (_ : r ∈ (Icc 1 W).filter (fun r => Close h v r ∧ 1 ≤ 4*|θ| * r)) =>
    min_le_right 1 (1/√(ν*r))).trans hfar
  change _ ≤ 32*μ at h1
  linarith

end OracleCount.GridFine
