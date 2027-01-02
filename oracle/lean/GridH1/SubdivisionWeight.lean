module

public import GridH1.StrictTotal
public import GridFine.HeightSum

/-! # Continuations after keeping only large-denominator equal cuts

Section 2 of `grid-subdivisions.md`. Counts and widths in a bin of reduced
width per observation p/q are multiples of q and p. The spacing p replaces
the all-width rounding term in the continuation bound. Unequal heights
include the case of zero merge gain.
-/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {f g : ℝ → ℝ} {lam c M h C : ℝ} {n G : ℕ} {P Q R : Pt}

/-- The first bin has reduced width per observation p/q, positive height
at most M and denominator at least h^(5/4). -/
def LargeDenom (M h : ℝ) (n G : ℕ) (P Q : Pt) : Prop :=
  ∃ p q : ℕ, 0 < p ∧ p.Coprime q ∧
    ((Q.2:ℝ)-P.2)*p = q*((Q.1:ℝ)-P.1) ∧
    h^(5/4:ℝ) ≤ q ∧ (q:ℝ) ≤ M*((n:ℝ)/G*p)

/-- On a tie the reduced width of the previous bin divides the new width. -/
theorem equal_width_dvd (hp : P.1 < Q.1) (hr : Q.1 < R.1) (he : detCount P Q R = 0)
    {p q : ℕ} (hp' : 0 < p) (hcop : p.Coprime q)
    (hfrac : ((Q.2:ℝ)-P.2)*p = q*((Q.1:ℝ)-P.1)) : p ∣ R.1-Q.1 := by
  have h₁ : (0:ℝ) < (Q.1:ℝ)-P.1 := sub_pos.mpr (by exact_mod_cast hp)
  have h₂ : (0:ℝ) < (R.1:ℝ)-Q.1 := sub_pos.mpr (by exact_mod_cast hr)
  have eq : ((R.2:ℝ)-Q.2)*p = q*((R.1:ℝ)-Q.1) := by
    apply mul_right_cancel₀ h₁.ne'
    unfold detCount at he
    linear_combination (p:ℝ)*he + ((R.1:ℝ)-Q.1)*hfrac
  have h₃ : Q.2 ≤ R.2 := by
    have : 0 ≤ (R.2:ℝ)-Q.2 := nonneg_of_mul_nonneg_left
      (eq.symm ▸ (by positivity : (0:ℝ) ≤ q*((R.1:ℝ)-Q.1))) (by positivity : (0:ℝ) < p)
    exact_mod_cast sub_nonneg.mp this
  rw [← Nat.cast_sub h₃, ← Nat.cast_sub hr.le] at eq
  have hnat : (R.2-Q.2)*p = q*(R.1-Q.1) := by exact_mod_cast eq
  exact hcop.dvd_of_dvd_mul_left ⟨R.2-Q.2,by rw [← hnat,mul_comm]⟩

/-- Equal-height continuation weight for any finite list whose lengths in
sample units are at most L. The right hand side is 2 M √L / q, with q
replaced by the threshold. -/
theorem equal_lattice_weight (hp : P.1 < Q.1) (hn : 0 < n) (hg : 0 < G)
    (hh : 0 < h) (hd : LargeDenom M h n G P Q)
    {L : ℝ} (hL : 0 ≤ L) (S : Finset Pt)
    (hs : ∀ R ∈ S, Q.1 < R.1 ∧ detCount P Q R = 0 ∧ n*gridLen G Q.1 R.1 ≤ L) :
    ∑ R ∈ S, 1/√(n*gridLen G Q.1 R.1) ≤ 2*M*√L/h^(5/4:ℝ) := by
  obtain ⟨p,q,hp',hcop,hfrac,hlo,hhi⟩ := hd
  let ν := (n:ℝ)/G
  have hν : 0 < ν := by unfold ν; positivity
  let d (R : Pt) := R.1-Q.1
  have key (R) (hr : R ∈ S) : 0 < d R ∧ p ∣ d R ∧
      n*gridLen G Q.1 R.1 = ν*d R := by
    obtain ⟨hr,he,_⟩ := hs R hr
    refine ⟨Nat.sub_pos_of_lt hr,equal_width_dvd hp hr he hp' hcop hfrac,?_⟩
    unfold d
    rw [gridLen,Nat.cast_sub hr.le]
    unfold ν
    ring
  have inj : Set.InjOn d S := by
    intro R hR T hT he
    obtain ⟨hr,eq,_⟩ := hs R hR
    obtain ⟨ht,eq',_⟩ := hs T hT
    have hw : R.1 = T.1 := by unfold d at he; omega
    have h₁ : (0:ℝ) < (Q.1:ℝ)-P.1 := sub_pos.mpr (by exact_mod_cast hp)
    refine Prod.ext hw ?_
    unfold detCount at eq eq'
    rw [hw] at eq
    have : (R.2:ℝ) = T.2 := by
      apply mul_right_cancel₀ h₁.ne'
      linarith
    exact_mod_cast this
  have hsum := GridFine.spaced_sum (W := ⌊L/ν⌋₊) hν hp' (S.image d) (by
    intro r hr
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hr
    obtain ⟨h₁,h₂,h₃⟩ := key R hR
    exact ⟨Nat.le_of_dvd h₁ h₂,Nat.le_floor ((le_div_iff₀' hν).mpr
      (h₃.symm.le.trans (hs R hR).2.2))⟩) (by
    intro r hr a ha h
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hr
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ha
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt h)
      (Nat.dvd_sub (key R hR).2.1 (key T hT).2.1))
  rw [sum_image inj] at hsum
  calc
    _ = ∑ R ∈ S, 1/√(ν*d R) := sum_congr rfl fun R hR => by rw [(key R hR).2.2]
    _ ≤ _ := hsum
    _ ≤ 2*√(L/ν/ν)/p := by gcongr; exact Nat.floor_le (by positivity)
    _ = 2*√L/(ν*p) := by rw [div_div, sqrt_div hL, sqrt_mul_self hν.le]; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left (hlo.trans hhi) (by positivity : 0 ≤ 2*√L)
      unfold ν
      linarith

/-- Both the energy scale for unequal heights and the length scale for ties. -/
def subdivisionLevel (g : ℝ → ℝ) (lam c h : ℝ) (n G a b : ℕ) : ℕ :=
  level g (c*lam/(G^2*n)) (c*h^2/n) G a b

/-- The equal-height weight still contracts after a reward h^(1/4) per tie.
This spends the whole inverse quarter power from the denominator cutoff. -/
theorem equal_total (hl : 0 < lam) (hc : 0 < c) (hM : 0 < M) (hh : 0 < h)
    (hn : 0 < n) (hg : 0 < G) (hC : 0 ≤ C) (hp : P.1 < Q.1) (S : Finset Pt)
    (hs : ∀ R ∈ S, Q.1 < R.1 ∧ detCount P Q R = 0 ∧ LargeDenom M h n G P Q) :
    ∑ R ∈ S, (1/16:ℝ)^(subdivisionLevel g lam c h n G P.1 R.1) * h^(1/4:ℝ) *
        (C/(√(n*lam)*√(gridLen G Q.1 R.1))) ≤ 4*C*M*√c/√lam := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let i (R : Pt) := subdivisionLevel g lam c h n G P.1 R.1
  have hm : ∀ R ∈ S, i R ∈ range (S.sup i+1) :=
    fun R hr => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := i) hr))
  rw [← sum_fiberwise_of_maps_to hm]
  have key (k : ℕ) : ∑ R ∈ S.filter (fun R => i R = k),
      (1/16:ℝ)^(i R)*h^(1/4:ℝ)*(C/(√(n*lam)*√(gridLen G Q.1 R.1))) ≤
      2*C*M*√c/√lam*(1/2)^k := by
    let F := S.filter (fun R => i R = k)
    change ∑ R ∈ F, _ ≤ _
    rcases F.eq_empty_or_nonempty with he|⟨r,hr⟩
    · rw [he,sum_empty]; positivity
    have hd := (hs r (mem_filter.mp hr).1).2.2
    have hw := equal_lattice_weight hp hn hg hh hd (L := c*h^2*2^k) (by positivity) F (by
      intro R hR
      obtain ⟨hR,hk⟩ := mem_filter.mp hR
      obtain ⟨hr,he,_⟩ := hs R hR
      have hlv : Fits g (c*lam/(G^2*n)) (c*h^2/n) G k P.1 R.1 :=
        hk ▸ level_fits (by positivity) (by positivity) _ _
      refine ⟨hr,he,(mul_le_mul_of_nonneg_left
        ((gridLen_mono hp.le le_rfl).trans hlv.2) hn'.le).trans_eq ?_⟩
      field_simp)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ (1/16:ℝ)^k*h^(1/4:ℝ)*(C/√lam))).trans ?_)
    · rw [mul_sum]
      refine sum_congr rfl fun R hR => ?_
      rw [(mem_filter.mp hR).2,sqrt_mul hn'.le,sqrt_mul hn'.le]
      ring
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (sqrt_scale (r := 2) (by norm_num) (by norm_num) k) (by positivity))
    rw [sqrt_mul (by positivity : 0 ≤ c*h^2),sqrt_mul hc.le,sqrt_sq hh.le,
      show (5/4:ℝ) = 1+1/4 by norm_num,rpow_add hh,rpow_one]
    field_simp
  refine (sum_le_sum fun k _ => key k).trans ?_
  rw [← mul_sum]
  have hsum : ∑ k ∈ range (S.sup i+1), (1/2:ℝ)^k ≤ 2 := by
    rw [geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
    linarith [show 0 ≤ (1/2:ℝ)^(S.sup i+1) by positivity]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

/-- Multiplying the comparison scale by four puts even a zero-gain
unequal pair strictly inside the strip. This is only a lattice estimate,
with the original sample size still used for the atom probabilities. -/
theorem unequal_total (hf : PosDens f g lam) (hc : 0 < c) (hh : 0 < h)
    (hn : 0 < n) (hg : 0 < G) (hC : 0 ≤ C) (hp : P.1 < Q.1) (S : Finset Pt)
    (hs : ∀ R ∈ S, Q.1 < R.1 ∧ R.1 ≤ G ∧ R.2 ≤ n ∧
      Mergeable f n G P Q R ∧ detCount P Q R ≠ 0) :
    ∑ R ∈ S, (1/16:ℝ)^(subdivisionLevel g lam c h n G P.1 R.1) *
        (C/(√(n*lam)*√(gridLen G Q.1 R.1))) ≤ 448*C*√c := by
  have hl := hf.pos
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  have hs' : S ⊆ (range (G+1) ×ˢ range (4*n+1)).filter
      (fun R => Q.1 < R.1 ∧ StrictPair f (4*n) G P Q R) := by
    intro R hR
    obtain ⟨hr,hrg,hrn,hm,he⟩ := hs R hR
    refine mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hr,?_⟩
    change 0 ≤ detCount P Q R * (2*(n*((R.1:ℝ)-P.1))*
      chordDev f ((P.1:ℝ)/G) ((Q.1:ℝ)/G) ((R.1:ℝ)/G) - detCount P Q R) at hm
    unfold StrictPair
    push_cast
    linarith only [sq_pos_of_ne_zero he,hm]
  have h4 : √4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]
  have hsum := strict_total hf (n := 4*n) (by positivity) hg (C := 2*C) (by positivity)
    (c := 4*c) (by positivity) P Q hp
  refine le_trans ?_ (hsum.trans_eq ?_)
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => by positivity)
    refine sum_le_sum fun R hR => ?_
    have hlev : strictLev g lam (4*c) (4*n) G P.1 R.1 ≤
        subdivisionLevel g lam c h n G P.1 R.1 := by
      unfold strictLev
      rw [show 4*c*lam/(G^2*((4*n:ℕ):ℝ)) = c*lam/(G^2*n) by push_cast; ring]
      refine level_le ⟨(level_fits (by positivity : 0 < c*lam/(G^2*n))
        (by positivity : 0 < c*h^2/n) P.1 R.1).1,?_⟩
      rw [one_mul]
      have hr : (R.1:ℝ) ≤ G := by exact_mod_cast (hs R hR).2.1
      exact (show gridLen G P.1 R.1 ≤ 1 from (div_le_one hg').mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) P.1])).trans (one_le_pow₀ (by norm_num))
    refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlev) ?_
      (by positivity) (by positivity)
    push_cast
    rw [mul_assoc (4:ℝ),sqrt_mul (by norm_num : (0:ℝ) ≤ 4),h4]
    exact le_of_eq (by ring)
  · rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),h4]
    ring

/-- All continuations obey the (weak) merge test. Retain an equal-height
continuation only for a large denominator, and give it an extra reward. -/
theorem subdivision_total (hf : PosDens f g lam) (hc : 0 < c) (hM : 0 < M) (hh : 0 < h)
    (hn : 0 < n) (hg : 0 < G) (hC : 0 ≤ C) (hp : P.1 < Q.1) (S : Finset Pt)
    (hs : ∀ R ∈ S, Q.1 < R.1 ∧ R.1 ≤ G ∧ R.2 ≤ n ∧ Mergeable f n G P Q R ∧
      (detCount P Q R = 0 → LargeDenom M h n G P Q)) :
    ∑ R ∈ S, (1/16:ℝ)^(subdivisionLevel g lam c h n G P.1 R.1) *
        (if detCount P Q R = 0 then h^(1/4:ℝ) else 1) *
        (C/(√(n*lam)*√(gridLen G Q.1 R.1))) ≤ (4*M/√lam+448)*C*√c := by
  rw [← sum_filter_add_sum_filter_not S (fun R => detCount P Q R = 0)]
  refine le_trans (b := 4*C*M*√c/√lam + 448*C*√c) (add_le_add ?_ ?_) (le_of_eq (by ring))
  · refine le_trans ?_ (equal_total (g := g) hf.pos hc hM hh hn hg hC hp
      (S.filter fun R => detCount P Q R = 0) ?_)
    · refine (sum_congr rfl fun R hR => ?_).le
      rw [ite_eq_left (mem_filter.mp hR).2]
    intro R hR
    obtain ⟨hR,he⟩ := mem_filter.mp hR
    obtain ⟨hr,_,_,_,hd⟩ := hs R hR
    exact ⟨hr,he,hd he⟩
  · refine le_trans ?_ (unequal_total hf hc hh hn hg hC hp
      (S.filter fun R => ¬ detCount P Q R = 0) ?_)
    · refine (sum_congr rfl fun R hR => ?_).le
      rw [ite_eq_right (mem_filter.mp hR).2,mul_one]
    intro R hR
    obtain ⟨hR,he⟩ := mem_filter.mp hR
    obtain ⟨hr,hg,hn,hm,_⟩ := hs R hR
    exact ⟨hr,hg,hn,hm,he⟩

end OracleCount.GridH1
