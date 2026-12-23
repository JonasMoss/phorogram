module

public import GridCounts.StepSum
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

/-! One continuation step for strict minimizers. The integer k'q - kq' is
positive, so there are few continuations even when a bin holds less than one
observation per cell and the count of a single bin width would be too large. -/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- Integers in an interval of length D in one residue class modulo q. -/
theorem card_class_le {q a D : ℤ} (hq : 0 < q) (hD : 0 < D) (S : Finset ℤ)
    (h : ∀ x ∈ S, a ≤ x ∧ x < a+D) (hc : ∀ x ∈ S, ∀ y ∈ S, q ∣ x-y) :
    (S.card:ℝ) ≤ (D:ℝ)/q+1 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS]; simp; positivity
  obtain ⟨b,hb,hmin⟩ := exists_min_image S id hS
  have hsub : S ⊆ (Icc 0 (D/q)).image fun j => b+q*j := by
    intro x hx
    obtain ⟨j,hj⟩ := hc x hx b hb
    have h1 : b ≤ x := hmin x hx
    have h2 := (h x hx).2
    have h3 := (h b hb).1
    refine mem_image.mpr ⟨j,mem_Icc.mpr ⟨?_,Int.le_ediv_of_mul_le hq ?_⟩,by linarith⟩
    · by_contra! hj0
      have := mul_neg_of_pos_of_neg hq hj0
      omega
    · rw [mul_comm]; omega
  have h1 := (card_le_card hsub).trans card_image_le
  rw [Int.card_Icc] at h1
  have h2 : 0 ≤ D/q := Int.ediv_nonneg hD.le hq.le
  have h3 : (S.card:ℤ) ≤ D/q+1 := by omega
  have h4 : ((D/q:ℤ):ℝ) ≤ (D:ℝ)/q := by
    rw [le_div_iff₀ hq']
    exact_mod_cast Int.ediv_mul_le D hq.ne'
  have h5 : (S.card:ℝ) ≤ ((D/q:ℤ):ℝ)+1 := by exact_mod_cast h3
  linarith

/-- Lattice points (q',k') with q' in [D,2D) in the open strip 0 < k'q - kq' < L. -/
theorem lattice_count {q k D : ℤ} {L : ℝ} (hq : 0 < q) (hD : 0 < D) (hL : 0 ≤ L)
    (S : Finset (ℤ × ℤ)) (h : ∀ x ∈ S, (D ≤ x.1 ∧ x.1 < 2*D) ∧ 0 < x.2*q-k*x.1 ∧
      ((x.2*q-k*x.1:ℤ):ℝ) < L) : (S.card:ℝ) ≤ L*((D:ℝ)/q+1) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hg : 0 < Int.gcd k q := Int.gcd_pos_of_ne_zero_right _ hq.ne'
  obtain ⟨g,k₁,q₁,hg0,hcop,hk,hqe⟩ := Int.exists_gcd_one' hg
  have hg0' : (0:ℤ) < g := by exact_mod_cast hg0
  have hg' : (0:ℝ) < g := by exact_mod_cast hg0
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg0
  have hq1 : 0 < q₁ := by
    by_contra! hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hg0'.le
    omega
  have hq1' : (0:ℝ) < q₁ := by exact_mod_cast hq1
  have hcop' : IsCoprime k₁ q₁ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  let r (x : ℤ × ℤ) : ℤ := x.2*q₁-k₁*x.1
  have hr (x) : x.2*q-k*x.1 = g*r x := by unfold r; rw [hk,hqe]; ring
  have hmap : ∀ x ∈ S, r x ∈ Icc 1 ⌊L/g⌋ := by
    intro x hx
    obtain ⟨_,h1,h2⟩ := h x hx
    rw [hr] at h1 h2
    refine mem_Icc.mpr ⟨?_,Int.le_floor.mpr ?_⟩
    · have := (mul_pos_iff_of_pos_left hg0').mp h1
      omega
    · rw [le_div_iff₀ hg']
      push_cast at h2
      linarith
  have hfib : ∀ j ∈ Icc 1 ⌊L/g⌋, ((S.filter fun x => r x = j).card:ℝ) ≤ (D:ℝ)/q₁+1 := by
    intro j _
    let F := S.filter fun x => r x = j
    have hF {x} (hx : x ∈ F) : x ∈ S ∧ r x = j := mem_filter.mp hx
    have hinj : Set.InjOn Prod.fst (F : Set (ℤ × ℤ)) := by
      intro x hx y hy he
      have h1 : r x = r y := (hF hx).2.trans (hF hy).2.symm
      unfold r at h1
      rw [he] at h1
      have h2 : x.2*q₁ = y.2*q₁ := by linarith
      exact Prod.ext he (Int.eq_of_mul_eq_mul_right hq1.ne' h2)
    change (F.card:ℝ) ≤ _
    rw [← card_image_of_injOn hinj]
    refine card_class_le (a := D) hq1 hD _ ?_ ?_
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have := (h x (hF hx).1).1
      omega
    · intro z hz z' hz'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz'
      have h1 : r x = r y := (hF hx).2.trans (hF hy).2.symm
      unfold r at h1
      refine hcop'.symm.dvd_of_dvd_mul_left ⟨x.2-y.2,?_⟩
      linarith
  have hcard : (S.card:ℝ) = ∑ j ∈ Icc 1 ⌊L/g⌋, ((S.filter fun x => r x = j).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise hmap
  rw [hcard]
  refine (sum_le_sum hfib).trans ?_
  rw [sum_const,nsmul_eq_mul,Int.card_Icc]
  have h0 : 0 ≤ ⌊L/g⌋ := Int.floor_nonneg.mpr (by positivity)
  have h1 : (((⌊L/g⌋+1-1).toNat:ℕ):ℝ) ≤ L/g := by
    have : (((⌊L/g⌋+1-1).toNat:ℕ):ℤ) = ⌊L/g⌋ := by omega
    have e : (((⌊L/g⌋+1-1).toNat:ℕ):ℝ) = ⌊L/g⌋ := by exact_mod_cast this
    rw [e]; exact Int.floor_le _
  calc _ ≤ L/g*((D:ℝ)/q₁+1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = L*((D:ℝ)/(q₁*g)+1/g) := by field_simp
    _ ≤ L*((D:ℝ)/(q₁*g)+1) := by
      gcongr
      exact (div_le_one hg').mpr hg1
    _ = _ := by rw [hqe]; push_cast; rfl

/-- The strict merging inequality for three consecutive points of a chain. -/
def StrictMergeable (ρ : ℝ) (P Q R : ℕ × ℕ) : Prop :=
  0 < ((R.2:ℝ)-Q.2)*((Q.1:ℝ)-P.1) - ((Q.2:ℝ)-P.2)*((R.1:ℝ)-Q.1) ∧
  ((R.2:ℝ)-Q.2)*((Q.1:ℝ)-P.1) - ((Q.2:ℝ)-P.2)*((R.1:ℝ)-Q.1) <
    ρ*((Q.1:ℝ)-P.1)*((R.1:ℝ)-Q.1)*(((Q.1:ℝ)-P.1)+((R.1:ℝ)-Q.1))

/-- Continuations with a last bin of width in [D,2D). -/
theorem strict_count {ρ : ℝ} (hρ : 0 ≤ ρ) {P Q : ℕ × ℕ} (hPQ : P.1 < Q.1) {D : ℕ} (hD : 0 < D)
    (S : Finset (ℕ × ℕ)) (h : ∀ R ∈ S, Q.1+D ≤ R.1 ∧ R.1 < Q.1+2*D ∧ StrictMergeable ρ P Q R) :
    (S.card:ℝ) ≤ 4*ρ*D*(((Q.1:ℝ)-P.1)+D)^2 := by
  have hq : (0:ℝ) < (Q.1:ℝ)-P.1 := sub_pos.mpr (by exact_mod_cast hPQ)
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  set q := (Q.1:ℝ)-P.1 with hqq
  let f (R : ℕ × ℕ) : ℤ × ℤ := ((R.1:ℤ)-Q.1,(R.2:ℤ)-Q.2)
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f,Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) (by omega)
  have h1 := lattice_count (q := (Q.1:ℤ)-P.1) (k := (Q.2:ℤ)-P.2) (D := D)
    (L := ρ*q*(2*D)*(q+2*D)) (by omega) (by exact_mod_cast hD) (by positivity) (S.image f) (by
      intro x hx
      obtain ⟨R,hR,rfl⟩ := mem_image.mp hx
      obtain ⟨h1,h2,h3,h4⟩ := h R hR
      simp only [f]
      refine ⟨by omega,?_,?_⟩
      · exact_mod_cast h3
      · push_cast
        refine h4.trans_le ?_
        have h5 : (R.1:ℝ)-Q.1 ≤ 2*D := by
          have : (R.1:ℝ) < Q.1+2*D := by exact_mod_cast h2
          linarith
        have h6 : 0 ≤ (R.1:ℝ)-Q.1 := sub_nonneg.mpr (by exact_mod_cast (by omega : Q.1 ≤ R.1))
        gcongr)
  rw [card_image_of_injective _ hf] at h1
  refine h1.trans ?_
  push_cast
  rw [← hqq]
  calc ρ*q*(2*D)*(q+2*D)*(D/q+1) = 2*ρ*D*((q+2*D)*(q+D)) := by field_simp; ring
    _ ≤ 2*ρ*D*((2*(q+D))*(q+D)) := by gcongr; linarith
    _ = _ := by ring

/-- The weights of the dyadic widths. -/
def dyad (Q : ℝ) (i : ℕ) : ℝ := √((2:ℝ)^i)*min 1 ((Q/2^i)^2)

theorem dyad_sum {Q : ℝ} (hQ : 1 ≤ Q) (M : ℕ) : ∑ i ∈ range M, dyad Q i ≤ 7*√Q := by
  have hQ0 : 0 < Q := by linarith
  have hs := sqrt_pos.mpr hQ0
  have hs2 : (5/4:ℝ) ≤ √2 := by apply le_sqrt_of_sq_le; norm_num
  have h : ∑ i ∈ range M, dyad Q i ≤
      if (2:ℝ)^M ≤ Q then 4*√((2:ℝ)^M) else 7*√Q-2*√Q*(Q/2^M) := by
    induction M with
    | zero => rw [ite_eq_left (by simpa using hQ)]; simp
    | succ M ih =>
      rw [sum_range_succ]
      have hp : (0:ℝ) < 2^M := by positivity
      by_cases h : (2:ℝ)^(M+1) ≤ Q
      · rw [ite_eq_left h]
        rw [ite_eq_left (by rw [pow_succ] at h; linarith)] at ih
        have h1 : dyad Q M ≤ √((2:ℝ)^M) := mul_le_of_le_one_right (sqrt_nonneg _) (min_le_left _ _)
        have h2 : √((2:ℝ)^(M+1)) = √((2:ℝ)^M)*√2 := by rw [pow_succ,sqrt_mul hp.le]
        rw [h2]
        have := mul_le_mul_of_nonneg_left hs2 (sqrt_nonneg ((2:ℝ)^M))
        linarith
      · rw [ite_eq_right h]
        push Not at h
        have e : Q/2^(M+1) = Q/2^M/2 := by rw [pow_succ,div_div]
        by_cases h' : (2:ℝ)^M ≤ Q
        · rw [ite_eq_left h'] at ih
          have h1 : dyad Q M ≤ √((2:ℝ)^M) := mul_le_of_le_one_right (sqrt_nonneg _)
              (min_le_left _ _)
          have h2 : √((2:ℝ)^M) ≤ √Q := sqrt_le_sqrt h'
          have h3 : Q/2^(M+1) ≤ 1 := (div_le_one (by positivity)).mpr h.le
          have := mul_le_mul_of_nonneg_left h3 hs.le
          linarith
        · rw [ite_eq_right h'] at ih
          push Not at h'
          have h1 : dyad Q M ≤ √Q*(Q/2^M) := by
            set y := Q/2^M with hy
            have hy0 : 0 < y := by positivity
            have hy1 : y ≤ 1 := (div_le_one hp).mpr h'.le
            have e2 : √((2:ℝ)^M)*√y = √Q := by
              rw [← sqrt_mul hp.le]; congr 1; rw [hy]; field_simp
            have h4 : y ≤ √y := le_sqrt_of_sq_le (by nlinarith)
            calc dyad Q M ≤ √((2:ℝ)^M)*y^2 := by
                  unfold dyad; gcongr; exact min_le_right _ _
              _ = √((2:ℝ)^M)*y*y := by ring
              _ ≤ √((2:ℝ)^M)*√y*y := by gcongr
              _ = _ := by rw [e2]
          rw [e]
          linarith
  refine h.trans ?_
  split
  · next h1 => linarith [sqrt_le_sqrt h1]
  · have : 0 ≤ 2*√Q*(Q/2^M) := by positivity
    linarith

theorem strict_step_sum {Q₀ K G n : ℕ} {s C κ ρ : ℝ} (hQ : 0 < Q₀) (hG : 0 < G)
    (hK : G ≤ Q₀*2^K) (hs : 0 < s) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hρ : ρ = s^2/G)
    (hb : κ*C*(28*(s/G)*(√(Q₀:ℝ)*Q₀*Q₀)) ≤ 1) (P Q : ℕ × ℕ) (hPQ : P.1 < Q.1) :
    ∑ R ∈ (range (G+1) ×ˢ range (n+1)).filter (fun R => Q.1 < R.1 ∧ StrictMergeable ρ P Q R),
      κ*(1/16:ℝ)^(lvl Q₀ K P.1 R.1) * (C/(s*√((R.1:ℝ)-Q.1))) ≤ 1 := by
  have hQ' : (1:ℝ) ≤ Q₀ := by exact_mod_cast hQ
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hq : (0:ℝ) < (Q.1:ℝ)-P.1 := sub_pos.mpr (by exact_mod_cast hPQ)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  let S := (range (G+1) ×ˢ range (n+1)).filter (fun R => Q.1 < R.1 ∧ StrictMergeable ρ P Q R)
  let i (R : ℕ × ℕ) := Nat.log 2 (R.1-Q.1)
  have hS {R} (hR : R ∈ S) : R.1 ≤ G ∧ Q.1 < R.1 ∧ StrictMergeable ρ P Q R := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hR
    exact ⟨Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp h1).1),h2⟩
  have hmap : ∀ R ∈ S, i R ∈ range (Nat.log 2 G+1) := by
    intro R hR
    have := (hS hR).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hfib (j : ℕ) : ∑ R ∈ S.filter (fun R => i R = j),
      κ*(1/16:ℝ)^(lvl Q₀ K P.1 R.1) * (C/(s*√((R.1:ℝ)-Q.1))) ≤
        4*κ*C*(s/G)*(Q₀:ℝ)^2*dyad Q₀ j := by
    let F := S.filter fun R => i R = j
    set q := (Q.1:ℝ)-P.1 with hqq
    have hF {R} (hR : R ∈ F) : R ∈ S ∧ Q.1+2^j ≤ R.1 ∧ R.1 < Q.1+2*2^j := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hR
      have h3 := (hS h1).2.1
      have h4 := Nat.pow_log_le_self 2 (show R.1-Q.1 ≠ 0 by omega)
      have h5 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (R.1-Q.1)
      change Nat.log 2 (R.1-Q.1) = j at h2
      rw [h2] at h4 h5
      rw [Nat.succ_eq_add_one,pow_succ] at h5
      exact ⟨h1,by omega,by omega⟩
    have hd : (0:ℝ) < 2^j := by positivity
    set x := q+(2:ℝ)^j with hx
    have hx0 : 0 < x := by positivity
    have hcard : (F.card:ℝ) ≤ 4*ρ*2^j*x^2 := by
      have h1 := strict_count hρ0 hPQ (D := 2^j) (by positivity) F
        (fun R hR => ⟨(hF hR).2.1,(hF hR).2.2,(hS (hF hR).1).2.2⟩)
      push_cast at h1
      exact h1
    let W := min 1 (((Q₀:ℝ)/x)^4)
    have hterm (R) (hR : R ∈ F) : κ*(1/16:ℝ)^(lvl Q₀ K P.1 R.1) * (C/(s*√((R.1:ℝ)-Q.1))) ≤
        κ*W*(C/(s*√((2:ℝ)^j))) := by
      obtain ⟨h1,h2,h3⟩ := hF hR
      have h4 : (2:ℝ)^j ≤ (R.1:ℝ)-Q.1 := by
        have : (Q.1:ℝ)+2^j ≤ R.1 := by exact_mod_cast h2
        linarith
      have hl : x ≤ Q₀*2^(lvl Q₀ K P.1 R.1) := by
        have h := lvl_spec (a := P.1) (b := R.1) (K := K) hQ ((hS h1).1.trans hK)
        have h' : ((R.1-P.1:ℕ):ℝ) ≤ Q₀*2^(lvl Q₀ K P.1 R.1) := by exact_mod_cast h
        rw [Nat.cast_sub (hPQ.trans (hS h1).2.1).le] at h'
        unfold x q; linarith
      have hw : (1/16:ℝ)^(lvl Q₀ K P.1 R.1) ≤ W := by
        refine le_min (pow_le_one₀ (by norm_num) (by norm_num)) ?_
        have h5 : (1/2:ℝ)^(lvl Q₀ K P.1 R.1) ≤ Q₀/x := by
          rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) hx0]
          linarith
        calc _ = ((1/2:ℝ)^(lvl Q₀ K P.1 R.1))^4 := by
              rw [← pow_mul,mul_comm (lvl Q₀ K P.1 R.1),pow_mul]; norm_num
          _ ≤ _ := pow_le_pow_left₀ (by positivity) h5 4
      have h6 : √((2:ℝ)^j) ≤ √((R.1:ℝ)-Q.1) := sqrt_le_sqrt h4
      have h7 : 0 < √((2:ℝ)^j) := sqrt_pos.mpr hd
      gcongr
    have hW0 : 0 ≤ W := by positivity
    have hWx : x^2*W ≤ (Q₀:ℝ)^2*min 1 (((Q₀:ℝ)/2^j)^2) := by
      have h1 : (Q₀:ℝ)/x ≤ Q₀/2^j := div_le_div_of_nonneg_left (by linarith) hd (by linarith)
      have e : (Q₀:ℝ) = Q₀/x*x := by field_simp
      set y := (Q₀:ℝ)/x
      have hy0 : 0 < y := by positivity
      have h2 : W ≤ y^2 := by
        rcases le_total y 1 with h|h
        · exact (min_le_right _ _).trans (pow_le_pow_of_le_one hy0.le h (by norm_num))
        · exact (min_le_left _ _).trans (one_le_pow₀ h)
      have h3 : W ≤ y^2*((Q₀:ℝ)/2^j)^2 := by
        refine (min_le_right _ _).trans ?_
        calc y^4 = y^2*y^2 := by ring
          _ ≤ _ := by gcongr
      calc x^2*W ≤ x^2*(y^2*min 1 (((Q₀:ℝ)/2^j)^2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [mul_min_of_nonneg _ _ (by positivity),mul_one]
            exact le_min h2 h3
        _ = (y*x)^2*min 1 (((Q₀:ℝ)/2^j)^2) := by ring
        _ = _ := by rw [← e]
    calc _ ≤ ∑ R ∈ F, κ*W*(C/(s*√((2:ℝ)^j))) := sum_le_sum hterm
      _ = F.card*(κ*W*(C/(s*√((2:ℝ)^j)))) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 4*ρ*2^j*x^2*(κ*W*(C/(s*√((2:ℝ)^j)))) := by gcongr
      _ = 4*κ*C*(s/G)*(√((2:ℝ)^j)*(x^2*W)) := by
        have e : (2:ℝ)^j = √((2:ℝ)^j)*√((2:ℝ)^j) := (mul_self_sqrt hd.le).symm
        have h7 : 0 < √((2:ℝ)^j) := sqrt_pos.mpr hd
        rw [hρ]
        set u := √((2:ℝ)^j)
        rw [show 4*(s^2/(G:ℝ))*2^j*x^2 = 4*(s^2/(G:ℝ))*(u*u)*x^2 by rw [← e]]
        field_simp
      _ ≤ 4*κ*C*(s/G)*(√((2:ℝ)^j)*((Q₀:ℝ)^2*min 1 (((Q₀:ℝ)/2^j)^2))) := by gcongr
      _ = _ := by unfold dyad; ring
  change ∑ R ∈ S, _ ≤ _
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_sum fun j _ => hfib j).trans ?_
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (dyad_sum hQ' _) (by positivity))
      (le_trans (le_of_eq ?_) hb)
  ring

end OracleCount.GridFine
