module

public import Count.LeafSum
public import Mathlib.Tactic.GCongr
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Push

/-! One continuation step. The last three knots of a chain and the counts of
its last two bins satisfy the merging inequality. Triples inside one dyadic
cell have small total weight, and larger triples are discounted by their level. -/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- The number of scales at which a and b lie in different cells. -/
def lvl (Q K a b : ℕ) : ℕ := ((range K).filter fun k => a/(Q*2^k) ≠ b/(Q*2^k)).card

theorem lvl_spec {Q K a b : ℕ} (hQ : 0 < Q) (hb : b ≤ Q*2^K) : b - a ≤ Q*2^(lvl Q K a b) := by
  have hle : lvl Q K a b ≤ K := (card_filter_le (range K) _).trans (card_range K).le
  rcases hle.eq_or_lt with h|h
  · rw [h]; omega
  have hs : a/(Q*2^(lvl Q K a b)) = b/(Q*2^(lvl Q K a b)) := by
    by_contra hne
    have hsub : range (lvl Q K a b+1) ⊆ (range K).filter fun k => a/(Q*2^k) ≠ b/(Q*2^k) := by
      intro k hk
      have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),fun he => hne ?_⟩
      have e : Q*2^(lvl Q K a b) = Q*2^k*2^(lvl Q K a b-k) := by
        rw [mul_assoc,← pow_add,Nat.add_sub_cancel' hk']
      rw [e,← Nat.div_div_eq_div_mul a (Q*2^k),← Nat.div_div_eq_div_mul b (Q*2^k),he]
    have := card_le_card hsub
    rw [card_range] at this
    change lvl Q K a b + 1 ≤ lvl Q K a b at this
    omega
  set D := Q*2^(lvl Q K a b)
  have hD : 0 < D := by unfold D; positivity
  have h1 := Nat.div_add_mod a D
  have h2 := Nat.div_add_mod b D
  have h3 := Nat.mod_lt b hD
  rw [hs] at h1
  omega

private def uu (q : ℝ) (d : ℕ) : ℝ := if (d:ℝ) ≤ q then 1 else (q/d)^2
private def vv (q : ℝ) (d : ℕ) : ℝ := if (d:ℝ) ≤ q then 1/√d else (q/d)^2/√q

private lemma uu_sum {Q : ℕ} (hQ : 0 < Q) (M : ℕ) :
    ∑ d ∈ range M, uu Q (d+1) ≤ if M ≤ Q then (M:ℝ) else 2*Q - (Q:ℝ)^2/M := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    by_cases h : M+1 ≤ Q
    · rw [ite_eq_left h]
      rw [ite_eq_left (by omega)] at ih
      have : uu Q (M+1) = 1 := ite_eq_left (by exact_mod_cast h)
      rw [this]; push_cast; linarith
    · rw [ite_eq_right h]
      have hu : uu Q (M+1) = ((Q:ℝ)/((M+1:ℕ):ℝ))^2 := ite_eq_right (by exact_mod_cast h)
      rw [hu]
      have hM : 0 < M := by omega
      have hM' : (0:ℝ) < M := by exact_mod_cast hM
      have hstep : ((Q:ℝ)/((M+1:ℕ):ℝ))^2 ≤ (Q:ℝ)^2/M - (Q:ℝ)^2/((M+1:ℕ):ℝ) := by
        push_cast
        rw [div_pow,div_sub_div _ _ hM'.ne' (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (Q:ℝ),mul_nonneg (sq_nonneg (Q:ℝ)) hM'.le]
      by_cases h' : M ≤ Q
      · rw [ite_eq_left h'] at ih
        have : M = Q := by omega
        subst this
        have e : (M:ℝ)^2/M = M := by field_simp
        rw [e] at hstep
        linarith
      · rw [ite_eq_right h'] at ih
        linarith

private lemma vv_sum {Q : ℕ} (hQ : 0 < Q) (M : ℕ) :
    ∑ d ∈ range M, vv Q (d+1) ≤ if M ≤ Q then 2*√(M:ℝ) else 2*√(Q:ℝ) + ((Q:ℝ) - (Q:ℝ)^2/M)/√(Q:ℝ) := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hsq : 0 < √(Q:ℝ) := sqrt_pos.mpr hQ'
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    by_cases h : M+1 ≤ Q
    · rw [ite_eq_left h]
      rw [ite_eq_left (by omega)] at ih
      have : vv Q (M+1) = 1/√((M+1:ℕ):ℝ) := ite_eq_left (by exact_mod_cast h)
      rw [this]
      have h1 : 0 < √((M+1:ℕ):ℝ) := sqrt_pos.mpr (by positivity)
      have h2 := sqrt_nonneg (M:ℝ)
      have e1 := mul_self_sqrt (show (0:ℝ) ≤ ((M+1:ℕ):ℝ) by positivity)
      have e2 := mul_self_sqrt (show (0:ℝ) ≤ (M:ℝ) by positivity)
      have : 1/√((M+1:ℕ):ℝ) ≤ 2*√((M+1:ℕ):ℝ) - 2*√(M:ℝ) := by
        rw [div_le_iff₀ h1]
        push_cast at e1 ⊢
        nlinarith [sq_nonneg (√((M:ℝ)+1) - √(M:ℝ))]
      linarith
    · rw [ite_eq_right h]
      have hu : vv Q (M+1) = ((Q:ℝ)/((M+1:ℕ):ℝ))^2/√(Q:ℝ) := ite_eq_right (by exact_mod_cast h)
      rw [hu]
      have hM : 0 < M := by omega
      have hM' : (0:ℝ) < M := by exact_mod_cast hM
      have hstep : ((Q:ℝ)/((M+1:ℕ):ℝ))^2/√(Q:ℝ) ≤ ((Q:ℝ)^2/M - (Q:ℝ)^2/((M+1:ℕ):ℝ))/√(Q:ℝ) := by
        apply div_le_div_of_nonneg_right _ hsq.le
        push_cast
        rw [div_pow,div_sub_div _ _ hM'.ne' (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (Q:ℝ),mul_nonneg (sq_nonneg (Q:ℝ)) hM'.le]
      rw [sub_div] at hstep ⊢
      by_cases h' : M ≤ Q
      · rw [ite_eq_left h'] at ih
        have : M = Q := by omega
        subst this
        have e : (M:ℝ)^2/M = M := by field_simp
        rw [e] at hstep
        linarith
      · rw [ite_eq_right h',sub_div] at ih
        linarith

theorem card_nat_between (N : ℕ) (x L : ℝ) (hL : 0 ≤ L) :
    (((range N).filter fun t : ℕ => x ≤ (t:ℝ) ∧ (t:ℝ) ≤ x+L).card:ℝ) ≤ L+1 := by
  let S := (range N).filter fun t : ℕ => x ≤ (t:ℝ) ∧ (t:ℝ) ≤ x+L
  by_cases hS : S.Nonempty
  · obtain ⟨a,ha,hmin⟩ := exists_min_image S id hS
    have ha' := (mem_filter.mp ha).2
    have hsub : S ⊆ Icc a (a+⌊L⌋₊) := by
      intro t ht
      have ht' := (mem_filter.mp ht).2
      have hle : a ≤ t := hmin t ht
      refine mem_Icc.mpr ⟨hle,?_⟩
      have : t - a ≤ ⌊L⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hle]; linarith)
      omega
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    have h' : (S.card:ℝ) ≤ (⌊L⌋₊:ℝ)+1 := by
      have : S.card ≤ ⌊L⌋₊+1 := by omega
      exact_mod_cast this
    exact h'.trans (by linarith [Nat.floor_le hL])
  · have : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    change (S.card:ℝ) ≤ _
    rw [this]; simp; positivity

/-- The merging inequality for three consecutive points of a chain. A point
is a grid index together with the number of observations to its left. -/
def Mergeable (ρ : ℝ) (P Q R : ℕ × ℕ) : Prop :=
  0 ≤ ((R.2:ℝ)-Q.2)*((Q.1:ℝ)-P.1) - ((Q.2:ℝ)-P.2)*((R.1:ℝ)-Q.1) ∧
  ((R.2:ℝ)-Q.2)*((Q.1:ℝ)-P.1) - ((Q.2:ℝ)-P.2)*((R.1:ℝ)-Q.1) ≤
    ρ*((Q.1:ℝ)-P.1)*((R.1:ℝ)-Q.1)*(((Q.1:ℝ)-P.1)+((R.1:ℝ)-Q.1))

private lemma level_weight {q x d : ℝ} (hq : 0 < q) (hd : 0 < d) (hx : d ≤ x) {l : ℕ}
    (h : x ≤ q*2^l) :
    (1/16:ℝ)^l * (√d*x) ≤ √q*q*(if d ≤ q then 1 else (q/d)^2) ∧
    (1/16:ℝ)^l * (1/√d) ≤ if d ≤ q then 1/√d else (q/d)^2/√q := by
  have hx0 : 0 < x := hd.trans_le hx
  have hw : (1/16:ℝ)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hw0 : (0:ℝ) < (1/16:ℝ)^l := by positivity
  have h4 : (1/16:ℝ)^l ≤ (q/x)^4 := by
    have h1 : (1/2:ℝ)^l ≤ q/x := by
      rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) hx0]
      linarith
    calc (1/16:ℝ)^l = ((1/2:ℝ)^l)^4 := by rw [← pow_mul,mul_comm l,pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 4
  have hsd := sqrt_pos.mpr hd
  have hsq := sqrt_pos.mpr hq
  constructor
  · split
    · next hle =>
      rw [mul_one]
      have hs : √d ≤ √q := sqrt_le_sqrt hle
      by_cases hxq : x ≤ q
      · calc _ ≤ 1*(√d*x) := by gcongr
          _ ≤ _ := by rw [one_mul]; gcongr
      · push Not at hxq
        have hr : q/x ≤ 1 := (div_le_one hx0).mpr hxq.le
        have h3 : (q/x)^4*x ≤ q := by
          have e : (q/x)^4*x = (q/x)^3*q := by field_simp
          rw [e]
          exact mul_le_of_le_one_left hq.le (pow_le_one₀ (by positivity) hr)
        calc _ = √d*((1/16:ℝ)^l*x) := by ring
          _ ≤ √q*q := by
            gcongr
            exact (mul_le_mul_of_nonneg_right h4 hx0.le).trans h3
    · next hlt =>
      push Not at hlt
      have hr : q/x ≤ 1 := (div_le_one hx0).mpr (hlt.le.trans hx)
      have hsx : √d ≤ √x := sqrt_le_sqrt hx
      have h5 : √(q/x) ≤ 1 := sqrt_le_one.mpr hr
      have h6 : q/x ≤ q/d := div_le_div_of_nonneg_left hq.le hd hx
      have e : (q/x)^4*(√x*x) = √q*q*((q/x)^2*√(q/x)) := by
        rw [sqrt_div hq.le]
        have := sqrt_pos.mpr hx0
        field_simp
        rw [show √x^2 = x from sq_sqrt hx0.le,show √q^2 = q from sq_sqrt hq.le]
        ring
      calc _ ≤ (q/x)^4*(√x*x) := by gcongr
        _ = _ := e
        _ ≤ √q*q*((q/d)^2*1) := by gcongr
        _ = _ := by ring
  · split
    · exact mul_le_of_le_one_left (by positivity) hw
    · next hlt =>
      push Not at hlt
      have hr : q/x ≤ 1 := (div_le_one hx0).mpr (hlt.le.trans hx)
      have h6 : q/x ≤ q/d := div_le_div_of_nonneg_left hq.le hd hx
      have h7 : (q/x)^4 ≤ (q/d)^2 := (pow_le_pow_of_le_one (by positivity) hr (by norm_num)).trans
        (pow_le_pow_left₀ (by positivity) h6 2)
      rw [mul_one_div]
      exact div_le_div₀ (by positivity) (h4.trans h7) hsq (sqrt_le_sqrt hlt.le)

theorem step_sum {Q₀ K G n : ℕ} {s C κ ρ : ℝ} (hQ : 0 < Q₀) (hG : 0 < G) (hK : G ≤ Q₀*2^K)
    (hs : 0 < s) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hρ : ρ = s^2/G)
    (hb : κ*C*(2*(s/G)*(√(Q₀:ℝ)*Q₀*Q₀) + 3*√(Q₀:ℝ)/s) ≤ 1) (P Q : ℕ × ℕ) (hPQ : P.1 < Q.1) :
    ∑ R ∈ (range (G+1) ×ˢ range (n+1)).filter (fun R => Q.1 < R.1 ∧ Mergeable ρ P Q R),
      κ*(1/16:ℝ)^(lvl Q₀ K P.1 R.1) * (C/(s*√((R.1:ℝ)-Q.1))) ≤ 1 := by
  have hQ' : (0:ℝ) < Q₀ := by exact_mod_cast hQ
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hsq := sqrt_pos.mpr hQ'
  have hq : (0:ℝ) < (Q.1:ℝ)-P.1 := sub_pos.mpr (by exact_mod_cast hPQ)
  let F (d : ℕ) : ℝ := κ*C*((s/G)*(√(Q₀:ℝ)*Q₀)*uu Q₀ (d+1) + vv Q₀ (d+1)/s)
  have hu0 (d) : 0 ≤ uu Q₀ d := by unfold uu; split <;> positivity
  have hv0 (d) : 0 ≤ vv Q₀ d := by unfold vv; split <;> positivity
  have hF (d) : 0 ≤ F d := by have := hu0 (d+1); have := hv0 (d+1); unfold F; positivity
  have key (c : ℕ) (hc : c ∈ range (G+1)) (hbc : Q.1 < c) :
      ∑ t ∈ (range (n+1)).filter (fun t => Mergeable ρ P Q (c,t)),
        κ*(1/16:ℝ)^(lvl Q₀ K P.1 c) * (C/(s*√((c:ℝ)-Q.1))) ≤ F (c-Q.1-1) := by
    have hd : (0:ℝ) < (c:ℝ)-Q.1 := sub_pos.mpr (by exact_mod_cast hbc)
    set d := (c:ℝ)-Q.1 with hdd
    set q := (Q.1:ℝ)-P.1 with hqq
    have hsd := sqrt_pos.mpr hd
    have hcard : (((range (n+1)).filter (fun t => Mergeable ρ P Q (c,t))).card:ℝ) ≤ ρ*d*(q+d)+1 := by
      have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
      refine le_trans ?_ (card_nat_between (n+1) (Q.2+((Q.2:ℝ)-P.2)*d/q) (ρ*d*(q+d)) (by positivity))
      refine Nat.cast_le.mpr (card_le_card ?_)
      intro t ht
      obtain ⟨ht,h1,h2⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨ht,?_,?_⟩
      · rw [← le_sub_iff_add_le',div_le_iff₀ hq]
        simp only at h1
        linarith
      · rw [add_assoc,← sub_le_iff_le_add',div_add' _ _ _ hq.ne',le_div_iff₀ hq]
        simp only at h2
        linarith
    have hl : q+d ≤ Q₀*2^(lvl Q₀ K P.1 c) := by
      have h := lvl_spec (a := P.1) (b := c) (K := K) hQ
        ((Nat.lt_succ_iff.mp (mem_range.mp hc)).trans hK)
      have h' : ((c-P.1:ℕ):ℝ) ≤ Q₀*2^(lvl Q₀ K P.1 c) := by exact_mod_cast h
      rw [Nat.cast_sub (hPQ.trans hbc).le] at h'
      unfold q d; linarith
    obtain ⟨hw1,hw2⟩ := level_weight hQ' hd (by linarith : d ≤ q+d) hl
    have hcast : ((c-Q.1-1+1:ℕ):ℝ) = d := by
      rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt hbc),Nat.cast_sub hbc.le]
    have eu : uu Q₀ (c-Q.1-1+1) = if d ≤ (Q₀:ℝ) then 1 else ((Q₀:ℝ)/d)^2 := by
      unfold uu; rw [hcast]
    have ev : vv Q₀ (c-Q.1-1+1) = if d ≤ (Q₀:ℝ) then 1/√d else ((Q₀:ℝ)/d)^2/√(Q₀:ℝ) := by
      unfold vv; rw [hcast]
    rw [← eu] at hw1
    rw [← ev] at hw2
    rw [sum_const,nsmul_eq_mul]
    set w := (1/16:ℝ)^(lvl Q₀ K P.1 c)
    have hw0 : 0 < w := by unfold w; positivity
    calc _ ≤ (ρ*d*(q+d)+1)*(κ*w*(C/(s*√d))) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = κ*C*((s/G)*(w*(√d*(q+d))) + (w*(1/√d))/s) := by
        rw [hρ]
        have e : d = √d*√d := (mul_self_sqrt hd.le).symm
        field_simp
        rw [show √d^2 = d from sq_sqrt hd.le]
        ring
      _ ≤ _ := by
        unfold F
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hw1 (by positivity)
        · exact div_le_div_of_nonneg_right hw2 hs.le
  have hsum : ∑ R ∈ (range (G+1) ×ˢ range (n+1)).filter (fun R => Q.1 < R.1 ∧ Mergeable ρ P Q R),
      κ*(1/16:ℝ)^(lvl Q₀ K P.1 R.1) * (C/(s*√((R.1:ℝ)-Q.1))) ≤
      ∑ c ∈ (range (G+1)).filter (fun c => Q.1 < c), F (c-Q.1-1) := by
    rw [sum_filter,sum_product,sum_filter]
    apply sum_le_sum
    intro c hc
    split
    · next hbc =>
      refine le_trans (le_of_eq ?_) (key c hc hbc)
      rw [sum_filter]
      apply sum_congr rfl
      intro t _
      simp only [hbc,true_and]
    · next hbc => simp [hbc]
  have hinj : ∑ c ∈ (range (G+1)).filter (fun c => Q.1 < c), F (c-Q.1-1) ≤ ∑ d ∈ range G, F d := by
    rw [← sum_image (f := F) (g := fun c => c-Q.1-1)]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
        obtain ⟨h1,h2⟩ := mem_filter.mp hc
        have := mem_range.mp h1
        exact mem_range.mpr (by omega)
      · exact fun d _ _ => hF d
    · intro c hc c' hc' h
      have h1 := (mem_filter.mp hc).2
      have h2 := (mem_filter.mp hc').2
      simp only at h
      omega
  refine (hsum.trans hinj).trans (le_trans ?_ hb)
  unfold F
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hU : ∑ d ∈ range G, uu Q₀ (d+1) ≤ 2*Q₀ := by
    refine (uu_sum hQ G).trans ?_
    split
    · next h => have : (G:ℝ) ≤ Q₀ := by exact_mod_cast h
                linarith
    · linarith [show 0 ≤ (Q₀:ℝ)^2/G by positivity]
  have hV : ∑ d ∈ range G, vv Q₀ (d+1) ≤ 3*√(Q₀:ℝ) := by
    refine (vv_sum hQ G).trans ?_
    split
    · next h =>
        have : √(G:ℝ) ≤ √(Q₀:ℝ) := sqrt_le_sqrt (by exact_mod_cast h)
        linarith
    · have h1 : ((Q₀:ℝ) - (Q₀:ℝ)^2/G)/√(Q₀:ℝ) ≤ (Q₀:ℝ)/√(Q₀:ℝ) :=
        div_le_div_of_nonneg_right (by linarith [show 0 ≤ (Q₀:ℝ)^2/G by positivity]) hsq.le
      rw [div_sqrt] at h1
      linarith
  apply add_le_add
  · calc _ ≤ s/G*(√(Q₀:ℝ)*Q₀)*(2*Q₀) := mul_le_mul_of_nonneg_left hU (by positivity)
      _ = _ := by ring
  · exact div_le_div_of_nonneg_right hV hs.le

end OracleCount
