module

public import JumpRisk.Oracle.Line
public import SharpRisk.Compare

/-! # Comparison with mesh partitions on a block close to a line

`good_compare`: if f is within θ/N of a line with slope at most R on a block, then the best mesh
partition of the block is almost as good as any partition with real knots. The proof replaces f
by a Lipschitz density with the same values as the line, uses `block_compare` for it, and goes
back. Both changes cost a factor 1+ε and errors of order θ². -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

/-- Costs that are close up to a factor and a term proportional to the length. -/
theorem opt_affine {c c' : ℕ → ℕ → ℝ} {r κ : ℝ} {m : ℕ}
    (h : ∀ i j, i < j → j ≤ m → c i j ≤ r * c' i j + κ * ((j:ℝ)-i)) :
    opt c m ≤ r * opt c' m + κ * m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq c' hm
      have h1 := ih i hi fun a b hab hb => h a b hab (hb.trans hi.le)
      have h2 := h i m hi le_rfl
      rw [he, mul_add]
      linarith [opt_le c hi]

variable {f φ : ℝ → ℝ} {M R θ ω ρ ε η : ℝ} {n N T k J : ℕ} {X : Fin n → ℝ}

/-- Count errors for a nearby density. -/
theorem massErr_near (h : BDens f M) (hφ : Continuous φ) {l r e : ℝ} (hlr : l ≤ r)
    (he : ∀ y ∈ Icc l r, |f y - φ y| ≤ e) :
    (n * massErr φ X l r)^2 ≤ 2*(n * massErr f X l r)^2 + 2*(n*(e*(r-l)))^2 := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r)
    (f := fun y => f y - φ y) (C := e) fun y hy => he y (Ioc_subset_Icc_self (by
      rwa [uIoc_of_le hlr] at hy))
  rw [intervalIntegral.integral_sub (h.int _ _) (hφ.intervalIntegrable _ _), ← h.prim_sub,
    ← OracleCount.prim_sub hφ, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlr)] at h1
  set d := (prim f r - prim f l) - (prim φ r - prim φ l)
  have h2 : massErr φ X l r = massErr f X l r + d := by simp only [massErr, d]; ring
  have h3 : d^2 ≤ (e*(r-l))^2 := sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (n:ℝ))
  rw [h2]
  nlinarith [sq_nonneg (n * massErr f X l r - n*d)]

/-- The observable bounds for a nearby density. -/
theorem bounds_near (h : BDens f M) (hφ : Continuous φ) (hn : 0 < n) (hT : 0 < T) (hk : 0 < k)
    (hJ : J < N) (he : ∀ y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), |f y - φ y| ≤ θ/N)
    (hb : BlockBounds f X N T k J ω ρ) :
    BlockBounds φ X N T k J (2*ω + 2*(n/(N:ℝ)^3*θ^2)) (2*ρ + 8*(n/(N:ℝ)^3*θ^2)) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsub (i j : ℕ) (hj : j ≤ T*k) (y : ℝ) (hy : y ∈ Icc (node N (T*k) J i) (node N (T*k) J j)) :
      y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N) :=
    ⟨(node_ge_first _ _ _ i).trans hy.1, hy.2.trans (node_le_last hm hj _ _)⟩
  constructor
  · intro i hi y hy
    have h1 := massErr_near (n := n) (X := X) h hφ hy.1 fun t ht =>
      he t (hsub i (i+1) hi t ⟨ht.1, ht.2.trans hy.2⟩)
    have h2 := hb.cell i hi y hy
    have h3 : 0 ≤ y - node N (T*k) J i := sub_nonneg.mpr hy.1
    have h4 : y - node N (T*k) J i ≤ 1/(N*T) := by
      have := node_sub N (T*k) J i (i+1)
      have e1 : node N (T*k) J (i+1) - node N (T*k) J i ≤ 1/(N*T) := by
        rw [this]; push_cast
        rw [add_sub_cancel_left]
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hk') hN'.le
      linarith [hy.2]
    have h5 : (n*(θ/N*(y - node N (T*k) J i)))^2*(N*T)/n ≤ n/(N:ℝ)^3*θ^2 := by
      calc _ = n*θ^2*T/N*(y - node N (T*k) J i)^2 := by field_simp
        _ ≤ n*θ^2*T/N*(1/(N*T))^2 := by gcongr
        _ = n/(N:ℝ)^3*θ^2*(1/T) := by field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hT')
    calc _ ≤ (2*(n * massErr f X (node N (T*k) J i) y)^2 +
          2*(n*(θ/N*(y - node N (T*k) J i)))^2)*(N*T)/n := by gcongr
      _ = 2*((n * massErr f X (node N (T*k) J i) y)^2*(N*T)/n) +
          2*((n*(θ/N*(y - node N (T*k) J i)))^2*(N*T)/n) := by ring
      _ ≤ _ := by linarith
  · intro b hbm i hi j hj hij hik
    have h1 := massErr_near (n := n) (X := X) h hφ (node_mono N (T*k) J (show i ≤ j by omega))
      fun t ht => he t (hsub i j hj t ht)
    have h2 := hb.base b hbm i hi j hj hij hik
    have hv : (0:ℝ) < (j:ℝ)-i := by
      rw [sub_pos]; exact_mod_cast (show i < j by omega)
    have hv2 : (j:ℝ)-i ≤ T*k := by
      have : (j:ℝ) ≤ (T*k:ℕ) := by exact_mod_cast hj
      push_cast at this
      linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    rw [node_sub] at h1
    push_cast at h1
    have h5 : (n*(θ/N*(((j:ℝ)-i)/(N*(T*k)))))^2*(N*T)*k/(n*((j:ℝ)-i)) ≤ n/(N:ℝ)^3*θ^2 := by
      calc _ = n/(N:ℝ)^3*θ^2*(((j:ℝ)-i)/(T*k)) := by field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hv2)
    calc _ ≤ (2*(n * massErr f X (node N (T*k) J i) (node N (T*k) J j))^2 +
          2*(n*(θ/N*(((j:ℝ)-i)/(N*(T*k)))))^2)*(N*T)*k/(n*((j:ℝ)-i)) := by gcongr
      _ = 2*((n * massErr f X (node N (T*k) J i) (node N (T*k) J j))^2*(N*T)*k/(n*((j:ℝ)-i))) +
          2*((n*(θ/N*(((j:ℝ)-i)/(N*(T*k)))))^2*(N*T)*k/(n*((j:ℝ)-i))) := by ring
      _ ≤ _ := by linarith

/-- The error of `good_compare` in units of n/N³. -/
def goodErr (T : ℕ) (R θ ε η : ℝ) : ℝ :=
  4*η*R^2/T + 108*R^2/(T:ℝ)^3 + (5*(1+1/ε) + 4*(8*T/(ε*η^2)) + 16)*θ^2

/-- **Comparison on a block close to a line**, for every partition B. -/
theorem good_compare (h : BDens f M) (hθ : 0 ≤ θ) (hL : NearLine f N J R θ) (hn : 0 < n)
    (hX : ∀ i, 0 ≤ X i) {B : Bins} (hB : FreePartition B) (hT : 5 ≤ T) (hk : 0 < k) (hJ : J < N)
    (hN2 : 2 ≤ N) (hN : 3*(M+θ/N) < N) (hb : BlockBounds f X N T k J ω ρ)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hη0 : 0 < η) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) :
    blockOpt f X N (T*k) J ≤ (1+ε)^2*(1+3*ε) *
        (n * ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, (histogram X B x - f x)^2) +
      4*(8*T/(ε*η^2))*ω + 4*ρ + goodErr T R θ ε η * (n/(N:ℝ)^3) := by
  obtain ⟨b, a, ha, hab⟩ := hL
  have hT0 : 0 < T := by omega
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN0 : 0 < N := (Nat.zero_le J).trans_lt hJ
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN0
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hz0 : 0 ≤ (J:ℝ)/N := by positivity
  have he1 : ((J:ℝ)+1)/N ≤ 1 := block_end_le hJ
  have hw : ((J:ℝ)+1)/N - (J:ℝ)/N = 1/N := by ring
  have hze : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by linarith [(by positivity : (0:ℝ) ≤ 1/N)]
  have hθN : θ/N ≤ θ := div_le_self hθ hN1
  obtain ⟨φ, g, hφ, hval, hen⟩ := line_dens (b := b) (a := a) (B := M+θ/N) hJ hN2 hN
    (fun y hy => by linarith [(abs_le.mp (hab y hy)).1, h.le y])
    (add_nonneg h.M_nonneg (by positivity))
  have hnear : ∀ y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), |f y - φ y| ≤ θ/N := fun y hy => by
    have h1 := pos_sub (f y) (b + a*y)
    rw [max_eq_right (h.nonneg y), ← hval y hy] at h1
    exact h1.trans (hab y hy)
  have ha2 : a^2 ≤ R^2 := sq_le_sq' (by linarith [(abs_le.mp ha).1]) (abs_le.mp ha).2
  set A := 8*(T:ℝ)/(ε*η^2)
  have hA : 0 ≤ A := by positivity
  let q := (n:ℝ)/(N:ℝ)^3
  have hq : 0 ≤ q := by positivity
  set I := ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, (histogram X B x - f x)^2
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall hze fun _ => sq_nonneg _
  -- comparison for the Lipschitz density
  have h1 := block_compare hφ hn hX hB hT hk hJ (bounds_near h hφ.cont hn hT0 hk hJ hnear hb)
    hε hε1 hη hkη
  -- the energies
  have h3w : 3/((N:ℝ)*T) ≤ 1/N := by
    have : (5:ℝ) ≤ T := by exact_mod_cast hT
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have h3 : 0 ≤ 3/((N:ℝ)*T) := by positivity
  have e1 := hen _ _ le_rfl hze le_rfl
  have e2 := hen ((J:ℝ)/N) ((J:ℝ)/N + 3/((N:ℝ)*T)) le_rfl (by linarith) (by linarith)
  have e3 := hen (((J:ℝ)+1)/N - 3/((N:ℝ)*T)) (((J:ℝ)+1)/N) (by linarith) (by linarith) le_rfl
  rw [hw] at e1
  rw [add_sub_cancel_left] at e2
  rw [sub_sub_cancel] at e3
  have e4 : 2*η*n/((N:ℝ)^2*T) * (∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2) ≤ 2*η*R^2/T*q := by
    calc _ ≤ 2*η*n/((N:ℝ)^2*T) * (R^2*(1/N)) := by
          gcongr; exact e1.trans (by gcongr)
      _ = _ := by simp only [q]; field_simp
  have e5 : 9*n/((N:ℝ)*T)^2 * ((∫ x in (J:ℝ)/N..(J:ℝ)/N+3/((N:ℝ)*T), g x ^ 2) +
      ∫ x in ((J:ℝ)+1)/N-3/((N:ℝ)*T)..((J:ℝ)+1)/N, g x ^ 2) ≤ 54*R^2/(T:ℝ)^3*q := by
    calc _ ≤ 9*n/((N:ℝ)*T)^2 * (R^2*(3/((N:ℝ)*T)) + R^2*(3/((N:ℝ)*T))) := by
          gcongr
          · exact e2.trans (by gcongr)
          · exact e3.trans (by gcongr)
      _ = _ := by simp only [q]; field_simp; ring
  -- from the Lipschitz density to f in the loss of B
  have h2 := sq_pert (s := ε) (e := θ/N) (hist_err_int hφ.cont X hB hz0 hze he1)
    (h.hist_sq X B hz0 hze he1) hze hε fun y hy => by rw [abs_sub_comm]; exact hnear y hy
  rw [hw] at h2
  have h2' := mul_le_mul_of_nonneg_left h2 hn'.le
  have e6 : (n:ℝ)*((1+ε)*I + (1+1/ε)*(1/N*(θ/N)^2)) = (1+ε)*(n*I) + (1+1/ε)*(q*θ^2) := by
    simp only [q]; field_simp
  rw [e6] at h2'
  -- from f to the Lipschitz density in the mesh costs
  have h4 : blockOpt f X N (T*k) J ≤ (1+ε) * blockOpt φ X N (T*k) J + (1+1/ε)*(q*θ^2) := by
    have h5 := opt_affine (c := blockCost f X N (T*k) J) (c' := blockCost φ X N (T*k) J)
      (r := 1+ε) (κ := (1+1/ε)*(q*θ^2)/(T*k:ℕ)) (m := T*k) fun i j hij hj => by
        have hlt := node_strict hN0 hm J hij
        have h6 := sq_pert (s := ε) (e := θ/N) (h.sq_int' (sampleHeight X (node N (T*k) J i)
          (node N (T*k) J j)) (node N (T*k) J i) (node N (T*k) J j))
          (((continuous_const.sub hφ.cont).pow 2).intervalIntegrable _ _) hlt.le hε fun y hy =>
            hnear y ⟨(node_ge_first _ _ _ i).trans hy.1, hy.2.trans (node_le_last hm hj _ _)⟩
        have h7 := mul_le_mul_of_nonneg_left h6 hn'.le
        simp only [blockCost, binLossOf, sub_sq_comm _ (sampleHeight X _ _)]
        refine h7.trans_eq ?_
        rw [node_sub]
        have : ((T*k:ℕ):ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        simp only [q]
        field_simp
    rw [div_mul_cancel₀ _ (by exact_mod_cast hm.ne')] at h5
    exact h5
  -- together
  have hω : 0 ≤ ω := le_trans (by positivity) (hb.cell 0 hm _ ⟨le_rfl, node_mono _ _ _ (by omega)⟩)
  have hρ : 0 ≤ ρ := by
    have hkk : k ≤ T*k := Nat.le_mul_of_pos_left _ hT0
    have := hb.base 0 (by simp) 0 (Nat.zero_le _) k hkk (Or.inl rfl) (by omega)
    have h0 : (0:ℝ) ≤ (n * massErr f X (node N (T*k) J 0) (node N (T*k) J k))^2 * (N*T) * k /
      (n * ((k:ℝ)-(0:ℕ))) := by push_cast; rw [sub_zero]; positivity
    linarith
  let s := q*θ^2
  have hs : 0 ≤ s := by positivity
  have i1 : 0 ≤ 1+1/ε := by positivity
  let E := 2*η*R^2/T*q + 54*R^2/(T:ℝ)^3*q
  have hE : 0 ≤ E := by positivity
  let P := A*(2*ω + 2*s) + (2*ρ + 8*s) + E
  have hP : 0 ≤ P := by positivity
  have h8 : blockOpt φ X N (T*k) J ≤ (1+3*ε)*((1+ε)*(n*I) + (1+1/ε)*s) + P := by
    have := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ 1+3*ε)
    simp only [P, E, s]
    simp only [q] at this e4 e5 ⊢
    linarith
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 1+ε)
  have j1 : (1+ε)*P ≤ 2*P := mul_le_mul_of_nonneg_right (by linarith) hP
  have j2 : (1+ε)*(1+3*ε)*((1+1/ε)*s) ≤ 4*((1+1/ε)*s) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have j3 : goodErr T R θ ε η * (n/(N:ℝ)^3) = 2*E + (5*(1+1/ε) + 4*A + 16)*s := by
    simp only [goodErr, E, s, A, q]; ring
  have j4 : (1+ε)^2*(1+3*ε)*(n*I) = (1+ε)*((1+3*ε)*((1+ε)*(n*I))) := by ring
  rw [j3, j4]
  simp only [P] at j1
  change _ ≤ (1+ε) * blockOpt φ X N (T*k) J + (1+1/ε)*s at h4
  linarith

end OracleCount.JumpRisk
