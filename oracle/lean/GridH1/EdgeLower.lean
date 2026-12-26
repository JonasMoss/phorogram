module

public import GridH1.EdgePack
public import GridH1.StrictChain
public import GridH1.FineLower

/-! Intermediate lower bound from the occupation of the two edge strips. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral GridMiddle
variable {f g : ℝ → ℝ}

private theorem budget_root {N n : ℕ} {C : ℝ} (hN : 0 < N) (hn : 0 < n)
    (hc : 0 < C) (D k : ℕ) :
    (edgeBudget C n (N*n) D k 1:ℝ) ≤
      6*(28*C/√(1/(N:ℝ))+2)*(√k*√D)+1 := by
  let J := 28*C/√(1/(N:ℝ))
  have hj : 0 < J := by unfold J; positivity
  change _ ≤ 6*(J+2)*(√k*√D)+1
  by_cases h : D ≤ k
  · have hd : (D:ℝ) ≤ √k*√D := by
      calc (D:ℝ) = √D*√D := (Real.mul_self_sqrt (by positivity)).symm
           _ ≤ _ := by gcongr
    refine (Nat.cast_le.mpr (min_le_left _ _)).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    nlinarith [mul_nonneg hj.le (by positivity : 0 ≤ √(k:ℝ)*√D)]
  have hk : (k:ℝ) ≤ √k*√D := by
    calc (k:ℝ) = √k*√k := (Real.mul_self_sqrt (by positivity)).symm
         _ ≤ _ := by gcongr; omega
  have hd : (k:ℝ)*√((D/k:ℕ):ℝ) ≤ √k*√D := by
    have e : (k:ℝ)*((D/k:ℕ):ℝ) ≤ D := by exact_mod_cast Nat.mul_div_le D k
    calc
      _ = √k*√((k:ℝ)*((D/k:ℕ):ℝ)) := by
        rw [sqrt_mul (by positivity),← mul_assoc,Real.mul_self_sqrt (by positivity)]
      _ ≤ _ := by gcongr
  have hcost : (hitBudget C n (N*n) (D/k) 1:ℝ) ≤ J*√((D/k:ℕ):ℝ)+2 := by
    unfold hitBudget
    rw [show (n:ℝ)/(N*n:ℕ) = 1/(N:ℝ) by push_cast; field_simp]
    rw [Nat.cast_add,Nat.cast_one]
    have he := Nat.ceil_lt_add_one (show 0 ≤ 4*(6*1+1)*C*√((D/k:ℕ):ℝ)/√(1/(N:ℝ)) by positivity)
    unfold J
    rw [div_mul_eq_mul_div]
    linarith
  refine (Nat.cast_le.mpr (min_le_right _ _)).trans ?_
  push_cast
  linarith [mul_le_mul_of_nonneg_left hd hj.le,
    mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg k)]

private theorem edge_cost {N : ℕ} {C L : ℝ} (hN : 0 < N) (hc : 0 < C) (hl : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (z : ℝ), 0 < n → 0 < z → 1 ≤ √(1+log n)*√((n:ℝ)*z) →
    ((2*(edgeBudget C n (N*n) ⌈2*(L*z)*(N*n:ℕ)⌉₊ (logBudget n) 1)+3:ℕ):ℝ) ≤
      K*(√(1+log n)*√((n:ℝ)*z)) := by
  let J := 6*(28*C/√(1/(N:ℝ))+2)
  have hj : 0 < J := by unfold J; positivity
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨max (2*J*√(9/log 2+1)*√(2*L*N+1)+5) (4*L*N+7),by positivity,fun n z hn hg hs => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_nonneg hn'
  let x := (n:ℝ)*z
  let y := 2*(L*z)*(N*n:ℕ)
  by_cases hx : 1 ≤ x
  case neg =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hs)
    have hcap : edgeBudget C n (N*n) ⌈y⌉₊ (logBudget n) 1 ≤ ⌈y⌉₊+1 := min_le_left _ _
    have hy : y ≤ 2*L*N := by
      rw [show y = 2*L*N*x by unfold y x; push_cast; ring]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hcap
    rw [Nat.cast_add,Nat.cast_one] at hcast
    rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
    unfold y at *
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*(L*z)*(N*n:ℕ) by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hd : (⌈y⌉₊:ℝ) ≤ (2*L*N+1)*x := by
    have e : y = 2*L*N*x := by unfold y x; push_cast; ring
    linarith [Nat.ceil_lt_add_one (by unfold y; positivity : 0 ≤ y)]
  have hk : (logBudget n:ℝ) ≤ (9/log 2+1)*(1+log n) := by
    have he := Nat.ceil_lt_add_one (show 0 ≤ 9*log n/log 2 by positivity)
    unfold logBudget
    rw [mul_div_right_comm] at he ⊢
    linarith [show 0 < 9/log 2 by positivity]
  have bound : √(logBudget n:ℝ)*√(⌈y⌉₊:ℝ) ≤
      √(9/log 2+1)*√(1+log n)*(√(2*L*N+1)*√x) := by
    rw [← sqrt_mul (by positivity : (0:ℝ) ≤ 9/log 2+1),← sqrt_mul (by positivity : 0 ≤ 2*L*N+1)]
    gcongr
  have he := (budget_root hN hn hc ⌈y⌉₊ (logBudget n)).trans
    (add_le_add (mul_le_mul_of_nonneg_left bound hj.le) (le_refl 1))
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
  change 2*(edgeBudget C n (N*n) ⌈y⌉₊ (logBudget n) 1:ℝ)+3 ≤ _ * (√(1+log n)*√x)
  have hu : 1 ≤ √(1+log n)*√x := hs
  unfold J at *
  linarith

variable {n : ℕ}

/-- Intermediate widths at a proposed scale z. Outside this set, width L*z
suffices for packing. The wider bound applies to every subset of bins. -/
def middleBins (P : Bins) (X : Fin n → ℝ) (G : ℕ) (L z : ℝ) : Bins :=
  P.filter fun e => 0 < sampleMass X e.1 e.2 ∧ 2*L*z < e.2-e.1 ∧
    (G:ℝ)*z*(e.2-e.1) < 2*L

def visitCost (K : ℝ) (n : ℕ) (z : ℝ) := K*(√(1+log n)*√((n:ℝ)*z))

def CrossingProfile (f : ℝ → ℝ) (X : Fin n → ℝ) (G : ℕ) (α β L K z : ℝ) : Prop :=
  ∃ (P : Bins) (U : Finset ℝ) (k : ℝ → ℝ × ℝ),
    GridFit f X G P ∧ gridMinOf f G X = (occupied X P:ℝ) ∧ Unmergeable f X P ∧
    α*(n:ℝ)^(2/3:ℝ) ≤ U.card ∧
    (∀ x ∈ U, k x ∈ P ∧ x ∈ Ico (k x).1 (k x).2 ∧
      RobustCrossing X (k x).1 (k x).2 (β/n) x) ∧
    (((U.filter fun x => k x ∉ middleBins P X G L z).card:ℝ) ≤
      gridMinOf f G X * visitCost K n z) ∧
    ∀ S : Bins, ((U.filter fun x => k x ∈ S).card:ℝ) ≤
      S.card * visitCost K n (1/√G)

theorem crossing_profile (hf : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ α β L K C : ℝ, 0 < α ∧ 0 < β ∧ 0 < L ∧ 0 < K ∧ 0 < C ∧
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, C*n ≤ G → G ≤ n^2 →
    ∀ z : ℝ, 1 ≤ √(1+log n)*√((n:ℝ)*z) →
      (iidLaw (densLaw f) n).real {X | ¬ CrossingProfile f X G α β L K z} ≤ δ := by
  have := hf.prob
  obtain ⟨a,lo,hi,A,B,O,_,D,β,η,α,hβ,hα,hcalm,ha,hA,hB,_,sp,_,hD,h⟩ :=
    strip_spot_full hf hne
  have hlo := sp.pos
  have hhi := sp.hi_pos
  let M := 2*hi + 4*(lo*η^2)/β
  have hm : 0 < M := by unfold M; positivity
  have ha' := abs_pos.mpr ha
  let L := √(24*M/|a|)
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨J,hJ,event⟩ := edge_event hf sp hA hB
  obtain ⟨N,hN⟩ := exists_nat_gt (max (24*M/β) (6*M))
  have hN₁ := (le_max_left _ _).trans hN.le
  have hN₂ := (le_max_right _ _).trans hN.le
  have hN0 : 0 < N := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 6*M) hN₂)
  obtain ⟨K,hk,cost⟩ := edge_cost hN0 hJ hl
  let C := max D (24*M/β)
  have hC : 0 < C := lt_of_lt_of_le (by linarith : 0 < D) (le_max_left _ _)
  refine ⟨α,β,L,K,C,hα,hβ,hl,hk,hC,fun δ hδ => ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h (δ/3) (by positivity),event (δ/3) (by positivity),ht.eventually_ge_atTop D,eventually_gt_atTop 0] with n hn hevent hd hn0 G hG hsG z hz1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hz : 0 < z := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn'.le h),mul_zero] at hz1
    norm_num at hz1
  have hg : (0:ℝ) < G := lt_of_lt_of_le (mul_pos hC hn') hG
  have hg0 : 0 < G := by exact_mod_cast hg
  obtain ⟨_,eq,eq'⟩ := cube_scale n
  have hT : (n:ℝ)^(1/3:ℝ) ≤ n := by
    exact le_trans (le_self_pow₀ (hD.trans hd) (by decide : (3:ℕ) ≠ 0)) eq.ge
  obtain ⟨E,_,hp,hX⟩ := hn G (le_trans (mul_le_mul (le_max_left _ _) hT
    (by positivity) hC.le) hG)
  have hH : 0 < N*n := Nat.mul_pos hN0 hn0
  obtain ⟨F,hpF,hF⟩ := hevent G (N*n) hsG hH (L/√G)
  obtain ⟨Z,hpZ,hZ⟩ := hevent G (N*n) hsG hH (L*z)
  have hu := measureReal_union_le (μ := iidLaw (densLaw f) n) Eᶜ (Fᶜ ∪ Zᶜ)
  refine le_trans ?_ (hu.trans ((add_le_add hp ((measureReal_union_le _ _).trans
    (add_le_add hpF hpZ))).trans_eq (by ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hf.reg n, offTimes_ae hf n (N*n)] with X reg off
  intro hx
  by_contra bad
  apply hx
  obtain ⟨hxE,hxF,hxZ⟩ : X ∈ E ∧ X ∈ F ∧ X ∈ Z := by simpa using bad
  obtain ⟨P,fit,he,strict⟩ := min_strict hf.cont X hg0
  have supply := ((hX X hxE P fit).2 D le_rfl hd).1
  have mesh : 8*M*(3/G) ≤ β/n := by
    have h1 : 24*M/β*n ≤ G := (mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le).trans hG
    field_simp at h1 ⊢
    linarith
  have hs : 0 < √(G:ℝ) := by positivity
  have size : 2*M*(3/G) ≤ |a| * (L/√G)^2/4 := by
    rw [div_pow,Real.sq_sqrt hg.le,show L^2 = 24*M/|a| from Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  have aux : 8*M*(3/((N*n:ℕ):ℝ)) ≤ β/n := by
    push_cast
    field_simp at hN₁ ⊢
    linarith
  have small : (n:ℝ)*(2*M*(3/((N*n:ℕ):ℝ))) ≤ 1 := by
    push_cast
    field_simp
    linarith
  obtain ⟨U,hcard,hU⟩ := supply
  choose! k hk' using fun x hx => (hU x hx).2
  rw [eq'] at hcard
  refine ⟨P,U,k,fit,he,strict,hcard,?_,?_,?_⟩
  · intro x hx
    obtain ⟨he,_,_,_,hmem,hr⟩ := hk' x hx
    exact ⟨he,hmem,hr⟩
  · let S := P.filter fun e => 0 < sampleMass X e.1 e.2 ∧ e ∉ middleBins P X G L z
    have hsize (e) (heS : e ∈ S) (_ : A ≤ e.1) (_ : e.2 ≤ B) (hd : 2*(L*z) < e.2-e.1) :
        2*M*(3/G) ≤ |a| * max ((L*z)^2) (L*z*(e.2-e.1)/2)/4 := by
      obtain ⟨he,hocc,hout⟩ := Finset.mem_filter.mp heS
      have hlong : 2*L ≤ (G:ℝ)*z*(e.2-e.1) :=
        le_of_not_gt fun ht => hout (Finset.mem_filter.mpr ⟨he,hocc,by linarith,ht⟩)
      refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_max_right _ _) (abs_nonneg a)) (by norm_num))
      have hsq : L^2 = 24*M/|a| := Real.sq_sqrt (by positivity)
      rw [eq_div_iff ha'.ne'] at hsq
      field_simp
      linarith only [hsq,mul_le_mul_of_nonneg_left hlong (show 0 ≤ L*|a| by positivity)]
    have count := edge_pack_on S hU hk' fit hf sp hcalm ha hn0 hg0 hβ (le_refl M)
      (mul_pos hl hz) mesh hsize hH aux small hA reg (off.counted hf) (hZ X hxZ)
    have sub : (U.filter fun x => k x ∉ middleBins P X G L z) ⊆
        U.filter fun x => k x ∈ S := by
      intro x hx
      obtain ⟨hx,ho⟩ := Finset.mem_filter.mp hx
      obtain ⟨he,_,_,_,hmem,hr⟩ := hk' x hx
      exact Finset.mem_filter.mpr ⟨hx,Finset.mem_filter.mpr ⟨he,hr.occupied_bin
        (by positivity) (fit.1.proper _ he).2.1 hmem.1,ho⟩⟩
    have hc : S.card ≤ occupied X P := Finset.card_le_card fun e he => by
      obtain ⟨he,hocc,_⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨he,hocc⟩
    refine (Nat.cast_le.mpr ((Finset.card_le_card sub).trans count)).trans ?_
    rw [he,Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hc) (cost n z hn0 hz hz1) (by positivity) (by positivity)
  · intro S
    have count := edge_pack_on S hU hk' fit hf sp hcalm ha hn0 hg0 hβ (le_refl M)
      (div_pos hl hs) mesh (fun _ _ _ _ _ => size.trans (by gcongr; exact le_max_left _ _))
      hH aux small hA reg (off.counted hf) (hF X hxF)
    refine (Nat.cast_le.mpr count).trans ?_
    rw [Nat.cast_mul]
    have hcost := cost n (1/√G) hn0 (by positivity) (by
      apply one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr
        (by linarith [log_nonneg (by exact_mod_cast hn0 : (1:ℝ) ≤ n)]))
      apply Real.one_le_sqrt.mpr
      rw [← mul_div_assoc,mul_one]
      exact (one_le_div hs).mpr ((sqrt_le_left hn'.le).mpr (by exact_mod_cast hsG)))
    rw [← mul_div_assoc,mul_one] at hcost
    exact mul_le_mul_of_nonneg_left hcost (by positivity)

private theorem edge_dens (hf : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, C*n ≤ G → G ≤ n^2 →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X <
        c*(n:ℝ)^(2/3:ℝ)/(√(1+log n)*√((n:ℝ)/√G))} ≤ δ := by
  have := hf.prob
  obtain ⟨α,β,L,K,C,hα,hβ,hl,hk,hC,h⟩ := crossing_profile hf hne
  refine ⟨α/K,C,by positivity,hC,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ,eventually_gt_atTop 0] with n hn hn0 G hG hsG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hg : (0:ℝ) < G := lt_of_lt_of_le (mul_pos hC hn') hG
  have hs : 0 < √(G:ℝ) := by positivity
  have hz : 1 ≤ √(1+log n)*√((n:ℝ)*(1/√G)) := by
    apply one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr
      (by linarith [log_nonneg (by exact_mod_cast hn0 : (1:ℝ) ≤ n)]))
    apply Real.one_le_sqrt.mpr
    rw [← mul_div_assoc,mul_one]
    exact (one_le_div hs).mpr ((sqrt_le_left hn'.le).mpr (by exact_mod_cast hsG))
  refine (measureReal_mono ?_).trans (hn G hG hsG _ hz)
  intro X hx profile
  obtain ⟨P,U,k,_,_,_,hcard,_,narrow,_⟩ := profile
  have empty : middleBins P X G L (1/√G) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    obtain ⟨_,_,hd,hd'⟩ := Finset.mem_filter.mp he
    rw [show (G:ℝ)*(1/√G) = √G by field_simp; rw [Real.sq_sqrt hg.le]] at hd'
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ hs] at hd
    linarith
  simp only [empty,Finset.notMem_empty,not_false_eq_true,Finset.filter_true,
    visitCost,← mul_div_assoc,mul_one] at narrow
  have hlog := log_nonneg (by exact_mod_cast hn0 : (1:ℝ) ≤ n)
  apply (show gridMinOf f G X < _ from hx).not_ge
  rw [div_mul_eq_mul_div, div_right_comm, div_le_iff₀ hk, div_le_iff₀ (by positivity)]
  exact (hcard.trans narrow).trans_eq (by ring)

/-- The lower constant is fixed before the tail probability. -/
theorem grid_edge_probability (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, C*n ≤ G → G ≤ n^2 →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X <
        c*(n:ℝ)^(2/3:ℝ)/(√(1+log n)*√((n:ℝ)/√G))} ≤ δ := by
  obtain ⟨x,hx,hx'⟩ := hne
  have h1 := edge_dens h.dens ⟨x,hx,by rwa [ext_eq hx]⟩
  simpa only [(ext_counts f _ _).1,h.law_ext] using h1


theorem grid_edge_mean (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, C*n ≤ G → G ≤ n^2 →
      c*(n:ℝ)^(2/3:ℝ)/(√(1+log n)*√((n:ℝ)/√G)) ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n := by
  obtain ⟨c,C,hc,hC,p⟩ := grid_edge_probability h hne
  refine ⟨c/2,C,half_pos hc,hC,?_⟩
  filter_upwards [p (1/2) (by norm_num)] with n hn G hG hsG
  exact le_trans (le_of_eq (by ring)) (mean_half h (by positivity) (hn G hG hsG))

end OracleCount.GridH1
