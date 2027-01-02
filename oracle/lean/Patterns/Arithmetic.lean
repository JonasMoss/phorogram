module
public import Patterns.Empirical
import Mathlib.RingTheory.Int.Basic
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic

/-! # Which menus have pieces that are powers of one number

`pattern_limit` gives one constant for all densities unless all pieces are powers r^a of one
number. If the pieces are rational, r can be taken as 1/b with an integer b (`rational_base`).
A menu with a common lower bound on the pieces and infinitely many patterns is never an exception
(`dense_of_infinite`). -/
open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Patterns
open HaarRisk SharpRisk GeneralPilot Information

variable {ι : Type*} {S : ι → Pattern} {η : ℝ}

/-- Rational pieces that are powers of one number are powers of 1/b for an integer b. -/
theorem rational_base [Nonempty ι] (hq : ∀ i j, ∃ q : ℚ, (S i).p j = q) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) (h : ∀ i j, ∃ a : ℕ, (S i).p j = r^a) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ i j, ∃ a : ℕ, (S i).p j = (1/(b:ℝ))^a := by
  have hr0 : r ≠ 0 := hr.1.ne'
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ q : ℚ, r^m = q}
      zero_mem' := ⟨1,by simp⟩
      add_mem' := fun {a b} ⟨x,hx⟩ ⟨y,hy⟩ => ⟨x*y,by rw [zpow_add₀ hr0,hx,hy]; push_cast; rfl⟩
      neg_mem' := fun {a} ⟨x,hx⟩ => ⟨x⁻¹,by rw [zpow_neg,hx]; push_cast; rfl⟩ }
  obtain ⟨g,hg⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp (AddSubgroup.isAddCyclic H)
  have hgH : g ∈ H := by rw [← hg]; exact AddSubgroup.mem_zmultiples g
  have hG : (g.natAbs:ℤ) ∈ H := by
    rcases g.natAbs_eq with e|e
    · rwa [← e]
    · have := H.neg_mem hgH
      rwa [show ((g.natAbs:ℕ):ℤ) = -g by omega]
  choose a ha using h
  have dv (i) (j) : g.natAbs ∣ a i j := by
    have hm : (a i j:ℤ) ∈ H := by
      obtain ⟨q,hq⟩ := hq i j
      exact ⟨q,by rw [zpow_natCast,← ha,hq]⟩
    rw [← hg] at hm
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    rw [smul_eq_mul] at hk
    exact Int.natCast_dvd_natCast.mp ((Int.natAbs_dvd.mpr ⟨k,by rw [← hk]; ring⟩))
  have apos (i) (j) : 0 < a i j := by
    rcases Nat.eq_zero_or_pos (a i j) with e|e
    · have := (S i).p_lt j
      rw [ha,e,pow_zero] at this
      exact absurd this (lt_irrefl _)
    · exact e
  choose c hc using dv
  obtain ⟨ρ,hρ⟩ := hG
  rw [zpow_natCast] at hρ
  have hp (i) (j) : (S i).p j = (ρ:ℝ)^(c i j) := by rw [ha,hc,pow_mul,hρ]
  have cpos (i) (j) : 0 < c i j := Nat.pos_of_mul_pos_left (hc i j ▸ apos i j)
  have i := Classical.arbitrary ι
  have hρ0 : 0 < ρ := by
    have : (0:ℝ) < ρ := hρ ▸ pow_pos hr.1 _
    exact_mod_cast this
  have hρ1 : ρ < 1 := by
    by_contra! hle
    have h1 : (1:ℝ) ≤ ρ := by exact_mod_cast hle
    have := (S i).p_lt ⟨0,(S i).kpos⟩
    rw [hp] at this
    exact absurd (one_le_pow₀ h1) (not_le.mpr this)
  have hsum : ∑ j, ρ^(c i j) = 1 := by
    have := (S i).sum
    simp_rw [hp] at this
    exact_mod_cast this
  let A := ∑ j, c i j
  have hA (j) : c i j ≤ A := Finset.single_le_sum (f := c i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hd0 : (ρ.den:ℚ) ≠ 0 := by exact_mod_cast ρ.den_ne_zero
  have key : ∑ j, ρ.num^(c i j) * (ρ.den:ℤ)^(A-c i j) = (ρ.den:ℤ)^A := by
    have : ∑ j, (ρ.num:ℚ)^(c i j) * (ρ.den:ℚ)^(A-c i j) = (ρ.den:ℚ)^A := by
      rw [← one_mul ((ρ.den:ℚ)^A),← hsum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : ρ^(c i j) = (ρ.num:ℚ)^(c i j)/(ρ.den:ℚ)^(c i j) := by
        rw [← div_pow,Rat.num_div_den]
      have f : (ρ.den:ℚ)^A = (ρ.den:ℚ)^(A-c i j)*(ρ.den:ℚ)^(c i j) := by
        rw [← pow_add,Nat.sub_add_cancel (hA j)]
      rw [e,f]
      field_simp
    exact_mod_cast this
  have div : ρ.num ∣ (ρ.den:ℤ)^A := key ▸ Finset.dvd_sum fun j _ =>
    Dvd.dvd.mul_right (dvd_pow_self _ (cpos i j).ne') _
  have cop : IsCoprime ρ.num ((ρ.den:ℤ)^A) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using ρ.reduced)).pow_right
  have unit := cop.isUnit_of_dvd' dvd_rfl div
  have num : ρ.num = 1 := by
    rcases Int.isUnit_iff.mp unit with e|e
    · exact e
    · have := Rat.num_pos.mpr hρ0
      omega
  have val : (ρ:ℝ) = 1/(ρ.den:ℝ) := by
    have : ρ = 1/(ρ.den:ℚ) := by
      conv_lhs => rw [← Rat.num_div_den ρ,num]
      simp
    have h := congrArg (Rat.cast : ℚ → ℝ) this
    rwa [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] at h
  refine ⟨ρ.den,?_,fun i j => ⟨c i j,by rw [hp,val]⟩⟩
  by_contra! hlt
  have : ρ.den = 1 := by have := ρ.den_pos; omega
  rw [this] at val
  norm_num at val
  exact hρ1.ne (by exact_mod_cast val)

/-- **Rational menus.** For a finite menu with rational pieces, either all pieces are powers of 1/b
for one integer b, or one constant serves all densities. -/
theorem rational_limit [Finite ι] [Nonempty ι] (S : ι → Pattern)
    (hq : ∀ i j, ∃ q : ℚ, (S i).p j = q) :
    (∃ b : ℕ, 2 ≤ b ∧ ∀ i j, ∃ a : ℕ, (S i).p j = (1/(b:ℝ))^a) ∨
      ∃ L : ℝ, sharpC < L ∧ ∀ f, H1Density f → Tendsto (patternRisk S f) atTop (𝓝 (L * J f)) := by
  rcases pattern_limit S with ⟨r,hr,h⟩|h
  · exact Or.inl (rational_base hq hr h)
  · exact Or.inr h

/-- A menu with infinitely many patterns and a common lower bound on the pieces has a dense group
of log lengths. -/
theorem dense_of_infinite (h : Fine S η) (hi : (range S).Infinite) :
    Dense (AddSubgroup.closure (logSteps S) : Set ℝ) := by
  by_contra hd
  apply hi
  obtain ⟨s,hs⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp
    ((AddSubgroup.dense_or_isCyclic _).resolve_left hd)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/η)
  have hη := h.pos
  -- the possible pieces
  let F := (fun z : ℤ => Real.exp (z*s)) '' {z : ℤ | |z*s| ≤ -Real.log η}
  have fin : F.Finite := by
    rcases eq_or_ne s 0 with rfl|h0
    · refine (finite_singleton (1:ℝ)).subset ?_
      rintro _ ⟨z,_,rfl⟩
      simp
    · refine Set.Finite.image _ ((Set.finite_Icc (-⌈-Real.log η/|s|⌉) ⌈-Real.log η/|s|⌉).subset ?_)
      intro z hz
      have hz' : |(z:ℝ)| ≤ -Real.log η/|s| := by
        rw [le_div_iff₀ (abs_pos.mpr h0),← abs_mul]
        exact hz
      have h2 : ((|z|:ℤ):ℝ) ≤ (⌈-Real.log η/|s|⌉:ℤ) := by
        push_cast
        exact hz'.trans (Int.le_ceil _)
      exact abs_le.mp (by exact_mod_cast h2)
  have piece (i) (j) : (S i).p j ∈ F := by
    have hm : -Real.log ((S i).p j) ∈ AddSubgroup.zmultiples s := by
      rw [hs]
      exact AddSubgroup.subset_closure ⟨i,j,rfl⟩
    obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    rw [zsmul_eq_mul] at hz
    refine ⟨-z,?_,?_⟩
    · have h1 := Real.log_le_log hη (h.le i j)
      have h2 := Real.log_neg ((S i).pos j) ((S i).p_lt j)
      rw [mem_ofPred_eq]
      push_cast
      rw [neg_mul,hz,neg_neg,abs_of_neg h2]
      exact neg_le_neg h1
    · dsimp only
      push_cast
      rw [neg_mul,hz,neg_neg,Real.exp_log ((S i).pos j)]
  have size (i) : (S i).k < N := by
    have h1 : ((S i).k:ℝ)*η ≤ 1 := by
      rw [← (S i).sum]
      simpa using Finset.card_nsmul_le_sum Finset.univ (S i).p η fun j _ => h.le i j
    have h2 : ((S i).k:ℝ) ≤ 1/η := (le_div_iff₀ hη).mpr h1
    exact_mod_cast h2.trans_lt hN
  let code (Q : Pattern) : Σ k, Fin k → ℝ := ⟨Q.k,Q.p⟩
  have inj : Function.Injective code := by
    rintro ⟨k,p,_,_,_⟩ ⟨k',p',_,_,_⟩ e
    simp only [code,Sigma.mk.injEq] at e
    obtain ⟨rfl,e⟩ := e
    obtain rfl := eq_of_heq e
    rfl
  have all : (⋃ k ∈ Finset.range N, (Sigma.mk k) '' (univ.pi fun _ : Fin k => F) :
      Set (Σ k, Fin k → ℝ)).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => (Set.Finite.pi fun _ => fin).image _
  refine (all.preimage inj.injOn).subset ?_
  rintro _ ⟨i,rfl⟩
  refine mem_iUnion₂.mpr ⟨(S i).k,Finset.mem_range.mpr (size i),(S i).p,fun j _ => piece i j,rfl⟩

end OracleCount.Patterns
