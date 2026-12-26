module

public import LinearZero.RampGapTest

/-!
# What remains to certify the adaptive count decision

The quantitative separation statement concerns a *single* sample. If
it holds there, a successful finite-difference test certifies the entire
composition throughout the advertised input box. If it holds uniformly,
the probability estimate for second differences applies to near ties.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral
open FreeCuts GapMove

variable {n : ℕ} {X Y : Fin n → ℝ} {P Q : List Knot} {e a s η τ : ℝ}

/-- Positive increments only. Empty intervals at any position are ignored. -/
def increments : List ℕ → List ℕ
  | j :: k :: t => if j < k then (k-j) :: increments (k :: t) else increments (k :: t)
  | _ => []

def composition (P : List Knot) := increments (P.map Prod.snd)

theorem length_composition (P : List Knot) : (composition P).length = bins P := by
  induction P with
  | nil => rfl
  | cons j P ih =>
    cases P with
    | nil => rfl
    | cons k P =>
      change (increments (j.2 :: k.2 :: P.map Prod.snd)).length = _
      rw [increments,bins]
      unfold composition at ih
      simp only [List.map_cons] at ih
      split <;> simp [*,Nat.add_comm]

def NearTie (X : Fin n → ℝ) (e : ℝ) : Prop :=
  ∃ P Q, IsPartition X P ∧ IsPartition X Q ∧ loss ramp n P ≤ value X + e ∧
    loss ramp n Q ≤ value X + e ∧ composition P ≠ composition Q

/-- Open deterministic step. The two slope witnesses can be different
from the original competitors, for example the two splices. -/
def Separation (X : Fin n → ℝ) (e a : ℝ) : Prop :=
  NearTie X e → X ∈ separated n e a

theorem gap_of_pass (hs : 0 < s) (he : 2*e ≤ 1) (hsmall : s ≤ 1/(16*(n:ℝ)^2))
    (hscale : a*s = 16*e) (hcurv : 8*(4096*(n:ℝ)^5)*s ≤ a)
    {U : (Fin n → ℝ) → ℝ} (hu : Accurate Y s τ U) (ht : Pass Y s e τ U)
    (hsep : Separation Y e a) : ¬ NearTie Y e := by
  intro h
  obtain ⟨P,Q,i,hp,hq,hle⟩ := hsep h
  exact hle.not_gt (abs_lt.mp (pass_slopes hs he hsmall hscale hcurv hu ht hp hq i)).2

theorem local_order (hy : Room Y s) (hs : 0 < s) (hη : 2*η < s)
    (herr : ∀ i, |Y i-X i| ≤ η) :
    (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ (∀ i j, X i < X j ↔ Y i < Y j) := by
  have gap (i j : Fin n) (h : Y i < Y j) : X i < X j := by
    have l := (hy j).2.2 i (fun e => h.ne (congrArg Y e))
    rw [abs_of_pos (sub_pos.mpr h)] at l
    linarith [(abs_le.mp (herr i)).1,(abs_le.mp (herr j)).2]
  refine ⟨fun i => ?_,fun i j => ⟨fun h => ?_,gap i j⟩⟩
  · constructor <;> linarith [(hy i).1,(hy i).2.1,(abs_le.mp (herr i)).1,(abs_le.mp (herr i)).2]
  · by_contra! h'
    rcases h'.eq_or_lt with eq|lt
    · have l := (hy i).2.2 j (fun e => h.ne (congrArg X e.symm))
      rw [eq,sub_self,abs_zero] at l
      linarith
    · exact (gap _ _ lt).not_ge h.le

/-- A composition gap at the rational centre controls every optimum of
the true sample. No slope or randomness assumption enters this transfer. -/
theorem robust_count (hn : 0 < n) (hy : Room Y s) (hs : 0 < s)
    (hsmall : s ≤ 1/(16*(n:ℝ)^2)) (hη : 2*η < s)
    (herr : ∀ i, |Y i-X i| ≤ η) (hcost : 2*(256*(n:ℝ)^3*η) ≤ e)
    (hgap : ¬ NearTie Y e) (hp : IsPartition Y P) (hl : loss ramp n P ≤ value Y + e) :
    (∀ Q, IsOptimal ramp X Q → composition Q = composition P) ∧
      mMin ramp X = bins P ∧ mMax ramp X = bins P := by
  obtain ⟨hx,ord⟩ := local_order hy hs hη herr
  obtain ⟨hY,inj,_⟩ := shifted hy hs ⟨0,hn⟩ (t := 0) (by simpa using hs.le)
  simp only [shiftAt,add_zero,Function.update_eq_self] at hY inj
  obtain ⟨R,hr⟩ := exists_optimal ramp_density hn (fun i => Ioo_subset_Icc_self (hY i))
  have comp (Q) (hq : IsOptimal ramp X Q) : composition Q = composition P := by
    have hlip := (abs_le.mp (lipschitz hn hq hr hx hY ord herr)).1
    obtain ⟨S,hS,map,_,ll⟩ := transport hn hq.1 ((uniform_bound hn hq).trans (by norm_num))
      hx hY ord herr (by linarith)
    have same : composition S = composition Q := by simp [composition,map]
    rw [← same]
    by_contra ne
    exact hgap ⟨S,P,hS,hp,by rw [value_eq inj hr]; linarith,hl,ne⟩
  obtain ⟨_,ho⟩ := exists_optimal ramp_density hn (fun i => Ioo_subset_Icc_self (hx i))
  obtain ⟨A,ha,ea⟩ := ho.exists_mMin
  obtain ⟨B,hb,eb⟩ := ho.exists_mMax
  exact ⟨comp,by rw [← ea,← length_composition,comp A ha,length_composition],
    by rw [← eb,← length_composition,comp B hb,length_composition]⟩

/-- A successful round gives both exact extremes, conditional on the
single-sample separation lemma. -/
theorem exact_of_pass (hn : 0 < n) (hs : 0 < s) (he : 2*e ≤ 1)
    (hsmall : s ≤ 1/(16*(n:ℝ)^2)) (hscale : a*s = 16*e)
    (hcurv : 8*(4096*(n:ℝ)^5)*s ≤ a) (ha : a ≤ 1)
    {U : (Fin n → ℝ) → ℝ} (hu : Accurate Y s τ U) (ht : Pass Y s e τ U) (hτ : τ ≤ e/8)
    (herr : ∀ i, |Y i-X i| ≤ e/(16*(256*(n:ℝ)^3)))
    (hp : IsPartition Y P) (hw : loss ramp n P = U Y) (hsep : Separation Y e a) :
    (∀ Q, IsOptimal ramp X Q → composition Q = composition P) ∧
      mMin ramp X = bins P ∧ mMax ramp X = bins P := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ hn1
  have he0 : 0 ≤ e := by
    have hpos : 0 < 8*(4096*(n:ℝ)^5)*s := by positivity
    linarith [mul_pos (hpos.trans_le hcurv) hs]
  refine robust_count hn ht.1 hs hsmall ?_ herr ?_
    (gap_of_pass hs he hsmall hscale hcurv hu ht hsep) hp ?_
  · rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hn3 hs.le,mul_le_mul_of_nonneg_right ha hs.le]
  · field_simp
    linarith
  · have h := (hu ⟨0,hn⟩ 0 (.inl rfl)).2
    simp only [shiftAt,add_zero,Function.update_eq_self] at h
    linarith

/-- The proposed gap estimate conditional only on deterministic separation
at samples with room for the two probes. The near-tie event uses outer
measure and does not require a measurable choice of competing placements. -/
theorem gap_probability {p : ℝ → ℝ} {M : ℝ} (hp : IsDensity p) (hM : 0 ≤ M)
    (hden : ∀ᵐ x ∂volume, p x ≤ M) (hn : 0 < n) (ha : 0 < a) (ha' : a ≤ 1)
    (he : 0 < e) (he' : e ≤ a^2 / (128*(4096*(n:ℝ)^5)))
    (hsep : ∀ X : Fin n → ℝ, Room X (16*e/a) → Separation X e a) :
    let s := 16*e/a
    sampleLaw p n {X | NearTie X e} ≤ ENNReal.ofReal
      ((n:ℝ) * M * (2*n*s + 8*(4096*(n:ℝ)^5 + n*(256*(n:ℝ)^3))*s/a)) := by
  intro s
  obtain ⟨hs,h1,hsmall,hscale,hcurv⟩ := scale hn ha ha' he he' (s := s) rfl
  refine (measure_mono ?_).trans (test_probability hp hM hden hs ha le_rfl hsmall)
  intro X hX
  by_contra hn'
  have good (j : Fin n) : X ∉ bad value s a s j := fun h => hn' (mem_iUnion.mpr ⟨j,h⟩)
  have hx : Room X s := by
    intro j
    refine ⟨lt_of_not_ge (fun h => good j (.inl h)),
      lt_of_not_ge (fun h => good j (.inr (.inl h))), ?_⟩
    intro k hk
    exact lt_of_not_ge fun h => good j (.inr (.inr (.inl ⟨k,hk,h⟩)))
  exact hn' (separated_subset hs h1 ha hsmall hscale hcurv (hsep X hx hX))

end LinearZero.GapIntegral
