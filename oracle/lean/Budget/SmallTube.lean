module

public import Threshold.QuietCells
public import SharpCount.Deficit
public import SharpCount.LowerCount
public import SharpRisk.LinearBlock
public import Budget.SmallCell
import Mathlib.Tactic

/-! # Many observations lie in the tube around zero

For the linear density. A partition with small excess has at least c T² observations with a gap in
(-1,0], where T is the cube root of n. All small levels are passed almost equally often, at once for
all partitions of bounded loss (`level_sum`). The sum over the integer levels up to aT gives at
least c a T³ observations with a gap of size at most aT (`tube_obs`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk SharpCount Threshold

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T h p b β δ : ℝ}

/-- The observations with time in I and a gap in (y-1,y]. -/
def atLevel (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (y : ℝ) (I : Set ℝ) : ℕ :=
  Set.ncard {i : Fin n | prim f (X i) ∈ I ∧ gap X B (X i) ∈ Ioc (y-1) y}

theorem atLevel_union (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (y : ℝ) {I J : Set ℝ}
    (h : Disjoint I J) : atLevel f X B y (I ∪ J) = atLevel f X B y I + atLevel f X B y J := by
  rw [atLevel, atLevel, atLevel, ← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  · congr 1; ext i; simp only [mem_union, mem_ofPred_eq]; tauto
  · exact Set.disjoint_left.mpr fun i h1 h2 => Set.disjoint_left.mp h h1.1 h2.1

/-- In a good cell the level bT is passed almost as often as the level 0. -/
theorem level_cell (hD : Dens f g) (hr : Reg f X) (hpos : ∀ i, 0 < f (X i)) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hB : FreePartition B) (hh : 0 < h) (hnh : 1 ≤ (n:ℝ)*h)
    (hu : HasEnergyOn (timeCurve f X B T) p (p+h) 1)
    (hG : ShiftGood β δ (1/√((n:ℝ)*h)) (windowJumps p h (times f X)))
    (hb : |b*T| ≤ β*√((n:ℝ)*h)) :
    (atLevel f X B 0 (Ioc p (p+h)) : ℝ) ≤ atLevel f X B (b*T) (Ioc p (p+h)) + √((n:ℝ)*h)*δ := by
  classical
  obtain ⟨u, hu1, hgap⟩ := window_gap hD hr hT hn hB hh hnh hu
  have hs : 0 < √((n:ℝ)*h) := Real.sqrt_pos.mpr (by linarith)
  set s := √((n:ℝ)*h) with hsdef
  let ε := 1/s
  have he : 0 < ε := by unfold ε; positivity
  have h1 := cell_ups hr hpos hh hnh hgap univ
  have h2 : atLevel f X B 0 (Ioc p (p+h)) =
      unitUps ε 0 (windowJumps p h (times f X)) u univ := by
    rw [← h1]; simp only [mem_univ, and_true, atLevel, ups, zero_sub]; rfl
  have hb' : |b*T/s| ≤ β := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact hb
  have h3 : unitUps ε 0 (windowJumps p h (times f X)) (fun t => u t + b*T/s) univ ≤
      atLevel f X B (b*T) (Ioc p (p+h)) := by
    have h4 := cell_ncard hr hpos hh hnh hgap fun _ y => y ∈ Ioc (b*T-1) (b*T)
    unfold unitUps atLevel
    refine (Set.ncard_le_ncard ?_ ?_).trans h4.symm.le
    · rintro t ⟨h6, -, ⟨h7, h8⟩, -⟩
      refine ⟨h6, ?_, ?_⟩
      · have := mul_lt_mul_of_pos_left h7 hs
        have e1 : s * -ε = -1 := by unfold ε; field_simp
        have e2 : s*(b*T/s) = b*T := by field_simp
        rw [e1, mul_sub, mul_add, e2] at this
        rw [mul_sub]; linarith
      · have := mul_le_mul_of_nonneg_left h8 hs.le
        have e2 : s*(b*T/s) = b*T := by field_simp
        rw [mul_zero, mul_sub, mul_add, e2] at this
        rw [mul_sub]; linarith
    · exact (Finset.finite_toSet _).subset fun t ht => ht.1
  have h6 := hG u hu1 _ hb'
  change ε * _ ≤ ε * _ + δ at h6
  have h7 := mul_le_mul_of_nonneg_left h6 hs.le
  have e3 : s*ε = 1 := by unfold ε; field_simp
  rw [mul_add, ← mul_assoc, ← mul_assoc, e3, one_mul, one_mul] at h7
  rw [h2]
  have : (unitUps ε 0 (windowJumps p h (times f X)) (fun t => u t + b*T/s) univ : ℝ) ≤
    atLevel f X B (b*T) (Ioc p (p+h)) := by exact_mod_cast h3
  linarith

/-- All small levels are passed almost as often as the level 0, for all partitions at once. -/
theorem level_sum {Λ δ : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) : ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ᶠ n : ℕ in atTop,
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw lin) n) ∧
      (∫ X, R X ∂iidLaw (densLaw lin) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw lin) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - lin x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ b : ℝ, |b| ≤ b₁ →
          (atLevel lin X B 0 univ : ℝ) ≤ atLevel lin X B (b*(n:ℝ)^(1/3:ℝ)) univ + R X := by
  classical
  obtain ⟨C₁, hC₁, H₁⟩ := grid_sum
  have hL : 0 ≤ Λ/(1/2) := by positivity
  have hK : 0 < C₁*(1+Λ/(1/2)) := by positivity
  set w := min 1 (δ/(C₁*(1+Λ/(1/2)))) with hwdef
  have hw : 0 < w := by positivity
  have hw1 : w ≤ 1 := min_le_left _ _
  have hwδ : C₁*(1+Λ/(1/2))*w ≤ δ := by
    rw [← le_div_iff₀' hK]; exact min_le_right _ _
  clear_value w
  obtain ⟨β, ε₀, hβ, hε₀, hlik⟩ := unit_shift (show 0 < w^5 by positivity)
    (show 0 < w^8 by positivity)
  have hD := lin_dens
  refine ⟨β*w^4, by positivity, ?_⟩
  filter_upwards [large_root (max 2 (max (1/w^4) (max (2/(ε₀*w^4)) (w^8))))] with n hTm
  set T := (n:ℝ)^(1/3:ℝ) with hTn
  simp only [max_le_iff] at hTm
  obtain ⟨m1, m2, m3, m4⟩ := hTm
  have hT : 0 < T := by linarith
  have hn : (n:ℝ) = T^3 := by rw [hTn]; exact root_cube n
  rw [div_le_iff₀ (by positivity)] at m2
  have h1 : 1/(T*w^4) < ε₀ := by
    rw [div_le_iff₀ (by positivity)] at m3
    rw [div_lt_iff₀ (by positivity)]; linarith [show T*(ε₀*w^4) = ε₀*(T*w^4) by ring]
  have hh : 0 < w^8/T := by positivity
  have hnh : (n:ℝ)*(w^8/T) = (T*w^4)^2 := by rw [hn]; field_simp
  have hnh1 : 1 ≤ (n:ℝ)*(w^8/T) := by rw [hnh]; exact one_le_pow₀ m2
  have hs : √((n:ℝ)*(w^8/T)) = T*w^4 := by rw [hnh, Real.sqrt_sq (by positivity)]
  have p0 : prim lin 0 = 0 := by simp [prim]
  have p1 : prim lin 1 = 1 := by
    have := lin_prim (le_refl (0:ℝ)) zero_le_one le_rfl
    rw [p0] at this; linarith
  set h := w^8/T with hhdef
  obtain ⟨R₁, r1, r2, r3, r4⟩ := H₁ (fun _ => ShiftGood β (w^5)) ∅ ε₀ w hw hw1
    (fun _ _ => hlik) lin _ hD n T m1 hn h 0 1 (Λ/(1/2)) m2 h1 rfl le_rfl le_rfl
    (by rw [zero_add, hhdef, div_le_one hT]; exact m4) hL (fun _ _ => by simpa using hT.le)
  refine ⟨R₁, r1, r2, ?_, ?_⟩
  · rw [root_sq, ← hTn]
    exact r3.trans (mul_le_mul_of_nonneg_right hwδ (sq_nonneg T))
  · filter_upwards [r4, hD.reg n, hD.positive n] with X hX hr hpos B hB hl b hb
    have hE := loss_energy (X := X) hD hB hT hn le_rfl zero_lt_one le_rfl
      (by norm_num : (0:ℝ) < 1/2) fun x hx => by
        rw [show lin x = density x from ext_eq hx]; exact (density_bounds hx).1
    rw [p0, p1] at hE
    have hE' := hE.mono le_rfl le_rfl (show _ ≤ Λ/(1/2)*T by
      rw [div_mul_eq_mul_div]; gcongr)
    let Z (I : Set ℝ) : ℝ := (atLevel lin X B 0 I : ℝ) - atLevel lin X B (b*T) I
    have hall (y : ℝ) : atLevel lin X B y univ = atLevel lin X B y (Ioc 0 1) := by
      unfold atLevel
      congr 1; ext i
      simp only [mem_univ, true_and, mem_ofPred_eq, iff_and_self]
      exact fun _ => Ioo_subset_Ioc_self (hr.tmem i)
    have a1 : Z (Ioc 0 1) ≤ R₁ X := by
      refine hX B hB hE' (1/T) le_rfl Z (fun p q r hpq hqr => ?_) (fun I => ?_)
        fun j _ h3 h4 he hg => ?_
      · have h5 (y : ℝ) := atLevel_union lin X B y (I := Ioc p q) (J := Ioc q r)
          (Ioc_disjoint_Ioc_of_le le_rfl)
        rw [Ioc_union_Ioc_eq_Ioc hpq hqr] at h5
        simp only [Z, h5]
        push_cast
        linarith
      · refine le_trans ?_ (le_max_left _ _)
        have h5 : (atLevel lin X B 0 I : ℝ) = upsTime lin X B I := by
          simp only [atLevel, upsTime, ups, zero_sub, mem_preimage]
        simp only [Z, h5]
        linarith [show (0:ℝ) ≤ atLevel lin X B (b*T) I from Nat.cast_nonneg _]
      · have h5 := level_cell (b := b) hD hr hpos hT hn hB hh hnh1 he hg (by
          rw [hs, abs_mul, abs_of_pos hT]
          calc |b| * T ≤ β*w^4*T := by gcongr
            _ = _ := by ring)
        rw [hs] at h5 ⊢
        simp only [Z]
        linarith
    rw [hall, hall]
    simp only [Z] at a1
    linarith

/-- **Many observations in the tube.** -/
theorem tube_obs : ∃ c b₁ : ℝ, 0 < c ∧ 0 < b₁ ∧ Mostly density (1/4) fun n X =>
    ∀ B, Excess density X B c → ∀ a : ℝ, 0 < a → a ≤ b₁ → 1 ≤ a*(n:ℝ)^(1/3:ℝ) →
      c*a*(n:ℝ) ≤ Set.ncard {i | |gap X B (X i)| ≤ a*(n:ℝ)^(1/3:ℝ)} := by
  classical
  obtain ⟨c₁, hc₁, hlow⟩ := ups_lower density_h1 ⟨0, by simp, by norm_num [density]⟩
  obtain ⟨M₁, hM₁, hbud⟩ := budget_tight density_h1 (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨b₁, hb₁, hlev⟩ := level_sum (Λ := M₁+c₁) (δ := c₁/2*(1/16)) (by positivity)
    (by positivity)
  have m1 := hlow.mostly (show (0:ℝ) < 1/16 by norm_num)
  have m2 : Mostly density (1/16) fun n X => Budget density M₁ n X := Mostly.of_bad hbud
  have m3 : Mostly density (1/16) fun n X => ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - lin x)^2) ≤ (M₁+c₁)*(n:ℝ)^(1/3:ℝ) →
        ∀ b : ℝ, |b| ≤ b₁ → (atLevel lin X B 0 univ : ℝ) ≤
          atLevel lin X B (b*(n:ℝ)^(1/3:ℝ)) univ + c₁/2*(n:ℝ)^(2/3:ℝ) :=
    Mostly.of_mean (P := fun n X v => ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - lin x)^2) ≤ (M₁+c₁)*(n:ℝ)^(1/3:ℝ) →
        ∀ b : ℝ, |b| ≤ b₁ → (atLevel lin X B 0 univ : ℝ) ≤
          atLevel lin X B (b*(n:ℝ)^(1/3:ℝ)) univ + v) (by positivity)
      (fun n X v v' hvv h1 B hB hl b hb => (h1 B hB hl b hb).trans (by linarith)) density_h1 (by
        have := density_h1.law_ext
        change densLaw lin = _ at this
        simpa only [sampleLaw, this] using hlev)
  refine ⟨min c₁ (c₁/2), b₁, by positivity, hb₁, ((m1.and m2).and m3).transfer (by norm_num) ?_⟩
  filter_upwards [large_root 1] with n hT1 X ⟨⟨h1, h2⟩, h3⟩ B hB a ha hab haT
  set T := (n:ℝ)^(1/3:ℝ) with hTn
  have hT : 0 < T := by linarith
  have hn : (n:ℝ) = T^3 := by rw [hTn]; exact root_cube n
  have hB1 : Excess density X B c₁ := ⟨hB.1, hB.2.trans (by gcongr; exact min_le_left _ _)⟩
  have k1 := h1 B hB1
  have k0 : (atLevel lin X B 0 univ : ℝ) = ups X B univ := by
    simp only [atLevel, ups, mem_univ, zero_sub]
  have kl : (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - lin x)^2) ≤ (M₁+c₁)*T := by
    rw [show lin = ext density from rfl, loss_ext le_rfl zero_le_one le_rfl]
    have := h2.1
    have h4 := hB1.2
    change n*histLoss density X B ≤ _
    rw [show cube n = T from rfl] at this
    linarith
  have k2 (b : ℝ) (hb : |b| ≤ b₁) : c₁/2*T^2 ≤ atLevel lin X B (b*T) univ := by
    have := h3 B hB.1 kl b hb
    rw [k0] at this
    rw [root_sq] at k1 this
    linarith
  set m := ⌊a*T⌋₊ with hm
  have hma : (m:ℝ) ≤ a*T := Nat.floor_le (by linarith)
  have hm1 : a*T < m+1 := Nat.lt_floor_add_one _
  have hm0 : 1 ≤ m := Nat.le_floor (by simpa using haT)
  -- the levels k+1-m for k < 2m
  let S (k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i =>
    gap X B (X i) ∈ Ioc ((k:ℝ)+1-m-1) ((k:ℝ)+1-m)
  have hS (k : ℕ) (hk : k ∈ Finset.range (2*m)) : c₁/2*T^2 ≤ (S k).card := by
    have hk' : (k:ℝ)+1 ≤ 2*m := by exact_mod_cast Finset.mem_range.mp hk
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have h5 := k2 (((k:ℝ)+1-m)/T) (by
      rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hab hT.le)
      rw [abs_le]; constructor <;> linarith)
    rw [div_mul_cancel₀ _ hT.ne'] at h5
    refine h5.trans (le_of_eq ?_)
    rw [atLevel, Set.ncard_eq_toFinset_card']
    congr 2
    ext i; simp [S]
  have hdis : (Finset.range (2*m) : Set ℕ).PairwiseDisjoint S := by
    intro j _ k _ hjk
    refine Finset.disjoint_left.mpr fun i hi hi' => hjk ?_
    have h5 := (Finset.mem_filter.mp hi).2
    have h6 := (Finset.mem_filter.mp hi').2
    have a1 : (j:ℝ) < k+1 := by linarith [h5.1, h6.2]
    have a2 : (k:ℝ) < j+1 := by linarith [h5.2, h6.1]
    have a3 : j < k+1 := by exact_mod_cast a1
    have a4 : k < j+1 := by exact_mod_cast a2
    omega
  have hsub : (Finset.range (2*m)).biUnion S ⊆
      Finset.univ.filter fun i => |gap X B (X i)| ≤ a*T := by
    intro i hi
    obtain ⟨k, hk, hi⟩ := Finset.mem_biUnion.mp hi
    have h5 := (Finset.mem_filter.mp hi).2
    have hk' : (k:ℝ)+1 ≤ 2*m := by exact_mod_cast Finset.mem_range.mp hk
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [abs_le]; constructor <;> linarith [h5.1, h5.2]
  have h7 : ((Finset.range (2*m)).biUnion S).card ≤ Set.ncard {i | |gap X B (X i)| ≤ a*T} := by
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext i; simp
  have h8 : (2*m:ℝ)*(c₁/2*T^2) ≤ ((Finset.range (2*m)).biUnion S).card := by
    rw [Finset.card_biUnion hdis, Nat.cast_sum]
    have := Finset.card_nsmul_le_sum _ (fun k => ((S k).card:ℝ)) _ hS
    rw [Finset.card_range, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have h9 : a*T ≤ 2*m := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm0
    linarith
  calc min c₁ (c₁/2)*a*n ≤ c₁/2*a*n := by gcongr; exact min_le_right _ _
    _ = a*T*(c₁/2*T^2) := by rw [hn]; ring
    _ ≤ 2*m*(c₁/2*T^2) := by gcongr
    _ ≤ _ := h8.trans (by exact_mod_cast h7)

end OracleCount.Budget
