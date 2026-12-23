module

public import GridH1.Energy
public import GridH1.Level

/-! # A cheap competitor on the grid between two knots

`grid_flat` cuts a stretch where the discrepancy is within γ of a constant into grid bins of scaled
width about ρ. `grid_compete` puts one longer bin between two such stretches. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {l r T c ρ W γ : ℝ} {a b : ℕ}

theorem cell_cost (hT : 0 < T) (hn : (n:ℝ) = T^3) (hlr : l < r) {δ : ℝ} (hδ : 0 < δ)
    (hw : δ ≤ T*(r-l)) (h1 : |discr f X T l - c| ≤ γ) (h2 : |discr f X T r - c| ≤ γ) :
    (n:ℝ)*(massErr f X l r^2/(r-l)) ≤ 4*γ^2/δ := by
  have hw0 := sub_pos.mpr hlr
  have h3 : |T^2*massErr f X l r| ≤ 2*γ := by
    rw [discr_mass hlr.le]
    have := abs_sub (discr f X T r - c) (discr f X T l - c)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have h4 : (T^2*massErr f X l r)^2 ≤ (2*γ)^2 := by rw [← sq_abs]; gcongr
  have h5 : (n:ℝ)*(massErr f X l r^2/(r-l)) = (T^2*massErr f X l r)^2/(T*(r-l)) := by
    rw [hn]; field_simp
  rw [h5]
  calc _ ≤ (2*γ)^2/(T*(r-l)) := by gcongr
    _ ≤ (2*γ)^2/δ := by gcongr
    _ = _ := by ring

/-- N almost equal steps from 0 to q, for N ≤ q. -/
theorem even_steps {q N : ℕ} (hN : 0 < N) (hq : N ≤ q) (i : ℕ) :
    i*q/N < (i+1)*q/N ∧ (((i+1)*q/N:ℕ):ℝ) - ((i*q/N:ℕ):ℝ) ≤ 2*(q/N) ∧
      (q:ℝ)/N/2 ≤ (((i+1)*q/N:ℕ):ℝ) - ((i*q/N:ℕ):ℝ) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h0 : 1 ≤ q/N := (Nat.one_le_div_iff hN).mpr hq
  have h1 : i*q/N + q/N ≤ (i+1)*q/N := by
    rw [add_mul, one_mul]; exact Nat.div_add_div_le_add_div
  have h2 : (((i+1)*q/N:ℕ):ℝ) ≤ (((i+1)*q:ℕ):ℝ)/(N:ℝ) := Nat.cast_div_le
  have h3 : ((i*q:ℕ):ℝ)/N < ((i*q/N:ℕ):ℝ) + 1 := by
    rw [div_lt_iff₀ hN']
    have h4 : ((i*q:ℕ):ℝ) < ((i*q/N)*N+N:ℕ) := by exact_mod_cast Nat.lt_div_mul_add hN
    push_cast at h4 ⊢; linarith
  have h5 : (1:ℝ) ≤ q/N := by rw [le_div_iff₀ hN']; exact_mod_cast by simpa using hq
  have h6 : (((i+1)*q:ℕ):ℝ)/N = ((i*q:ℕ):ℝ)/N + q/N := by push_cast; ring
  have h7 : ((i*q/N:ℕ):ℝ) + ((q/N:ℕ):ℝ) ≤ (((i+1)*q/N:ℕ):ℝ) := by exact_mod_cast h1
  have h8 : (q:ℝ)/N < ((q/N:ℕ):ℝ) + 1 := by
    rw [div_lt_iff₀ hN']
    have h9 : (q:ℝ) < (q/N*N+N:ℕ) := by exact_mod_cast Nat.lt_div_mul_add (a := q) hN
    push_cast at h9 ⊢; linarith
  have h10 : (1:ℝ) ≤ ((q/N:ℕ):ℝ) := by exact_mod_cast h0
  exact ⟨by omega, by linarith, by linarith⟩

/-- Grid bins of scaled width about ρ on a flat stretch. -/
theorem grid_flat (h : Dens f g) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hG : 0 < G) (hρ : 0 < ρ)
    (hGρ : 2*T ≤ ρ*G) (hab : a < b) (hb : b ≤ G) (hlo : ρ ≤ T*((b:ℝ)/G-(a:ℝ)/G))
    (hhi : T*((b:ℝ)/G-(a:ℝ)/G) ≤ W)
    (hz : ∀ x ∈ Icc ((a:ℝ)/G) ((b:ℝ)/G), |discr f X T x - c| ≤ γ) :
    ∃ C, Patch (OnGrid G) ((a:ℝ)/G) ((b:ℝ)/G) C ∧ (n:ℝ)*lossOf f X C ≤
      (2*ρ)^2*(T*∫ x in (a:ℝ)/G..(b:ℝ)/G, g x ^ 2) + 32*W*γ^2/ρ^2 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  let q := b-a
  have hq' : ((q:ℕ):ℝ) = (b:ℝ)-a := Nat.cast_sub hab.le
  have hq0 : (0:ℝ) < q := by rw [hq']; exact sub_pos.mpr (by exact_mod_cast hab)
  have eq : T*((b:ℝ)/G-(a:ℝ)/G) = T*(q/G) := by rw [hq', sub_div]
  rw [eq] at hlo hhi
  let N := ⌈T*(q/G)/ρ⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hq1 : 1 ≤ T*(q/G)/ρ := (one_le_div hρ).mpr hlo
  have c1 : T*(q/G)/ρ ≤ N := Nat.le_ceil _
  have c2 : (N:ℝ) ≤ 2*(T*(q/G)/ρ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ T*(q/G)/ρ by positivity)
    change (N:ℝ) < _ at this; linarith
  have hNq : N ≤ q := by
    have h1 : 2*(T*(q/G)/ρ) ≤ q := by
      have : 2*(T*(q/G)/ρ) = 2*T/(ρ*G)*q := by field_simp
      rw [this]
      have h2 : 2*T/(ρ*G) ≤ 1 := (div_le_one (by positivity)).mpr hGρ
      nlinarith
    exact_mod_cast c2.trans h1
  let k (i : ℕ) : ℕ := a+i*q/N
  have k0 : k 0 = a := by simp [k]
  have kN : k N = b := by
    simp only [k]; rw [Nat.mul_div_cancel_left _ hN]; omega
  have hk (i) := even_steps hN hNq i
  have hmono : Monotone k := monotone_nat_of_le_succ fun i => by
    have := (hk i).1; simp only [k]; omega
  obtain ⟨C, hC, hl⟩ := knots_patch h X hG (a := k) N (fun i _ => by
    have := (hk i).1; simp only [k]; omega) (fun i hi => (hmono hi).trans (kN.le.trans hb))
  rw [k0, kN] at hC
  refine ⟨C, hC, ?_⟩
  have hstep (i : ℕ) : ρ/4 ≤ T*((k (i+1):ℝ)/G-(k i:ℝ)/G) ∧
      T*((k (i+1):ℝ)/G-(k i:ℝ)/G) ≤ 2*ρ := by
    obtain ⟨-, h2, h3⟩ := hk i
    have e : (k (i+1):ℝ)/G-(k i:ℝ)/G = ((((i+1)*q/N:ℕ):ℝ) - ((i*q/N:ℕ):ℝ))/G := by
      simp only [k]; push_cast; ring
    rw [e]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hG'.le) hT.le)
      rw [show T*((q:ℝ)/N/2/G) = T*(q/G)/(2*N) by field_simp, le_div_iff₀ (by positivity)]
      calc ρ/4*(2*N) ≤ ρ/4*(2*(2*(T*(q/G)/ρ))) := by gcongr
        _ = _ := by field_simp; norm_num
    · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hG'.le) hT.le).trans ?_
      rw [show T*(2*((q:ℝ)/N)/G) = 2*(T*(q/G)/N) by field_simp]
      rw [div_le_iff₀ hρ] at c1
      have : T*(q/G)/N ≤ ρ := by rw [div_le_iff₀ hN']; linarith
      linarith
  have hin (i : ℕ) (hi : i ≤ N) : (k i:ℝ)/G ∈ Icc ((a:ℝ)/G) ((b:ℝ)/G) := by
    have h1 := hmono (Nat.zero_le i)
    have h2 := hmono hi
    rw [k0] at h1; rw [kN] at h2
    exact ⟨grid_le G h1, grid_le G h2⟩
  have hI (i : ℕ) : 0 ≤ ∫ x in (k i:ℝ)/G..(k (i+1):ℝ)/G, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (grid_le G (hmono (Nat.le_succ i)))
      fun _ => sq_nonneg _
  have hterm (i) (hi : i ∈ Finset.range N) :
      (n:ℝ)*(((k (i+1):ℝ)/G - (k i:ℝ)/G)^2*(∫ x in (k i:ℝ)/G..(k (i+1):ℝ)/G, g x ^ 2) +
        massErr f X ((k i:ℝ)/G) ((k (i+1):ℝ)/G)^2/((k (i+1):ℝ)/G - (k i:ℝ)/G)) ≤
      (2*ρ)^2*(T*∫ x in (k i:ℝ)/G..(k (i+1):ℝ)/G, g x ^ 2) + 16*γ^2/ρ := by
    obtain ⟨s1, s2⟩ := hstep i
    have hi' := Finset.mem_range.mp hi
    have hlt : (k i:ℝ)/G < (k (i+1):ℝ)/G :=
      sub_pos.mp (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) s1) hT.le)
    have h1 := cell_cost (X := X) (f := f) (c := c) (γ := γ) hT hn hlt (by positivity) s1
      (hz _ (hin i hi'.le)) (hz _ (hin (i+1) hi'))
    rw [mul_add]
    refine add_le_add ?_ (h1.trans_eq (by field_simp; ring))
    set w := (k (i+1):ℝ)/G - (k i:ℝ)/G
    have hw : 0 ≤ T*w := le_trans (by positivity) s1
    have e : (n:ℝ)*(w^2*∫ x in (k i:ℝ)/G..(k (i+1):ℝ)/G, g x ^ 2) =
        (T*w)^2*(T*∫ x in (k i:ℝ)/G..(k (i+1):ℝ)/G, g x ^ 2) := by rw [hn]; ring
    rw [e]
    have := mul_nonneg hT.le (hI i)
    gcongr
  refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    intervalIntegral.sum_integral_adjacent_intervals (a := fun i => (k i:ℝ)/G)
      fun i _ => h.sq _ _, k0, kN, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  calc (N:ℝ)*(16*γ^2/ρ) ≤ 2*(W/ρ)*(16*γ^2/ρ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact c2.trans (by gcongr)
    _ = _ := by ring

/-- Flat stretches on both sides of one longer bin. -/
theorem grid_compete (h : Dens f g) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hG : 0 < G) (hρ : 0 < ρ)
    (hGρ : 2*T ≤ ρ*G) {k₁ x₁ x₂ k₂ : ℕ} {m₀ m₁ : ℝ} (hm : 0 < m₀) (hk : k₂ ≤ G)
    (h1 : ρ ≤ T*((x₁:ℝ)/G-(k₁:ℝ)/G)) (h1' : T*((x₁:ℝ)/G-(k₁:ℝ)/G) ≤ W)
    (h2 : ρ ≤ T*((k₂:ℝ)/G-(x₂:ℝ)/G)) (h2' : T*((k₂:ℝ)/G-(x₂:ℝ)/G) ≤ W)
    (h3 : m₀ ≤ T*((x₂:ℝ)/G-(x₁:ℝ)/G)) (h3' : T*((x₂:ℝ)/G-(x₁:ℝ)/G) ≤ m₁)
    (hz : ∀ x ∈ Icc ((k₁:ℝ)/G) ((x₁:ℝ)/G) ∪ Icc ((x₂:ℝ)/G) ((k₂:ℝ)/G),
      |discr f X T x - c| ≤ γ) :
    ∃ C, Patch (OnGrid G) ((k₁:ℝ)/G) ((k₂:ℝ)/G) C ∧ (n:ℝ)*lossOf f X C ≤
      ((2*ρ)^2+m₁^2)*(T*∫ x in (k₁:ℝ)/G..(k₂:ℝ)/G, g x ^ 2) + 64*W*γ^2/ρ^2 + 4*γ^2/m₀ := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have o1 : (k₁:ℝ)/G < (x₁:ℝ)/G := sub_pos.mp (pos_of_mul_pos_right (hρ.trans_le h1) hT.le)
  have o2 : (x₂:ℝ)/G < (k₂:ℝ)/G := sub_pos.mp (pos_of_mul_pos_right (hρ.trans_le h2) hT.le)
  have o3 : (x₁:ℝ)/G < (x₂:ℝ)/G := sub_pos.mp (pos_of_mul_pos_right (hm.trans_le h3) hT.le)
  have n1 : k₁ < x₁ := by exact_mod_cast (div_lt_div_iff_of_pos_right hG').mp o1
  have n2 : x₂ < k₂ := by exact_mod_cast (div_lt_div_iff_of_pos_right hG').mp o2
  have n3 : x₁ < x₂ := by exact_mod_cast (div_lt_div_iff_of_pos_right hG').mp o3
  obtain ⟨C₁, hC₁, b₁⟩ := grid_flat h hT hn hG hρ hGρ n1 (by omega) h1 h1'
    (fun x hx => hz x (.inl hx))
  obtain ⟨C₂, hC₂, b₂⟩ := grid_flat h hT hn hG hρ hGρ n2 hk h2 h2' (fun x hx => hz x (.inr hx))
  have hs := Patch.singleton (allowed := OnGrid G) o3 ⟨x₁, by omega, rfl⟩ ⟨x₂, by omega, rfl⟩
  have ha := hC₁.append hs o1.le o3.le
  refine ⟨_, ha.append hC₂ (o1.trans o3).le o2.le, ?_⟩
  rw [ha.lossOf_append hC₂, hC₁.lossOf_append hs,
    show lossOf f X {((x₁:ℝ)/G, (x₂:ℝ)/G)} = binLossOf f X ((x₁:ℝ)/G) ((x₂:ℝ)/G) by simp [lossOf]]
  have hb := mul_le_mul_of_nonneg_left (h.loss_le (X := X) o3) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [mul_add] at hb
  have hc := cell_cost (X := X) (f := f) (c := c) (γ := γ) hT hn o3 hm h3
    (hz _ (.inl ⟨o1.le, le_rfl⟩)) (hz _ (.inr ⟨le_rfl, o2.le⟩))
  have i1 : 0 ≤ T*∫ x in (k₁:ℝ)/G..(x₁:ℝ)/G, g x ^ 2 := mul_nonneg hT.le
    (intervalIntegral.integral_nonneg_of_forall o1.le fun _ => sq_nonneg _)
  have i2 : 0 ≤ T*∫ x in (x₁:ℝ)/G..(x₂:ℝ)/G, g x ^ 2 := mul_nonneg hT.le
    (intervalIntegral.integral_nonneg_of_forall o3.le fun _ => sq_nonneg _)
  have i3 : 0 ≤ T*∫ x in (x₂:ℝ)/G..(k₂:ℝ)/G, g x ^ 2 := mul_nonneg hT.le
    (intervalIntegral.integral_nonneg_of_forall o2.le fun _ => sq_nonneg _)
  have hd : (n:ℝ)*(((x₂:ℝ)/G-(x₁:ℝ)/G)^2*∫ x in (x₁:ℝ)/G..(x₂:ℝ)/G, g x ^ 2) ≤
      m₁^2*(T*∫ x in (x₁:ℝ)/G..(x₂:ℝ)/G, g x ^ 2) := by
    have : (n:ℝ)*(((x₂:ℝ)/G-(x₁:ℝ)/G)^2*∫ x in (x₁:ℝ)/G..(x₂:ℝ)/G, g x ^ 2) =
      (T*((x₂:ℝ)/G-(x₁:ℝ)/G))^2*(T*∫ x in (x₁:ℝ)/G..(x₂:ℝ)/G, g x ^ 2) := by rw [hn]; ring
    rw [this]
    have := pow_le_pow_left₀ (hm.le.trans h3) h3' 2
    gcongr
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.sq _ ((x₂:ℝ)/G)) (h.sq _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (h.sq _ ((x₁:ℝ)/G)) (h.sq _ _)]
  have e : 64*W*γ^2/ρ^2 = 32*W*γ^2/ρ^2+32*W*γ^2/ρ^2 := by ring
  have j1 := mul_nonneg (sq_nonneg m₁) i1
  have j2 := mul_nonneg (sq_nonneg m₁) i3
  have j3 := mul_nonneg (sq_nonneg (2*ρ)) i2
  rw [e]; linarith

end OracleCount.GridH1
