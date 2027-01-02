module

public import MenuSharp.MenuParts
public import MenuSharp.Places
public import MenuSharp.MenuMean
import Mathlib.Tactic

/-! # A menu, made periodic

`moreMenu` adds a point to every g cells. `isCut` repeats the menu with period m on all of ℤ.
`shift_cost_mean`: the least mean cost of a long piece of it is at most that of the menu, per unit
length. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite MenuLower
open SharpCount.Mesh (best tot cst)

/-- The menu on {1, …, m} with a point at every multiple of g. -/
def moreMenu (A : Finset ℕ) (g m : ℕ) : Finset ℕ :=
  A.filter (fun i => 0 < i ∧ i ≤ m) ∪ (Finset.Ioc 0 m).filter (g ∣ ·)

/-- The menu with period m. -/
def isCut (C : Finset ℕ) (m : ℕ) (t : ℤ) : Prop := ∃ i ∈ C, (m:ℤ) ∣ t - i

variable {A C : Finset ℕ} {g m k G M : ℕ}

theorem more_of {i : ℕ} (h : i ∈ A) (h0 : 0 < i) (hm : i ≤ m) : i ∈ moreMenu A g m :=
  Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, h0, hm⟩)

theorem more_card : (moreMenu A g m).card ≤ A.card + m/g := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_filter_le _ _) ?_)
  rw [Nat.Ioc_filter_dvd_card_eq_div]

/-- **The periodic menu is a pattern.** -/
theorem cut_pattern (hk : 0 < k) (hG : 0 < G) (hm : 0 < m) (hA : m ∈ A) :
    ∃ Nb : ℕ, Nb ≤ k*(moreMenu A (k*G) m).card ∧
      Pattern k m G Nb (isCut (moreMenu A (k*G) m) m) := by
  classical
  have hmz : (0:ℤ) < m := by exact_mod_cast hm
  refine ⟨_, ?_, ⟨hk, hm, fun t => ?_, fun t => ?_, rfl⟩⟩
  · have h1 : ((Finset.range (k*m)).filter fun x : ℕ => isCut (moreMenu A (k*G) m) m x) ⊆
        (Finset.range k ×ˢ moreMenu A (k*G) m).image fun p => m*p.1 + p.2%m := by
      intro x hx
      obtain ⟨hx, i, hi, hd⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_image.2 ⟨(x/m, i), Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, hi⟩, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Finset.mem_range.1 hx)
      · have h2 : i % m = x % m := (Nat.modEq_iff_dvd.2 hd)
        simp only [h2]
        exact Nat.div_add_mod x m
    refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_range]
  · refine exists_congr fun i => and_congr_right fun _ => ?_
    have e : t + ((k*m : ℕ):ℤ) - i = t - i + m*k := by push_cast; ring
    rw [e]
    exact dvd_add_left (dvd_mul_right _ _)
  · obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, (ρ:ℤ) = t % m := ⟨(t % m).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hmz.ne')⟩
    have h1 : ρ < m := by
      have := Int.emod_lt_of_pos t hmz
      omega
    have h2 : (m:ℤ) ∣ t - ρ := by rw [hρ]; exact Int.dvd_self_sub_emod
    obtain ⟨g, hg⟩ : ∃ g, g = k*G := ⟨_, rfl⟩
    have hg0 : 0 < g := hg ▸ Nat.mul_pos hk hG
    rw [← hg]
    have h3 : ρ < g*(ρ/g+1) := Nat.lt_mul_div_succ ρ hg0
    have h4 : g*(ρ/g) ≤ ρ := Nat.mul_div_le ρ g
    have h5 : g*(ρ/g+1) = g*(ρ/g) + g := by ring
    rcases le_or_gt (g*(ρ/g+1)) m with h | h
    · refine ⟨g*(ρ/g+1) - ρ, by omega, g*(ρ/g+1), ?_, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, h⟩,
          dvd_mul_right _ _⟩)
      · rw [Nat.cast_sub h3.le]
        convert h2 using 1; ring
    · refine ⟨m - ρ, by omega, m, more_of hA hm le_rfl, ?_⟩
      rw [Nat.cast_sub h1.le]
      convert h2 using 1; ring

open scoped Classical in
/-- The allowed points on a piece of M cells that starts at the place σ. -/
def piece (B : ℤ → Prop) (M : ℕ) (σ : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 M).filter fun q => q = M ∨ B ((σ:ℤ)+q)

theorem piece_mem {B : ℤ → Prop} {σ q : ℕ} :
    q ∈ piece B M σ ↔ (0 < q ∧ q ≤ M) ∧ (q = M ∨ B ((σ:ℤ)+q)) := by
  classical
  rw [piece, Finset.mem_filter, Finset.mem_Ioc]

theorem piece_last (B : ℤ → Prop) (hM : 0 < M) (σ : ℕ) : M ∈ piece B M σ :=
  piece_mem.2 ⟨⟨hM, le_rfl⟩, Or.inl rfl⟩

/-- **The mean cost of a long piece.** -/
theorem piece_mean {d : ℝ} (hd : 0 < d) (hm : 0 < m) (hC : m ∈ C)
    (hM : m ≤ M) (σ : ℕ) : barRisk (piece (isCut C m) M σ) 1 1 d M ≤
      (M:ℝ)/m*barRisk C 1 1 d m + 2*((m*d)^3/12+1) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hr := Nat.mod_lt σ hm
  have hs := Nat.div_add_mod σ m
  obtain ⟨q₀, hq⟩ : ∃ q₀, q₀ = m - σ%m := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (M-q₀)/m := ⟨_, rfl⟩
  have j1 : J*m ≤ M-q₀ := hJ ▸ Nat.div_mul_le_self _ _
  have j2 : M-q₀ < J*m+m := hJ ▸ Nat.lt_div_mul_add hm
  have d0 : (m:ℤ) ∣ (σ:ℤ) + q₀ := by
    refine ⟨σ/m + 1, ?_⟩
    have : σ + q₀ = m*(σ/m+1) := by rw [mul_add, mul_one]; omega
    exact_mod_cast this
  have mem {q : ℕ} (h0 : 0 < q) (h1 : q ≤ M) (h2 : isCut C m ((σ:ℤ)+q)) :
      q ∈ piece (isCut C m) M σ := piece_mem.2 ⟨⟨h0, h1⟩, Or.inr h2⟩
  have h := period_mean (A := piece (isCut C m) M σ) (C := C) (M := M) (q₀ := q₀) (J := J) hd hm hC
    (Or.inr (mem (by omega) (by omega) ⟨m, hC, dvd_sub_self_right.2 d0⟩)) (by omega)
    (piece_last _ (by omega) σ) (by omega) (by omega) (by omega) fun j hj i hi h0 him => by
      have h3 : (j+1)*m ≤ J*m := Nat.mul_le_mul_right m hj
      have h4 : (j+1)*m = j*m+m := by ring
      refine mem (by omega) (by omega) ⟨i, hi, ?_⟩
      have e : (σ:ℤ) + ((q₀+j*m+i : ℕ):ℤ) - i = σ + q₀ + m*j := by push_cast; ring
      rw [e]
      exact dvd_add d0 (dvd_mul_right _ _)
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (barRisk_nonneg hm 1 zero_le_one hd.le)) le_rfl)
  rw [le_div_iff₀ hm0]
  have : J*m ≤ M := by omega
  exact_mod_cast this

/-- The least partitions of all shifts. -/
theorem piece_parts {B : ℤ → Prop} {d x₁ V : ℝ} {P : ℕ} (hd : 0 < d) (hM : 0 < k*M)
    (h : ∀ σ, barRisk (piece B (k*M) σ) 1 1 d (k*M) ≤ V)
    (hV : V ≤ ∫ f, best (cst d (SharpCount.Mesh.path d f)) 0 (k*M) ∂gaussLaw + x₁*(k*d*M)) :
    ShiftParts k M P d x₁ B (fun σ => menuPart (piece B (k*M) σ) d (k*M)) ∧
      ∀ σ, ∫ f, tot (cst d (SharpCount.Mesh.path d f)) (menuPart (piece B (k*M) σ) d (k*M) f) 0 (k*M)
        ∂gaussLaw ≤ V := by
  have hp := fun σ f => menu_part hd hM (piece_last B hM σ) f
  have e (σ : ℕ) : (fun f => tot (cst d (SharpCount.Mesh.path d f))
      (menuPart (piece B (k*M) σ) d (k*M) f) 0 (k*M)) =
        fun f => opt (barCost (piece B (k*M) σ) (k*M) (modelCost 1 1 d f)) (k*M) :=
    funext fun f => (hp σ f).2.2
  have hV2 (σ : ℕ) : ∫ f, tot (cst d (SharpCount.Mesh.path d f))
      (menuPart (piece B (k*M) σ) d (k*M) f) 0 (k*M) ∂gaussLaw ≤ V := by
    rw [e]; exact h σ
  refine ⟨⟨fun σ f => (hp σ f).1, fun σ f q hq => ?_, fun σ Q => menuPart_measurable _ _ _ Q,
    fun σ => ?_, fun σ _ => (hV2 σ).trans hV⟩, hV2⟩
  · refine ((hp σ f).2.1 q hq).imp_right fun h => ?_
    exact (piece_mem.1 h).2.imp_left fun h => h.ge
  · rw [e]; exact barModel_int hM (piece_last B hM σ) 1 zero_le_one hd.le

end OracleCount.MenuSharp
