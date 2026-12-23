module

public import GridH1.ZeroEnergy
public import GridH1.ZeroFull

/-! # Pairs of bins that are not fine, inside one shell

The bound holds for all minimizers at once in which every pair of adjacent bins holds an
observation, on the event `Calm`. The factor `crowd` is 1 if the grid is coarser than the
observations, and 1+log n otherwise. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lo hi u v a ρ κ₁ κ₂ τ R : ℝ} {n G m M : ℕ} {X : Fin n → ℝ} {B : Bins}
  {k : ℕ → ℕ} {J : Finset ℕ}

/-- The pairs of adjacent bins in a shell that are not fine. The first pair is left out. -/
def ShellPairs (g : ℝ → ℝ) (κ₁ κ₂ u v : ℝ) (G m : ℕ) (k : ℕ → ℕ) (J : Finset ℕ) : Prop :=
  ∀ j ∈ J, 0 < j ∧ j+2 ≤ m ∧ u ≤ (k j:ℝ)/G ∧ (k (j+2):ℝ)/G ≤ v ∧
    Rough g κ₁ κ₂ ((k j:ℝ)/G) ((k (j+2):ℝ)/G)

/-- The price of several observations in one cell of the last depth. -/
def crowd (n G : ℕ) (x : ℝ) : ℝ := if (G:ℝ) < n*x then 1 else 1+log n

theorem crowd_one (n G : ℕ) (x : ℝ) : 1 ≤ crowd n G x := by
  unfold crowd
  split_ifs
  · exact le_rfl
  · linarith [log_natCast_nonneg n]

/-- The distribution function is positive in a shell. -/
theorem Shell.prim_pos (s : Shell f g lo hi u v a ρ) (hf : Dens f g) {x : ℝ} (h0 : 0 < x)
    (hu : u ≤ x) (hv : x ≤ v) : 0 < prim f x := by
  have h := hf.prim_lt h0 (.inr (lt_of_lt_of_le (mul_pos s.lo_pos s.a_pos) (s.low x ⟨hu, hv⟩)))
  rwa [prim_zero] at h

/-- The visited cells bound the number of pairs. -/
theorem pairs_cells (s : Shell f g lo hi u v a ρ) (hf : Dens f g) (hn : 0 < n) (hG : 0 < G)
    (hX : Calm f G X) (hfull : Full X G m k)
    (hs : GridSeq B G m k) (hJ : ShellPairs g κ₁ κ₂ u v G m k J) (hM : (n:ℝ)*width M ≤ 2) :
    (J.card:ℝ) ≤ 54*crowd n G (lo*a)*((∑ N ∈ Finset.range (M+1),
      ((J.image fun j => gridTime f G (k j)).image (cellOf N) ∩
        roughCells f g κ₁ κ₂ u v N).card : ℕ):ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  have hk (i j) (hij : i ≤ j) (hj : j ≤ m) : k i ≤ k j := hs.le_of_le hij hj
  have hunit {j} (hj : j ≤ m) : (k j:ℝ)/G ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hG').mpr ?_⟩
    have := hk j m hj le_rfl
    rw [hs.last] at this; exact_mod_cast this
  have hpos (j) (hj : j ∈ J) : 0 < gridTime f G (k j) := by
    obtain ⟨h0, h1, h4, h5, -⟩ := hJ j hj
    have h2 : 0 < k j := lt_of_lt_of_le ((Nat.zero_le _).trans_lt (hs.lt 0 (by omega)))
      (hk 1 j h0 (by omega))
    exact s.prim_pos hf (show (0:ℝ) < (k j:ℝ)/G by positivity) h4
      ((grid_le G (hk _ _ (by omega) h1)).trans h5)
  have hmon {i j} (hij : i ≤ j) (hj : j ≤ m) : gridTime f G (k i) ≤ gridTime f G (k j) :=
    gridTime_mono hf G (hk i j hij hj)
  set y := fun j => gridTime f G (k j) with hy
  have ho : Ordered y J := by
    refine ⟨hpos, fun j hj => hmon (by omega) (hJ j hj).2.1, fun j hj => ?_, fun i _ j hj hij =>
      hmon hij (by have := (hJ j hj).2.1; omega)⟩
    exact (hf.mono (hunit (hJ j hj).2.1).2).trans hf.prim_one.le
  have h1 := triples_split ho M
  have hsub (N : ℕ) : (tripleCells y J N).card ≤
      ((J.image y).image (cellOf N) ∩ roughCells f g κ₁ κ₂ u v N).card :=
    Finset.card_le_card (triples_rough (x := fun j => (k j:ℝ)/G) hf s.right (fun j hj => by
      obtain ⟨h0, h2, h3, h4, h5⟩ := hJ j hj
      exact ⟨h3, grid_le G (hk _ _ (by omega) h2), h4, hpos j hj, h5⟩) N)
  set S : ℕ → ℕ := fun N => ((J.image y).image (cellOf N) ∩ roughCells f g κ₁ κ₂ u v N).card
  have h2 : ((J.filter (Same y M)).card:ℝ) ≤ 52*crowd n G (lo*a)*S M := by
    unfold crowd
    split_ifs with hc
    · have h0 : J.filter (Same y M) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun j hj hsame => ?_
        obtain ⟨-, h2, h3, h4, -⟩ := hJ j hj
        have h5 : ((k j:ℝ)+2)/G ≤ (k (j+2):ℝ)/G := by
          refine div_le_div_of_nonneg_right ?_ hG'.le
          have := hs.lt j (by omega)
          have : k (j+1) < k (j+2) := hs.lt (j+1) (by omega)
          exact_mod_cast (by omega : k j + 2 ≤ k (j+2))
        have h6 := (s.mass hf h3 (grid_le G (hk _ _ (by omega) h2)) h4).1
        have h7 := cellOf_mem (N := M) (hpos j hj)
        have h8 := cellOf_mem (N := M) ((hpos j hj).trans_le (hmon (by omega) h2))
        change cellOf M (gridTime f G (k j)) = cellOf M (gridTime f G (k (j+2))) at hsame
        rw [← hsame] at h8
        have h9 := right_sub_left M (cellOf M (gridTime f G (k j)))
        have hla : 0 < lo*a := mul_pos s.lo_pos s.a_pos
        have h10 : lo*a*(2/G) ≤ width M := by
          have h11 : 2/(G:ℝ) ≤ (k (j+2):ℝ)/G - (k j:ℝ)/G := by
            rw [add_div] at h5; linarith
          have h12 := mul_le_mul_of_nonneg_left h11 hla.le
          have h13 : gridTime f G (k (j+2)) - gridTime f G (k j) < width M := by
            linarith [h7.1, h8.2]
          exact h12.trans (h6.trans h13.le)
        have h14 := (mul_le_mul_of_nonneg_left h10 hn'.le).trans hM
        have h15 : (n:ℝ)*(lo*a*(2/G)) = 2*(n*(lo*a)/G) := by ring
        rw [h15] at h14
        have h16 : 1 < n*(lo*a)/G := (one_lt_div hG').mpr hc
        linarith
      rw [h0]; simp
    · refine (pairs_same hf hn hX hfull hk hs.last (fun j hj => (hJ j hj).2.1) hpos hM).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast hsub M
  have h3 : (J.card:ℝ) ≤ 2*(∑ N ∈ Finset.range M, S N : ℕ) + (J.filter (Same y M)).card := by
    have h4 := h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Finset.sum_le_sum fun N _ => hsub N)) _)
    exact_mod_cast h4
  have h5 := crowd_one n G (lo*a)
  rw [Finset.sum_range_succ]
  push_cast at h3 ⊢
  have h6 : (0:ℝ) ≤ ∑ N ∈ Finset.range M, (S N:ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have h7 : (0:ℝ) ≤ S M := Nat.cast_nonneg _
  change (J.card:ℝ) ≤ 54*crowd n G (lo*a)*((∑ N ∈ Finset.range M, (S N:ℝ)) + S M)
  have h8 := mul_le_mul_of_nonneg_right h5 h6
  have h9 := mul_le_mul_of_nonneg_right h5 h7
  linarith

theorem shell_pairs {lo hi : ℝ} (hlo : 0 < lo) (hhi : 1 ≤ hi) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n G : ℕ), 0 < G → ∀ τ : ℝ, 2 ≤ τ → 1+log n ≤ τ → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ {u v a ρ : ℝ}, Shell f g lo hi u v a ρ →
    (n:ℝ)*a*ρ = τ^3 → ∀ {κ₁ κ₂ R : ℝ}, 0 < κ₁ → 0 < κ₂ → 0 < R →
    (ρ/(lo*κ₂))^5 + hi*ρ^3*a^2/(lo^4*κ₁) ≤ R^5 →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*crowd n G (lo*a)*(√(τ*R) + (1+log n)^2) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, Calm f G X → ∀ B, GridFit f X G B → ∀ m k, GridSeq B G m k →
        Full X G m k → ∀ J, ShellPairs g κ₁ κ₂ u v G m k J → (J.card:ℝ) ≤ V X := by
  let A₀ := (137*hi+72)/(2*lo)
  obtain ⟨A, hA, hvis⟩ := shell_visits (lo := lo) (A₀ := A₀) hhi (by positivity)
  refine ⟨4*(1+hi)+54*A+26*hi, by positivity, ?_⟩
  intro n G hG τ hτ2 hL f g hf u v a ρ s hnτ κ₁ κ₂ R h1 h2 hR hRR
  have := hf.prob
  have ha := s.a_pos
  have hρ := s.rho_pos
  have hτ : 0 < τ := by linarith
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn8 : (8:ℝ) ≤ n := by
    calc (8:ℝ) = 2^3 := by norm_num
      _ ≤ τ^3 := by gcongr
      _ = n*(a*ρ) := by rw [← hnτ]; ring
      _ ≤ n*1 := by have := s.small; gcongr
      _ = n := mul_one _
  have hn' : (0:ℝ) < n := by linarith
  have hn : 0 < n := by exact_mod_cast hn'
  have hc1 := crowd_one n G (lo*a)
  set c := crowd n G (lo*a) with hc
  have hc0 : 0 < c := by linarith
  set Y := √(τ*R) + (1+log n)^2 with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYs : √(τ*R) ≤ c*Y := by
    calc _ ≤ 1*Y := by rw [one_mul]; exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := by gcongr
  by_cases hGτ : G*ρ ≤ τ
  · refine ⟨fun _ => 4*(1+hi)*√(τ*R), integrable_const _, fun _ => by positivity, ?_,
      ae_of_all _ fun X _ B _ m k hs _ J hJ => ?_⟩
    · rw [integral_const, probReal_univ, one_smul]
      have := mul_le_mul_of_nonneg_left hYs (by positivity : 0 ≤ 4*(1+hi))
      have : 0 ≤ (54*A+26*hi)*(c*Y) := by positivity
      linarith
    · exact pairs_direct s hf hG h1 h2 hR hRR (fun i j hij hj => hs.le_of_le hij hj) hs.lt
        (fun j hj => (hJ j hj).2) (by linarith) hGτ
  push Not at hGτ
  obtain ⟨q, hq, hq1, hq2⟩ := lattice_size hτ hG hGτ.le
  obtain ⟨M, hM1, hM2⟩ := base_depth (x := 2/n) (by positivity)
    ((div_le_one hn').mpr (by linarith))
  have hMle : (n:ℝ)*width M ≤ 2 := by rw [le_div_iff₀ hn'] at hM1; linarith
  have hMge : 1 ≤ (n:ℝ)*width M := by rw [div_lt_iff₀ hn'] at hM2; linarith
  obtain ⟨hNi, hNm⟩ := latticeNoise_mean s hf hn hG hq hτ hq1
  let E (X : Fin n → ℝ) : ℝ := (136*hi+72)*(τ*a) + n*latticeNoise f u v G q X
  have hE0 (X) : 0 ≤ E X := by
    have := latticeNoise_nonneg (f := f) (u := u) (v := v) (G := G) X q
    positivity
  have hEi : Integrable E (iidLaw (densLaw f) n) :=
    (integrable_const _).add (hNi.const_mul _)
  have hEm : ∫ X, E X ∂iidLaw (densLaw f) n ≤ (137*hi+72)*(τ*a) := by
    simp only [E]
    rw [integral_add (integrable_const _) (hNi.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul]
    linarith
  obtain ⟨V, hV, hV0, hVm, hVa⟩ := hvis n M τ hτ2 hL hMge hf s (fun X => E X/(2*(lo*a)))
    (fun X => div_nonneg (hE0 X) (by positivity)) (hEi.div_const _)
    (by
      rw [integral_div, div_le_iff₀ (by positivity)]
      refine hEm.trans (le_of_eq ?_)
      simp only [A₀]; field_simp) h1 h2 hR hRR
  refine ⟨fun X => 54*c*V X + 26*hi*(1+log n), (hV.const_mul _).add (integrable_const _),
    fun X => by have := hV0 X; positivity, ?_, ?_⟩
  · rw [integral_add (hV.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have i1 := mul_le_mul_of_nonneg_left hVm (by positivity : 0 ≤ 54*c)
    have i2 : 1+log n ≤ c*Y := by
      calc 1+log n ≤ (1+log n)^2 := le_self_pow₀ (by linarith) (by norm_num)
        _ ≤ 1*Y := by rw [one_mul]; exact le_add_of_nonneg_left (by positivity)
        _ ≤ _ := by gcongr
    have i3 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ 26*hi)
    have i4 : 0 ≤ 4*(1+hi)*(c*Y) := by positivity
    linarith
  · filter_upwards [hVa, hf.reg n] with X hXV hreg hX B hB m k hs hfull J hJ
    have hVX := hV0 X
    rcases J.eq_empty_or_nonempty with h0 | hne
    · rw [h0]; simp; positivity
    have hk (i j) (hij : i ≤ j) (hj : j ≤ m) : k i ≤ k j := hs.le_of_le hij hj
    obtain ⟨p0, p1, p2, p3, -⟩ := hJ _ (J.min'_mem hne)
    obtain ⟨q0, q1, q2, q3, -⟩ := hJ _ (J.max'_mem hne)
    have hpq := J.min'_le_max' hne
    set i := J.min' hne
    set j := J.max' hne
    by_cases hlen : 1+log n ≤ n*a*((k (j+2):ℝ)/G-(k i:ℝ)/G)
    · have hlt : k i < k (j+2) := (hs.lt i (by omega)).trans_le (hk _ _ (by omega) q1)
      obtain ⟨C, hC, hCl⟩ := shell_cheap s hf hG hn (by linarith) hnτ hL hq hq1 hq2 hX hlt p2 q3
        hlen
      obtain ⟨w, hw, hwk⟩ := local_curve s hf hn hG hreg.mem hB hs (show i < j+2 by omega) q1 p2
        q3 hC (E := E X) hCl
      have hcells := pairs_cells s hf hn hG hX hfull hs hJ hMle
      have hv := hXV w (by convert hw using 1; field_simp) (J.image fun j => gridTime f G (k j))
        (fun y hy => by
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨r0, r1, r2, r3, -⟩ := hJ j' hj'
          have r4 : 0 < k j' := lt_of_lt_of_le ((Nat.zero_le _).trans_lt (hs.lt 0 (by omega)))
            (hk 1 j' r0 (by omega))
          have r5 : (k j':ℝ)/G ≤ 1 := (grid_le G (hk _ _ (by omega) r1)).trans (r3.trans s.right)
          have r6 := s.prim_pos hf (show (0:ℝ) < (k j':ℝ)/G by positivity) r2
            ((grid_le G (hk _ _ (by omega) r1)).trans r3)
          refine ⟨⟨r6, (hf.mono r5).trans hf.prim_one.le⟩, hwk j' (J.min'_le j' hj') ?_ (by omega)⟩
          have := J.le_max' j' hj'
          omega)
        (fun y hy => by
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨r0, r1, r2, r3, -⟩ := hJ j' hj'
          exact ⟨(k j':ℝ)/G, r2, (grid_le G (hk _ _ (by omega) r1)).trans r3, rfl⟩)
      refine hcells.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_)
      exact le_add_of_nonneg_right (by positivity)
    · have h3 := (s.mass hf p2 (grid_le G (hk i (j+2) (by omega) q1)) q3).2
      have h4 := mul_le_mul_of_nonneg_left h3 hn'.le
      have h5 := mul_le_mul_of_nonneg_left (not_le.mp hlen).le (by linarith : 0 ≤ hi)
      refine (pairs_few hf hn hX hfull hk hs.last hne (fun j hj => (hJ j hj).2.1) hhi ?_).trans
        (le_add_of_nonneg_left (by positivity))
      change n*(prim f ((k (j+2):ℝ)/G) - prim f ((k i:ℝ)/G)) ≤ _
      linarith

end OracleCount.GridH1
