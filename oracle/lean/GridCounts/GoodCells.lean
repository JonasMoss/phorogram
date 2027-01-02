module

public import GridCounts.GoodLeaf
public import Count.LeafBound
public import Count.LeafSum
public import Count.Stopping

/-! Quiet cells with a knot, over the whole interval. Their number is at most
T √(2^m) in mean, uniformly over all curves with the given energy. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- The dyadic scales of the upper bound. -/
structure Scales (n : ℕ) (T : ℝ) (d J : ℕ) : Prop where
  cube : (n:ℝ) = T^3
  root : (2:ℝ)^d ≤ 2*T
  half : ∀ j ≤ J, width (d+j) ≤ 1/2
  count : ∀ j ≤ J, 1 ≤ (n:ℝ)*width (d+j)

theorem dyadic_inside {d m i k j : ℕ} (hj : j ≤ m) {x : ℝ}
    (hx : x = right (d+m) k) (hm : x ∈ Ioc (left (d+j) i) (left (d+j) i + width (d+j))) :
    left (d+j) i ≤ left (d+m) k ∧ right (d+m) k ≤ left (d+j) i + width (d+j) := by
  refine ⟨?_,hx ▸ hm.2⟩
  have hW := width_pos (d+m)
  have e : width (d+j) = (2^(m-j) : ℕ)*width (d+m) := by
    unfold width
    rw [show d+m = (d+j)+(m-j) by omega,pow_add (1/2:ℝ) (d+j)]
    push_cast
    rw [mul_left_comm,← mul_pow]
    norm_num
  have h1 := hm.1
  rw [hx,right,left,left,e,← mul_assoc] at h1
  have h2 := lt_of_mul_lt_mul_right h1 hW.le
  have h3 : i*2^(m-j) ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast h2)
  rw [left,left,e,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3) hW.le

theorem good_cells_near (A₀ : ℝ) (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T →
    Scales n T d J → ∀ m ≤ J, ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) →
    Integrable D (iidLaw linearLaw n) → ∫ X, D X ∂iidLaw linearLaw n ≤ A₀*T →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ U X) ∧
      ∫ X, U X ∂iidLaw linearLaw n ≤ A*(T*√((2:ℝ)^m)) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ S : Finset ℕ,
        (∀ k ∈ S, k < 2^(d+m) ∧ QuietCell n T (sampleTimes n X) (d+m) k ∧
          ∃ y ∈ Ioc (left (d+m) k) (right (d+m) k),
            |before (sampleTimes n X) y - (n:ℝ)*y - √(n:ℝ)*v y| ≤ √(n*width (d+m))) → (S.card:ℝ) ≤ U X := by
  obtain ⟨M,hM,hpot⟩ := fixed_sample_potential
  refine ⟨45*(10*(2+4*A₀)+20*M),by positivity,?_⟩
  intro n T d J hT hs m hmJ D hD hD0 hDi hDm
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hs.cube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hex (j : ℕ) (i : Fin (2^(d+j))) : ∃ K : (Fin n → ℝ) → ℝ, j ≤ m → Measurable K ∧ (∀ x, 1 ≤ K x) ∧
      Integrable (fun x => K x ^ 4) (iidLaw linearLaw n) ∧
      (∫ x, K x ^ 4 ∂iidLaw linearLaw n) ≤ M ∧
      ∀ᵐ x ∂iidLaw linearLaw n, ∀ u, HasEnergyOn u 0 1 1 → ∀ r ∈ Icc (1/√((n:ℝ)*width (d+j))) 1,
        tubeMass (1/√((n:ℝ)*width (d+j))) (windowJumps (left (d+j) i) (width (d+j)) (sampleTimes n x)) u r
          + 2*r ≤ K x * r := by
    by_cases hj : j ≤ m
    · have hw := width_pos (d+j)
      have h1 := hs.count j (hj.trans hmJ)
      have h2 : left (d+j) i + width (d+j) ≤ 1 := by
        have := right_le (d := d+j) i.isLt
        have h3 := right_sub_left (d+j) i
        linarith
      obtain ⟨K,a1,a2,a3,a4,_,a6⟩ := hpot n hn (left (d+j) i) (width (d+j)) (1/√((n:ℝ)*width (d+j)))
        (left_nonneg _ _) hw h2 (hs.half j (hj.trans hmJ)) (by positivity)
        ((div_le_one (by positivity)).mpr (one_le_sqrt.mpr h1))
        (by rw [div_pow,sq_sqrt (by positivity)]; field_simp)
      exact ⟨K,fun _ => ⟨a1,a2,a3,a4,a6⟩⟩
    · exact ⟨fun _ => 0,fun h => (hj h).elim⟩
  choose K hK using hex
  obtain ⟨U,hU,hUi,hUm,hUs⟩ := leaf_sum (P := iidLaw linearLaw n) (T := T) (A := 2+4*A₀) (M := M) (m := m+1)
    (B := fun j => 2^(d+j)) (K := K) (D := fun X => (2:ℝ)^d+2*(2*D X)) hT hM
    (fun j _ => by push_cast; rw [pow_add]; exact mul_le_mul_of_nonneg_right hs.root (by positivity))
    (fun j hj i => (hK j i (by omega)).1)
    (fun j hj i x => zero_le_one.trans ((hK j i (by omega)).2.1 x))
    (fun j hj i => (hK j i (by omega)).2.2.1) (fun j hj i => (hK j i (by omega)).2.2.2.1)
    (measurable_const.add ((hD.const_mul 2).const_mul 2)) (fun X => by have := hD0 X; positivity)
    ((integrable_const _).add ((hDi.const_mul 2).const_mul 2))
    (by
      rw [integral_add (integrable_const _) ((hDi.const_mul 2).const_mul 2),integral_const_mul,
        integral_const_mul]
      have h9 : ∫ _, (2:ℝ)^d ∂iidLaw linearLaw n = (2:ℝ)^d := by simp
      rw [h9]
      nlinarith [hs.root])
  have hsm : 0 < √((2:ℝ)^m) := by positivity
  refine ⟨fun X => 45*√((2:ℝ)^m)/T*|U X|,hUi.abs.const_mul _,fun X => by positivity,?_,?_⟩
  · have hU0 (X) : 0 ≤ U X := by
      refine le_trans ?_ (hUs X (fun _ => ∅) fun j _ => ?_)
      · simp
      · have := hD0 X
        simp only [Finset.card_empty,Nat.cast_zero]
        positivity
    simp_rw [fun X => abs_of_nonneg (hU0 X)]
    rw [integral_const_mul]
    calc _ ≤ 45*√((2:ℝ)^m)/T*((10*(2+4*A₀)+20*M)*T^2) := mul_le_mul_of_nonneg_left hUm (by positivity)
      _ = _ := by field_simp
  · have hae : ∀ᵐ X ∂iidLaw linearLaw n, ∀ j : ℕ, ∀ i : Fin (2^(d+j)), j ≤ m →
        ∀ u, HasEnergyOn u 0 1 1 → ∀ r ∈ Icc (1/√((n:ℝ)*width (d+j))) 1,
        tubeMass (1/√((n:ℝ)*width (d+j))) (windowJumps (left (d+j) i) (width (d+j)) (sampleTimes n X)) u r
          + 2*r ≤ K j i X * r := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
      by_cases hj : j ≤ m
      · filter_upwards [(hK j i hj).2.2.2.2] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hj h).elim
    filter_upwards [hae,sampleTimes_injective n] with X hX hinj v hv S hS
    obtain ⟨s,hsc,hsp,hcov⟩ := energy_stopping hv d m
    have hsum := hUs X s fun j hj => hsc j (by omega)
    let W (j : ℕ) (i : Fin (2^(d+j))) := S.filter fun k =>
      left (d+j) i ≤ left (d+m) k ∧ right (d+m) k ≤ left (d+j) i + width (d+j)
    have hsub : S ⊆ (Finset.range (m+1)).biUnion fun j => (s j).biUnion (W j) := by
      intro k hk
      obtain ⟨hk1,_⟩ := hS k hk
      have hx : right (d+m) k ∈ Ioc (0:ℝ) 1 :=
        ⟨(left_nonneg _ _).trans_lt (left_lt_right _ _),right_le hk1⟩
      obtain ⟨j,hj,i,hi,hxi⟩ := hcov _ hx
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range_succ_iff.mpr hj,Finset.mem_biUnion.mpr
        ⟨i,hi,Finset.mem_filter.mpr ⟨hk,dyadic_inside hj rfl hxi⟩⟩⟩
    have hcard : (S.card:ℝ) ≤ ∑ j ∈ Finset.range (m+1), ∑ i ∈ s j, ((W j i).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le))
    have hleaf (j : ℕ) (hj : j ∈ Finset.range (m+1)) (i) (hi : i ∈ s j) :
        ((W j i).card:ℝ) ≤ 45*√((2:ℝ)^m)/T*(T/√((2:ℝ)^j)*K j i X) := by
      have hj' : j ≤ m := Finset.mem_range_succ_iff.mp hj
      have hK1 := (hK j i hj').2.1 X
      have hsj : 0 < √((2:ℝ)^j) := by positivity
      have e : 45*√((2:ℝ)^m)/T*(T/√((2:ℝ)^j)*K j i X) = 45*K j i X*(√((2:ℝ)^m)/√((2:ℝ)^j)) := by
        field_simp
      rw [e]
      rcases hsp j hj' i hi with rfl|hen
      · have h1 : (W j i).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun k hk l hl => ?_
          have h2 (k) (hk : k ∈ W j i) : k = i := by
            obtain ⟨_,h3,_⟩ := Finset.mem_filter.mp hk
            obtain ⟨_,_,h4⟩ := Finset.mem_filter.mp hk
            have h5 : right (d+j) k ≤ right (d+j) i := by
              have := right_sub_left (d+j) i
              linarith
            have h6 := (left_mono (d+j)).le_iff_le.mp h3
            have h7 : k+1 ≤ i+1 := (left_mono (d+j)).le_iff_le.mp h5
            omega
          rw [h2 k hk,h2 l hl]
        rw [div_self hsj.ne',mul_one]
        have : ((W j i).card:ℝ) ≤ 1 := by exact_mod_cast h1
        linarith
      · have hwm := width_pos (d+m)
        have hwj := width_pos (d+j)
        have e2 : √(width (d+m)/width (d+j)) = √((2:ℝ)^j)/√((2:ℝ)^m) := by
          rw [← sqrt_div (by positivity)]
          congr 1
          rw [div_eq_div_iff hwj.ne' (by positivity)]
          unfold width
          rw [pow_add,pow_add,mul_assoc,← mul_pow,mul_left_comm,← mul_pow]
          norm_num
        have h1 := leaf_good_near (w := sampleTimes n X) (a := left (d+j) i) (b := width (d+j)) (T := T)
          (K := K j i X) (v := v) (N := d+m) (S := W j i) hinj hwj hT' hs.cube (hs.count m hmJ)
          (width_anti.antitone (by omega)) hen hK1
          (fun u hu r hr => by
            have h2 := hX j i hj' u hu r hr
            have h3 := time_le_tubeMass (1/√((n:ℝ)*width (d+j)))
              (windowJumps (left (d+j) i) (width (d+j)) (sampleTimes n X)) u r
            have h4 : 0 ≤ r := (by positivity : (0:ℝ) ≤ 1/√((n:ℝ)*width (d+j))).trans hr.1
            change volume.real (timeTubeSet (preState (1/√((n:ℝ)*width (d+j))) _) u r) ≤ _
            linarith)
          (fun k hk => by
            obtain ⟨hk1,h2,h3⟩ := Finset.mem_filter.mp hk
            obtain ⟨_,h4,h5⟩ := hS k hk1
            exact ⟨h2,h3,h4,h5⟩)
        rw [e2] at h1
        calc ((W j i).card:ℝ) = (W j i).card*(√((2:ℝ)^j)/√((2:ℝ)^m))*(√((2:ℝ)^m)/√((2:ℝ)^j)) := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    refine hcard.trans ((Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => hleaf j hj i hi).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hsum.trans (le_abs_self _)) (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

theorem good_cells (A₀ : ℝ) (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T →
    Scales n T d J → ∀ m ≤ J, ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) →
    Integrable D (iidLaw linearLaw n) → ∫ X, D X ∂iidLaw linearLaw n ≤ A₀*T →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ U X) ∧
      ∫ X, U X ∂iidLaw linearLaw n ≤ A*(T*√((2:ℝ)^m)) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ S : Finset ℕ,
        (∀ k ∈ S, k < 2^(d+m) ∧ QuietCell n T (sampleTimes n X) (d+m) k ∧
          ∃ y ∈ Ioc (left (d+m) k) (right (d+m) k),
            √(n:ℝ)*v y = before (sampleTimes n X) y - (n:ℝ)*y) → (S.card:ℝ) ≤ U X := by
  obtain ⟨A,hA,h⟩ := good_cells_near A₀ hA₀
  refine ⟨A,hA,fun n T d J ht hs m hm D hd hp hi he => ?_⟩
  obtain ⟨U,i,p,b,u⟩ := h n T d J ht hs m hm D hd hp hi he
  refine ⟨U,i,p,b,?_⟩
  filter_upwards [u] with X hu v hv S hS
  apply hu v hv S
  intro k hk
  obtain ⟨l,q,y,hy,hit⟩ := hS k hk
  exact ⟨l,q,y,hy,by rw [← hit,sub_self,abs_zero]; exact sqrt_nonneg _⟩

end OracleCount
