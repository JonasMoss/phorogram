import Greedy.PoolChain

/-!
# The comparison sites of one sample

The pooled cuts are thinned to a separated net with the two ends of [0,1]. Each point of the regular
grid goes to a nearest point of the net. The conditions of Greedy/Paths.lean hold for the best
histogram on the pool and the best histogram on the grid.
-/

open MeasureTheory Set OracleCount OracleCount.SharpRisk GreedyStuck GreedyAffine GreedyLimits
  GreedyRounding GreedyRisk GreedyEmpirical
open scoped List
noncomputable section
namespace GreedyPool

variable {n : ℕ} {b : ℝ} {X : Fin n → ℝ} {p : Params} {S : Set (Cut (List.ofFn X))}

theorem one_le_scale (hn : 0 < n) : 1 ≤ scale n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

/-- A net of the pool. Every retained place has the count of one cut there. -/
theorem exists_net (b : ℝ) (hn : 0 < n) (hr : p.r < 1) (hS : ∀ c ∈ S, 0 < c.x ∧ c.x < 1) :
    ∃ (N : Net p) (P : Finset ℝ), N.points = (P : Set ℝ) ∧ 0 ∈ P ∧ scale n ∈ P ∧
      (∀ c ∈ S, ∃ s ∈ N.points, |s - scale n * c.x| ≤ p.r) ∧
      ∀ t ∈ N.points, ∃ c : Cut (List.ofFn X), (c ∈ S ∨ c = left _ ∨ c = right _) ∧
        scale n * c.x = t ∧ N.value t = noiseAt b c := by
  classical
  have ht := scale_pos hn
  have h1 := one_le_scale hn
  let A : Set (Cut (List.ofFn X)) := {c | c ∈ S ∨ c = left _ ∨ c = right _}
  let Q : Set ℝ := (fun c => scale n * c.x) '' A
  have hQ : Q ⊆ Icc 0 (scale n) := by
    rintro _ ⟨c, hc, rfl⟩
    have : 0 ≤ c.x ∧ c.x ≤ 1 := by
      rcases hc with h | rfl | rfl
      · exact ⟨(hS c h).1.le, (hS c h).2.le⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    exact ⟨mul_nonneg ht.le this.1, mul_le_of_le_one_right ht.le this.2⟩
  have hseed : (({0, scale n} : Finset ℝ) : Set ℝ) ⊆ Q := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨left _, .inr (.inl rfl), by simp [left, GreedyStuck.cutAt]⟩
    · exact ⟨right _, .inr (.inr rfl), by simp [right]⟩
  have hsep : Separated p {0, scale n} := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rw [sub_zero, abs_of_pos ht]; linarith
    · rw [zero_sub, abs_neg, abs_of_pos ht]; linarith
    · exact absurd rfl hxy
  obtain ⟨P, h2, h3, h4, h5⟩ := thin p hQ hseed hsep
  have : Nonempty (Cut (List.ofFn X)) := ⟨left _⟩
  choose! q hq hq' using fun t (h : t ∈ Q) => h
  refine ⟨⟨P, fun t => noiseAt b (q t), h4⟩, P, rfl, h2 (by simp), h2 (by simp),
    fun c hc => h5 _ ⟨c, .inl hc, rfl⟩, fun t h => ⟨q t, hq t (h3 h), hq' t (h3 h), rfl⟩⟩

/-- What the sites of one sample satisfy, for the pool S and the grid with G cells. -/
structure SampleSites (b : ℝ) (X : Fin n → ℝ) (S : Set (Cut (List.ofFn X))) (p : Params) (G : ℕ)
    (a : ℕ → Site) (e : Site) (N : Net p) : Prop where
  cover : ∀ c ∈ S, ∃ s ∈ N.points, |s - scale n * c.x| ≤ p.r
  zero : 0 ∈ N.points
  place : ∀ i < G, (a i).x = (i:ℝ) * scale n / G ∧ Nearest p N (a i)
  fixed : e.e = 0 ∧ e.err = 0
  counts : Function.Injective X → ∀ i < G, CountKnot (line b) 1 X ⟨(a i).x, (a i).z⟩ ∧
    CountKnot (line b) 1 X ⟨(a i).s, (a i).y⟩ ∧
    ∃ v, CountKnot (line b) 1 X v ∧ |v.t - (a i).x| ≤ radius p (a i) ∧ |(a i).osc| ≤ |v.z - (a i).y|
  paths : (∀ i, X i < 1) → Paths n p N ((List.range G).map a ++ [e])
    ((n:ℝ)^(2/3:ℝ) * poolLoss (line b) S) ((n:ℝ)^(2/3:ℝ) * gridLoss (line b) X G)

theorem scale_sq (n : ℕ) : (n:ℝ)^(2/3:ℝ) = scale n ^ 2 := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem scale_loss (hn : 0 < n) (v : ℝ) : (n:ℝ)^(2/3:ℝ) * v = n * v / scale n := by
  have ht := (scale_pos hn).ne'
  rw [scale_sq, eq_div_iff ht, ← GreedyEmpirical.cube n]
  ring

theorem exists_sites (hb : 0 ≤ b) (hb' : b ≤ 2) (hn : 0 < n) (hc : p.c = b^2/12) (hr : p.r < 1)
    {G : ℕ} (hG : 0 < G) (hΔ : p.Δ * G ≤ scale n) (hS : ∀ c ∈ S, 0 < c.x ∧ c.x < 1) :
    ∃ (a : ℕ → Site) (e : Site) (N : Net p), SampleSites b X S p G a e N := by
  have ht := scale_pos hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨N, P, hP, h0, h1, hcov, hval⟩ := exists_net b hn hr hS
  have h0' : (0:ℝ) ∈ N.points := by rw [hP]; exact h0
  have h1' : scale n ∈ N.points := by rw [hP]; exact h1
  let z (i : ℕ) := noiseAt b (GreedyStuck.cutAt (List.ofFn X) ((i:ℝ)/G))
  choose a ax az an aw using fun i : ℕ => round_site p N hP ⟨_, h0⟩ ((i:ℝ) * scale n / G) (z i)
  let e : Site := ⟨scale n, scale n, noiseAt b (right (List.ofFn X)), N.value (scale n), 0⟩
  -- the value at the right end is that of the right end
  have hend : N.value (scale n) = noiseAt b (right (List.ofFn X)) := by
    obtain ⟨c, h2, h3, h4⟩ := hval _ h1'
    have h5 : c.x = 1 := (mul_eq_left₀ ht.ne').mp h3
    rcases h2 with h | h | h
    · exact absurd h5 (hS c h).2.ne
    · rw [h] at h5; exact absurd h5 zero_ne_one
    · rw [h4, h]
  have ee : e.e = 0 := by simp [e, Site.e]
  have en : Nearest p N e := by
    refine ⟨h1', rfl, fun t _ => by rw [ee]; exact abs_nonneg _, fun t _ h => ?_⟩
    rw [radius, ee, mul_zero] at h
    have : t = scale n := sub_eq_zero.mp (abs_nonpos_iff.mp h)
    simp [this, e]
  have hknot (hX : Function.Injective X) {t : ℝ} (h : t ∈ N.points) :
      CountKnot (line b) 1 X ⟨t, N.value t⟩ := by
    obtain ⟨c, h2, h3, h4⟩ := hval _ h
    have : 0 ≤ c.x ∧ c.x ≤ 1 := by
      rcases h2 with h | rfl | rfl
      · exact ⟨(hS c h).1.le, (hS c h).2.le⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    rw [← h3] at h4 ⊢
    rw [h4]
    exact countKnot_cut hn hX this.1 this.2
  refine ⟨a, e, N, hcov, h0', fun i _ => ⟨ax i, an i⟩, ⟨ee, ?_⟩, fun hX i hi => ⟨?_, ?_, ?_⟩,
    fun hX => ⟨?_, ?_, h0', h1', ?_, ?_⟩⟩
  · simp only [Site.err, e, hend, sub_self]
  · have h : CountKnot (line b) 1 X ⟨scale n * ((i:ℝ)/G), z i⟩ :=
      countKnot_cut (c := GreedyStuck.cutAt (List.ofFn X) ((i:ℝ)/G)) hn hX
        (by change 0 ≤ (i:ℝ)/G; positivity)
        ((div_le_one hG').mpr (by exact_mod_cast hi.le))
    rw [ax, az, show (i:ℝ) * scale n / G = scale n * ((i:ℝ)/G) by ring]
    exact h
  · rw [(an i).2.1]; exact hknot hX (an i).1
  · obtain ⟨t, h2, h3, h4⟩ := aw i
    exact ⟨⟨t, N.value t⟩, hknot hX h2, h3, by rw [h4, abs_abs]⟩
  · have hstep : p.Δ ≤ scale n / G := (le_div_iff₀ hG').mpr hΔ
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {i j} hij => ?_)
      rw [ax, ax]
      have : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
      calc p.Δ ≤ 1 * (scale n / G) := by rwa [one_mul]
        _ ≤ ((j:ℝ) - i) * (scale n / G) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    · intro u hu v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      obtain rfl := List.mem_singleton.mp hv
      rw [ax]
      have : (i:ℝ) + 1 ≤ G := by exact_mod_cast List.mem_range.mp hi
      calc p.Δ ≤ 1 * (scale n / G) := by rwa [one_mul]
        _ ≤ ((G:ℝ) - i) * (scale n / G) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by change _ = scale n - _; field_simp
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu; exact an i
    · obtain rfl := List.mem_singleton.mp hu; exact en
  · let st (i : ℕ) : Site := if i < G then a i else e
    have hst : (List.range (G+1)).map st = (List.range G).map a ++ [e] := by
      rw [List.range_succ, List.map_append]
      congr 1
      · exact List.map_congr_left fun i hi => by simp [st, List.mem_range.mp hi]
      · simp [st]
    obtain ⟨j, js, h2, h3, h4⟩ := grid_optimum hb hb' hn hc hG hX st
      (fun i hi => by simp only [st, hi, ite_true]; exact ⟨by rw [ax]; ring, az i⟩)
      (by simp only [st, lt_irrefl, ite_false]; exact ⟨rfl, rfl⟩)
    rw [hst] at h2
    refine ⟨st 0, st G, (j :: js).map st, h2, ?_, h3, ?_, ?_⟩
    · simp only [st, hG, ite_true]; rw [ax]; simp
    · simp only [st, lt_irrefl, ite_false]; rfl
    · rw [scale_loss hn, ← h4]; exact le_rfl
  · intro s v xs h2 h3 h4 h5 h6
    cases xs with
    | nil =>
      obtain rfl : s = v := by simpa using h3
      rw [h2] at h4; exact absurd h4 ht.ne
    | cons u xs =>
      have hs := h5 s (by simp)
      obtain ⟨c, h7, h8, h9⟩ := hval _ hs.1
      have h10 : c.x = 0 := by
        rw [h2] at h8; exact (mul_eq_zero.mp h8).resolve_left ht.ne'
      have h11 : c = left _ := by
        rcases h7 with h | h | h
        · exact absurd h10 (hS c h).1.ne'
        · exact h
        · rw [h] at h10; exact absurd h10 one_ne_zero
      subst h11
      obtain ⟨cs, h12, h13, h14⟩ := chain_loss hn hc hS hval xs s u v (left _) le_rfl h8
        (hs.2.trans h9) h3 h4 (fun w hw => h5 w (List.mem_cons_of_mem _ hw)) h6
      rw [scale_loss hn, ← h14]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (poolLoss_le h12 h13) (Nat.cast_nonneg n)) ht.le

end GreedyPool
