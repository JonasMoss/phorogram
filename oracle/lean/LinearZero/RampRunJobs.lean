module

public import LinearZero.RampBitWork

/-!
# Bisection data directly from the generated graph

For consecutive cumulative counts i,k the squared height is the common
level plus 2(i+k)/n. We use the first squared height as scalar and
subtract the first pair's offset. Pad with the right count, so unused
slots have zero mass. This module bounds one anchored attempt per edge.
A movable start can also require a separate free-start calculation.
-/

@[expose] public section
namespace LinearZero.Adaptive
open Scan.Q Scan.Q.Bits

variable {n : ℕ} {Y : Fin n → ℚ} {a b : Mark} {cs : List ℕ}

theorem vertex_grid (ha : a ∈ vertices Y) : a.1.den ∣ common Y := by
  rcases Finset.mem_insert.mp ha with rfl|ha
  · simp
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp ha).1 with rfl|ha
  · simp
  rcases Finset.mem_union.mp ha with h|h <;>
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h <;>
    exact Finset.dvd_lcm hi

theorem valid_counts (h : valid Y a b cs) :
    ((a.2 :: cs) ++ [b.2]).Pairwise (· < ·) ∧ b.2 ≤ n ∧ b.1-a.1 ∈ Set.Icc (0:ℚ) 1 := by
  let t := mid Y a b a.2
  let s := cs.map (mid Y a b) ++ [b]
  have e : (if t.2 = 0 then ((0,0) : Mark) else t) = a := h.1
  have hc : (t :: s).IsChain (fun p q => p.2 < q.2) := h.2.1
  have hx : (t :: s).IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) := h.2.2.1
  have hb : b ∈ s := by simp [s]
  have b0 := h.2.2.2 b (List.mem_cons_of_mem _ hb)
  have ta := (h.2.2.2 t (by simp [t])).2.1
  have count : b.2 ≤ n := b0.1.2.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  refine ⟨?_,count,?_⟩
  · have h' := (List.isChain_map Prod.snd).mpr hc
    have hm : (t :: s).map Prod.snd = (a.2 :: cs) ++ [b.2] := by
      simp [t,s,List.map_map,Function.comp_def,mid]
    exact hm ▸ List.isChain_iff_pairwise.mp h'
  have ht := (List.isChain_map Prod.fst).mpr
    (hx.imp (fun _ _ hr => hr.1))
  have lt : t.1 < b.1 := (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp ht)).1
    _ (List.mem_map_of_mem hb)
  have le : 0 ≤ a.1 ∧ a.1 ≤ t.1 := by
    split at e <;> rw [← e] <;> simp [ta]
  exact ⟨sub_nonneg.mpr (le.2.trans lt.le), (sub_le_self _ le.1).trans b0.2.2⟩

theorem increasing (u : List ℕ) (r : ℕ) (h : (u ++ [r]).Pairwise (· < ·)) :
    Monotone (fun i => (u ++ [r]).getD i r) ∧ ∀ i, (u ++ [r]).getD i r ≤ r := by
  have ub (k : ℕ) : (u ++ [r]).getD k r ≤ r := by
    rcases lt_or_ge k (u ++ [r]).length with lt|le
    · rw [List.getD_eq_getElem _ _ lt]
      have last : u.length < (u ++ [r]).length := by simp
      have hv := List.getElem_concat_length (a := r) rfl last
      rcases lt_or_eq_of_le (show k ≤ u.length by simpa using lt) with lk|rfl
      · exact (List.pairwise_iff_getElem.mp h k u.length lt last lk).le.trans hv.le
      exact hv.le
    rw [List.getD_eq_default _ _ le]
  refine ⟨?_,ub⟩
  intro i j le
  dsimp only
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  rcases lt_or_ge j (u ++ [r]).length with hj|hj
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (lt.trans hj)]
    exact (List.pairwise_iff_getElem.mp h i j (lt.trans hj) hj lt).le
  rw [List.getD_eq_default _ _ hj]
  exact ub i

theorem div_grid (k n : ℕ) : ((k:ℚ)/n).den ∣ n := by
  have h := Rat.den_dvd k n
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  exact_mod_cast h

def offset (f : ℕ → ℕ) (i : ℕ) := 2 * ((f i + f (i+1)) - (f 0 + f 1))

def runData (hn : 0 < n) (f : ℕ → ℕ) (hf : Monotone f) (hb : ∀ i, f i ≤ n) :
    Approx.Data n where
  p i := ((f (i.val+1) - f i.val : ℕ) : ℚ) / n
  c i := (offset f i.val : ℚ) / n
  mass _ := by positivity
  offset _ := by positivity
  total := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ((f (k+1)-f k : ℕ):ℚ)/n)]
    simp only [Nat.cast_sub (hf (Nat.le_succ _)),← Finset.sum_div]
    rw [Finset.sum_range_sub (fun k => (f k : ℚ)), div_le_iff₀ (by positivity), one_mul]
    exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast hb n)

theorem length_size {q : ℚ} {D : ℕ} (hd : 0 < D) (hq : q ∈ Set.Icc (0:ℚ) 1)
    (h : q.den ∣ D) : Approx.Bits.lengthBits q ≤ D.size := by
  have hh := Nat.le_of_dvd hd h
  have num : q.num.natAbs ≤ q.den := by
    have le : |q| ≤ 1 := by rw [abs_of_nonneg hq.1]; exact hq.2
    conv_lhs at le => rw [← q.num_div_den]
    rw [abs_div,abs_of_pos (by positivity : (0:ℚ) < q.den),
      div_le_iff₀ (by positivity),one_mul,← Int.cast_abs] at le
    rw [← Int.ofNat_le,Int.natCast_natAbs]
    exact_mod_cast le
  exact max_le (Nat.size_le_size (num.trans hh)) (Nat.size_le_size hh)

/-- An executable conversion with no guesses of the unknown heights. -/
def runJobs (hn : 0 < n) : Jobs n := fun Y e =>
  let a := e.val.1
  let b := e.val.2.1
  let cs := e.val.2.2
  let f := fun k => ((a.2 :: cs) ++ [b.2]).getD k b.2
  have v : a ∈ vertices Y ∧ b ∈ vertices Y ∧ a.2 < b.2 ∧ valid Y a b cs :=
    (Finset.mem_filter.mp e.property).2
  have w := valid_counts v.2.2.2
  have mono := increasing (a.2 :: cs) b.2 w.1
  have ub (k) : f k ≤ n := (mono.2 k).trans w.2.1
  { data := runData hn f mono.1 ub
    len := b.1-a.1
    masses := fun _ => div_grid _ _
    offsets := fun _ => div_grid _ _
    small := fun i => by
      change (offset f i.val : ℚ) / n ≤ 4
      rw [div_le_iff₀ (by positivity)]
      have small : offset f i.val ≤ 4*n := by
        unfold offset
        have := ub i.val
        have := ub (i.val+1)
        omega
      exact_mod_cast small
    pos := w.2.2.1
    lengthBits := length_size (common_pos Y) w.2.2
      ((Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd (vertex_grid v.2.1) (vertex_grid v.1))) }

end LinearZero.Adaptive
