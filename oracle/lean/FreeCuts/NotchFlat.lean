module

public import FreeCuts.NotchList

/-!
# One bin is optimal on a flat

Lemma 1 of `oracle/notes/notched-density.md`. `F` is the distribution function. It is the identity
on the flat except inside the notches, and the notches near the points
`α + (i/c)(β - α)` are very short. Then no histogram with knots at `α` and `β` beats a single bin.
Only `F` matters in the proof, not the shape of the density in the notches.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts.Notch

variable {n : ℕ} {X : Fin n → ℝ} {f F : ℝ → ℝ} {p q : Knot} {N : ℕ → ℝ × ℝ} {α β : ℝ}

/-! ## The length of a set to the left of a place -/

/-- Length of the part of `B` to the left of `x`. -/
def meter (B : Set ℝ) (x : ℝ) : ℝ := volume.real (B ∩ Iic x)

section meter
variable {B : Set ℝ} {x y : ℝ}

theorem meter_sub (hB : volume B ≠ ⊤) (h : x ≤ y) :
    meter B y - meter B x = volume.real (B ∩ Ioc x y) := by
  have e : B ∩ Iic y = (B ∩ Iic x) ∪ (B ∩ Ioc x y) := by
    rw [← inter_union_distrib_left, Iic_union_Ioc_eq_Iic h]
  have hf : ∀ C, volume (B ∩ C) ≠ ⊤ := fun C => measure_ne_top_of_subset inter_subset_left hB
  have h1 := measureReal_inter_add_sdiff (μ := volume) (s := B ∩ Iic y) (t := Iic x)
    measurableSet_Iic (hf _)
  have h2 : B ∩ Iic y ∩ Iic x = B ∩ Iic x := by
    ext z; simp only [mem_inter_iff, mem_Iic]
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hz.2.trans h⟩, hz.2⟩⟩
  have h3 : (B ∩ Iic y) \ Iic x = B ∩ Ioc x y := by
    ext z; simp; tauto
  rw [h2, h3] at h1
  unfold meter; linarith

theorem meter_mono (hB : volume B ≠ ⊤) (h : x ≤ y) : meter B x ≤ meter B y := by
  have := meter_sub hB h
  have h0 : 0 ≤ volume.real (B ∩ Ioc x y) := measureReal_nonneg
  linarith

theorem meter_sub_le (hB : volume B ≠ ⊤) (h : x ≤ y) : meter B y - meter B x ≤ y - x := by
  rw [meter_sub hB h]
  calc volume.real (B ∩ Ioc x y) ≤ volume.real (Ioc x y) :=
        measureReal_mono inter_subset_right (by simp)
    _ = y - x := by rw [Real.volume_real_Ioc_of_le h]

theorem le_meter_sub (hB : volume B ≠ ⊤) (h : x ≤ y) (hs : Ioo x y ⊆ B) :
    y - x ≤ meter B y - meter B x := by
  rw [meter_sub hB h]
  calc y - x = volume.real (Ioo x y) := by rw [Real.volume_real_Ioo_of_le h]
    _ ≤ volume.real (B ∩ Ioc x y) := measureReal_mono
        (fun z hz => ⟨hs hz, Ioo_subset_Ioc_self hz⟩)
        (measure_ne_top_of_subset inter_subset_left hB)

theorem meter_nonneg : 0 ≤ meter B x := measureReal_nonneg

theorem meter_le {c : ℝ} (hc : 0 ≤ c) (hB : volume B ≤ ENNReal.ofReal c) : meter B x ≤ c := by
  refine ENNReal.toReal_le_of_le_ofReal hc ((measure_mono inter_subset_left).trans hB)

end meter

/-! ## The distribution function on a flat -/

/-- The right end of a notch is in no notch. -/
theorem right_not_mem
    (hd : Pairwise fun i j => Disjoint (Ioo (N i).1 (N i).2) (Ioo (N j).1 (N j).2))
    {j : ℕ} {x : ℝ} (hx : x ∈ Ioo (N j).1 (N j).2) (i : ℕ) : (N j).2 ∉ Ioo (N i).1 (N i).2 := by
  intro h
  rcases eq_or_ne i j with rfl | hij
  · exact lt_irrefl _ h.2
  · obtain ⟨z, hz, hz'⟩ := exists_between (max_lt h.1 hx.2)
    exact Set.disjoint_left.1 (hd hij) ⟨(le_max_left _ _).trans_lt hz, hz'.trans h.2⟩
      ⟨hx.1.trans ((le_max_right _ _).trans_lt hz), hz'⟩

/-- The left end of a notch is in no notch. -/
theorem left_not_mem
    (hd : Pairwise fun i j => Disjoint (Ioo (N i).1 (N i).2) (Ioo (N j).1 (N j).2))
    {j : ℕ} {x : ℝ} (hx : x ∈ Ioo (N j).1 (N j).2) (i : ℕ) : (N j).1 ∉ Ioo (N i).1 (N i).2 := by
  intro h
  rcases eq_or_ne i j with rfl | hij
  · exact lt_irrefl _ h.1
  · obtain ⟨z, hz, hz'⟩ := exists_between (lt_min h.2 hx.1)
    exact Set.disjoint_left.1 (hd hij) ⟨h.1.trans hz, hz'.trans_le (min_le_left _ _)⟩
      ⟨hz, (hz'.trans_le (min_le_right _ _)).trans hx.2⟩

/-- Between two places of a flat, `F x - x` changes at most by twice the length of the notches that
contain one of the two places. -/
theorem gain_le (h0 : ∀ x y, x ≤ y → F x ≤ F y) (h3 : ∀ x y, x ≤ y → F y - F x ≤ 3 * (y - x))
    (hd : Pairwise fun i j => Disjoint (Ioo (N i).1 (N i).2) (Ioo (N j).1 (N j).2))
    (hfix : ∀ x ∈ Icc α β, (∀ j, x ∉ Ioo (N j).1 (N j).2) → F x = x)
    {B : Set ℝ} (hB : volume B ≠ ⊤) {x y : ℝ} (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) (hxy : x < y)
    (hx' : ∀ j, x ∈ Ioo (N j).1 (N j).2 → Ioo (N j).1 (N j).2 ⊆ B)
    (hy' : ∀ j, y ∈ Ioo (N j).1 (N j).2 → Ioo (N j).1 (N j).2 ⊆ B) :
    |F y - F x - (y - x)| ≤ 2 * (meter B y - meter B x) := by
  have base : ∀ s t, s ≤ t → |F t - F s - (t - s)| ≤ 2 * (t - s) := fun s t h => by
    have := h0 s t h; have := h3 s t h; rw [abs_le]; constructor <;> linarith
  by_cases hs : ∃ j, x ∈ Ioo (N j).1 (N j).2 ∧ y < (N j).2
  · obtain ⟨j, hj, hj'⟩ := hs
    have := le_meter_sub hB hxy.le
      ((Ioo_subset_Ioo hj.1.le hj'.le).trans (hx' j hj))
    linarith [base x y hxy.le]
  have hr : ∃ s, x ≤ s ∧ s ≤ y ∧ F s = s ∧ Ioo x s ⊆ B ∧
      ((∀ j, x ∉ Ioo (N j).1 (N j).2) ∧ s = x ∨ ∃ j, x ∈ Ioo (N j).1 (N j).2 ∧ s = (N j).2) := by
    by_cases h : ∃ j, x ∈ Ioo (N j).1 (N j).2
    · obtain ⟨j, hj⟩ := h
      have hle : (N j).2 ≤ y := not_lt.1 fun h => hs ⟨j, hj, h⟩
      exact ⟨(N j).2, hj.2.le, hle, hfix _ ⟨hx.1.trans hj.2.le, hle.trans hy.2⟩
        (right_not_mem hd hj), (Ioo_subset_Ioo_left hj.1.le).trans (hx' j hj), .inr ⟨j, hj, rfl⟩⟩
    · push Not at h
      exact ⟨x, le_rfl, hxy.le, hfix x hx h, by simp, .inl ⟨h, rfl⟩⟩
  obtain ⟨s, hxs, hsy, hFs, hsB, hs'⟩ := hr
  have hl : ∃ t, s ≤ t ∧ t ≤ y ∧ F t = t ∧ Ioo t y ⊆ B := by
    by_cases h : ∃ j, y ∈ Ioo (N j).1 (N j).2
    · obtain ⟨j, hj⟩ := h
      have hle : s ≤ (N j).1 := by
        by_contra hc
        push Not at hc
        rcases hs' with ⟨h, rfl⟩ | ⟨i, hi, rfl⟩
        · exact h j ⟨hc, hxy.trans hj.2⟩
        · exact right_not_mem hd hi j ⟨hc, hsy.trans_lt hj.2⟩
      exact ⟨(N j).1, hle, hj.1.le, hfix _ ⟨hx.1.trans (hxs.trans hle), hj.1.le.trans hy.2⟩
        (left_not_mem hd hj), (Ioo_subset_Ioo_right hj.2.le).trans (hy' j hj)⟩
    · push Not at h
      exact ⟨y, hsy, le_rfl, hfix y hy h, by simp⟩
  obtain ⟨t, hst, hty, hFt, htB⟩ := hl
  have m1 := le_meter_sub hB hxs hsB
  have m2 := le_meter_sub hB hty htB
  have m3 := meter_mono hB hst
  have b1 := abs_le.1 (base x s hxs)
  have b2 := abs_le.1 (base t y hty)
  rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-! ## Lemma 1 -/

/-- Deviation of a knot from the line of the single bin that starts at `p` and has height `a`. -/
def off (n : ℕ) (a : ℝ) (p k : Knot) : ℝ := ((k.2 : ℝ) - p.2) / n - a * (k.1 - p.1)

/-- The bin from `x` to `y` costs at least the change of a potential, for each slope `l`. -/
theorem bin_ge (hn : 0 < n) {a l P b : ℝ} {k x y : Knot} (hxy : x.1 < y.1)
    (hP : P = ∫ t in x.1..y.1, f t) (hb : |P - (y.1 - x.1)| ≤ 2 * b) (hb' : b ≤ y.1 - x.1) :
    a ^ 2 * (y.1 - x.1) + (2 * a - 2) * (off n a k y - off n a k x) - 2 * a * P +
      (2 * l * (off n a k y - off n a k x) - l ^ 2 * (y.1 - x.1)) / 2 - 8 * b
      ≤ binLoss f n x y := by
  have hh : 0 < y.1 - x.1 := sub_pos.2 hxy
  have n0 : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨d, hd⟩ : ∃ d, d = height n x y - a := ⟨_, rfl⟩
  have he : off n a k y - off n a k x = d * (y.1 - x.1) := by
    rw [hd]; unfold off height; field_simp; ring
  have hH : height n x y = a + d := by rw [hd]; ring
  rw [binLoss, ← hP, he, hH]
  generalize y.1 - x.1 = h at *
  obtain ⟨g, hg⟩ : ∃ g, g = P - h := ⟨_, rfl⟩
  have hPg : P = h + g := by rw [hg]; ring
  rw [← hg] at hb
  have b0 : 0 ≤ b := by linarith [abs_nonneg g]
  have hg2 : g ^ 2 ≤ 4 * b * h := by
    calc g ^ 2 = |g| ^ 2 := (sq_abs g).symm
      _ ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (abs_nonneg g) hb 2
      _ ≤ 4 * b * h := by nlinarith
  have key : 2 * d * g ≤ d ^ 2 * h / 2 + 8 * b := by
    have h1 : 2 * (d * h) * g ≤ (d * h) ^ 2 / 2 + 2 * g ^ 2 := by
      nlinarith [sq_nonneg (d * h - 2 * g)]
    have h2 : h * (2 * d * g) ≤ h * (d ^ 2 * h / 2 + 8 * b) := by nlinarith
    exact le_of_mul_le_mul_left h2 hh
  have h4 : 2 * l * (d * h) - l ^ 2 * h ≤ d ^ 2 * h := by
    nlinarith [mul_nonneg hh.le (sq_nonneg (d - l))]
  rw [hPg]; nlinarith

/-- **Lemma 1.** Let `p` and `q` be the knots at the ends of a flat. No middle part `m` makes the
loss smaller than that of the single bin from `p` to `q`. -/
theorem flat_le (hn : 0 < n) (hF : ∀ x y, ∫ t in x..y, f t = F y - F x)
    (h0 : ∀ x y, x ≤ y → F x ≤ F y) (h3 : ∀ x y, x ≤ y → F y - F x ≤ 3 * (y - x))
    (hd : Pairwise fun i j => Disjoint (Ioo (N i).1 (N i).2) (Ioo (N j).1 (N j).2))
    (hfix : ∀ x ∈ Icc p.1 q.1, (∀ j, x ∉ Ioo (N j).1 (N j).2) → F x = x)
    (hsmall : ∀ c i j : ℕ, 1 ≤ c → c ≤ n → i ≤ c → ∀ x ∈ Icc (N j).1 (N j).2,
      (N j).2 - (N j).1 ≤
        (1 / 2) ^ (j + 1) * ((x - (p.1 + (i : ℝ) / c * (q.1 - p.1))) ^ 2 / (4 * n ^ 2)))
    (hp : F p.1 = p.1) (hq : F q.1 = q.1) (h1 : q.1 - p.1 ≤ 1) (hc : p.2 < q.2) (hcn : q.2 ≤ n)
    {m : List Knot} (hm : (p :: (m ++ [q])).IsChain Rel) :
    binLoss f n p q ≤ loss f n (p :: (m ++ [q])) := by
  set L := p :: (m ++ [q]) with hL
  have hpw := chain_iff.1 hm
  have hpq : p.1 < q.1 := by
    simp only [hL, List.pairwise_cons] at hpw; exact (hpw.1 q (by simp)).1
  have hin : ∀ x ∈ L, p.1 ≤ x.1 ∧ x.1 ≤ q.1 ∧ p.2 ≤ x.2 ∧ x.2 ≤ q.2 := by
    simp only [hL, List.pairwise_cons, List.pairwise_append, List.mem_append,
      List.mem_cons] at hpw ⊢
    rintro x (rfl | hx | hx)
    · exact ⟨le_rfl, hpq.le, le_rfl, hc.le⟩
    · have a1 := hpw.1 x (by simp [hx]); have a2 := hpw.2.2.2 x hx q (by simp)
      exact ⟨a1.1.le, a2.1.le, a1.2, a2.2⟩
    · have : x = q := by simpa using hx
      subst this; exact ⟨hpq.le, le_rfl, hc.le, le_rfl⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlen : 0 < q.1 - p.1 := sub_pos.2 hpq
  obtain ⟨c, hcdef⟩ : ∃ c, q.2 = p.2 + c := ⟨q.2 - p.2, by omega⟩
  have hc1 : 1 ≤ c := by omega
  have c0 : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hqc : (q.2 : ℝ) - p.2 = c := by rw [hcdef]; push_cast; ring
  obtain ⟨a, ha⟩ : ∃ a, a = height n p q := ⟨_, rfl⟩
  have ha' : a * (n * (q.1 - p.1)) = c := by
    rw [ha, height, hqc]; field_simp
  have ha1 : 1 ≤ a * n := by
    have : 0 < a := by rw [ha, height, hqc]; positivity
    nlinarith [mul_pos this n0]
  -- the knot with the largest deviation
  obtain ⟨k, hkL, hk⟩ := L.toFinset.exists_max_image (fun x => |off n a p x|)
    ⟨p, by simp [hL]⟩
  rw [List.mem_toFinset] at hkL
  set e := off n a p k with he
  have hmax : ∀ x ∈ L, |off n a p x| ≤ |e| := fun x hx => hk x (by simpa using hx)
  -- the notches that contain a knot
  set B : Set ℝ := ⋃ j ∈ {j | ∃ x ∈ L, x.1 ∈ Ioo (N j).1 (N j).2}, Ioo (N j).1 (N j).2 with hBdef
  have hone : ∀ j, (∃ x ∈ L, x.1 ∈ Ioo (N j).1 (N j).2) →
      (N j).2 - (N j).1 ≤ (1 / 2) ^ (j + 1) * (e ^ 2 / 4) := by
    rintro j ⟨x, hx, hxj⟩
    obtain ⟨h4, h5, h6, h7⟩ := hin x hx
    have hs := hsmall c (x.2 - p.2) j hc1 (by omega) (by omega) x.1 (Ioo_subset_Icc_self hxj)
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h8 := hmax x hx
    have e1 : off n a p x =
        -(a * (x.1 - (p.1 + ((x.2 - p.2 : ℕ) : ℝ) / c * (q.1 - p.1)))) := by
      rw [Nat.cast_sub h6]
      unfold off
      have : ((x.2 : ℝ) - p.2) / n = a * (((x.2 : ℝ) - p.2) / c * (q.1 - p.1)) := by
        rw [← ha']; field_simp
        have : a ≠ 0 := by rintro rfl; simp at ha1; linarith
        field_simp
      rw [this]; ring
    rw [e1, abs_neg] at h8
    generalize x.1 - (p.1 + ((x.2 - p.2 : ℕ) : ℝ) / c * (q.1 - p.1)) = w at *
    have h9 : (a * w) ^ 2 ≤ e ^ 2 := sq_le_sq.2 h8
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h10 : w ^ 2 ≤ (a * n) ^ 2 * w ^ 2 := by
      have : 1 ≤ (a * n) ^ 2 := one_le_pow₀ ha1
      nlinarith [sq_nonneg w]
    nlinarith [mul_le_mul_of_nonneg_left h9 (sq_nonneg (n : ℝ))]
  have hBv : volume B ≤ ENNReal.ofReal (e ^ 2 / 4) := by
    calc volume B ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 2) ^ (j + 1) * (e ^ 2 / 4)) := by
          refine (measure_iUnion_le _).trans (tsum_le_tsum fun j => ?_)
          by_cases hj : ∃ x ∈ L, x.1 ∈ Ioo (N j).1 (N j).2
          · refine (measure_mono (iUnion_subset fun _ => Subset.rfl)).trans ?_
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_le_ofReal (hone j hj)
          · refine (measure_mono (iUnion_subset fun h => absurd h hj)).trans
              ((measure_empty (μ := volume)).le.trans zero_le)
      _ = ENNReal.ofReal (e ^ 2 / 4) := by
          have hsum : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (e ^ 2 / 4)) (e ^ 2 / 4) := by
            have := (hasSum_geometric_two.mul_left (1 / 2 : ℝ)).mul_right (e ^ 2 / 4)
            convert this using 1
            · ext j; rw [pow_succ]; ring
            · ring
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum.summable,
            hsum.tsum_eq]
  have hBt : volume B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBv
  have hsub : ∀ x ∈ L, ∀ j, x.1 ∈ Ioo (N j).1 (N j).2 → Ioo (N j).1 (N j).2 ⊆ B :=
    fun x hx j hj => subset_biUnion_of_mem (u := fun j => Ioo (N j).1 (N j).2)
      (show j ∈ {j | ∃ x ∈ L, x.1 ∈ Ioo (N j).1 (N j).2} from ⟨x, hx, hj⟩)
  -- the potential
  let Ψ : ℝ → Knot → ℝ := fun l x => a ^ 2 * x.1 + (2 * a - 2) * off n a p x - 2 * a * F x.1 +
    (2 * l * off n a p x - l ^ 2 * x.1) / 2 - 8 * meter B x.1
  have hbin : ∀ l, ∀ x ∈ L, ∀ y ∈ L, Rel x y → Ψ l y - Ψ l x ≤ binLoss f n x y := by
    intro l x hx y hy hxy
    obtain ⟨h4, h5, -⟩ := hin x hx
    obtain ⟨h6, h7, -⟩ := hin y hy
    have := bin_ge (f := f) (l := l) (a := a) (k := p) hn hxy.1 (hF x.1 y.1).symm
      (gain_le h0 h3 hd hfix hBt ⟨h4, h5⟩ ⟨h6, h7⟩ hxy.1 (hsub x hx) (hsub y hy))
      (meter_sub_le hBt hxy.1.le)
    refine le_trans (le_of_eq ?_) this
    simp only [Ψ]; ring
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hkL
  have hloss : loss f n L = loss f n (l1 ++ [k]) + loss f n (k :: l2) := by
    rw [hsplit, loss_append]
  have hR : Ψ (-(2 * e)) q - Ψ (-(2 * e)) k ≤ loss f n (k :: l2) := by
    refine telescope _ l2 k ?_ ?_ q ?_
    · rw [hsplit] at hm; exact (List.isChain_append.1 hm).2.1
    · intro x hx y hy
      exact hbin _ x (by rw [hsplit]; exact List.mem_append_right _ hx) y
        (by rw [hsplit]; exact List.mem_append_right _ hy)
    · have : L.getLast? = some q := by simp [hL, List.getLast?_cons]
      rw [hsplit, List.getLast?_append] at this
      simpa [List.getLast?_cons] using this
  have hLe : Ψ (2 * e) k - Ψ (2 * e) p ≤ loss f n (l1 ++ [k]) := by
    have hch : (l1 ++ [k]).IsChain Rel := by
      rw [chain_iff]; rw [hsplit] at hpw
      exact hpw.sublist (List.Sublist.append_left (by simp) l1)
    have hmem : ∀ x ∈ l1 ++ [k], x ∈ L := fun x hx => by
      rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hx ⊢; simp at hx; tauto
    have hhead : (l1 ++ [k]).head? = some p := by
      have : L.head? = some p := by simp [hL]
      rw [hsplit] at this; cases l1 <;> simpa using this
    obtain ⟨t, ht⟩ : ∃ t, l1 ++ [k] = p :: t := by
      cases h : l1 ++ [k] with
      | nil => simp at h
      | cons b t => rw [h] at hhead; simp at hhead; exact ⟨t, by rw [hhead]⟩
    have hlast : (p :: t).getLast? = some k := by rw [← ht]; simp
    rw [ht] at hch hmem ⊢
    exact telescope _ t p hch (fun x hx y hy => hbin _ x (hmem x hx) y (hmem y hy)) k hlast
  have op : off n a p p = 0 := by simp [off]
  have oq : off n a p q = 0 := by
    unfold off; rw [hqc, ← ha']; field_simp; ring
  have hPQ : binLoss f n p q = a ^ 2 * (q.1 - p.1) - 2 * a * (q.1 - p.1) := by
    rw [binLoss, ← ha, hF, hp, hq]
  have hm1 : meter B q.1 ≤ e ^ 2 / 4 := meter_le (by positivity) hBv
  have hm2 : 0 ≤ meter B p.1 := meter_nonneg
  simp only [Ψ, op, oq, hp, hq, ← he] at hR hLe
  rw [hPQ, hloss]
  have h9 : e ^ 2 * (q.1 - p.1) ≤ e ^ 2 := by nlinarith [sq_nonneg e]
  nlinarith

end FreeCuts.Notch
