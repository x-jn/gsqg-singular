/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/ModeLeibniz.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   The multinomial recurrence is retained. New estimates use only one
   free slot and the horizontal weights of the total-order jet norm. -/
module

public import GsqgSingular.GraphKernelDerivative
public import GsqgSingular.Horizontal.Difference
public import GsqgSingular.Horizontal.Charge

@[expose] public section

/-!
# Total-order graph estimates at arbitrary vertical order

A multi-index on Option ι records how many derivatives fall on the
profile (none) and on each input (some i). We count every term with its
actual multinomial coefficient. There is no loss in the potential.
-/

noncomputable section
open Filter Set MeasureTheory Function
open scoped Topology

namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

section Combinatorics

variable {β : Type*} [Fintype β] [DecidableEq β] {m : ℕ}

def inc (a : β → ℕ) (i : β) : β → ℕ := update a i (a i + 1)

def dec (a : β → ℕ) (i : β) : β → ℕ := update a i (a i - 1)

theorem sum_inc (a : β → ℕ) (i : β) :
    ∑ j, inc a i j = (∑ j, a j) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ a (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, inc a i j = ∑ j ∈ Finset.univ.erase i, a j := by
    exact Finset.sum_congr rfl fun _ hj => update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [he, inc, update_self]
  omega

theorem prod_inc (a : β → ℕ) (i : β) :
    ∏ j, (inc a i j).factorial = (a i + 1) * ∏ j, (a j).factorial := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (a j).factorial) (Finset.mem_univ i)]
  have he : ∏ j ∈ Finset.univ.erase i, (inc a i j).factorial =
      ∏ j ∈ Finset.univ.erase i, (a j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [inc, update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, inc, update_self, Nat.factorial_succ, mul_assoc]

theorem multinomial_inc (a : β → ℕ) (i : β) :
    ((∑ j, a j)+1) * Nat.multinomial Finset.univ a =
      inc a i i * Nat.multinomial Finset.univ (inc a i) := by
  have he := Nat.multinomial_spec Finset.univ (inc a i)
  rw [sum_inc, Nat.factorial_succ, prod_inc] at he
  have hp : 0 < ∏ j, (a j).factorial :=
    Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    _ = ((∑ j, a j)+1) * ((∑ j, a j).factorial) := by
      rw [mul_left_comm, Nat.multinomial_spec]
    _ = _ := by
      rw [← he, show inc a i i = a i + 1 from update_self ..]
      ring

omit [Fintype β] in
theorem dec_inc (a : β → ℕ) (i : β) : dec (inc a i) i = a := by
  simp [inc, dec]

omit [Fintype β] in
theorem inc_dec {a : β → ℕ} {i : β} (h : 0 < a i) : inc (dec a i) i = a := by
  simp [inc, dec, Nat.sub_add_cancel h]

/-- Reindex the terms which place the next derivative in coordinate i. -/
theorem sum_push (i : β) (f : (β → ℕ) → ℂ) (m : ℕ) :
    (∑ a ∈ Finset.piAntidiag Finset.univ m, f (inc a i)) =
      ∑ b ∈ (Finset.piAntidiag Finset.univ (m+1)).filter (fun b => 0 < b i), f b := by
  apply Finset.sum_bij' (fun a _ => inc a i) (fun b _ => dec b i)
  · intro a ha
    have he := (Finset.mem_piAntidiag.mp ha).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr
      ⟨by rw [sum_inc,he],fun _ _ => Finset.mem_univ _⟩,by simp [inc]⟩
  · intro b hb
    obtain ⟨hb,hbi⟩ := Finset.mem_filter.mp hb
    have he := sum_inc (dec b i) i
    rw [inc_dec hbi, (Finset.mem_piAntidiag.mp hb).1] at he
    exact Finset.mem_piAntidiag.mpr ⟨(Nat.add_right_cancel he).symm,fun _ _ => Finset.mem_univ _⟩
  · exact fun _ _ => dec_inc ..
  · exact fun _ hb => inc_dec (Finset.mem_filter.mp hb).2
  · exact fun _ _ => rfl

theorem push_multinomial (i : β) (f : (β → ℕ) → ℂ) (m : ℕ) :
    ((m:ℂ) + 1) * (∑ a ∈ Finset.piAntidiag Finset.univ m,
      (Nat.multinomial Finset.univ a : ℂ) * f (inc a i)) =
      ∑ b ∈ Finset.piAntidiag Finset.univ (m+1),
        (b i : ℂ) * Nat.multinomial Finset.univ b * f b := by
  let g := fun b : β → ℕ => (b i : ℂ) * Nat.multinomial Finset.univ b * f b
  rw [Finset.mul_sum]
  calc
    _ = ∑ a ∈ Finset.piAntidiag Finset.univ m, g (inc a i) := by
      apply Finset.sum_congr rfl
      intro a ha
      have h := multinomial_inc a i
      rw [(Finset.mem_piAntidiag.mp ha).1] at h
      unfold g
      rw [← mul_assoc]
      exact congrArg (· * f (inc a i)) (by exact_mod_cast h)
    _ = _ := by
      rw [sum_push, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : 0 < b i
      · rw [ite_eq_left h]
      · simp [Nat.eq_zero_of_not_pos h]

/-- Multinomial recursion with an arbitrary function of the multi-index. -/
theorem collect (f : (β → ℕ) → ℂ) (m : ℕ) :
    (∑ a ∈ Finset.piAntidiag Finset.univ m, (Nat.multinomial Finset.univ a : ℂ) *
      ∑ i, f (inc a i)) =
    ∑ b ∈ Finset.piAntidiag Finset.univ (m+1), (Nat.multinomial Finset.univ b : ℂ) * f b := by
  simp_rw [Finset.mul_sum]
  apply mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m : (m:ℂ)+1 ≠ 0)
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [push_multinomial]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
    (Finset.mem_piAntidiag.mp hb).1, Nat.cast_add, Nat.cast_one, mul_assoc]

end Combinatorics

section Expansion

variable {β : Type*} [Fintype β] [DecidableEq β] {m : ℕ}
    {U : (β → ℕ) → ℝ → ℂ} {E : Set ℝ}

/-- The r-th Leibniz sum with its multinomial coefficients. -/
def expansion (U : (β → ℕ) → ℝ → ℂ) (r : ℕ) (y : ℝ) : ℂ :=
  ∑ a ∈ Finset.piAntidiag Finset.univ r, (Nat.multinomial Finset.univ a : ℂ) * U a y

theorem expansion_step
    (hd : ∀ a, (∑ i, a i) < m → ∀ y ∈ E,
      HasDerivWithinAt (U a) (∑ i, U (inc a i) y) E y)
    {r : ℕ} (hr : r < m) {y : ℝ} (hy : y ∈ E) :
    HasDerivWithinAt (expansion U r) (expansion U (r+1) y) E y := by
  unfold expansion
  rw [← collect (fun b => U b y)]
  refine HasDerivWithinAt.fun_sum (A := fun a t =>
    (Nat.multinomial Finset.univ a : ℂ) * U a t) ?_
  intro a ha
  exact (hd a ((Finset.mem_piAntidiag.mp ha).1.trans_lt hr) y hy).const_mul _

theorem iterated_expansion (hu : UniqueDiffOn ℝ E)
    (hd : ∀ a, (∑ i, a i) < m → ∀ y ∈ E,
      HasDerivWithinAt (U a) (∑ i, U (inc a i) y) E y)
    {r : ℕ} (hr : r ≤ m) :
    EqOn (iteratedDerivWithin r (U 0) E) (expansion U r) E := by
  induction r with
  | zero =>
    intro y _
    simp [expansion, Nat.multinomial]
  | succ r ih =>
    intro y hy
    have he := ih (by omega)
    rw [iteratedDerivWithin_succ, derivWithin_congr he (he hy)]
    exact (expansion_step hd hr hy).derivWithin (hu y hy)

/-- The induction from the first derivative to the C^m identity. -/
theorem leibniz (hu : UniqueDiffOn ℝ E)
    (hc : ∀ a, (∑ i, a i) ≤ m → ContinuousOn (U a) E)
    (hd : ∀ a, (∑ i, a i) < m → ∀ y ∈ E,
      HasDerivWithinAt (U a) (∑ i, U (inc a i) y) E y) :
    ContDiffOn ℝ m (U 0) E ∧
      ∀ r ≤ m, EqOn (iteratedDerivWithin r (U 0) E) (expansion U r) E := by
  refine ⟨?_, fun _ hr => iterated_expansion hu hd hr⟩
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu]
  constructor
  · intro r hr
    refine ContinuousOn.congr ?_ (iterated_expansion hu hd hr)
    refine continuousOn_finsetSum _ (fun a ha => continuousOn_const.mul ?_)
    exact hc a ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)
  · intro r hr
    exact (show DifferentiableOn ℝ (expansion U r) E from
      fun _ hy => (expansion_step hd hr hy).differentiableWithinAt).congr
      (fun _ hy => iterated_expansion hu hd hr.le hy)

end Expansion

section Profiles

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

omit [DecidableEq ι] in
/-- The number of derivatives on any one factor is at most the total. -/
theorem degree_le (a : Option ι → ℕ) (i : Option ι) : a i ≤ ∑ j, a j :=
  Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)


variable {ε : ℝ} {q : ℝ → ℂ}

/-- All derivatives up to and including the last one vanish on the
boundary because their continuous restrictions vanish on the exterior. -/
theorem weight_vanishes (hq : ContDiff ℝ m q) (hs : ∀ t ∉ domain ε, q t = 0)
    {r : ℕ} (hr : r ≤ m) {y : ℝ} (hy : y ∉ interior (domain ε)) :
    iteratedDeriv r q y = 0 := by
  have hc := hq.continuous_iteratedDeriv r (Nat.cast_le.mpr hr)
  have he : EqOn (iteratedDeriv r q) (fun _ => (0:ℂ)) (domain ε)ᶜ := by
    intro u hu
    have h : q =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [(show IsCompact (domain ε) from isCompact_iff_compactSpace.mpr inferInstance).isClosed.isOpen_compl.mem_nhds hu] with v hv
      exact hs v hv
    rw [h.iteratedDeriv_eq r]
    simp
  exact he.closure hc continuous_const (by rwa [closure_compl])


end Profiles

variable {ι : Type*} [Fintype ι] {ε α c ω Q : ℝ} {q : ℝ → ℂ} {χ : ℝ → ℝ} {m : ℕ}

/-- A common bound on the compactly supported profile through order m. -/
structure ProfileJet (ε : ℝ) (m : ℕ) (q : ℝ → ℂ) (Q : ℝ) : Prop where
  regular : ContDiff ℝ m q
  support : ∀ t ∉ domain ε, q t = 0
  bound : ∀ r ≤ m, ∀ t, ‖iteratedDeriv r q t‖ ≤ Q

theorem ProfileJet.profile (h : ProfileJet ε m q Q) {r : ℕ} (hr : r ≤ m) :
    Profile (domain ε) (iteratedDeriv r q) Q :=
  ⟨h.regular.continuous_iteratedDeriv r (Nat.cast_le.mpr hr), h.bound r hr,
    fun _ ht => weight_vanishes h.regular h.support hr (fun he => ht (interior_subset he))⟩

theorem profileJet_exists (hq : ContDiff ℝ m q) (hs : ∀ t ∉ domain ε, q t = 0) :
    ∃ Q, ProfileJet ε m q Q := by
  have hd : IsCompact (domain ε) := isCompact_iff_compactSpace.mpr inferInstance
  choose C hC using fun i : Fin (m+1) => hd.exists_bound_of_continuousOn
    (hq.continuous_iteratedDeriv i.val (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))).continuousOn
  refine ⟨∑ i, |C i|, hq, hs, ?_⟩
  intro r hr t
  by_cases ht : t ∈ domain ε
  · let i : Fin (m+1) := ⟨r, Nat.lt_succ_of_le hr⟩
    exact ((hC i t ht).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  · rw [weight_vanishes hq hs hr (fun he => ht (interior_subset he)), norm_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem value_measurable (j : ℕ) (u : Jet (domain ε) m) : Measurable (value j u) := by
  have hd : IsCompact (domain ε) := isCompact_iff_compactSpace.mpr inferInstance
  refine measurable_of_restrict_of_restrict_compl hd.measurableSet
    (continuousOn_rep _ (component (domain ε) m j u)).domRestrict.measurable ?_
  have he : (domain ε)ᶜ.domRestrict (value j u) = fun _ => 0 := by
    funext t
    simp [value, Compactness.rep, show (t:ℝ) ∉ domain ε from t.property]
  rw [he]
  exact measurable_const

omit [Fintype ι] in
/-- A weighted mode estimate can choose any permissible free index. -/
theorem jet_inputs (hε : ε ≤ 1/10) (hω : 0 ≤ ω) (k : ι → ℝ)
    (u : ι → Jet (domain ε) m) (j : ι → ℕ) {h : ℕ} (i : ι)
    (hi : j i + h ≤ m) (hl : ∀ l, l ≠ i → j l + 1 ≤ m) :
    Inputs (domain ε) ω k (fun l => value (j l) (u l)) i (P ω (k i) ^ h)
      (fun l => A ω (k l) (u l)) := by
  refine ⟨fun _ => value_measurable _ _, one_le_pow₀ (one_le_P hω _),
    fun _ => A_nonneg hω _ _, fun y _ z _ => delta_free_le_A hω _ hi _ y z, ?_⟩
  intro l hli y hy z hz
  simpa only [pow_zero, one_mul, delta] using
    (delta_le_A (k := k l) (h := 0) hε hω (u l) (hl l hli) hy hz)

/-- Data of one multilinear coefficient. No smoothness or convergence
of the output appears in these hypotheses. -/
structure Tuple (ι : Type*) (m : ℕ) where
  α : ℝ
  c : ℝ
  ε : ℝ
  ω : ℝ
  Q : ℝ
  χ : ℝ → ℝ
  q : ℝ → ℂ
  k : ι → ℝ
  u : ι → Jet (domain ε) m
  ha : 1 < α
  hb : α < 2
  hc : 0 ≤ c
  small : 0 < ε
  upper : ε ≤ 1/10
  scale : 0 ≤ ω
  order : 0 < m
  cutoff : Measurable χ
  bound : ∀ r, |χ r| ≤ 1
  weight : ProfileJet ε m q Q

namespace Tuple
variable [Nonempty ι] (T : Tuple ι m) {j : Option ι → ℕ}

/-- A vertical derivative distribution evaluated before inserting its
multinomial multiplicity. -/
def factors (j : Option ι → ℕ) (i : ι) := value (j (some i)) (T.u i)

def part (j : Option ι → ℕ) :=
  mode T.α T.c T.χ (iteratedDeriv (j none) T.q) T.ω T.k (T.factors j)

theorem controlled (hj : (∑ l, j l) ≤ m) :
    Controlled (domain T.ε) T.ω T.k (T.factors j) := by
  have hs : (∑ i, j (some i)) + 0 ≤ m := by
    rw [Fintype.sum_option] at hj
    omega
  obtain ⟨i,hi,hl,_⟩ := exists_free T.scale T.k (fun i => j (some i)) T.order hs
  exact ⟨i, _, _, jet_inputs T.upper T.scale T.k T.u (fun i => j (some i)) i hi hl⟩

theorem continuous (hj : (∑ l, j l) ≤ m) : ContinuousOn (T.part j) (domain T.ε) := by
  obtain ⟨i,W,B,H⟩ := T.controlled hj
  exact mode_continuousOn T.ha T.hb T.hc T.cutoff T.bound
    (T.weight.profile ((degree_le j none).trans hj)) H (fun i => continuousOn_rep _ _)

theorem integrable (hj : (∑ l, j l) ≤ m) {y : ℝ} (hy : y ∈ domain T.ε) :
    Integrable (modeDensity T.α T.c T.χ (iteratedDeriv (j none) T.q) T.ω T.k (T.factors j) y)
      strip :=
  (T.controlled hj).integrable T.ha T.hb T.hc T.cutoff T.bound
    (T.weight.profile ((degree_le j none).trans hj)) hy

variable [DecidableEq ι]

omit [Fintype ι] [Nonempty ι] in
theorem update_factors (j : Option ι → ℕ) (i : ι) :
    T.factors (inc j (some i)) =
      update (T.factors j) i (value (j (some i) + 1) (T.u i)) := by
  funext l
  by_cases h : l = i
  · subst l
    simp [factors, inc]
  · simp [factors, inc, h]

omit [Fintype ι] [Nonempty ι] in
theorem factors_none (j : Option ι → ℕ) : T.factors (inc j none) = T.factors j := by
  funext i
  simp [factors, inc]

theorem derivative (hj : (∑ l, j l) < m) {y : ℝ} (hy : y ∈ domain T.ε) :
    HasDerivWithinAt (T.part j) (∑ i, T.part (inc j i) y) (domain T.ε) y := by
  have ht (i : Option ι) := (degree_le j i).trans_lt hj
  have hdq (t : ℝ) : HasDerivAt (iteratedDeriv (j none) T.q)
      (iteratedDeriv (j none+1) T.q t) t := by
    rw [iteratedDeriv_succ]
    exact (T.weight.regular.differentiable_iteratedDeriv _ (Nat.cast_lt.mpr (ht _)) t).hasDerivAt
  have hv (t : ℝ) (h : t ∉ interior (domain T.ε)) :
      iteratedDeriv (j none) T.q t = 0 ∧ iteratedDeriv (j none+1) T.q t = 0 :=
    ⟨weight_vanishes T.weight.regular T.weight.support (ht none).le h,
      weight_vanishes T.weight.regular T.weight.support (ht none) h⟩
  let da := fun i => value (j (some i) + 1) (T.u i)
  have hg := (domain_geometry T.small T.upper).1
  have hd (i : ι) (t : ℝ) (h : t ∈ domain T.ε) :
      HasDerivWithinAt (T.factors j i) (da i t) (domain T.ε) t :=
    deriv_component _ _ hg (T.u i) (ht (some i)) h
  have hu (i : ι) : Controlled (domain T.ε) T.ω T.k (update (T.factors j) i (da i)) := by
    unfold da
    rw [← T.update_factors]
    exact T.controlled (by rw [sum_inc]; exact hj)
  obtain ⟨J,hJ,_,hc,hy',hnear⟩ := hg y hy
  have H := mode_derivative T.ha T.hb T.hc T.cutoff T.bound
    (T.weight.profile (ht none).le) (T.weight.profile (ht none)) hdq hv hc hy' hJ hd
    (T.controlled hj.le) hu
  rw [Fintype.sum_option]
  have hn : inc j none none = j none+1 := update_self ..
  have hi (i : ι) : inc j (some i) none = j none := by simp [inc]
  simp only [part, hn, hi, T.factors_none, T.update_factors]
  exact H.mono_of_mem_nhdsWithin hnear

/-- All components of the one-sided jet are the true iterated derivatives. -/
theorem all_orders :
    ContDiffOn ℝ m (T.part 0) (domain T.ε) ∧
    ∀ r ≤ m, EqOn (iteratedDerivWithin r (T.part 0) (domain T.ε))
      (expansion T.part r) (domain T.ε) :=
  leibniz (domain_geometry T.small T.upper).2 (fun _ hj => T.continuous hj)
    (fun _ hj _ hy => T.derivative hj hy)

def output : Jet (domain T.ε) m :=
  ofContDiffOn _ _ (domain_geometry T.small T.upper).2 (T.part 0) T.all_orders.1

theorem output_apply (y : domain T.ε) :
    coord (domain T.ε) m 0 T.output y =
      mode T.α T.c T.χ T.q T.ω T.k (fun i => value 0 (T.u i)) y := by
  rw [output, coord_ofContDiffOn, Fin.val_zero, iteratedDerivWithin_zero]
  simp [part]
  rfl

theorem output_leibniz (r : Fin (m+1)) (y : domain T.ε) :
    coord (domain T.ε) m r T.output y =
      ∑ j ∈ distributions ι r.val, (Nat.multinomial Finset.univ j : ℂ) * T.part j y := by
  rw [output, coord_ofContDiffOn]
  exact T.all_orders.2 r.val (Nat.le_of_lt_succ r.isLt) y.property

/-- Total-order estimate (nl:total). The exponent m in the polynomial
cost is sufficient, because the vertical and horizontal orders add to m. -/
theorem total :
    A T.ω (∑ i, T.k i) T.output ≤ (m+1 : ℝ) * (Fintype.card ι + 1 : ℝ)^m *
      (T.c * T.Q * 8^Fintype.card ι * (∏ i, A T.ω (T.k i) (T.u i)) *
        ∫ z, majorant T.α z ∂strip) := by
  have hQ := (T.weight.profile (Nat.zero_le _)).nonneg
  have hc := T.hc
  have hp : 0 ≤ ∏ i, A T.ω (T.k i) (T.u i) :=
    Finset.prod_nonneg fun _ _ => A_nonneg T.scale _ _
  have hi : 0 ≤ ∫ z, majorant T.α z ∂strip := integral_nonneg (majorant_nonneg _)
  refine A_of_free T.scale T.k T.order T.output (by positivity)
    (fun j y => T.part j y) T.output_leibniz ?_
  intro r j hj i hfree hrest y
  have hj' := (mem_distributions.mp hj).trans_le (Nat.le_of_lt_succ r.isLt)
  exact mode_bound T.ha T.hb T.hc T.cutoff T.bound
    (T.weight.profile ((degree_le j none).trans hj'))
    (jet_inputs T.upper T.scale T.k T.u (fun l => j (some l)) i hfree hrest) y.property

end Tuple

end GsqgSingular.GraphKernel
