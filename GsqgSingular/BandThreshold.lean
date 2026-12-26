/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandForm
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The variational band and its shear threshold

We take the real Rayleigh infimum on the whole weighted L² space.
Comparison of signed tests uses the variance gap, without assuming
existence, sign or analytic dependence of an extremizer.
-/

noncomputable section
open Set MeasureTheory Real
namespace GsqgSingular.Band

variable {q R ε k h b B : ℝ} {ν : Measure ℝ} {f g : ℝ → ℝ}

/-- Rayleigh values, with division restricted to nonzero L² tests. -/
def values (ν : Measure ℝ) (q k B : ℝ) : Set ℝ :=
  {z | ∃ f : ℝ → ℝ, MemLp f 2 ν ∧ 0 < mass ν f ∧ D ν q k B f = z * mass ν f}

def m (ν : Measure ℝ) (q k B : ℝ) : ℝ := sInf (values ν q k B)

variable [IsProbabilityMeasure ν]

theorem values_nonempty (ν : Measure ℝ) [IsProbabilityMeasure ν] (q k B : ℝ) :
    (values ν q k B).Nonempty :=
  ⟨D ν q k B (fun _ => 1), fun _ => 1, memLp_const _, by simp, by simp⟩

theorem values_bdd (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    BddBelow (values ν q k B) := by
  refine ⟨3 / 4 * B - 2 * d q, ?_⟩
  rintro z ⟨f, hf, hm, he⟩
  exact le_of_mul_le_mul_right ((D_lower s p hf hk hB).trans_eq he) hm

theorem m_test (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) (hB : 0 ≤ B)
    (hf : MemLp f 2 ν) : m ν q k B * mass ν f ≤ D ν q k B f := by
  obtain he | hp := (mass_nonneg ν f).eq_or_lt
  · simpa only [← he, mul_zero] using D_lower s p hf hk hB
  rw [← le_div_iff₀ hp]
  exact csInf_le (values_bdd s p hk hB) ⟨f, hf, hp, (div_mul_cancel₀ _ hp.ne').symm⟩

theorem le_m {z : ℝ} (hl : ∀ f : ℝ → ℝ, MemLp f 2 ν → 0 < mass ν f →
    z * mass ν f ≤ D ν q k B f) : z ≤ m ν q k B := by
  refine le_csInf (values_nonempty ν q k B) ?_
  rintro u ⟨f, hf, hm, he⟩
  exact le_of_mul_le_mul_right ((hl f hf hm).trans_eq he) hm

theorem m_lower (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    3 / 4 * B - 2 * d q ≤ m ν q k B :=
  le_m fun _ hf _ => D_lower s p hf hk hB

theorem m_high (s : Scales q R ε) (p : Profile ε ν) (hk : R ≤ k) (hB : 0 ≤ B) :
    3 / 4 * B + 2 * d q ≤ m ν q k B :=
  le_m fun _ hf _ => D_high s p hf hk hB

theorem m_high_pos (s : Scales q R ε) (p : Profile ε ν) (hk : R ≤ k) (hB : 0 ≤ B) :
    0 < m ν q k B := by
  have := d_pos s.exponent
  exact lt_of_lt_of_le (by positivity) (m_high s p hk hB)

theorem m_upper (s : Scales q R ε) (p : Profile ε ν) (hk : k ∈ Icc 0 R)
    (hB : B ∈ Icc 0 (4 * d q)) : m ν q k B ≤ 5 * d q + 2 * L q R 0 := by
  have h := m_test s p hk.1 hB.1 (memLp_const (1:ℝ))
  rw [mass_one, mul_one] at h
  exact h.trans (D_trial s p hk hB)

theorem m_origin (s : Scales q R ε) (p : Profile ε ν) : m ν q 0 0 ≤ -(2/3) * d q := by
  have h := m_test s p (le_refl (0:ℝ)) (le_refl (0:ℝ)) (memLp_const (1:ℝ))
  rw [mass_one, mul_one] at h
  exact h.trans (D_trial_zero s p)

theorem m_negative_iff (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    m ν q k B < 0 ↔ ∃ f : ℝ → ℝ, MemLp f 2 ν ∧ 0 < mass ν f ∧ D ν q k B f < 0 := by
  constructor
  · intro hn
    by_contra! h
    exact hn.not_ge (le_m fun f hf hm => by rw [zero_mul]; exact h f hf hm)
  · rintro ⟨f, hf, hm, hn⟩
    exact lt_of_mul_lt_mul_right (by rw [zero_mul]; exact (m_test s p hk hB hf).trans_lt hn)
      hm.le

theorem m_shear (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hbB : b ≤ B) :
    3 / 4 * (B - b) ≤ m ν q k B - m ν q k b ∧
      m ν q k B - m ν q k b ≤ 5 / 4 * (B - b) := by
  have hB := hb.trans hbB
  constructor
  · rw [le_sub_iff_add_le]
    refine le_m fun f hf _ => ?_
    linarith only [m_test s p hk hb hf, D_shear ν q k b B f,
      mul_le_mul_of_nonneg_left (Y_bounds s p hf).1 (sub_nonneg.mpr hbB)]
  · rw [sub_le_comm]
    refine le_m fun f hf _ => ?_
    linarith only [m_test s p hk hB hf, D_shear ν q k b B f,
      mul_le_mul_of_nonneg_left (Y_bounds s p hf).2 (sub_nonneg.mpr hbB)]

omit [IsProbabilityMeasure ν] in
private theorem large_variance (s : Scales q R ε)
    (hv : slope q R * mass ν f ≤ 2 * L q 1 0 * variance ν f) :
    (7 * d q + 2 * L q R 0 + slope q R * R ^ q) * mass ν f ≤ gap q R * variance ν f := by
  have hC := L_pos s.exponent zero_lt_one 0
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * L q 1 0)
  linarith only [mul_le_mul_of_nonneg_left hv s.gap_pos.le,
    mul_le_mul_of_nonneg_right (gap_slope s.exponent R) (mass_nonneg ν f)]

/-- A bi-Lipschitz estimate in k^q, through the zero-frequency endpoint. -/
theorem m_frequency (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Icc 0 (4 * d q)) (hk : 0 ≤ k) (hkh : k ≤ h) (hR : h ≤ R) :
    slope q R * (h ^ q - k ^ q) ≤ m ν q h B - m ν q k B ∧
      m ν q h B - m ν q k B ≤ 2 * L q 1 0 * (h ^ q - k ^ q) := by
  have hh := hk.trans hkh
  have hq := s.exponent
  have hδ := sub_nonneg.mpr (rpow_le_rpow hk hkh hq.1.le)
  constructor
  · rw [le_sub_iff_add_le]
    refine le_m fun f hf hm => ?_
    rcases le_total (2 * L q 1 0 * variance ν f) (slope q R * mass ν f) with hv | hv
    · linarith only [mul_le_mul_of_nonneg_left hv hδ,
        (D_diff s p hf B hk hkh hR).1, m_test s p hk hB.1 hf]
    · have hu := m_upper s p (show k ∈ Icc 0 R from ⟨hk, hkh.trans hR⟩) hB
      have hδ' : h ^ q - k ^ q ≤ R ^ q :=
        (sub_le_self _ (rpow_nonneg hk q)).trans (rpow_le_rpow hh hR hq.1.le)
      have hc := mul_le_mul_of_nonneg_left hδ' (slope_pos hq R).le
      linarith only [large_variance s hv, D_gap s p hf ⟨hh,hR⟩ hB.1,
        mul_le_mul_of_nonneg_right hu hm.le, mul_le_mul_of_nonneg_right hc hm.le,
        mul_nonneg hB.1 hm.le]
  · rw [sub_le_comm]
    refine le_m fun f hf _ => ?_
    linarith only [(D_diff s p hf B hk hkh hR).2, m_test s p hh hB.1 hf]

theorem m_shear_strict (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 ≤ k) (hb : 0 ≤ b) (hbB : b < B) : m ν q k b < m ν q k B := by
  have hd := sub_pos.mpr hbB
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (m_shear s p hk hb hbB.le).1)

theorem m_frequency_strict (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Icc 0 (4 * d q)) (hk : 0 ≤ k) (hkh : k < h) (hR : h ≤ R) :
    m ν q k B < m ν q h B :=
  sub_pos.mp ((mul_pos (slope_pos s.exponent R)
    (sub_pos.mpr (rpow_lt_rpow hk hkh s.exponent.1))).trans_le
    (m_frequency s p hB hk hkh.le hR).1)

private theorem continuousOn_of_increments {S : Set ℝ} {u v : ℝ → ℝ} (hv : Continuous v)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → 0 ≤ u y - u x ∧ u y - u x ≤ v y - v x) :
    ContinuousOn u S := by
  have hi : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → dist (u y) (u x) ≤ dist (v y) (v x) := by
    intro x hx y hy hxy
    obtain ⟨h₁, h₂⟩ := hd x hx y hy hxy
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg h₁, abs_of_nonneg (h₁.trans h₂)]
    exact h₂
  refine Metric.continuousOn_iff.mpr fun x hx δ hδ => ?_
  obtain ⟨ρ, hρ, hh⟩ := Metric.continuousAt_iff.mp (hv.continuousAt (x := x)) δ hδ
  refine ⟨ρ, hρ, fun y hy hxy => lt_of_le_of_lt ?_ (hh hxy)⟩
  rcases le_total x y with hl | hr
  · exact hi x hx y hy hl
  rw [dist_comm, dist_comm (v y)]
  exact hi y hy x hx hr

theorem m_shear_continuous (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) :
    ContinuousOn (fun B => m ν q k B) (Icc 0 (4 * d q)) := by
  refine continuousOn_of_increments (v := fun B => 5 / 4 * B) (by fun_prop)
    fun b hb B _ hbB => ?_
  have hd := m_shear s p hk hb.1 hbB
  rw [← mul_sub]
  exact ⟨le_trans (mul_nonneg (by norm_num) (sub_nonneg.mpr hbB)) hd.1, hd.2⟩

theorem m_frequency_continuous (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Icc 0 (4 * d q)) : ContinuousOn (fun k => m ν q k B) (Icc 0 R) := by
  have hc : Continuous (fun x : ℝ => x ^ q) :=
    continuous_id.rpow_const (fun _ => Or.inr s.exponent.1.le)
  refine continuousOn_of_increments (v := fun k => 2 * L q 1 0 * k ^ q)
    (continuous_const.mul hc) fun k hk h hh hkh => ?_
  have hd := m_frequency s p hB hk.1 hkh hh.2
  rw [← mul_sub]
  exact ⟨(mul_nonneg (slope_pos s.exponent R).le (sub_nonneg.mpr
    (rpow_le_rpow hk.1 hkh s.exponent.1.le))).trans hd.1, hd.2⟩

/-- A nonnegative root when one exists. In the stable regime we set
the frequency cutoff to zero by convention. -/
def root (F : ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ x, 0 ≤ x ∧ F x = 0 then Classical.choose h else 0

private theorem root_spec {F : ℝ → ℝ} (h : ∃ x, 0 ≤ x ∧ F x = 0) :
    0 ≤ root F ∧ F (root F) = 0 := by
  classical
  rw [root, dite_eq_left h]
  exact Classical.choose_spec h

private theorem root_nonneg (F : ℝ → ℝ) : 0 ≤ root F := by
  classical
  by_cases h : ∃ x, 0 ≤ x ∧ F x = 0
  · exact (root_spec h).1
  rw [root, dite_eq_right h]

def Bstar (ν : Measure ℝ) (q : ℝ) := root (fun B => m ν q 0 B)
def kc (ν : Measure ℝ) (q B : ℝ) := root (fun k => m ν q k B)

theorem Bstar_root (s : Scales q R ε) (p : Profile ε ν) : m ν q 0 (Bstar ν q) = 0 := by
  have hd := d_pos s.exponent
  have hB : 0 ≤ 4 * d q := by positivity
  have h₀ : m ν q 0 0 ≤ 0 := by linarith [m_origin s p]
  have h₁ : 0 ≤ m ν q 0 (4 * d q) := by linarith [m_lower s p le_rfl hB]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hB (m_shear_continuous s p le_rfl) ⟨h₀,h₁⟩
  exact (root_spec (F := fun B => m ν q 0 B) ⟨x, hx.1, he⟩).2

theorem Bstar_bounds (s : Scales q R ε) (p : Profile ε ν) :
    8 / 15 * d q ≤ Bstar ν q ∧ Bstar ν q ≤ 8 / 3 * d q := by
  have hb : 0 ≤ Bstar ν q := root_nonneg _
  constructor
  · linarith only [Bstar_root s p, (m_shear s p le_rfl le_rfl hb).2, m_origin s p]
  · linarith only [Bstar_root s p, m_lower s p le_rfl hb]

theorem Bstar_pos (s : Scales q R ε) (p : Profile ε ν) : 0 < Bstar ν q :=
  lt_of_lt_of_le (mul_pos (by norm_num) (d_pos s.exponent)) (Bstar_bounds s p).1

theorem shear_range (s : Scales q R ε) (p : Profile ε ν) (hB : B ∈ Icc 0 (Bstar ν q)) :
    B ∈ Icc 0 (4 * d q) :=
  ⟨hB.1, by linarith [hB.2, (Bstar_bounds s p).2, d_pos s.exponent]⟩

theorem Bstar_unique (s : Scales q R ε) (p : Profile ε ν) (hB : 0 ≤ B) :
    m ν q 0 B = 0 ↔ B = Bstar ν q := by
  constructor
  · intro he
    rcases lt_trichotomy B (Bstar ν q) with hl | h | hr
    · linarith [Bstar_root s p, m_shear_strict s p le_rfl hB hl]
    · exact h
    · linarith [Bstar_root s p, m_shear_strict s p le_rfl (Bstar_pos s p).le hr]
  · rintro rfl
    exact Bstar_root s p

theorem kc_nonneg (ν : Measure ℝ) (q B : ℝ) : 0 ≤ kc ν q B := root_nonneg _

theorem kc_root (s : Scales q R ε) (p : Profile ε ν) (hB : B ∈ Icc 0 (Bstar ν q)) :
    m ν q (kc ν q B) B = 0 := by
  have h₀ : m ν q 0 B ≤ 0 := by
    linarith [Bstar_root s p, (m_shear s p le_rfl hB.1 hB.2).1, hB.2]
  have h₁ := m_high_pos s p (le_refl R) hB.1
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc s.Rpos.le
    (m_frequency_continuous s p (shear_range s p hB)) ⟨h₀,h₁.le⟩
  exact (root_spec (F := fun k => m ν q k B) ⟨x, hx.1, he⟩).2

theorem m_supercritical_shear (s : Scales q R ε) (p : Profile ε ν)
    (hB : Bstar ν q ≤ B) (hk : 0 < k) : 0 < m ν q k B := by
  have hb := Bstar_pos s p
  rcases le_total k R with h | h
  · have hr := shear_range s p (show Bstar ν q ∈ Icc 0 (Bstar ν q) from ⟨hb.le, le_rfl⟩)
    linarith [Bstar_root s p, m_frequency_strict s p hr le_rfl hk h,
      (m_shear s p hk.le hb.le hB).1]
  · exact m_high_pos s p h (hb.le.trans hB)

theorem kc_zero (s : Scales q R ε) (p : Profile ε ν) (hB : Bstar ν q ≤ B) : kc ν q B = 0 := by
  classical
  by_cases h : ∃ x, 0 ≤ x ∧ m ν q x B = 0
  · obtain ⟨hx, he⟩ := root_spec (F := fun k => m ν q k B) h
    exact le_antisymm (le_of_not_gt fun hk =>
      (m_supercritical_shear s p hB hk).ne' he) hx
  rw [kc, root, dite_eq_right h]

theorem kc_pos (s : Scales q R ε) (p : Profile ε ν) (hb : 0 ≤ B)
    (hB : B < Bstar ν q) : 0 < kc ν q B := by
  have h := kc_root s p (show B ∈ Icc 0 (Bstar ν q) from ⟨hb,hB.le⟩)
  exact (kc_nonneg ν q B).lt_of_ne fun he =>
    hB.ne ((Bstar_unique s p hb).mp (by rwa [← he] at h))

theorem kc_lt (s : Scales q R ε) (p : Profile ε ν) (hB : 0 ≤ B) : kc ν q B < R := by
  rcases le_total B (Bstar ν q) with hl | hr
  · exact lt_of_not_ge fun hk => (m_high_pos s p hk hB).ne' (kc_root s p ⟨hB, hl⟩)
  rw [kc_zero s p hr]
  exact s.Rpos

theorem m_below (s : Scales q R ε) (p : Profile ε ν) (hB : 0 ≤ B)
    (hk : 0 ≤ k) (h : k < kc ν q B) : m ν q k B < 0 := by
  have hb : B ≤ Bstar ν q := le_of_not_gt fun h' => by
    rw [kc_zero s p h'.le] at h
    exact hk.not_gt h
  have hr : B ∈ Icc 0 (Bstar ν q) := ⟨hB, hb⟩
  exact (m_frequency_strict s p (shear_range s p hr) hk h (kc_lt s p hB).le).trans_eq
    (kc_root s p hr)

theorem m_above (s : Scales q R ε) (p : Profile ε ν) (hB : 0 ≤ B)
    (h : kc ν q B < k) : 0 < m ν q k B := by
  have hk := (kc_nonneg ν q B).trans_lt h
  rcases le_total B (Bstar ν q) with hl | hr
  · rcases le_total k R with h' | h'
    · have hb : B ∈ Icc 0 (Bstar ν q) := ⟨hB, hl⟩
      exact (kc_root s p hb).symm.trans_lt
        (m_frequency_strict s p (shear_range s p hb) (kc_nonneg _ _ _) h h')
    exact m_high_pos s p h' hB
  exact m_supercritical_shear s p hr hk

theorem kc_unique (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Icc 0 (Bstar ν q)) (hk : 0 ≤ k) : m ν q k B = 0 ↔ k = kc ν q B := by
  constructor
  · intro he
    rcases lt_trichotomy k (kc ν q B) with hl | h | hr
    · exact ((m_below s p hB.1 hk hl).ne he).elim
    · exact h
    · exact ((m_above s p hB.1 hr).ne' he).elim
  · rintro rfl
    exact kc_root s p hB

/-- The cutoff is strictly decreasing all the way to zero. -/
theorem kc_strict (s : Scales q R ε) (p : Profile ε ν)
    (hb : 0 ≤ b) (hbB : b < B) (hB : B ≤ Bstar ν q) : kc ν q B < kc ν q b := by
  have h₁ := kc_root s p (show b ∈ Icc 0 (Bstar ν q) from ⟨hb, hbB.le.trans hB⟩)
  have h₂ : 0 < m ν q (kc ν q b) B :=
    h₁.symm.trans_lt (m_shear_strict s p (kc_nonneg _ _ _) hb hbB)
  rcases lt_trichotomy (kc ν q B) (kc ν q b) with hl | he | hr
  · exact hl
  · rw [← he, kc_root s p ⟨hb.trans hbB.le, hB⟩] at h₂
    exact (lt_irrefl _ h₂).elim
  · exact (h₂.asymm (m_below s p (hb.trans hbB.le) (kc_nonneg _ _ _) hr)).elim

/-- The threshold is quantitatively nondegenerate in the k^q coordinate. -/
theorem kc_difference (s : Scales q R ε) (p : Profile ε ν)
    (hb : 0 ≤ b) (hbB : b ≤ B) (hB : B ≤ Bstar ν q) :
    3/4 * (B - b) ≤ 2 * L q 1 0 * (kc ν q b ^ q - kc ν q B ^ q) ∧
    slope q R * (kc ν q b ^ q - kc ν q B ^ q) ≤ 5/4 * (B - b) := by
  obtain rfl | hbB := hbB.eq_or_lt
  · simp
  have hr : b ∈ Icc 0 (Bstar ν q) := ⟨hb, hbB.le.trans hB⟩
  have h₁ := m_frequency s p (shear_range s p hr) (kc_nonneg _ _ _)
    (kc_strict s p hb hbB hB).le (kc_lt s p hb).le
  have h₂ := m_shear s p (kc_nonneg ν q B) hb hbB.le
  rw [kc_root s p hr] at h₁
  rw [kc_root s p ⟨hb.trans hbB.le, hB⟩] at h₂
  exact ⟨h₂.1.trans h₁.2, h₁.1.trans h₂.2⟩

theorem kc_power (s : Scales q R ε) (p : Profile ε ν) (hB : B ∈ Icc 0 (Bstar ν q)) :
    3/4 * (Bstar ν q - B) ≤ 2 * L q 1 0 * kc ν q B ^ q ∧
    slope q R * kc ν q B ^ q ≤ 5/4 * (Bstar ν q - B) := by
  have h := kc_difference s p hB.1 hB.2 le_rfl
  rwa [kc_zero s p le_rfl, zero_rpow s.exponent.1.ne', sub_zero] at h

theorem kc_continuous (s : Scales q R ε) (p : Profile ε ν) :
    ContinuousOn (kc ν q) (Icc 0 (Bstar ν q)) := by
  have hs := slope_pos s.exponent R
  have hc : ContinuousOn (fun B => -(kc ν q B ^ q)) (Icc 0 (Bstar ν q)) := by
    refine continuousOn_of_increments (v := fun B => 5 / 4 / slope q R * B)
      (by fun_prop) fun b hb B hB hbB => ?_
    have hd := kc_difference s p hb.1 hbB hB.2
    rw [neg_sub_neg, ← mul_sub, div_mul_eq_mul_div]
    constructor
    · obtain rfl | h := hbB.eq_or_lt
      · simp
      exact sub_nonneg.mpr (rpow_le_rpow (kc_nonneg _ _ _)
        (kc_strict s p hb.1 h hB.2).le s.exponent.1.le)
    rw [le_div_iff₀ hs, mul_comm _ (slope q R)]
    exact hd.2
  have hc' := hc.neg.rpow_const (p := q⁻¹) fun _ _ =>
    Or.inr (inv_nonneg.mpr s.exponent.1.le)
  simpa only [Pi.neg_apply, neg_neg, rpow_rpow_inv (kc_nonneg _ _ _) s.exponent.1.ne'] using hc'

theorem m_distance (s : Scales q R ε) (p : Profile ε ν)
    (hB : B ∈ Icc 0 (Bstar ν q)) (hk : k ∈ Icc 0 R) :
    slope q R * |k ^ q - kc ν q B ^ q| ≤ |m ν q k B| ∧
    |m ν q k B| ≤ 2 * L q 1 0 * |k ^ q - kc ν q B ^ q| := by
  have hq := s.exponent
  have hr := shear_range s p hB
  have hc := kc_nonneg ν q B
  rcases le_total k (kc ν q B) with hl | hg
  · have h := m_frequency s p hr hk.1 hl (kc_lt s p hB.1).le
    rw [kc_root s p hB, zero_sub] at h
    have hd := sub_nonneg.mpr (rpow_le_rpow hk.1 hl hq.1.le)
    have hm := (mul_nonneg (slope_pos hq R).le hd).trans h.1
    rw [abs_sub_comm, abs_of_nonneg hd, abs_of_nonpos (neg_nonneg.mp hm)]
    exact h
  · have h := m_frequency s p hr hc hg hk.2
    rw [kc_root s p hB, sub_zero] at h
    have hd := sub_nonneg.mpr (rpow_le_rpow hc hg hq.1.le)
    have hm := (mul_nonneg (slope_pos hq R).le hd).trans h.1
    rw [abs_of_nonneg hd, abs_of_nonneg hm]
    exact h

/-- Below the cutoff the actual real block has a negative direction.
At and above it the entire block is nonnegative. -/
theorem block_negative_iff (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    (∃ f g : ℝ → ℝ, MemLp f 2 ν ∧ MemLp g 2 ν ∧ block ν q k B f g < 0) ↔ k < kc ν q B := by
  constructor
  · rintro ⟨f,g,hf,hg,hn⟩
    have hd : D ν q k B f < 0 := by
      unfold block at hn
      linarith [K_nonneg s p hg hk hB]
    have hm : m ν q k B < 0 := lt_of_not_ge fun h =>
      hd.not_ge ((mul_nonneg h (mass_nonneg ν f)).trans (m_test s p hk hB hf))
    rcases lt_trichotomy k (kc ν q B) with hl | he | hr
    · exact hl
    · subst k
      rcases le_total B (Bstar ν q) with hl | hr
      · exact (hm.ne (kc_root s p ⟨hB,hl⟩)).elim
      rw [kc_zero s p hr] at hm
      exact (by linarith [Bstar_root s p, (m_shear s p le_rfl (Bstar_pos s p).le hr).1] :
        False).elim
    · exact (hm.asymm (m_above s p hB hr)).elim
  · intro h
    obtain ⟨f,hf,_,hn⟩ := (m_negative_iff s p hk hB).mp (m_below s p hB hk h)
    exact ⟨f, fun _ => 0, hf, memLp_const _, by rwa [block_right_zero]⟩

theorem block_pos_above (s : Scales q R ε) (p : Profile ε ν) (hB : 0 ≤ B) (h : kc ν q B < k)
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hn : 0 < mass ν f + mass ν g) :
    0 < block ν q k B f g := by
  have hm := m_above s p hB h
  have hk := (kc_nonneg ν q B).trans_lt h
  unfold block
  obtain he | hp := (mass_nonneg ν f).eq_or_lt
  · exact add_pos_of_nonneg_of_pos ((mul_nonneg hm.le (mass_nonneg ν f)).trans
      (m_test s p hk.le hB hf)) (K_pos s p hg hk hB (by linarith))
  exact add_pos_of_pos_of_nonneg ((mul_pos hm hp).trans_le (m_test s p hk.le hB hf))
    (K_nonneg s p hg hk.le hB)

/-- Existence with strictly positive shear and strictly positive
frequency, for every exponent of the original singular interval. -/
theorem band_exists {α : ℝ} (hα : α ∈ Ioo (1:ℝ) 2) :
    ∃ R ε : ℝ, Scales (α-1) R ε ∧
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Profile ε ν ∧
      ∃ B k : ℝ, 0 < B ∧ B < Bstar ν (α-1) ∧ 0 < k ∧ k < kc ν (α-1) B ∧
        (∃ f : ℝ → ℝ, MemLp f 2 ν ∧ 0 < mass ν f ∧ D ν (α-1) k B f < 0) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  obtain ⟨R,ε,hε,hs⟩ := scales_exist hq
  obtain ⟨μ,hμ,p⟩ := profile_exists hε
  have s := hs ε hε le_rfl
  obtain ⟨B,hb,hB⟩ := exists_between (Bstar_pos s p)
  obtain ⟨k,hk,hk'⟩ := exists_between (kc_pos s p hb.le hB)
  exact ⟨R,ε,s,μ,hμ,p,B,k,hb,hB,hk,hk',
    (m_negative_iff s p hk.le hb.le).mp (m_below s p hb.le hk.le hk')⟩

end GsqgSingular.Band
