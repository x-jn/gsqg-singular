/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentGeometry
public import GsqgSingular.PVCommutator
public import GsqgSingular.OldFlowMeasurable
public import GsqgSingular.OldFlowSegment

@[expose] public section

/-!
# A dual construction of the propagated direction sets

Impose inequalities against forward solutions started at any earlier
time. Their growth gives the inner ball. Starting at the present time
gives the outer ball. To propagate an inequality backwards, splice the
coefficients, solve one new forward equation and conserve its pairing
with the backwards path. Repeated propagation never spends a second
copy of the amplification constant.
-/

noncomputable section
open Set Filter MeasureTheory
namespace GsqgSingular.BareTangent

open OldFlow (Selected LinearPath CommonGrowth Growth normE normE_nonneg normE_sq)
open MovingFrame (Mat J traceless)

def polar (D : ℝ → Set Mat) (T : ℝ) (g : ℝ → ℝ) (w R t : ℝ) : Set Point :=
  {v | ∀ a ∈ Icc 0 t, ∀ A, Selected D 0 T A → IntervalIntegrable A volume a t →
      ∀ X, LinearPath A a t X → FlowJacobian.wedge v (X t) * g a ≤ R * w * normE (X a)}

variable {T R w a s t : ℝ} {A B : ℝ → Mat} {X Y : ℝ → Point}
variable {g : ℝ → ℝ} {D : ℝ → Set Mat}

theorem polar_inner (h : CommonGrowth D g 0 T R) (ht : t ∈ Icc 0 T)
    (hg : ∀ s ∈ Icc 0 T, 0 < g s) (hw : 0 ≤ w)
    {v : Point} (hv : PV.radius v ≤ w/g t) : v ∈ polar D T g w R t := by
  intro a ha A hA _ X hX
  have h₁ := h A hA ha.1 ha.2 ht.2 hX
  have h₂ := hg a (Icc_subset_Icc_right ht.2 ha)
  have h₃ := hg t ht
  have h₄ : normE v ≤ w / g t := hv
  calc
    _ ≤ normE v * normE (X t) * g a :=
      mul_le_mul_of_nonneg_right (OldFlow.wedge_bound _ _) h₂.le
    _ ≤ w / g t * normE (X t) * g a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ (normE_nonneg _)) h₂.le
    _ ≤ w / g t * (R * g t * normE (X a)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ (div_nonneg hw h₃.le)
    _ = R*w*normE (X a) := by field_simp

theorem polar_outer (hsel : ∃ A, Selected D 0 T A) (ht : t ∈ Icc 0 T) (hg : 0 < g t)
    (hw : 0 ≤ w) (hR : 0 ≤ R)
    {v : Point} (hv : v ∈ polar D T g w R t) : PV.radius v ≤ R * (w/g t) := by
  obtain ⟨A,hA⟩ := hsel
  have hi : IntervalIntegrable A volume t t := IntervalIntegrable.refl
  obtain ⟨X,hX,he⟩ := OldFlow.linear_exists le_rfl hi (J v)
  have hh := hv t (right_mem_Icc.mpr ht.1) A hA hi X hX
  rw [he, OldFlow.wedge_self, OldFlow.normE_J] at hh
  change normE v ≤ _
  rw [← mul_div_assoc, le_div_iff₀ hg]
  rcases (normE_nonneg v).eq_or_lt with hz|hz
  · rw [← hz, zero_mul]; positivity
  exact le_of_mul_le_mul_right (by nlinarith only [hh]) hz

theorem polar_contract (hw : 0 ≤ w) (hR : 0 ≤ R)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    {v : Point} (hv : v ∈ polar D T g w R t) : c • v ∈ polar D T g w R t := by
  intro a ha A hA hi X hX
  have hh := hv a ha A hA hi X hX
  have he : FlowJacobian.wedge (c • v) (X t) * g a = c * (FlowJacobian.wedge v (X t) * g a) := by
    simp only [FlowJacobian.wedge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hh hc).trans (mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg hR hw) (normE_nonneg _)) hc')

theorem same_endpoint (h : Growth A g 0 T R) (ha : 0 ≤ a) (has : a ≤ s)
    (hs : s ≤ T) (hg : 0 < g a) (hx : LinearPath A a s X)
    (hy : LinearPath A a s Y) (he : X a = Y a) : X s = Y s := by
  have hz : LinearPath A a s (X-Y) := by
    refine ⟨hx.ac.sub hy.ac, ?_⟩
    filter_upwards [hx.law,hy.law] with t h₁ h₂ ht
    rw [Pi.sub_apply, map_sub]
    exact (h₁ ht).sub (h₂ ht)
  have h₁ := h ha has hs hz
  rw [Pi.sub_apply, Pi.sub_apply, he, sub_self, show normE 0 = 0 by
    simp [normE,Stretch.length], mul_zero] at h₁
  have h₂ := nonpos_of_mul_nonpos_left h₁ hg
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((PV.norm_le_radius _).trans h₂))

theorem polar_transport (h : CommonGrowth D g 0 T R) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc s T)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r) (hB : Selected D 0 T B)
    (hi : IntervalIntegrable B volume s t)
    (htrace : ∀ᵐ r, r ∈ Icc s t → traceless (B r))
    (hY : LinearPath B s t Y) (hv : Y t ∈ polar D T g w R t) :
    Y s ∈ polar D T g w R s := by
  intro a ha A hA hia X hX
  let C : ℝ → Mat := fun r => if r ≤ s then A r else B r
  have hc : Selected D 0 T C := by
    filter_upwards [hA,hB] with r h₁ h₂ hr
    unfold C
    split
    · exact h₁ hr
    · exact h₂ hr
  have h₁ : IntervalIntegrable C volume a s := by
    refine hia.congr_uIoo ?_
    rw [uIoo_of_le ha.2]
    exact fun _ hr => (ite_eq_left hr.2.le).symm
  have h₂ : IntervalIntegrable C volume s t := by
    refine hi.congr_uIoo ?_
    rw [uIoo_of_le ht.1]
    exact fun _ hr => (ite_eq_right (not_le.mpr hr.1)).symm
  have hint := h₁.trans h₂
  obtain ⟨Z,hZ,h₀⟩ := OldFlow.linear_exists (ha.2.trans ht.1) hint (X a)
  have hsa : s ∈ Icc a t := ⟨ha.2,ht.1⟩
  have hl : LinearPath A a s Z := by
    refine ⟨(hZ.restrict (left_mem_Icc.mpr (ha.2.trans ht.1)) hsa).ac,?_⟩
    filter_upwards [hZ.law] with r hr hmem
    simpa only [C, ite_eq_left hmem.2] using hr ⟨hmem.1,hmem.2.trans ht.1⟩
  have hr : LinearPath B s t Z := by
    refine ⟨(hZ.restrict hsa (right_mem_Icc.mpr (ha.2.trans ht.1))).ac,?_⟩
    filter_upwards [hZ.law,OldFlow.ae_interior s t] with r hr hr' hmem
    simpa only [C, ite_eq_right (not_le.mpr (hr' hmem).1)] using hr ⟨ha.2.trans hmem.1,hmem.2⟩
  have he := same_endpoint (h A hA) ha.1 ha.2 hs.2 (hg a ⟨ha.1,ha.2.trans hs.2⟩) hl hX h₀
  have hw := hY.wedge_eq hr htrace (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  have hv' := hv a ⟨ha.1,ha.2.trans ht.1⟩ C hc hint Z hZ
  rwa [hw,he,h₀] at hv'

end GsqgSingular.BareTangent
