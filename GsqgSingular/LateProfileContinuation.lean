/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileConvergence
public import GsqgSingular.ClockContinuity

@[expose] public section

/-!
# Continuity of the extended graph and of the initial difference

The extension is by the value at the left endpoint, in the common
strip clock. For a high jet of the initial difference one needs a
bound on the next derivative of the difference alone.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Filter
open scoped Topology
namespace GsqgSingular.LateProfile.Plane
open GraphLevel (Event bands slice)
open GraphLevel.Estimates (Bounded domain rescale)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e P R B C r L Q T : ℝ} {m : ℕ}

theorem sample_difference [CompactSpace Y]
    {u b : X × Y → Event → ℝ} {t : X × Y → ℝ} {lam : X × Y → ℝ → ℝ}
    {I : X × Y → Set ℝ}
    (he : 0 < e) (hL : 0 < L) (hB : 0 ≤ B)
    (hu : Samples e lam t u) (hb : Samples e lam t b)
    (hc : Continuous fun z => lam z (t z)) (hl : ∀ z, L ≤ lam z (t z))
    (hr : r < P) (ht : ∀ z, t z ∈ I z) (ho : ∀ z, Overlap e (I z) r P (u z) (b z))
    (hf : ∀ z, Bounded (domain e) (m+1) B
      (rescale (u z) (t z) (lam z (t z)) - rescale (b z) (t z) (lam z (t z)))) :
    UniformAt e m (fun z => slice (copy P (u z) (b z)) (t z) - slice (b z) (t z)) := by
  have hp (z) := hL.trans_le (hl z)
  have h₁ : 1 ≤ max 1 L⁻¹ := le_max_left _ _
  have h₂ : 0 ≤ max 1 L⁻¹ := zero_le_one.trans h₁
  refine interpolate_uniform he
    (mul_nonneg hB (pow_nonneg h₂ (m+1))) (fun z => ?_) ?_
  · have h₃ : |(lam z (t z))⁻¹| ≤ max 1 L⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr (hp z))]
      exact (inv_anti₀ hL (hl z)).trans (le_max_right _ _)
    have h₄ := difference_bound (ho z) hr (ht z) hB (hf z)
    refine (stretch_bound he h₁ h₃ hB h₄).congr ?_
    intro p _
    simp only [Pi.sub_apply,rescale,slice,mul_inv_cancel_left₀ (hp z).ne']
  · intro x d hd
    filter_upwards [sample_compact hu hc hp P x _ (half_pos hd),
      sample_compact hb hc hp P x _ (half_pos hd)] with w hw h'
    intro y z hz
    by_cases h : |z.1| ≤ P
    · have hu' := hw y z hz h
      have hb' := h' y z hz h
      have ht' := (norm_sub_le _ _).trans (add_le_add hu' hb')
      rw [add_halves,sub_sub_sub_comm] at ht'
      simpa only [Pi.sub_apply,slice,copy,ite_eq_left h] using ht'
    · simp only [Pi.sub_apply,slice,copy,ite_eq_right h,sub_self,norm_zero,hd.le]

variable {a : X → ℝ} {u b : X → Event → ℝ} {lam ν : X → ℝ → ℝ}

def normalized (a : X → ℝ) (T : ℝ) (z : X × Icc (0:ℝ) 1) :=
  a z.1 + (T-a z.1)*z.2

def OnWindow (e : ℝ) (a : X → ℝ) (T : ℝ) (lam : X → ℝ → ℝ) (u : X → Event → ℝ) :=
  Samples e (fun z => lam z.1) (normalized a T) (fun z => u z.1)

theorem sample_window
    (ha : Continuous a) (hT : ∀ x, a x < T) (hu : OnWindow e a T lam u)
    (hc : Continuous fun z : X × Icc (0:ℝ) 1 => lam z.1 (normalized a T z))
    {t : X × Y → ℝ} (ht : Continuous t) (ht' : ∀ z, t z ∈ Icc (a z.1) T) :
    Samples e (fun z => lam z.1) t (fun z => u z.1) ∧
      Continuous fun z : X × Y => lam z.1 (t z) := by
  let p : X × Y → ℝ := fun z => (t z - a z.1)/(T-a z.1)
  have h₀ (z : X × Y) := sub_pos.mpr (hT z.1)
  have hp (z : X × Y) : p z ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (ht' z).1) (h₀ z).le,
      (div_le_one (h₀ z)).mpr (sub_le_sub (ht' z).2 le_rfl)⟩
  have h₁ : Continuous p := (ht.sub (ha.comp continuous_fst)).div
    (continuous_const.sub (ha.comp continuous_fst)) (fun z => (h₀ z).ne')
  let g : X × Y → X × Icc (0:ℝ) 1 := fun z => (z.1,⟨p z,hp z⟩)
  have h₂ : Continuous g := continuous_fst.prodMk (h₁.subtype_mk _)
  have h₃ (z : X × Y) : normalized a T (g z) = t z := by
    change a z.1 + (T-a z.1) * ((t z - a z.1)/(T-a z.1)) = _
    rw [mul_div_cancel₀ _ (h₀ z).ne',add_comm,sub_add_cancel]
  constructor
  · unfold OnWindow Samples at hu
    unfold Samples
    let f : ((X × Y) × Point) × bands e → ((X × Icc (0:ℝ) 1) × Point) × bands e :=
      fun v => ((g v.1.1,v.1.2),v.2)
    have hf : Continuous f :=
      ((h₂.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd
    apply (hu.comp hf).congr
    intro v
    change u (g v.1.1).1 ((normalized a T (g v.1.1),lam (g v.1.1).1
      (normalized a T (g v.1.1))*v.1.2.1),v.2.val) = u (g v.1.1).1
      ((t v.1.1,lam (g v.1.1).1 (t v.1.1)*v.1.2.1),v.2.val)
    rw [h₃]
  · apply (hc.comp h₂).congr
    intro z
    change lam (g z).1 (normalized a T (g z)) = lam (g z).1 (t z)
    rw [h₃]

def constantLeft (a : X → ℝ) (T : ℝ) (ν : X → ℝ → ℝ) (u : X → Event → ℝ)
    (x : X) (s : ℝ) :=
  slice (u x) (ClockContinuity.inverse T ν a x s)

theorem extended_graph (h : ClockContinuity.Regular T Q ν a)
    (he : 0 < e) (hL : 0 < L) (hB : 0 ≤ B)
    (hT : ∀ x, a x < T) (hu : OnWindow e a T lam u) (hb : OnWindow e a T lam b)
    (hc : Continuous fun z : X × Icc (0:ℝ) 1 => lam z.1 (normalized a T z))
    (hl : ∀ x, ∀ t ∈ Icc (a x) T, L ≤ lam x t)
    (hr : r < R) (ho : ∀ x, Overlap e (Icc (a x) T) r R (u x) (b x))
    (hP : 0 < P) (hper : ∀ x, ∀ t ∈ Icc (a x) T, ∀ y ∈ bands e,
      Function.Periodic (fun w => b x ((t,w),y)) P)
    (hf : ∀ x, ∀ t ∈ Icc (a x) T,
      Bounded (domain e) (m+1) B (rescale (u x) t (lam x t)))
    (hg : ∀ x, ∀ t ∈ Icc (a x) T,
      Bounded (domain e) (m+1) B (rescale (b x) t (lam x t))) :
    UniformAt e m (fun z : X × Icc (-(Q^2)) 0 =>
      constantLeft a T ν (fun x => copy R (u x) (b x)) z.1 z.2) := by
  let t (z : X × Icc (-(Q^2)) 0) := ClockContinuity.inverse T ν a z.1 z.2
  have ht (z) : t z ∈ Icc (a z.1) T := h.range z.1 z.2 z.2.property.2
  have hu' := sample_window h.start hT hu hc h.back ht
  have hb' := sample_window h.start hT hb hc h.back ht
  exact sample_jets he hL hB hu'.1 hb'.1 hu'.2
    (fun z => hl _ _ (ht z)) hP (fun z => hper _ _ (ht z))
      (fun z => rescaled_bound (ho z.1) hr (ht z)
        (hf z.1 _ (ht z)) (hg z.1 _ (ht z)))

theorem initial_graph (ha : Continuous a)
    (he : 0 < e) (hL : 0 < L)
    (hT : ∀ x, a x < T) (hu : OnWindow e a T lam u) (hb : OnWindow e a T lam b)
    (hc : Continuous fun z : X × Icc (0:ℝ) 1 => lam z.1 (normalized a T z))
    (hl : ∀ x, L ≤ lam x (a x))
    (hr : r < P) (ho : ∀ x, Overlap e (Icc (a x) T) r P (u x) (b x))
    (hB : 0 ≤ B)
    (hf : ∀ x, Bounded (domain e) (m+1) B
      (rescale (u x) (a x) (lam x (a x)) - rescale (b x) (a x) (lam x (a x)))) :
    let A := fun x => slice (copy P (u x) (b x)) (a x) - slice (b x) (a x)
    ∀ x : X, ∀ d : ℝ, 0 < d → ∀ᶠ w in 𝓝 x,
      Bounded (domain e) m d (A w - A x) := by
  intro A x d hd
  let t (z : X × Unit) := a z.1
  have ht (z) : t z ∈ Icc (a z.1) T := ⟨le_rfl,(hT z.1).le⟩
  have hc' : Continuous t := ha.comp continuous_fst
  have hu' := sample_window ha hT hu hc hc' ht
  have hb' := sample_window ha hT hb hc hc' ht
  have hg := sample_difference he hL hB hu'.1 hb'.1 hu'.2
    (fun z => hl z.1) hr (I := fun z => Icc (a z.1) T)
    ht (fun z => ho z.1) (fun z => hf z.1)
  filter_upwards [hg x d hd] with w hw
  exact hw ()

end GsqgSingular.LateProfile.Plane
