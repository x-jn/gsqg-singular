/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationModulus
public import GsqgSingular.LateIterationDeriv
public import GsqgSingular.LateProfileCost
public import GsqgSingular.LateProfileScales
public import GsqgSingular.LateProfileSheet
public import GsqgSingular.LateProfileCutoff

@[expose] public section

/-!
# Sums of smooth initial traces

A difference estimate for a primitive at order n+1 gives the estimate
for its horizontal derivative at order n. No high order time estimates
or high order norm of the driving path enter this step.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open GraphLevel
open scoped ContDiff
open LateProfile.Primitive (add_bound mul_bound)

variable {I : Type*} [TopologicalSpace I] {ε K Δ : ℝ} {n m j : ℕ}
  {G : Grid} {P : Moving} {f g : I → Field}

namespace JetContinuous

theorem zero : JetContinuous ε n (fun _ : I => 0) := by
  refine ⟨fun _ => ⟨0,LateProfile.bounded_zero le_rfl⟩,?_⟩
  intro x
  refine ⟨fun _ => 0,continuous_const,rfl,?_⟩
  intro y
  rw [sub_self]
  exact LateProfile.bounded_zero le_rfl

theorem add (hf : JetContinuous ε n f) (hg : JetContinuous ε n g) (he : 0 < ε) :
    JetContinuous ε n (fun i => f i + g i) := by
  constructor
  · intro i
    obtain ⟨_,h₁⟩ := hf.1 i
    obtain ⟨_,h₂⟩ := hg.1 i
    exact ⟨_,add_bound (uniqueDiffOn_univ.prod (unique_bands he)) h₁ h₂⟩
  intro x
  obtain ⟨d,hd,hx,h⟩ := hf.2 x
  obtain ⟨e,he',hy,h'⟩ := hg.2 x
  refine ⟨fun i => d i + e i,hd.add he',by simp only [hx,hy,add_zero],?_⟩
  intro i
  rw [add_sub_add_comm]
  exact add_bound (uniqueDiffOn_univ.prod (unique_bands he)) (h i) (h' i)

theorem cutoff (hf : JetContinuous ε n f) (he : 0 < ε)
    (hΔ : 1 ≤ Δ) (hr : LateProfile.Primitive.radius Δ j < G.period / 2) :
    JetContinuous ε n (fun i z => eta G Δ j z.1 * f i z) := by
  obtain ⟨B,hB,h⟩ := LateProfile.Window.cutoff_bound n
  obtain ⟨hs,hb⟩ := h hΔ hr
  have hη := LateProfile.Window.horizontal_bound he hs hb
  constructor
  · intro x
    obtain ⟨A,hA⟩ := hf.1 x
    exact ⟨_,mul_bound (uniqueDiffOn_univ.prod (unique_bands he)) (zero_le_one.trans hB)
      (abs_nonneg A) hη (hA.enlarge (le_abs_self A))⟩
  intro x
  obtain ⟨d,hd,hx,hh⟩ := hf.2 x
  refine ⟨fun i => 2^n*B*|d i|,continuous_const.mul hd.abs,by simp only [hx,abs_zero,mul_zero],?_⟩
  intro y
  refine (mul_bound (uniqueDiffOn_univ.prod (unique_bands he)) (zero_le_one.trans hB)
    (abs_nonneg (d y)) hη ((hh y).enlarge (le_abs_self _))).congr ?_
  intro z _
  exact (mul_sub _ _ _).symm

theorem differentiate (hf : JetContinuous ε (n+1) f) (he : 0 < ε)
    (hg : ∀ i x, ∀ y ∈ bands ε, HasDerivAt (fun r => f i (r,y)) (g i (x,y)) x) :
    JetContinuous ε n g := by
  constructor
  · intro i
    obtain ⟨_,h⟩ := hf.1 i
    refine ⟨_,(LateProfile.derivative_bound he h (-1) 1).congr ?_⟩
    intro z hz
    rw [LateProfile.differentiated,neg_neg,one_mul,one_mul]
    exact (hg i z.1 z.2 hz.2).deriv.symm
  intro i
  obtain ⟨d,hd,hi,h⟩ := hf.2 i
  refine ⟨d,hd,hi,?_⟩
  intro k
  have hu := LateProfile.derivative_bound he (h k) (-1) 1
  rw [neg_mul,one_mul,abs_neg,abs_one,one_mul] at hu
  refine hu.congr ?_
  intro z hz
  rw [LateProfile.differentiated,neg_neg,one_mul,one_mul]
  exact ((hg k z.1 z.2 hz.2).sub (hg i z.1 z.2 hz.2)).deriv.symm

theorem truncate (h : JetContinuous ε n f) (hm : m ≤ n) : JetContinuous ε m f := by
  constructor
  · intro i
    obtain ⟨_,hi⟩ := h.1 i
    exact ⟨_,hi.truncate hm⟩
  intro i
  obtain ⟨d,hd,h₀,hb⟩ := h.2 i
  exact ⟨d,hd,h₀,fun j => (hb j).truncate hm⟩

theorem smooth (h : ∀ n, JetContinuous ε n f) (i : I) :
    ContDiffOn ℝ ∞ (f i) (Estimates.domain ε) := by
  refine contDiffOn_infty.mpr ?_
  intro n
  obtain ⟨_,hn⟩ := (h n).1 i
  exact hn.reg

theorem varies (h : JetContinuous ε n f) (i : I) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in 𝓝 i, Estimates.Bounded (Estimates.domain ε) n d (f j - f i) := by
  obtain ⟨δ,hδ,h₀,hb⟩ := h.2 i
  have hi : δ i < d := h₀.le.trans_lt hd
  filter_upwards [hδ.continuousAt.eventually (gt_mem_nhds hi)] with j hj
  exact (hb j).enlarge hj.le

end JetContinuous

theorem Row.Derivatives.horizontal {r : Row P G K (domain ε) m}
    (h : r.Derivatives) (hm : 0 < m) (s : P.Time) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    HasDerivAt (fun t => Capped.field r.u s (t,y)) (Capped.field r.v s (x,y)) x := by
  have hs : id s.val ∈ Icc P.a 0 := s.property
  have hd := LateProfile.Lattice.horizontal r.u (n := 0) hm (σ := id) (t := s.val) hs x hy
  have heq (t : ℝ) : LateProfile.Lattice.sheet id r.u ((s.val,t),y) =
      Capped.field r.u s (t,y) := LateProfile.Lattice.sheet_eq _ hs t y
  simp only [heq] at hd
  rw [LateProfile.Lattice.sheet_eq _ hs, LateProfile.Lattice.field_dx (n := 0) hm h.1 _ x hy] at hd
  exact hd

end GsqgSingular.LateIteration
