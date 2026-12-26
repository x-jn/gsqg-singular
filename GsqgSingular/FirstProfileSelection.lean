/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileState
public import GsqgSingular.FirstProfileStrip
public import GsqgSingular.FirstProfileDriver

@[expose] public section

/-!
# Conversion of a selected grid correction into graph data

The two evolution equations are the carrier and the correction in
the same weighted space, with a common omission term. Their sum
gives the unprojected horizontal derivative of the graph potential.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel GraphLevel.ErrorMode FirstStretch
open Horizontal Horizontal.Weights
open Horizontal.KernelData (Strip Hermitian)
open scoped Real

variable {L e f B : ℝ} {m n N : ℕ} {hN : 0 < N}
  {W : Weights (Time.J (FirstStretch.time L))} {D : Family e m}
  {φ : ℝ → ℝ} {u : ℝ → ℂ} {a : Path}

def priceAt (K : KernelData e m) (B : ℝ) := (driverPrice K + 1)*B

theorem priceAt_ge (K : KernelData e m) (hB : 0 ≤ B) : B ≤ priceAt K B :=
  le_mul_of_one_le_left hB (le_add_of_nonneg_left (driverPrice_nn K))

def Leading (h : 0 ≤ FirstStretch.time L) (f : ℝ) (u : ℝ → ℂ)
    (v : Strip W (Mixed.first N hN) e m) :=
  ∀ t ∈ full L, ∀ x, ∀ y ∈ bands e, Time.column h v 0 ((t,x),y) =
    waveAt L f t * GraphKernel.firstWave u (x,y)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1500000

theorem of_correction (R : D.TorusResponse W (Mixed.first N hN))
    (hL : 0 < L) (hT : 0 < FirstStretch.time L) (h : Band.Bump e φ) (hm : 5 ≤ m)
    (hq : D.q = fun y => (signedDensity φ y:ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hw : ∀ t, W.w t ≤ 1) (hω : ∀ t, W.ω t = f)
    (hgrid : f*D.L = 2*π*N)
    {hn : n+1 ≤ m} {w z g r v : Strip W (Mixed.first N hN) e m}
    (hB : 0 ≤ B) (hsmall : B * FirstStretch.freq L ≤ 1/32)
    (hu : ‖w+z‖ ≤ B * FirstStretch.freq L) (hg : ‖g‖ ≤ B * FirstStretch.freq L)
    (hl : Leading hT.le f u v) (happrox : ‖(w+z)-v‖ ≤ B * noise L)
    (hr : Hermitian (w+z)) (ho : ∀ t, Time.OddAt (w+z) t)
    (he : Time.Trace hT.le (w+z) g (fun t => PeriodicYoung.potential D.α D.δ (a t)))
    (h₁ : Time.Follows hT.le w (Time.scaledX hn (R.plane.apply w - r)))
    (h₂ : Time.Follows hT.le z (Time.scaledX hn (R.plane.L z + R.source w z g r)))
    {H : ℕ → ℝ} (hstart : AtStart e (FirstStretch.time L) f H (restored hT.le (w+z))) :
    GraphData D.α L D.L D.δ f e (priceAt D.toKernelData B) (2^m) N H φ u a
      (restored hT.le (w+z)) := by
  have hu' := hu.trans hsmall
  obtain ⟨A,_,hp,_,heq⟩ := R.first_graph hT h hq hc hχ hw hω hgrid hu' hr he h₁ h₂
  have hb := priceAt_ge D.toKernelData hB
  have hfreq := freq_pos hL
  have hsize := hu.trans (mul_le_mul_of_nonneg_right hb hfreq.le)
  have hd := R.driven_of_correction h₁ h₂
  refine ⟨A,hp,fun _ hs => restored_odd hT.le ho hs,?_,
    restored_fifth hT.le D.small D.upper hω hw hm (hu'.trans (by norm_num)),hstart,
    fun _ hs x y _ => (restored_bound hT.le hw (w+z) hs x y).trans hsize,
    fun _ hs x _ hy => (restored_vertical hT.le hw D.order A hs x hy).trans hsize,
    ?_,?_⟩
  · intro t ht
    have h' := heq _ (FirstScale.first_mem ht)
    rw [sub_add_cancel] at h'
    exact h'
  · intro s hs x y hy
    refine (restored_time (u := w+z) (v := Time.scaledX hn (R.apply (w+z) + g))
      hT hw A hd hs x hy).trans ?_
    exact driver_size R hn hsmall hu hg
  · intro t ht x y hy
    have h' := restored_sub hT.le hw (w+z) v (FirstScale.first_mem ht) x hy
    rw [restored_eq hT.le v,hl t ht x y hy] at h'
    exact (h'.trans happrox).trans
      (mul_le_mul_of_nonneg_right hb (by unfold noise; positivity))

end GsqgSingular.FirstProfile
