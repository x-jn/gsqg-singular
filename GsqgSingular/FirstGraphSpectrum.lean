/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphResponse
public import GsqgSingular.FirstGraphCarrier
public import GsqgSingular.Horizontal.LatticeMean

@[expose] public section

/-!
# The exact horizontal spectrum of the selected initial graph

The correction solves the full lattice problem. Only at the initial
time does it have a hard frequency bound. At that time the entire
graph has a finite Fourier expansion with no zero mode. Later times
retain the zero mean independently of the analytic norm.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open Carrier (Coeff)
open Horizontal.Weights (coeff)

variable (p : Scale) {G : Grid} {ε : ℝ} {M : ℕ}

/-- The two spectral conclusions available directly from the selector,
with no restriction on the input spectrum. -/
def Narrow (z : p.Layer G ε M) : Prop :=
  p.mode z 0 = 0 ∧ ∀ i, 7/2 < |G.freq i| → p.mode z i p.start = 0

theorem narrow_response {F : p.Modes (domain ε) M} {z u : p.Layer G ε M}
    (hf₀ : ∀ g, F 0 g = 0)
    (h₀ : ∀ k N, 7/2 < |k| → WeightedStep.extend (F k N) (-p.T) = 0)
    (hf : ∀ i, p.mode z i = F (G.freq i) (p.mode u i)) : p.Narrow z := by
  constructor
  · rw [hf,G.freq_zero,hf₀]
  intro i hi
  have hh := h₀ _ (p.mode u i) hi
  rw [WeightedStep.extend_on _ (show -p.T ∈ p.I from p.start.property)] at hh
  rw [hf]
  exact hh

def BandLimited (d : ℕ) (u : p.Layer G ε M) : Prop :=
  p.mode u 0 = 0 ∧ ∀ i, max (d:ℝ) (7/2) < |G.freq i| → p.mode u i p.start = 0

theorem carrier_band {α ω μ : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {q : ℕ} {Z : Coeff}
    (s : Carrier.Solution α ε ω μ φ f q Z) (H : Carrier.Region α ε ω φ)
    (res : Carrier.Resolves α ε ω μ φ)
    (r : C(p.J,ℝ)) {z : p.Layer G ε M} (hz : p.Narrow z) :
    p.BandLimited q (p.carrier G M s.regular r q + z) := by
  let w := p.carrier G M s.regular r q
  have hw (i : ℤ) (hi : p.raw w i ≠ 0) :
      ∃ k : ℤ, G.freq i = k ∧ k ≠ 0 ∧ |k| ≤ (q:ℤ) :=
    Mixed.ae_atoms_iff.mp
      (Carrier.Lift.support p.W (Carrier.Lift.first _ G.positive) M s H res r q) i hi
  constructor
  · have h : p.raw w 0 = 0 := by
      by_contra hn
      obtain ⟨k,hk,hk',_⟩ := hw 0 hn
      rw [G.freq_zero] at hk
      exact hk' (by exact_mod_cast hk.symm)
    change p.mode (w+z) 0 = 0
    rw [p.mode_add,hz.1,add_zero,mode,h,p.rebase_zero]
  intro i hi
  have h : p.raw w i = 0 := by
    by_contra hn
    obtain ⟨k,hk,_,hk'⟩ := hw i hn
    apply (lt_of_le_of_lt (le_max_left _ _) hi).not_ge
    rw [hk]
    exact_mod_cast hk'
  change p.mode (w+z) i p.start = 0
  rw [p.mode_add]
  change p.mode w i p.start + p.mode z i p.start = 0
  rw [hz.2 _ (lt_of_le_of_lt (le_max_right _ _) hi),add_zero,mode,h,p.rebase_zero]
  rfl

def indices (G : Grid) (d : ℕ) :=
  Finset.Icc (-(((d:ℤ)+4)*G.N)) (((d:ℤ)+4)*G.N)

theorem in_indices {d : ℕ} {i : ℤ} (hi : |G.freq i| ≤ max (d:ℝ) (7/2)) :
    i ∈ indices G d := by
  rw [indices,Finset.mem_Icc,← abs_le]
  have hn : 0 < (G.N:ℝ) := by exact_mod_cast G.positive
  have hd : max (d:ℝ) (7/2) ≤ (d:ℝ)+4 := max_le (by linarith) (by linarith only [Nat.cast_nonneg (α := ℝ) d])
  rw [Grid.freq,abs_div,abs_of_pos hn] at hi
  have h := (div_le_iff₀ hn).mp (hi.trans hd)
  exact_mod_cast h

def initialSeries (d : ℕ) (u : p.Layer G ε M) (x : ℂ) :=
  ∑ j ∈ indices G d, Complex.exp (↑(G.freq j) * x * Complex.I) • p.mode u j p.start

theorem series_entire (d : ℕ) (u : p.Layer G ε M) :
    Differentiable ℂ (p.initialSeries d u) := by
  unfold initialSeries
  fun_prop

theorem iso_sum (u : p.Layer G ε M) (x : ℝ) (t : p.J) :
    StarProduct.synth G.measure (coeff u) x t =
      Capped.synth G ∞ p.W (domain ε) M x t ((Capped.firstIso G p.W (domain ε) M).symm u) := by
  rw [← Capped.synth_firstIso,LinearIsometryEquiv.apply_symm_apply]

theorem series_eq {d : ℕ} {u : p.Layer G ε M} (hu : p.BandLimited d u) (x : ℝ) :
    p.initialSeries d u x =
      StarProduct.synth G.measure (coeff u) x ⟨0,left_mem_Icc.mpr p.duration.le⟩ := by
  rw [p.iso_sum,← (Capped.synth_hasSum _ _ _).tsum_eq,tsum_eq_sum (s := indices G d)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Capped.wave,Capped.phase,Capped.firstIso_symm_coeff,p.mode_start,Complex.ofReal_mul]
    rfl
  · intro i hi
    have hv := hu.2 i (lt_of_not_ge (mt in_indices hi))
    rw [p.mode_start,raw] at hv
    rw [Capped.wave,Capped.firstIso_symm_coeff,hv,smul_zero]

theorem zero_mean {u : p.Layer G ε M} (hu : p.mode u 0 = 0) (t : p.J) :
    (∫ x in G.cell, StarProduct.synth G.measure (coeff u) x t) = 0 := by
  have ht : p.raw u 0 t = 0 := by
    have he := congrArg (fun f : C(p.I,Jet (domain ε) M) => f (p.clock.symm t)) hu
    change p.rebase (p.raw u 0) (p.clock.symm t) = 0 at he
    rwa [p.rebase_apply,Homeomorph.apply_symm_apply] at he
  rw [raw,G.freq_zero] at ht
  simp_rw [p.iso_sum]
  have hh := Capped.integral_wave ((Capped.firstIso G p.W (domain ε) M).symm u) t 0
  simpa only [Capped.firstIso_symm_coeff,ht,smul_zero,neg_zero,Capped.phase,G.freq_zero,
    zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_smul] using hh

theorem column_mean {u : p.Layer G ε M} (hu : p.mode u 0 = 0)
    (t : p.J) (y : domain ε) :
    (∫ x in G.cell, Time.column p.duration.le u 0 ((t,x),y)) = 0 := by
  let L := Complex.reCLM.comp ((coordCLM (domain ε) M 0 y).restrictScalars ℝ)
  have h : IntegrableOn (fun x => StarProduct.synth G.measure (coeff u) x t) G.cell := by
    simp_rw [p.iso_sum]
    exact Capped.synth_integrable _ _
  simp_rw [Time.column_eq]
  change (∫ x in G.cell, L (StarProduct.synth G.measure (coeff u) x t)) = 0
  rw [L.integral_comp_comm h,p.zero_mean hu,map_zero]

theorem column_entire {d : ℕ} {u : p.Layer G ε M} (hu : p.BandLimited d u)
    (y : domain ε) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ x : ℝ, (f x).re = Time.column p.duration.le u 0 ((0,x),y) := by
  let L := coordCLM (domain ε) M 0 y
  let t : p.J := ⟨0,left_mem_Icc.mpr p.duration.le⟩
  refine ⟨L ∘ p.initialSeries d u, L.differentiable.comp (p.series_entire d u),?_⟩
  intro x
  change (L (p.initialSeries d u x)).re = Time.column p.duration.le u 0 ((t,x),y)
  rw [p.series_eq hu,Time.column_eq]
  rfl

end GsqgSingular.FirstGraph.Scale
