/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphBump
public import GsqgSingular.Horizontal.LatticeInverse
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-!
# The cutoffs on the moving circle and exact separation (pk:separation)

The central real representative is a convolution with respect to dx.
Its two endpoint values coincide by evenness, including the endpoints
of the closed fundamental cell used in the support statements.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff Real
namespace GsqgSingular.LateGraph
open Horizontal.Capped

scoped instance gridPeriodPos (G : Grid) : Fact (0 < G.period) := ⟨G.period_pos⟩

def central (Δ : ℝ) (i : ℕ) (x : ℝ) := window ((i:ℝ)+2) (x/Δ)

theorem central_smooth (Δ : ℝ) (i : ℕ) : ContDiff ℝ ∞ (central Δ i) :=
  (window_smooth _).comp (contDiff_id.div_const Δ)

theorem central_even (Δ : ℝ) (i : ℕ) : Function.Even (central Δ i) := by
  intro x
  rw [central, central, neg_div, window_even _ _]

theorem central_join (G : Grid) (Δ : ℝ) (i : ℕ) :
    central Δ i (-(G.period/2)) = central Δ i (-(G.period/2)+G.period) := by
  rw [show -(G.period/2)+G.period = G.period/2 by ring]
  exact central_even _ _ _

def etaCircle (G : Grid) (Δ : ℝ) (i : ℕ) : C(AddCircle G.period, ℝ) :=
  ⟨AddCircle.liftIco G.period (-(G.period/2)) (central Δ i),
    AddCircle.liftIco_continuous (central_join G Δ i)
      (central_smooth _ _).continuous.continuousOn⟩

def eta (G : Grid) (Δ : ℝ) (i : ℕ) (x : ℝ) := etaCircle G Δ i x

theorem eta_periodic (G : Grid) (Δ : ℝ) (i : ℕ) :
    Function.Periodic (eta G Δ i) G.period := by
  intro x
  rw [eta, eta, AddCircle.coe_add_period]

theorem eta_continuous (G : Grid) (Δ : ℝ) (i : ℕ) : Continuous (eta G Δ i) :=
  (etaCircle G Δ i).continuous.comp (AddCircle.continuous_mk' _)

theorem eta_range (G : Grid) (Δ : ℝ) (i : ℕ) (x : ℝ) : eta G Δ i x ∈ Icc (0:ℝ) 1 :=
  window_range (show 0 ≤ (i:ℝ)+2 by positivity)
    ((AddCircle.equivIco G.period (-(G.period/2)) (x : AddCircle G.period)).val / Δ)

variable {G : Grid} {Δ x : ℝ} {i : ℕ}

theorem eta_eq (Δ : ℝ) (i : ℕ) (hx : |x| ≤ G.period/2) :
    eta G Δ i x = central Δ i x := by
  change AddCircle.liftIco G.period (-(G.period/2)) (central Δ i) x = _
  rw [abs_le] at hx
  rcases lt_or_eq_of_le hx.2 with h|h
  · exact AddCircle.liftIco_coe_apply ⟨hx.1, by linarith⟩
  · rw [← AddCircle.liftIoc_eq_liftIco (central_join G Δ i)]
    have hp := G.period_pos
    exact AddCircle.liftIoc_coe_apply ⟨by linarith, by linarith⟩

theorem eta_even (G : Grid) (Δ : ℝ) (i : ℕ) : Function.Even (eta G Δ i) := by
  intro x
  let y := AddCircle.equivIco G.period (-(G.period/2)) (x : AddCircle G.period)
  have he : ((y : ℝ) : AddCircle G.period) = (x : AddCircle G.period) :=
    AddCircle.coe_equivIco
  have hy : |(y : ℝ)| ≤ G.period/2 := abs_le.mpr
    ⟨y.property.1,by linarith [y.property.2]⟩
  have h := eta_eq Δ i (x := -(y:ℝ)) (G := G) (by rw [abs_neg]; exact hy)
  rw [central_even _ _, ← eta_eq Δ i hy] at h
  unfold eta at h ⊢
  rw [AddCircle.coe_neg, he] at h
  rwa [AddCircle.coe_neg]

theorem eta_convolution (Δ : ℝ) (i : ℕ) (hx : |x| ≤ G.period/2) :
    eta G Δ i x = ∫ t in -((i:ℝ)+2)..((i:ℝ)+2), bump (x/Δ-t) := by
  rw [eta_eq Δ i hx, central, window_convolution]

theorem central_zero (hΔ : 0 < Δ) (hout : ((i:ℝ)+2+1/8)*Δ ≤ |x|) :
    central Δ i x = 0 := by
  apply window_zero (by positivity)
  rwa [abs_div, abs_of_pos hΔ, le_div_iff₀ hΔ]

theorem eta_zero (hΔ : 0 < Δ) (hx : |x| ≤ G.period/2)
    (hout : ((i:ℝ)+2+1/8)*Δ ≤ |x|) : eta G Δ i x = 0 := by
  rw [eta_eq Δ i hx, central_zero hΔ hout]

theorem eta_one (hΔ : 0 < Δ) (hx : |x| ≤ G.period/2)
    (hin : |x| ≤ ((i:ℝ)+2-1/8)*Δ) : eta G Δ i x = 1 := by
  rw [eta_eq Δ i hx]
  apply window_one
  rwa [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]

theorem eta_next_one (hΔ : 0 < Δ) (hx : |x| ≤ G.period/2)
    (hin : |x| ≤ ((i:ℝ)+2+1/4)*Δ) : eta G Δ (i+1) x = 1 := by
  apply eta_one hΔ hx
  refine hin.trans (mul_le_mul_of_nonneg_right ?_ hΔ.le)
  push_cast
  linarith

theorem eta_separation (G : Grid) (hΔ : 0 < Δ) (i : ℕ) :
    tsupport (eta G Δ i) ∩ Ioo (-(G.period/2)) (G.period/2) ⊆
      Icc (-(((i:ℝ)+2+1/8)*Δ)) (((i:ℝ)+2+1/8)*Δ) := by
  rintro y ⟨hy,hy'⟩
  by_contra hz
  have h : ((i:ℝ)+2+1/8)*Δ < |y| := lt_of_not_ge (fun h => hz (abs_le.mp h))
  have hs : IsOpen (Ioo (-(G.period/2)) (G.period/2) ∩
      {z : ℝ | ((i:ℝ)+2+1/8)*Δ < |z|}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const continuous_abs)
  obtain ⟨z,⟨hz',hz''⟩,hn⟩ := (mem_closure_iff.mp hy)
    (Ioo (-(G.period/2)) (G.period/2) ∩ {z : ℝ | ((i:ℝ)+2+1/8)*Δ < |z|})
    hs ⟨hy',h⟩
  exact hn (eta_zero hΔ (abs_lt.mpr hz').le (le_of_lt hz''))

end GsqgSingular.LateGraph
