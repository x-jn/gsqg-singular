/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyUpgrade

@[expose] public section

/-!
# Terminal traces from the localized late graph

The terminal regularity is one order higher than the energy. The
horizontal support of the difference gives exact agreement outside
the prescribed interval. Enlarging the polynomial exponent affects
only the estimate, leaving the profile unchanged.
-/

noncomputable section
open Set Real
open scoped ContDiff
namespace GsqgSingular.EarlyEnergy.Stream.Joining
open StripTimes (q q_ge_one nextScale)

variable {p : Tuning} {V S G l R B : ℝ} {g g₀ : Field} {Wb : Path} {m : ℕ}

def Trace (m : ℕ) (R B G : ℝ) (g g₀ : Field) : Prop :=
  ContDiff ℝ (m+1:ℕ) g ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ G) ∧
  GlobalEnergy.SupBound 1 1 g G ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ Function.Even g ∧
  (∀ x, |x.2| ≤ 86/100 → g x = 1) ∧ (∀ x, 114/100 ≤ |x.2| → g x = 0) ∧
  g 0 = 1 ∧ (∀ x, R < |x.1| → g x = g₀ x) ∧ Localized m R B (g-g₀)

theorem of_localized (hr : ContDiff ℝ (p.m+1:ℕ) g)
    (hv : ∀ x, g x ∈ Icc (0:ℝ) 1) (he : Function.Even g)
    (hh : ∀ x, |x.2| ≤ 86/100 → g x = 1) (hz : ∀ x, 114/100 ≤ |x.2| → g x = 0)
    (h : Localized p.m R B (g-Wb S)) (hR : R ≤ p.R l) (hB : B ≤ p.Y l) :
    Stream.Joining p l S Wb g := by
  refine ⟨hr,hv,he,hh,hz,?_,(h.toCb.enlarge hB).bound⟩
  intro x hx
  by_contra hne
  have hmem : x ∈ Function.support (g-Wb S) := sub_ne_zero.mpr hne
  exact not_le.mpr hx ((mem_rect.mp (h.support (subset_tsupport _ hmem))).1.trans hR)

theorem of_trace
    (h : Trace p.m (p.R l) (q l ^ V * exp (-p.c*nextScale l)) G g (Wb S))
    (hV : V ≤ p.V) : Stream.Joining p l S Wb g := by
  obtain ⟨hr,_,_,hv,he,hh,hz,_,_,hl⟩ := h
  exact of_localized hr hv he hh hz hl le_rfl
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (q_ge_one l) hV)
      (exp_pos _).le)

theorem order_trace (a : Parameters) (D V : ℕ → ℝ) (i : ℕ)
    (h : Trace (order i) (PacketBudget.radius a.α 40 l)
      (q l ^ V i * exp (-a.c*nextScale l)) G g (Wb S)) :
    Stream.Joining ((a.adjust (D i) (V i)).tune i) l S Wb g :=
  of_trace (p := (a.adjust (D i) (V i)).tune i) (V := V i) h (le_max_right _ _)

theorem trace_at {b : Field} (h : Trace p.m (p.R l)
    (q l ^ V * exp (-p.c*nextScale l)) G g b)
    (hV : V ≤ p.V) (hb : b = Wb S) : Stream.Joining p l S Wb g := by
  rw [hb] at h
  exact of_trace h hV

end GsqgSingular.EarlyEnergy.Stream.Joining
