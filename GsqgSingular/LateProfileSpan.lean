/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileRegular
public import GsqgSingular.LateProfilePlane

@[expose] public section

/-!
# Spatial estimates for the nonperiodic packet

The comparison through order m survives extension from the central
period. At a boundary point of the comparison box we use the room
between that box and the end of the central period.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Filter
namespace GsqgSingular.LateProfile.Lattice
open LateGraph (Moving)
open StripTimes (epsilon nextScale)
open GraphLevel (Event)
open GraphLevel.Estimates (Bounded domain rescale)
open Plane (Overlap copy)

variable {D : ℝ}

theorem spatial_copy (hD : 0 ≤ D) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {e R p r t a : ℝ} {I : Set ℝ} {Z b : Event → ℝ}
      {P : Moving} {s : P.Time} {w : Field},
      Overlap e I r p Z b → r < p → t ∈ I →
      (-P.S ≤ s.val → |a| * R < p) →
      Bounded (domain e) m (2^m*epsilon l^3) (rescale b t a) →
      FinalBounds e l D R m P s (rescale Z t a) w →
      FinalBounds e l D R m P s (rescale (copy p Z b) t a) w := by
  filter_upwards [price_small hD m] with l h
  intro e R p r t a I Z b P s w ho hr ht hroom hb hz
  have h₀ := graphPrice_one hD m
  have he : 2^m*epsilon l^3 ≤ epsilon l^2 := by
    refine le_trans ?_ h.2.2.1
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (StripTimes.epsilon_pos _).le _)
    unfold graphPrice
    linarith only [hD]
  have hl : 0 < nextScale l := zero_lt_one.trans_le h.1
  have hs : 0 ≤ PacketBudget.start l := (Real.rpow_pos_of_pos hl _).le
  have hε : epsilon l^2 ≤ 1/32 := calc
    _ ≤ PacketBudget.start l + epsilon l^2 := le_add_of_nonneg_left hs
    _ ≤ _ := le_mul_of_one_le_left (add_nonneg hs (sq_nonneg _)) h₀
    _ ≤ _ := h.2.2.2
  refine ⟨Plane.rescaled_bound ho hr ht hz.1 (hb.enlarge (he.trans hε)),
    fun hI => Plane.rescaled_bound ho hr ht (hz.2.1 hI) (hb.enlarge he),fun hJ => ?_⟩
  obtain ⟨hsize,hcenter⟩ := hz.2.2 hJ
  have hr₀ := (P.r_pos s).le
  have hb' := he.trans ((le_add_of_nonneg_left hr₀).trans
    (le_mul_of_one_le_left (add_nonneg hr₀ (sq_nonneg _)) h₀))
  refine ⟨Plane.rescaled_bound ho hr ht hsize (hb.enlarge hb'),
    AtCenter.congr_on_box (hroom hJ) ?_ hcenter⟩
  intro z _ hx
  exact congrArg (fun v => v - w z) (Plane.center hx Z b t z.2)

end GsqgSingular.LateProfile.Lattice
