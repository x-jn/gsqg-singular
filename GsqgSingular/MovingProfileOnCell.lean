/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLatePeriodic
public import GsqgSingular.LateProfileForcing
public import GsqgSingular.LateGraphCost
public import GsqgSingular.Horizontal.LatticeReal

@[expose] public section

/-! # Agreement of the lattice and the single physical exterior potential -/

noncomputable section
open Set
open scoped ENNReal Real
namespace GsqgSingular.MovingProfile

open Horizontal Horizontal.Capped
open LateGraph (grid)
open LateProfile.Forcing (stream)
open StripTimes (q)
open PacketBudget (radius)
open YoungStrip.Late (Fits repeated)

variable {α A H l k x : ℝ} {θ : Field}

theorem physical_cell (hf : Fits α A H l) (hk : 0 < k) (hK : k ≤ q l ^ A)
    (hd : 8 ≤ radius α 20 l) (hθ : PreparedYoung.confined (q l ^ 2) θ)
    (Ψb : Field) (hx : |x| ≤ (grid H l).period/2) (y : ℝ) :
    (Ψb + repeated (grid H l) k (PreparedYoung.potential α (radius α 20 l) θ))
      (x/k,y) = stream α (radius α 20 l) Ψb θ (x/k,y) := by
  have he : (grid H l).period/2 = π * (grid H l).N := by unfold Grid.period; ring
  exact hf.stream hk hK (by linarith only [hd]) hθ Ψb (hx.trans_eq he) y

theorem represented_field {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {m : ℕ} {e : ℝ}
    {v : Capped.Space G K W (VerticalJet.domain e) m} {t : T} {g : Field}
    (hv : Capped.Hermitian v) (hg : Capped.Represents v t g)
    (z : Point) (hz : z.2 ∈ VerticalJet.domain e) :
    g z = Capped.field v t z :=
  Complex.ofReal_injective ((hg z hz).symm.trans (hv.represents t z hz))

end GsqgSingular.MovingProfile
end
