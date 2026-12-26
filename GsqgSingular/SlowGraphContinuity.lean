/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphVariationField

@[expose] public section

/-!
# Continuous selection of the physical slow graph

The two one-sided comparisons use the weights of the moving input and
of the fixed input respectively. The single lower threshold is independent
of the particular family of admissible inputs.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1150000
open Set Filter Real
open scoped ENNReal ContDiff Topology
namespace GsqgSingular.SlowGraph
open Causal Horizontal.Capped Horizontal.VerticalJet StripTimes

variable {Z : Type*} [TopologicalSpace Z] {T α ε l A B H lo hi R ρ b : ℝ}
    {m n a : ℕ} {P : Profile α ε m}

namespace Parameter.Inputs
variable {S : Z → Strip T H l} {X : Z → C(Time T, PreparedOld.Input α B l)}
    (d : Inputs S X lo hi) (h : Prepared P A H B lo hi R a l)
include d

def response (z : Z) :=
  h.solution (S z) (d.lower z) (d.upper z) (X z)

theorem small (z : Z) : ‖d.response h z‖ ≤ sizeScale l :=
  (h.budget (S z) (d.lower z) (d.upper z) (X z)).solves.small

include h in
theorem compare :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ z z' t, (S z).frequency t ≤ L * (S z').frequency t := by
  have hl := zero_lt_one.trans_le h.large
  have hlo := h.frequency
  have hd : 0 < lo/l^2 := by positivity
  let K := exp ((2*H+1)*l) / (lo/l^2)
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro z z' t
  refine ((S z).frequency_upper (d.upper z) h.upper t).trans ?_
  calc
    _ = K * (lo/l^2) := (div_mul_cancel₀ _ hd.ne').symm
    _ ≤ max 1 K * (S z').frequency t :=
      mul_le_mul (le_max_right _ _) ((S z').frequency_lower h.large (d.lower z') t)
        hd.le (zero_le_one.trans (le_max_left _ _))

variable [FirstCountableTopology Z]

theorem coefficients (hR : 1 ≤ R) (hm : m ≤ a) : Varies (d.response h) :=
  (d.system h hR hm).solution

def distance (ρ b : ℝ) :=
  gap (fun z => (S z).clock α A h.large) (d.response h) ρ b

theorem uniform (hR : 1 ≤ R) (hρ : ρ+1 ≤ R) (hm : m ≤ a) (hb : b ≤ a) :
    Continuous (d.distance h ρ b) ∧
    (∀ z, Summable fun j => gapAt (fun z => (S z).clock α A h.large)
      (d.response h) ρ b j z) ∧
    ∀ z, Tendsto (fun z' => d.distance h ρ b (z',z)) (𝓝 z) (𝓝 0) ∧
      Tendsto (fun z' => d.distance h ρ b (z,z')) (𝓝 z) (𝓝 0) := by
  obtain ⟨L,hL,hc⟩ := d.compare h
  let C := fun z => (S z).clock α A h.large
  have hres (z : Z) : (C z).Reserve (ρ+1) a :=
    fun t => (add_le_add_left hρ _).trans (h.toReady.reserve (S z) (d.lower z) t)
  have hw : Continuous fun z => (C z).scale := d.frequency
  have hv := d.coefficients h hR hm
  exact ⟨gap_continuous hw hv hres (d.small h) hb hL hc,
    gap_summable hres (d.small h) hb hL hc,gap_limit hw hv hres (d.small h) hb hL hc⟩

end Parameter.Inputs

theorem continuous_selection (P : Profile α ε m) (hn : n+1 ≤ m)
    (hA : 0 < A) (hH : 0 ≤ H) (hB : 1 ≤ B) (hlo : 0 < lo) (hi ρ b : ℝ) :
    ∀ᶠ l in atTop, ∃ h : Prepared P A H B lo hi (max 1 (ρ+1)) (max m ⌈b⌉₊) l,
      ∀ {T : ℝ} {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
        {S : Z → Strip T H l} {X : Z → C(Time T, PreparedOld.Input α B l)}
        (d : Parameter.Inputs S X lo hi),
        (∀ z, (S z).conclusion P A ρ b (X z) (d.response h z) ∧
          (S z).close P A n (d.response h z) ∧
          ∀ v : (S z).Space α ε A h.large m,
            (S z).selected P A (X z) v → v = d.response h z) ∧
        Continuous (d.distance h ρ b) ∧
        (∀ z, Summable fun j => Parameter.gapAt (fun z => (S z).clock α A h.large)
          (d.response h) ρ b j z) ∧
        ∀ z, Tendsto (fun z' => d.distance h ρ b (z',z)) (𝓝 z) (𝓝 0) ∧
          Tendsto (fun z' => d.distance h ρ b (z,z')) (𝓝 z) (𝓝 0) := by

  let a := max m ⌈b⌉₊
  have hm : m ≤ a := le_max_left _ _
  have hb : b ≤ a := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  filter_upwards [prepared P hA hH hB hlo hi (max 1 (ρ+1)) a,
    slow P hn hA hH hB hlo hi ρ b] with l h hs
  refine ⟨h,?_⟩
  intro T Z _ _ S X d
  have hu := d.uniform h (le_max_left _ _) (le_max_right _ _) hm hb
  refine ⟨?_,hu⟩
  intro z
  obtain ⟨_,hz⟩ := hs
  obtain ⟨u,hc,hb',huniq⟩ := hz (S z) (d.lower z) (d.upper z) (X z)
  have heq : d.response h z = u := huniq _ (h.selected (S z) (d.lower z) (d.upper z) (X z))
  rw [heq]
  exact ⟨hc,hb',huniq⟩

end GsqgSingular.SlowGraph
