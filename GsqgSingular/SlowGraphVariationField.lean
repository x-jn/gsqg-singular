/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphVariationMoment
public import GsqgSingular.SlowGraphResult

@[expose] public section

/-!
# Input paths of the moving frame and the prepared field

Continuity of the mixed Taylor coefficients includes the changes of
horizontal spacing. In particular a mode can cross the prescribed
cutoff as the input parameter changes.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Parameter
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet PacketBudget StripTimes

variable {Z : Type*} [TopologicalSpace Z] {T α ε l A B H lo hi R : ℝ}
    {m a : ℕ} {P : Profile α ε m} {C : Z → Clock T} {G : Grid}

theorem path_continuous {v : Z → C(Time T, Jet (domain ε) m)}
    (h : ∀ i, Continuous (fun p : (Z × Time T) × domain ε =>
      coord (domain ε) m i (v p.1.1 p.1.2) p.2)) : Continuous v := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc (i : Fin (m+1)) :
      Continuous fun p : Z × Time T => coord (domain ε) m i (v p.1 p.2) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (h i)
  have hv : Continuous fun p : Z × Time T => (v p.1 p.2).val :=
    (PiLp.continuous_toLp 1 _).comp (continuous_pi hc)
  exact hv.subtype_mk (fun p => (v p.1 p.2).property)

theorem varies_shear (C : Z → Clock T) (G : Grid) (ε : ℝ) (m : ℕ)
    {β : Z → Scalar T} (hβ : Continuous β) (i : ℕ) :
    Varies (fun z => (C z).shear G ε m (β z) i) := by
  intro j
  simp only [Clock.shear,coeff_place]
  by_cases hj : j = 0
  · simp only [hj,↓reduceIte]
    apply path_continuous
    intro k
    have hs := varies_complexify hβ
    change Continuous fun p : (Z × Time T) × domain ε =>
      Clock.complexify (β p.1.1) p.1.2 * Clock.shearValue i k.val p.2
    exact ((hs.comp continuous_fst.fst).eval continuous_fst.snd).mul
      (((Clock.shearLabel (T := T) i).continuous k.val).comp
        (continuous_fst.snd.prodMk (continuous_subtypeVal.comp continuous_snd)))
  · simp only [hj,↓reduceIte]
    exact continuous_const

structure Inputs (S : Z → Strip T H l) (X : Z → C(Time T, PreparedOld.Input α B l))
    (lo hi : ℝ) : Prop where
  time : 0 < T
  terminal : Continuous fun z => (S z).f
  height : Continuous fun z => (S z).P
  matrix : Continuous fun p : Z × Time T => (S p.1).M p.2
  exterior : Continuous X
  lower : ∀ z, lo ≤ (S z).f
  upper : ∀ z, (S z).f ≤ hi

namespace Inputs

variable {S : Z → Strip T H l} {X : Z → C(Time T, PreparedOld.Input α B l)}
    (d : Inputs S X lo hi)
include d

theorem frame : FrameExistence.ContinuousFrame
    (m := fun z => (S z).M) (fun z => (S z).F) :=
  FrameExistence.frame_continuous d.time.le d.matrix (fun z => (S z).F)

theorem stretch : Continuous fun z => (S z).F.g T :=
  d.frame.g.comp (continuous_id.prodMk (continuous_const
    (y := (⟨T,right_mem_Icc.mpr d.time.le⟩ : Time T))))

theorem frequency : Continuous fun z => (S z).frequency := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hg := d.frame.g
  exact ((d.terminal.mul (d.stretch.pow 2)).comp continuous_fst).div (hg.pow 2)
    (fun p => pow_ne_zero 2 ((S p.1).F.positive _ p.2.property).ne')

theorem shear : Continuous fun z => (S z).shearPath :=
  ContinuousMap.continuous_of_continuous_uncurry _ d.frame.shear

theorem speed : Continuous fun z => (S z).speedPath α := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hg := d.frame.g.div (d.stretch.comp continuous_fst) (fun p => (S p.1).final_pos.ne')
  have hp (p : Z × Time T) :
      0 < (S p.1).F.g p.2 / (S p.1).F.g T :=
    div_pos ((S p.1).F.positive _ p.2.property) (S p.1).final_pos
  exact ((continuous_const.mul d.height).comp continuous_fst).mul
    (hg.rpow_const (p := α) (fun p => Or.inl (hp p).ne'))

variable (h : Prepared P A H B lo hi R a l)

def exteriorPath (z : Z) :=
  h.fieldPath (S z) (d.upper z) (X z)

theorem entry {i j : ℕ} (hy : 0 < i+j) :
    Varies (fun z => ((d.exteriorPath h z).entry m P.small hy).path) := by
  intro n
  apply path_continuous
  intro k
  simp only [Clock.Exterior.entry_coeff]
  let Y := (Z × Time T) × domain ε
  have h₁ : Continuous (fun p : Y => X p.1.1 p.1.2) :=
    (d.exterior.comp continuous_fst.fst).eval continuous_fst.snd
  have h₂ : Continuous (fun p : Y => (S p.1.1).frequency p.1.2 / (cells H l : ℝ)) :=
    ((d.frequency.comp continuous_fst.fst).eval continuous_fst.snd).div_const _
  have h₃ : Continuous (fun p : Y => (↑p.2.val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd)
  exact (PreparedOld.mixedHat_continuous h.largeR (radius_pos _ _ _) (box_large P.lower _)
    (width_pos _ _) h.constant h₁ h₂ h₃ (PreparedOld.degree A l)
    (PreparedOld.cutoff α A B l) n i (k.val+j)).div_const _

theorem force :
    Varies (fun z => ((d.exteriorPath h z).rows m P.small (S z).shearPath).force) :=
  d.entry h (i := 1) (j := 0) (by decide)

theorem row (i : ℕ) :
    Varies (fun z => ((d.exteriorPath h z).rows m P.small (S z).shearPath).row i) :=
  (d.entry h (i := 0) (j := i+1) (by omega)).sub
    (varies_shear (fun z => (S z).clock α A h.large) (PreparedOld.grid H l) ε m d.shear i)

theorem rows_bound (z : Z) (i : ℕ) :
    ‖((d.exteriorPath h z).rows m P.small (S z).shearPath).row i‖ ≤
      1 + (m+1:ℝ)*(q l^3*2) := by
  have hv := ((d.exteriorPath h z).entry_bound m P.small
    (i := 0) (j := i+1) (by omega)).trans (h.size_le_one (S z) (d.lower z) (d.upper z) (X z))
  have hs := ((S z).clock α A h.large).shear_bound (PreparedOld.grid H l) P.small m
    (S z).shearPath i
  refine (norm_sub_le _ _).trans (add_le_add hv (hs.trans ?_))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((S z).shearPath_bound h.shear) zero_le_two) (by positivity)

theorem reserve (hR : 1 ≤ R) (hm : m ≤ a) (z : Z) :
    ((S z).clock α A h.large).Reserve 1 m := by
  intro t
  refine le_trans ?_ (h.toReady.reserve (S z) (d.lower z) t)
  exact add_le_add hR (mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
    ((S z).frequency_pos t).le)

theorem system (hR : 1 ≤ R) (hm : m ≤ a) :
    System (P.kernel (radius α 20 l)) (fun z => Clock.complexify ((S z).speedPath α))
      (fun z => (d.exteriorPath h z).rows m P.small (S z).shearPath)
      (fun z => (d.exteriorPath h z).rowCost m (S z).shearPath)
      (sizeScale l) (1 + (m+1:ℝ)*(q l^3*2)) (PreparedOld.degree A l+2) := by
  have hq := q_pos l
  exact ⟨fun z => h.budget (S z) (d.lower z) (d.upper z) (X z),
    d.reserve h hR hm,(size_pos l).le,h.toReady.exterior,fun _ => rfl,by positivity,
    d.rows_bound h,d.frequency,varies_complexify d.speed,d.force h,d.row h⟩

end Inputs
end GsqgSingular.SlowGraph.Parameter
