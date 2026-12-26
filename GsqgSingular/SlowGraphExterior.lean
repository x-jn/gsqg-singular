/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphShear
public import GsqgSingular.SlowGraphInput
public import GsqgSingular.PreparedOldContinuity
public import GsqgSingular.PreparedOldMass
public import GsqgSingular.PreparedOldGrid

@[expose] public section

/-!
# Entering the prescribed exterior field into the slow graph space

The input is a continuous path of genuine exterior potentials, with the
spatial cutoffs used to prepare the field. All positive-order mixed
derivatives have a common majorant. Consequently no combinatorial loss
in the degree of the prescribed polynomial is needed.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
open scoped ContDiff ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet
open PreparedOld (mixedHat gradientUnit commonWeight evalJets sharpHat)
open Causal.Exterior (Class)
open PreparedOld (potential)

variable {T ε : ℝ} {C : Clock T} {G : Grid}

structure Exterior (C : Clock T) (G : Grid) where
  α : ℝ
  D : ℝ
  B : ℝ
  d : ℝ
  R : ℝ
  Ξ : ℝ
  N : ℕ
  input : C(Time T, Class α D B d R)
  large : 2 ≤ R
  positive : 0 < d
  box : d ≤ R
  width : 0 < D
  constant : 1 ≤ B
  degree : 3 ≤ N
  cutoff : PreparedOld.Scales (PreparedOld.constant B) d Ξ N
  packed : ∀ t, C.scale t / G.N ≤ Ξ

namespace Exterior
variable (L : Exterior C G)

def spacing (C : Clock T) (G : Grid) (t : Time T) := C.scale t / (G.N : ℝ)

theorem spacing_pos (C : Clock T) (G : Grid) (t : Time T) : 0 < spacing C G t :=
  div_pos (C.pos t) (by exact_mod_cast G.positive)

def jets (t : Time T) := evalJets (potential (L.input t))

def stream (t : Time T) : Field :=
  PreparedOld.plane L.N L.Ξ (spacing C G t) (potential (L.input t))

theorem stream_even (t : Time T) : Function.Even (L.stream t) :=
  PreparedOld.plane_even (PreparedOld.potential_even (L.input t)
    (by linarith [L.large])) _ _ _

theorem stream_smooth (t : Time T) : ContDiff ℝ ∞ (L.stream t) :=
  PreparedOld.plane_smooth L.cutoff.pos (spacing_pos C G t) _ _

theorem data (t : Time T) :
    PreparedOld.Data (PreparedOld.constant L.B) (L.R * L.D^(-(L.α-1)/2))
      L.d L.R L.N (L.jets t) :=
  PreparedOld.class_data _ L.large L.positive L.box L.width L.constant L.degree

def unit := gradientUnit (PreparedOld.constant L.B) (L.R * L.D^(-(L.α-1)/2))
  L.d L.R L.N

theorem unit_nonneg : 0 ≤ L.unit := (L.data C.start).unit_nonneg

def bound (n : ℤ) := L.unit * commonWeight (G.N : ℝ) L.Ξ C.scale n

theorem bound_nonneg (n : ℤ) : 0 ≤ L.bound n := by
  let : Nonempty (Time T) := ⟨C.start⟩
  exact mul_nonneg L.unit_nonneg (PreparedOld.weight_le n (fun t => (spacing_pos C G t).le))

theorem summable : Summable L.bound := by
  let : Nonempty (Time T) := ⟨C.start⟩
  let t : Time T := ⟨T, right_mem_Icc.mpr C.time.le⟩
  have hlo (s : Time T) : C.floorScale t ≤ C.scale s :=
    (C.floor_antitone (show s ≤ t from s.property.2)).trans (C.floor_le s)
  exact (PreparedOld.commonWeight_sum (by exact_mod_cast G.positive : (0:ℝ) < G.N)
    L.cutoff.pos (C.floor_pos t) hlo L.packed).1.mul_left L.unit


theorem estimate (t : Time T) (n i j : ℕ) (p : ℤ) (h : 0 < i+j+n)
    {y : ℝ} (hy : |y| ≤ 2) :
    ‖mixedHat L.N L.Ξ (spacing C G t) (L.jets t) p i (j+n) y‖ ≤ L.bound p := by
  let : Nonempty (Time T) := ⟨C.start⟩
  have hz : ‖(y : ℂ)‖ ≤ 2 := by simpa [Real.norm_eq_abs] using hy
  exact ((L.data t).mixedHat_le L.cutoff (spacing_pos C G t).le p
    (by omega : 0 < i+(j+n)) hz).trans
    (mul_le_mul_of_nonneg_left (PreparedOld.bandHeight_le t p L.packed L.cutoff.pos.le)
      L.unit_nonneg)

def signal (p : ℤ) (i : ℕ) : Vertical (Time T) where
  read j t y := mixedHat L.N L.Ξ (spacing C G t) (L.jets t) p i j y
  continuous j := PreparedOld.mixedHat_continuous L.large L.positive L.box L.width
    L.constant (L.input.continuous.comp continuous_fst)
    ((C.scale.continuous.comp continuous_fst).div_const (G.N : ℝ))
    (Complex.continuous_ofReal.comp continuous_snd) L.N L.Ξ p i j
  differentiates j t y := by
    have hs := PreparedOld.sharpHat_entire L.N L.Ξ (spacing C G t) (L.jets t) p
    have hd := (hs.differentiable_iteratedDeriv j (by simp) (y:ℂ)).hasDerivAt
    simp only [mixedHat, iteratedDeriv_succ]
    exact hd.comp_ofReal.const_mul _

theorem signal_out (t : Time T) (p : ℤ) (i j : ℕ) (y : ℝ)
    (h : 2*L.Ξ < C.scale t * |G.freq p|) :
    (L.signal p i).read j t y = 0 := by
  have ha : 2*L.Ξ ≤ |spacing C G t * p| := by
    change 2*L.Ξ ≤ |PreparedOld.mesh G (C.scale t) * p|
    rw [PreparedOld.mesh_freq,abs_mul,abs_of_pos (C.pos t)]
    exact h.le
  exact PreparedOld.mixedHat_zero L.cutoff.pos ha _ _ _


variable (m : ℕ) (he : ε ≤ 1/10)

/-- The j-th Taylor coefficient of the i-th horizontal derivative. -/
def entry {i j : ℕ} (h : 0 < i+j) : Clock.Input C G (domain ε) m (2*L.Ξ) where
  signal p := ((L.signal p i).normalized j).path (domain ε) m
  bound p := (m+1:ℝ) * L.bound p
  nonneg p := mul_nonneg (by positivity) (L.bound_nonneg p)
  sum := L.summable.mul_left _
  frequency := mul_nonneg zero_le_two L.cutoff.pos.le
  control p t := by
    refine Vertical.path_bound _ _ _ (L.bound_nonneg p) fun k _ y hy => ?_
    exact ((L.signal p i).normalized_bound j k t y).trans
      (L.estimate t j i k p (by omega) (domain_abs he hy))
  support p t ht := by
    refine Vertical.path_zero _ _ _ fun k _ y _ => ?_
    change (L.signal p i).read (k+j) t y / (Nat.factorial j : ℂ) = 0
    rw [L.signal_out t p _ _ _ ht, zero_div]

def size : ℝ := C.supportCost m (2*L.Ξ) * ((m+1:ℝ) * ∑' p, L.bound p)

theorem size_nonneg : 0 ≤ L.size m :=
  mul_nonneg (C.supportCost_nonneg m (mul_nonneg zero_le_two L.cutoff.pos.le))
    (mul_nonneg (by positivity) (tsum_nonneg L.bound_nonneg))

theorem entry_bound {i j : ℕ} (h : 0 < i+j) :
    ‖(L.entry m he h).path‖ ≤ L.size m := by
  refine (L.entry m he h).path_bound.trans_eq ?_
  change C.supportCost m (2*L.Ξ) * (∑' p, (m+1:ℝ)*L.bound p) = _
  rw [tsum_mul_left,size]

theorem entry_coeff {i j : ℕ} (h : 0 < i+j) (p : ℤ) (t : Time T)
    (k : Fin (m+1)) (y : domain ε) :
    coord (domain ε) m k (coeff (L.entry m he h).path p t) y =
      mixedHat L.N L.Ξ (spacing C G t) (L.jets t) p i (k.val+j) y /
        (Nat.factorial j : ℂ) := by
  rw [Clock.Input.coefficient]
  rfl

theorem zero_force : coeff (L.entry m he (i := 1) (j := 0) (by decide)).path 0 = 0 := by
  refine ContinuousMap.ext fun t => VerticalJet.ext _ _ fun k => ContinuousMap.ext fun y => ?_
  rw [L.entry_coeff]
  simp [mixedHat]

end Exterior
end GsqgSingular.SlowGraph.Clock
