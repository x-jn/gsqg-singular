/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldPhysical

@[expose] public section

/-!
# Dependence of the prepared gradient on the input and clock

At fixed scale the lower speed bound gives one finite set of indices
for all trials and times. The underlying window is continuous at its
moving endpoints. A maximum over time and the *closed complex disc*
can therefore be taken separately before each summation.
-/

noncomputable section
set_option maxHeartbeats 800000
open Real Filter Set
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open Horizontal StripTimes PacketBudget

variable {α C₀ C H lo l : ℝ}

def row (C H lam : ℝ) (P : Input α C₀ l) (n : ℤ) (i j : ℕ) :=
  mixedHat (degree C l) (cutoff α C C₀ l) (spacing H l lam) (data P) n i j

theorem row_apply (C H lam : ℝ) (P : Input α C₀ l) (n : ℤ) (i j : ℕ) (z : ℂ) :
    row C H lam P n i j z =
      (((lam*(grid H l).freq n:ℝ):ℂ)*Complex.I)^i *
        iteratedDeriv j (coeff C H lam P n) z := by
  change (((mesh (grid H l) lam * n:ℝ):ℂ)*Complex.I)^i *
    iteratedDeriv j (coeff C H lam P n) z = _
  rw [mesh_freq]

variable {X Y : Type*}

def gap (C H : ℝ) (P : X → Y → Input α C₀ l) (L : X → Y → ℝ)
    (n : ℤ) (i j : ℕ) (x v : X) (p : Y × Disc) : ℝ :=
  ‖row C H (L v p.1) (P v p.1) n (i+1) j p.2 -
   row C H (L x p.1) (P x p.1) n (i+1) j p.2‖ +
  ‖row C H (L v p.1) (P v p.1) n i (j+1) p.2 -
   row C H (L x p.1) (P x p.1) n i (j+1) p.2‖

def distance (C H : ℝ) (P : X → Y → Input α C₀ l) (L : X → Y → ℝ)
    (i j : ℕ) (x v : X) (n : ℤ) := ⨆ p, gap C H P L n i j x v p

theorem gap_zero (C H : ℝ) (P : X → Y → Input α C₀ l) (L : X → Y → ℝ)
    (n : ℤ) (x v : X) (t : Y) (z : Disc) :
    gap C H P L n 0 0 x v (t,z) =
      ‖(((L v t)*(grid H l).freq n:ℝ):ℂ)*coeff C H (L v t) (P v t) n z -
       (((L x t)*(grid H l).freq n:ℝ):ℂ)*coeff C H (L x t) (P x t) n z‖ +
      ‖deriv (coeff C H (L v t) (P v t) n) z -
       deriv (coeff C H (L x t) (P x t) n) z‖ := by
  simp only [gap,row_apply,zero_add,pow_one,pow_zero,one_mul,
    iteratedDeriv_zero,iteratedDeriv_one]
  rw [mul_right_comm _ Complex.I, mul_right_comm _ Complex.I,
    ← sub_mul, norm_mul, Complex.norm_I, mul_one]

theorem compact_disc : CompactSpace Disc := by
  have h : IsCompact {z : ℂ | ‖z‖ ≤ 2} := by
    simpa only [Metric.closedBall,dist_zero_right] using (isCompact_closedBall (0:ℂ) 2)
  exact isCompact_iff_compactSpace.mp h

variable [TopologicalSpace X] [TopologicalSpace Y]
    {P : X → Y → Input α C₀ l} {L : X → Y → ℝ}

theorem gap_continuous (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hP : Continuous (Function.uncurry P)) (hL : Continuous (Function.uncurry L))
    (C H : ℝ) (n : ℤ) (i j : ℕ) (x : X) :
    Continuous (Function.uncurry (gap C H P L n i j x)) := by
  have hy : Continuous (fun b : X × Y × Disc => b.2.1) := continuous_snd.fst
  have hz : Continuous (fun b : X × Y × Disc => (b.2.2 : ℂ)) :=
    continuous_subtypeVal.comp continuous_snd.snd
  have hc {f : X × Y × Disc → X} (hf : Continuous f) (a b : ℕ) :
      Continuous (fun u : X × Y × Disc =>
        row C H (L (f u) u.2.1) (P (f u) u.2.1) n a b u.2.2) :=
    mixedHat_continuous hR (radius_pos _ _ _) (box_large ha _) (width_pos _ _) hC₀
      (hP.comp (hf.prodMk hy)) ((hL.comp (hf.prodMk hy)).div_const _) hz _ _ _ _ _
  exact ((hc continuous_fst (i+1) j).sub (hc (f := fun _ => x) continuous_const (i+1) j)).norm.add
    ((hc continuous_fst i (j+1)).sub (hc (f := fun _ => x) continuous_const i (j+1))).norm

variable [CompactSpace Y]

theorem gap_le (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hP : Continuous (Function.uncurry P)) (hL : Continuous (Function.uncurry L))
    (C H : ℝ) (n : ℤ) (i j : ℕ) (x v : X) (p : Y × Disc) :
    gap C H P L n i j x v p ≤ distance C H P L i j x v n := by
  let _ : CompactSpace Disc := compact_disc
  have hc : Continuous (gap C H P L n i j x v) :=
    (gap_continuous ha hC₀ hR hP hL C H n i j x).comp (.prodMk_right v)
  exact le_ciSup (f := gap C H P L n i j x v) (isCompact_range hc).bddAbove p

theorem distance_continuous (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hP : Continuous (Function.uncurry P)) (hL : Continuous (Function.uncurry L))
    (C H : ℝ) (n : ℤ) (i j : ℕ) (x : X) :
    Continuous fun v => distance C H P L i j x v n := by
  let _ : CompactSpace Disc := compact_disc
  have hc := isCompact_univ.continuous_sSup (f := gap C H P L n i j x)
    (gap_continuous ha hC₀ hR hP hL C H n i j x)
  simpa only [image_univ,distance,iSup] using hc

variable [Nonempty Y]

omit [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] in
theorem distance_support (H : ℝ) (hΞ : 0 < cutoff α C C₀ l)
    (hlo : 0 < lo) (hmin : ∀ x y, lo ≤ L x y) (P : X → Y → Input α C₀ l)
    (i j : ℕ) (x v : X) (n : ℤ)
    (hn : n ∉ modes (cutoff α C C₀ l) (spacing H l lo)) :
    distance C H P L i j x v n = 0 := by
  have hz (u : X) (y : Y) (a b : ℕ) (z : ℂ) :
      row C H (L u y) (P u y) n a b z = 0 := by
    refine mixedHat_zero hΞ ?_ _ _ _
    exact (not_le.mp fun h => hn (mem_modes (div_pos hlo (cells_pos H l))
      (div_le_div_of_nonneg_right (hmin u y) (cells_pos _ _).le) h)).le
  simp [distance,gap,hz]

theorem weighted_stable (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hP : Continuous (Function.uncurry P)) (hL : Continuous (Function.uncurry L))
    (H : ℝ) (hΞ : 0 < cutoff α C C₀ l)
    (hlo : 0 < lo) (hmin : ∀ x y, lo ≤ L x y)
    (w : ℤ → ℝ) (i j : ℕ) (x : X) :
    (∀ v, Summable fun n => w n * distance C H P L i j x v n) ∧
    Tendsto (fun v => ∑' n, w n * distance C H P L i j x v n) (𝓝 x) (𝓝 0) := by
  let s := modes (cutoff α C C₀ l) (spacing H l lo)
  have hz (v : X) (n : ℤ) (hn : n ∉ s) :
      w n * distance C H P L i j x v n = 0 := by
    rw [distance_support H hΞ hlo hmin P i j x v n hn,mul_zero]
  refine ⟨fun v => summable_of_ne_finset_zero (hz v),?_⟩
  have hc : Continuous fun v => ∑ n ∈ s, w n * distance C H P L i j x v n :=
    continuous_finsetSum _ fun n _ => continuous_const.mul
      (distance_continuous ha hC₀ hR hP hL C H n i j x)
  have he (v : X) : (∑' n, w n * distance C H P L i j x v n) =
      ∑ n ∈ s, w n * distance C H P L i j x v n := tsum_eq_sum (hz v)
  simp_rw [he]
  simpa only [distance,gap,sub_self,norm_zero,add_zero,ciSup_const,mul_zero,
    Finset.sum_const_zero] using hc.tendsto x

theorem clock_continuity {T : ℝ} {U : X → Icc 0 T → Input α C₀ l}
    {τ : X → Y → Icc 0 T} (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hU : Continuous (Function.uncurry U)) (ht : Continuous (Function.uncurry τ))
    (hL : Continuous (Function.uncurry L))
    (H : ℝ) (hΞ : 0 < cutoff α C C₀ l)
    (hlo : 0 < lo) (hmin : ∀ x y, lo ≤ L x y) (x : X) :
    Tendsto (fun v => ∑' n, distance C H (fun u y => U u (τ u y)) L 0 0 x v n)
      (𝓝 x) (𝓝 0) := by
  have hp : Continuous (Function.uncurry fun u y => U u (τ u y)) :=
    hU.comp (continuous_fst.prodMk ht)
  simpa only [one_mul] using
    (weighted_stable ha hC₀ hR hp hL H hΞ hlo hmin (fun _ => 1) 0 0 x).2

end GsqgSingular.PreparedOld
