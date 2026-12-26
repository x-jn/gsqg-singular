/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClassicalCasimir
public import GsqgSingular.SmoothTraceCompact
public import GsqgSingular.ObservedSpec

@[expose] public section

/-! # The conserved Hamiltonian on the terminal face

Pass finite sums to the limit for the symbol and for its complement.
Parseval and the classical transport identity exclude escape of mass.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular

variable {α T E M : ℝ} {f z : Field} {θ : Path} {u : Velocity}

namespace ClosedTrace

private theorem lower {X ι : Type*} {L : Filter X} [NeBot L] {a : X → ι → ℝ}
    {d : ι → ℝ} {b B : ℝ}
    (hp : ∀ᶠ x in L, ∀ i, 0 ≤ a x i)
    (ha : ∀ᶠ x in L, HasSum (a x) b) (hd : HasSum d B)
    (hl : ∀ i, Tendsto (fun x => a x i) L (𝓝 (d i))) : B ≤ b := by
  rw [← hd.tsum_eq]
  apply hd.summable.tsum_le_of_sum_le
  intro s
  refine le_of_tendsto (tendsto_finsetSum s (fun i _ => hl i)) ?_
  filter_upwards [hp,ha] with x hx hh
  exact (hh.summable.sum_le_tsum s (fun i _ => hx i)).trans_eq hh.tsum_eq

theorem preserve_sum {X ι : Type*} {L : Filter X} [NeBot L] {a : X → ι → ℝ}
    {d w : ι → ℝ} {Q B : ℝ}
    (hp : ∀ x i, 0 ≤ a x i) (hw : ∀ i, w i ∈ Icc (0:ℝ) 1)
    (ha : ∀ᶠ x in L, HasSum (a x) B ∧ HasSum (fun i => w i * a x i) Q)
    (hd : HasSum d B) (hl : ∀ i, Tendsto (fun x => a x i) L (𝓝 (d i))) :
    HasSum (fun i => w i * d i) Q := by
  have hn (i : ι) : 0 ≤ d i := ge_of_tendsto (hl i) (Eventually.of_forall (fun x => hp x i))
  have h₀ (i : ι) : 0 ≤ w i * d i := mul_nonneg (hw i).1 (hn i)
  have h₁ (i : ι) : w i * d i ≤ d i := mul_le_of_le_one_left (hn i) (hw i).2
  have hh := (Summable.of_nonneg_of_le h₀ h₁ hd.summable).hasSum
  have hu := lower (a := fun x i => w i * a x i)
    (Eventually.of_forall (fun x i => mul_nonneg (hw i).1 (hp x i)))
    (ha.mono (fun _ h => h.2)) hh (fun i => (hl i).const_mul _)
  have hb := lower (a := fun x i => a x i - w i * a x i)
    (Eventually.of_forall (fun x i =>
      sub_nonneg.mpr (mul_le_of_le_one_left (hp x i) (hw i).2)))
    (ha.mono (fun _ h => h.1.sub h.2)) (hd.sub hh)
    (fun i => (hl i).sub ((hl i).const_mul _))
  exact (le_antisymm hu (by linarith only [hb])) ▸ hh

theorem terminal_energy (hu : α ≤ 2) (h : PointHistory α T f θ u z E M)
    (hcl : ClassicalSolution α f T (fun t => if t < T then θ t else z) u) :
    HasSum (fun k => 1/2 * (symbol α k * ‖fourier z k‖ ^ 2)) E := by
  obtain ⟨o,_,_,_,_,ht,_,_,_,_,_,_,_,_,_,_,dyn⟩ := h
  have hev (s : ℝ) (hs : s ∈ Ico 0 T) : Continuous (θ s) := by
    have hc := (hcl.slice (Ico_subset_Icc_self hs)).1.continuous
    simpa only [ite_eq_left hs.2] using hc
  obtain ⟨_,_,_,hz,_,_,_,_,_,hlim,_⟩ := o
  have hmode := SmoothTrace.fourier_uniform hlim hz.continuous
    ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T from Ico_mem_nhdsLT ht).mono hev)
  have hsq := hcl.casimir (right_mem_Icc.mpr ht.le)
    (show ContDiff ℝ 1 (fun y : ℝ => y ^ 2) from contDiff_id.pow 2)
  simp only [lt_self_iff_false,ite_false] at hsq
  have hparse : HasSum (fun k => ‖fourier z k‖^2) (mean (fun x => f x ^ 2)) := by
    unfold mean
    rw [← hsq]
    exact Parseval.parseval hz.continuous
  have hw (k : Mode) : 1/2 * symbol α k ∈ Icc (0:ℝ) 1 := by
    have hpos : 0 ≤ symbol α k := by unfold symbol; split <;> positivity
    exact ⟨by positivity,by linarith only [le_abs_self (symbol α k),Synthesis.symbol_bound α hu k]⟩
  simp_rw [← mul_assoc]
  refine preserve_sum (L := 𝓝[<] T) (a := fun t k => ‖fourier (θ t) k‖^2)
    (fun _ _ => sq_nonneg _) hw ?_ hparse (fun k => (hmode k).norm.pow 2)
  filter_upwards [Ico_mem_nhdsLT ht] with t hs
  obtain ⟨_,_,_,_,_,_,eq,_,_,_,hE⟩ := dyn t hs
  refine ⟨?_,by simpa only [mul_assoc,Nat.cast_ofNat] using hE⟩
  rw [← eq]
  exact Parseval.parseval (hev t hs)

end ClosedTrace

end GsqgSingular
