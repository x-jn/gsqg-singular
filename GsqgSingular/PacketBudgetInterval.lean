/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetTracked

@[expose] public section

/-!
# A continuum of admissible intervals

A prescribed clock remains admissible if its initial segment is removed
while retaining more than two terminal intervals. The varying interval
of definition is handled by constant extension.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter Set StripTimes Propagator
open FirstScale (growth)
open LateGraph (Moving)
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 920000

variable {P : Moving} {l α ε H C E c ω : ℝ} {m p : ℕ}
    {φ χ lam B : ℝ → ℝ} {Z : Carrier.Coeff}

abbrev cuts (P : Moving) := Ico P.a (-2*P.S)

theorem cut_time (z : cuts P) : (z:ℝ) ∈ Icc P.a (0:ℝ) :=
  ⟨z.property.1,z.property.2.le.trans (by linarith only [P.Spos])⟩

def clipped (P : Moving) (z : cuts P) : Moving :=
  { P with a := z
           start := P.start.trans z.property.1
           early := z.property.2.le.trans (by linarith only [P.Spos]) }

theorem clipped_distinct (h : P.a < -2*P.S) :
    ∃ x y : cuts P, (clipped P x).a < (clipped P y).a := by
  obtain ⟨z,hz,hv⟩ := exists_between h
  exact ⟨⟨P.a,le_rfl,h⟩,⟨z,hz.le,hv⟩,hz⟩

theorem clipped_clock (h : TimeChange.Evolution P.a (q l) P.S P.f E lam B)
    (z : cuts P) : TimeChange.Evolution (clipped P z).a (q l)
      (clipped P z).S (clipped P z).f E lam B := by
  have hi : Icc z.val (0:ℝ) ⊆ Icc P.a 0 := Icc_subset_Icc_left z.property.1
  obtain ⟨J,K,hj,hk⟩ := h.lip
  refine ⟨h.exponent_ge,z.property.2,?_,h.final,fun _ hr => h.pos _ (hi hr),
    ⟨J,K,hj.mono hi,hk.mono hi⟩,⟨h.monotone.1.mono hi,h.monotone.2.mono hi⟩,?_,h.terminal⟩
  · change |z.val| ≤ q l^2
    rw [abs_of_nonpos (cut_time z).2]
    exact (neg_le_neg z.property.1).trans ((neg_le_abs _).trans h.length)
  · filter_upwards [h.bounds] with t ht hr
    obtain ⟨x,y,hx,hy,hh⟩ := ht (hi hr)
    exact ⟨x,y,hx.mono hi,hy.mono hi,hh⟩

theorem clipped_extension {u : ℝ → ℝ} (hu : ContinuousOn u (Icc P.a 0)) (x : cuts P) :
    TendstoUniformlyOn (fun y : cuts P => extendLeft y.val u)
      (extendLeft x.val u) (𝓝 x) (Icc P.a 0) := by
  refine extendLeft_tendstoUniformlyOn (X' := fun _ => u)
    hu (cut_time x) cut_time ?_ (continuous_subtypeVal.tendsto x)
  exact Metric.tendstoUniformlyOn_iff.mpr fun e he =>
    Eventually.of_forall fun _ _ _ => by simpa using he

theorem TrackedAt.on_cuts (ht : TrackedAt.{0} l α ε H C E c ω m p φ χ Z)
    (h : TimeChange.Evolution P.a (q l) P.S P.f E lam B)
    (hf : P.f = ω) (hr : P.r₀ = start l) (hh : P.h = growth ω (nextScale l))
    (hg : c * nextScale l ≤ P.h * P.S) :
    let G := LateGraph.grid H l
    let η := LateGraph.eta G (radius α 30 l) 0
    TrackedWork (clipped P) P.a G (cap C l) ε m (fun _ => lam)
      (fun s b x y => (packetError χ (radius α 20 l) α φ s Z p b η x y:ℂ)) (epsilon l^3) ∧
    TrackedWork (clipped P) P.a G (cap C l) ε m (fun _ => lam)
      (fun s b => trailingError χ (radius α 20 l) α φ s Z p b η) (epsilon l^3) := by
  obtain ⟨_,_,hl,hb⟩ := h.lip
  exact ht P.a (clipped P) (fun _ => lam) (fun _ => B) (clipped_clock h)
    (fun _ => hf) (fun _ => hr) (fun _ => hh) (fun _ => hg) (fun x => x.property.1)
    (clipped_extension hl.continuousOn) (clipped_extension hb.continuousOn)

end GsqgSingular.PacketBudget
