/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungCut

@[expose] public section

/-!
# A jointly smooth kernel for the localized physical potential

All cutoffs are on the input and output coordinates. In particular no
constant or derivative is dropped from the Green kernel on the bands.
-/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.PeriodicYoung

variable {α δ : ℝ} {z q : Point}

theorem green_off (ha : 1 < α) (hb : α < 2) (hz : |z.2| ≤ π) (hn : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (Riesz.periodicGreen α) z := by
  obtain ⟨y,hy,j,hj⟩ := Quotient.exists_cell z
  let k : Mode := (j.1,0)
  have h : z-lattice k = (y.1,z.2) := by
    apply Prod.ext
    · exact sub_eq_of_eq_add (congrArg Prod.fst hj)
    simp [lattice,k]
  have ht : ContDiffAt ℝ ∞ (Riesz.periodicGreen α) (z-lattice k) := by
    rw [h]
    exact Riesz.periodicGreen_smooth ha hb
      ⟨Riesz.margin_cell (abs_le.mpr ⟨hy.1.1,hy.2.1⟩),Riesz.margin_cell hz⟩
      (fun he => hn (congrArg Prod.snd he))
  have he : Riesz.periodicGreen α = (Riesz.periodicGreen α) ∘ (fun x => x-lattice k) := by
    funext x
    simpa using Riesz.periodicGreen_periodic ha hb (x-lattice k) k
  rw [he]
  exact ht.comp z (contDiffAt_id.sub contDiffAt_const)

def kernel (α δ : ℝ) (u : Point × Point) :=
  window δ u.1.2 * shield δ u.2.2 * Riesz.periodicGreen α (u.1-u.2)

theorem kernel_periodic (ha : 1 < α) (hb : α < 2) (δ : ℝ) (q : Point) :
    Periodic (fun z => kernel α δ (z,q)) := by
  intro z k
  change window δ (z.2+2*π*k.2) * shield δ q.2 *
      Riesz.periodicGreen α (z+lattice k-q) = _
  rw [window_periodic,add_sub_right_comm,Riesz.periodicGreen_periodic ha hb]
  rfl

private theorem kernel_cell (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hd : δ ≤ 1) (hz : z ∈ cell) (q : Point) :
    ContDiffAt ℝ ∞ (kernel α δ) (z,q) := by
  have hy : |z.2| ≤ π := abs_le.mpr ⟨hz.1.2,hz.2.2⟩
  by_cases h : |z.2| < 7*δ/10 ∨ 13*δ/10 < |z.2|
  · refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun u : Point × Point => u.1.2) (z,q) := by fun_prop
    filter_upwards [hc.eventually (window_zero_nhds hδ hd hy h)] with u hu
    rw [kernel,show window δ u.1.2 = 0 from hu,zero_mul,zero_mul]
  push Not at h
  by_cases hq : δ/4 < |q.2|
  · refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun u : Point × Point => |u.2.2|) (z,q) := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds hq)] with u hu
    rw [kernel,shield_zero hδ (le_of_lt hu),mul_zero,zero_mul]
  have hv : |(z-q).2| ≤ π := (abs_sub _ _).trans (by linarith [h.2,two_le_pi])
  have hn : (z-q).2 ≠ 0 := by
    intro he
    have hh : z.2 = q.2 := sub_eq_zero.mp he
    rw [hh] at h
    linarith [h.1]
  exact (((window_smooth δ).contDiffAt.comp (z,q) (contDiffAt_snd.comp (z,q) contDiffAt_fst)).mul
    ((shield_smooth δ).contDiffAt.comp (z,q) (contDiffAt_snd.comp (z,q) contDiffAt_snd))).mul
      ((green_off ha hb hv hn).comp (z,q) (contDiffAt_fst.sub contDiffAt_snd))

theorem kernel_smooth (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1) :
    ContDiff ℝ ∞ (kernel α δ) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨z,q⟩
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell z
  let g (u : Point × Point) := (u.1 - lattice k,u.2)
  have hs : ContDiffAt ℝ ∞ (kernel α δ) (g (y+lattice k,q)) := by
    simpa [g] using kernel_cell ha hb hδ hd hy q
  have he : kernel α δ = kernel α δ ∘ g := by
    funext u
    simpa [g] using kernel_periodic ha hb δ u.2 (u.1-lattice k) k
  rw [he]
  exact hs.comp _ ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd)

end GsqgSingular.PeriodicYoung
