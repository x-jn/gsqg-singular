/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungPacket
public import GsqgSingular.LateGraphNormMask
public import GsqgSingular.Horizontal.LatticeDiff

@[expose] public section

/-!
# Strong Fourier coefficients of a differentiated packet

One summable majorant works at every time. The horizontal moment and
the vertical jet have the same order here. This stronger estimate allows
a change of scale in the kernel after localization.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set Real
open scoped ENNReal
namespace GsqgSingular.PreparedYoung
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving CutBound Admissible)
open PacketBudget (gridWeight gridWeight_pos gridWeight_add)
open Packet (Paths)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T}
    {G : Grid} {E : Set ℝ} [CompactSpace E] {m : ℕ} {K ρ Δ B c C D : ℝ}
    {F H : T → ℝ} {u v : Paths G K W E m}

def Moment (C : ℝ) (F : T → ℝ) (u : Paths G K W E m) : Prop :=
  ∃ g : ℤ → ℝ, Summable g ∧ (∀ i, 0 ≤ g i) ∧ (∑' i, g i) ≤ C ∧
    ∀ i t, gridWeight G m K (W.ρ t) i * ‖Horizontal.Capped.coeff u i t‖ ≤ g i * F t

namespace Moment

theorem nonneg (h : Moment C F u) : 0 ≤ C := by
  obtain ⟨g,_,hg,hc,_⟩ := h
  exact (tsum_nonneg hg).trans hc

theorem mono (h : Moment C F u) (hc : C ≤ D) (hf : ∀ t, F t ≤ H t) : Moment D H u := by
  obtain ⟨g,hs,hg,he,hw⟩ := h
  exact ⟨g,hs,hg,he.trans hc,fun j t =>
    (hw j t).trans (mul_le_mul_of_nonneg_left (hf t) (hg j))⟩

theorem scale (h : Moment C F u) (hD : 0 ≤ D) (hf : ∀ t, F t ≤ D * H t) :
    Moment (D*C) H u := by
  obtain ⟨g,hs,hg,he,hw⟩ := h
  refine ⟨_,hs.mul_left D,fun i => mul_nonneg hD (hg i),?_,fun i t => ?_⟩
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left he hD
  refine (hw i t).trans ((mul_le_mul_of_nonneg_left (hf t) (hg i)).trans_eq ?_)
  ring

theorem swap (h : Moment (D*C) F u) (hD : 0 < D) :
    Moment C (fun t => D * F t) u := by
  have h' := h.scale (H := fun t => D * F t) (inv_pos.mpr hD).le
    (fun t => (inv_mul_cancel_left₀ hD.ne' _).ge)
  rwa [inv_mul_cancel_left₀ hD.ne'] at h'

theorem zero : Moment 0 F (0 : Paths G K W E m) := by
  refine ⟨fun _ => 0,summable_zero,fun _ => le_rfl,by simp,fun j t => ?_⟩
  change _ * ‖atIndex G _ W E m j 0 t‖ ≤ _
  rw [map_zero,zero_apply,norm_zero,mul_zero,zero_mul]

theorem add (h : Moment C F u) (h' : Moment D F v) : Moment (C+D) F (u+v) := by
  obtain ⟨f,hs,hf,hc,hu⟩ := h
  obtain ⟨g,ht,hg,hd,hv⟩ := h'
  refine ⟨fun j => f j + g j,hs.add ht,fun j => add_nonneg (hf j) (hg j),
    (hs.tsum_add ht).trans_le (add_le_add hc hd),fun j t => ?_⟩
  rw [coeff_add,add_apply,add_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (gridWeight_pos ..).le)
  rw [mul_add]
  exact add_le_add (hu j t) (hv j t)


theorem sum {ι : Type*} {s : Finset ι} {U : ι → Paths G K W E m} {a : ι → ℝ}
    (h : ∀ j ∈ s, Moment (a j) F (U j)) :
    Moment (∑ j ∈ s, a j) F (∑ j ∈ s, U j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem smul (h : Moment C F u) (z : ℂ) : Moment (‖z‖*C) F (z • u) := by
  obtain ⟨g,hs,hg,hc,hu⟩ := h
  refine ⟨_,hs.mul_left ‖z‖,fun i => mul_nonneg (norm_nonneg _) (hg i),?_,fun j t => ?_⟩
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  rw [coeff_smul,smul_apply,norm_smul,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu j t) (norm_nonneg _)

omit [CompactSpace T] in
theorem shift (a : Admissible W K ρ) (t : T) (j n : ℤ) :
    gridWeight G m K (W.ρ t) j ≤ gridWeight G m K ρ n * gridWeight G m K (W.ρ t) (j-n) := by
  have he := gridWeight_add G m a.cap (W.ρ_nonneg t) n (j-n)
  rw [add_sub_cancel] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (gridWeight_pos ..).le)
  unfold gridWeight PacketBudget.multiplier
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (a.strip t) (le_min (abs_nonneg _) a.cap))) (by positivity)


theorem mask (h : Moment C F u) (a : Admissible W K ρ) {A : ℤ → ℂ}
    (ha : Summable (PacketBudget.windowCost G m K ρ A)) (hb : (∑' j, PacketBudget.windowCost G m K ρ A j) ≤ B) :
    Moment (B*C) F (a.mask G E m A u) := by
  obtain ⟨g,hs,hg,hc,hu⟩ := h
  have h₀ := PacketBudget.windowCost_nonneg G m K ρ A
  obtain ⟨hm,ht,he⟩ := LateGraph.conv_cost ha hs h₀ hg
  refine ⟨_,ht,fun j => tsum_nonneg (fun n => mul_nonneg (h₀ n) (hg (j-n))),
    he.trans_le (mul_le_mul hb hc (tsum_nonneg hg) ((tsum_nonneg h₀).trans hb)),
    fun j t => ?_⟩
  let Z := gridWeight G m K (W.ρ t) j
  have hz : 0 < Z := gridWeight_pos ..
  let V := fun n => A n • Horizontal.Capped.coeff u (j-n) t
  have hv : HasSum V (Horizontal.Capped.coeff (a.mask G E m A u) j t) :=
    hasSum_apply (a.mask_coeff ha u j) t
  have hle (n : ℤ) : Z * ‖V n‖ ≤ PacketBudget.windowCost G m K ρ A n * g (j-n) * F t := by
    rw [show ‖V n‖ = ‖A n‖ * ‖Horizontal.Capped.coeff u (j-n) t‖ from norm_smul _ _]
    refine (mul_le_mul_of_nonneg_right (shift a t j n) (by positivity)).trans ?_
    refine le_trans ?_ (show _ ≤ PacketBudget.windowCost G m K ρ A n * g (j-n) * F t from
      (mul_le_mul_of_nonneg_left (hu (j-n) t) (h₀ n)).trans_eq (mul_assoc _ _ _).symm)
    exact le_of_eq (mul_mul_mul_comm _ _ _ _)

  have h' : Summable (fun n => ‖V n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (le_div_iff₀' hz).mpr (hle n)) (((hm j).mul_right (F t)).div_const Z)
  rw [← hv.tsum_eq]
  exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm h') hz.le).trans
    (hasSum_le hle (h'.hasSum.mul_left Z) ((hm j).hasSum.mul_right (F t)))

theorem win (h : Moment C F u) (a : Admissible W K ρ)
    (hb : CutBound G Δ 0 m K ρ B c) : Moment ((B * log 2)*C) F (Packet.win a Δ u) := by
  have he := hb.total
  rw [Nat.cast_zero,zero_add] at he
  exact h.mask a hb.summable he

theorem dx (h : Moment C F u) (a : Admissible W K ρ)
    (hb : CutBound G Δ 0 m K ρ B c) : Moment (B/Δ*C) F (Packet.dx a Δ u) :=
  h.mask a hb.dx.1 hb.dx.2

theorem layer (h : Moment C F u) (a : Admissible W K ρ) (hb : CutBound G Δ 0 m K ρ B c)
    (j : ℕ) : Moment ((B * log 2)^j*C) F (Packet.layer a Δ j u) := by
  induction j with
  | zero => rwa [pow_zero,one_mul,Packet.layer_zero]
  | succ j ih => rw [Packet.layer_succ,pow_succ',mul_assoc]; exact ih.win a hb

theorem series {p : ℕ} {Z : ℕ → Paths G K W E m}
    (a : Admissible W K ρ) (hb : CutBound G Δ 0 m K ρ B c)
    (hz : ∀ j ∈ Finset.Icc 2 p, Moment C F (Z j)) :
    Moment (∑ j ∈ Finset.Icc 2 p, (B * log 2)^j*C) F (Packet.series a Δ p Z) :=
  sum (fun j hj => (hz j hj).layer a hb j)


theorem derivativePart {p : ℕ} {Z : ℕ → Paths G K W E m}
    (a : Admissible W K ρ) (hb : CutBound G Δ 0 m K ρ B c)
    (hz : ∀ j ∈ Finset.Icc 2 p, Moment C F (Z j)) :
    Moment (∑ j ∈ Finset.Icc 2 p, (j:ℝ) * (B/Δ * ((B * log 2)^(j-1)*C)))
      F (Packet.derivativePart a Δ p Z) := by
  unfold Packet.derivativePart
  refine sum (fun j hj => ?_)
  simpa only [Complex.norm_natCast] using
    (((hz j hj).layer a hb (j-1)).dx a hb).smul (j:ℂ)

theorem ordinary {V : Weights T} {w : Paths G K V E m}
    (h : Moment C F u) (hK : 0 ≤ K) (hr : ∀ t, V.ρ t ≤ W.ρ t)
    (hs : ∀ t, V.ω t ≤ 1) (hv : ∀ t, V.w t = 1)
    (he : ∀ i, Horizontal.Capped.coeff w i = Horizontal.Capped.coeff u i) (hD : 0 ≤ D) (hf : ∀ t, F t ≤ D) :
    ‖w‖ ≤ C*D := by
  obtain ⟨g,hg,h₀,hc,hu⟩ := h
  refine (hasSum_le ?_ (hasSum_weight w) (hg.hasSum.mul_right D)).trans
    (mul_le_mul_of_nonneg_right hc hD)
  intro i
  rw [he i]
  apply Weights.envelope_le _ _ _ (mul_nonneg (h₀ i) hD)
  intro t
  have hω : Horizontal.P (V.ω t) (G.freq i) ≤ 1+|G.freq i| := by
    simpa only [Horizontal.P,one_mul] using P_mono (hs t) (G.freq i)
  have hA := (A_le (V.ω_pos t).le (G.freq i) (Horizontal.Capped.coeff u i t)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (P_nonneg (V.ω_pos t).le _) hω m)
      (norm_nonneg _))

  rw [factor_eq,hv,div_one,height_finite hK]
  have h' := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hr t)
    (le_min (abs_nonneg (G.freq i)) hK))
  refine (mul_le_mul h' hA (A_nonneg (V.ω_pos t).le _ _) (exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_comm (exp _)]
  exact (hu i t).trans (mul_le_mul_of_nonneg_left (hf t) (h₀ i))

end Moment

def project {J : ℝ≥0∞} (u : Space G J W E (m+1)) : Space G J W E m :=
  (Capped.diff G J W E (show 0+m+0 ≤ m+1 by omega)).map u

theorem project_norm {J : ℝ≥0∞} (u : Space G J W E (m+1)) :
    ‖project u‖ ≤ ‖u‖ :=
  Capped.diff_contract (show 0+m+0 ≤ m+1 by omega) u

theorem project_coeff {J : ℝ≥0∞} (u : Space G J W E (m+1)) (n : ℤ) (t : T) :
    Horizontal.Capped.coeff (project u) n t = derivativeCLM E (m+1)
      (show 0+m ≤ m+1 by omega) (Horizontal.Capped.coeff u n t) := by
  rw [project,Capped.diff_coeff,pow_zero,one_smul]

theorem project_eval {J : ℝ≥0∞} (u : Space G J W E (m+1)) (x : ℝ) (t : T) (y : E) :
    YoungStrip.eval G J W m x t y (project u) =
      YoungStrip.eval G J W (m+1) x t y u := by
  have hv := (coordCLM E m 0 y).hasSum (synth_hasSum (project u) x t)
  have hw := (coordCLM E (m+1) 0 y).hasSum (synth_hasSum u x t)
  refine hv.unique (hw.congr_fun fun j => ?_)
  rw [wave,wave,map_smul,map_smul,project_coeff,coordCLM_apply,
    coordCLM_apply,coord_derivativeCLM]
  rfl

end GsqgSingular.PreparedYoung
