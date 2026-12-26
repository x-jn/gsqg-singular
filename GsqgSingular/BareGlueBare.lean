/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueCoordinate
public import GsqgSingular.BareGlueTransfer
public import GsqgSingular.BareTangentFrame
public import GsqgSingular.BareTangentResult

@[expose] public section

/-!
# Transfer from the bare construction

The input is the estimate for the concrete physical bare profile,
including its actual time rate. Every bound in ordered words follows
from the same directional bound used in the expansion.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real
namespace GsqgSingular.BareGlue
open GlobalEnergy (Word SupBound FinReg frame)
open MovingFrame
open BareTangent (scaled bareEstimate moving)
open UniformDecay (time)

variable {T S t w α d δ a A q : ℝ} {M : ℝ → Mat} {m n : ℕ}
variable {F : Frame S M} {f : Field} {U : Velocity} {u : TorusFlow.Regular T U}
variable {P : Path} {K : BareTangent.Parameters} {Ω : Set Point}

theorem scaled_word (h : scaled δ n f A) (hδ : 0 < δ) (hf : ContDiff ℝ n f) :
    SupBound δ n f A := by
  intro l hl x
  rw [congrFun (jet_vectors hf δ hl) x,BareTangent.jet_scaled,abs_mul,abs_of_nonneg (pow_nonneg hδ.le _)]
  exact h _ hl x _ (fun i => (vectors_radius l i).le)

theorem bare_track (h : bareEstimate K u a q m f Ω P) (n : ℕ) :
    Track T n P (time T P) := by
  refine ⟨family_spatial h.2.1 _,family_spatial h.2.2.1 _,?_⟩
  intro s hs x
  simpa only [iteratedFDeriv_zero_apply] using!
    h.2.2.2.1 ⟨s,hs⟩ 0 x Fin.elim0

theorem bare_periodic (h : bareEstimate K u a q m f Ω P) (ht : t ∈ Icc 0 T) :
    Periodic (P t) :=
  (h.2.2.2.2.2 ⟨t,ht⟩).1.2

theorem bare_classical (h : bareEstimate K u a q m f Ω P) :
    GlobalEnergy.FiniteTime.ClassicalPath T P (time T P) :=
  (bare_track h 6).classical u.positive fun _ ht => bare_periodic h ht

theorem bare_word (h : bareEstimate K u a q m f Ω P) (ht : t ∈ Icc 0 T)
    (hδ : 0 < K.δ t) (hn : n ≤ 41) :
    FinReg n (P t) ∧ SupBound (K.δ t) n (P t) (q^493) := by
  obtain ⟨hP,_,_,h₁,_⟩ := h.2.2.2.2.2 ⟨t,ht⟩
  have hg := FinReg.of_smooth hP n
  exact ⟨hg,scaled_word (h₁.lower hn) hδ hg.1⟩

def bareResidual (F : Frame S M) (T α w d a : ℝ) (U : Velocity) (P : Path) : Path :=
  fun s => actual α (F.δ w s*d) a (F.e s) (U s) 0 (P s) (time T P s)

theorem bareResidual_eq (F : Frame S M) (T α w d a : ℝ) (U : Velocity) (P : Path) :
    bareResidual F T α w d a U P =
      BareTangent.residual T a (moving F α w d a) U P := by
  funext s x
  rw [bareResidual,actual,add_zero]
  rfl

theorem bare_residual (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hw : 0 < w)
    (hT : T ≤ S) (hu : TorusFlow.Family (fun s : Icc 0 T => U s))
    (h : bareEstimate (moving F α w d a) u a q m f Ω P)
    (ht : t ∈ Icc 0 T) (hn : n ≤ 40) :
    FinReg n (bareResidual F T α w d a U P t) ∧
    SupBound (F.δ w t) n (bareResidual F T α w d a U P t) (Real.exp (-50000*q^m)) := by
  have hv : EarlyProfile.Spatial T n (0:Velocity) :=
    EarlyProfile.spatial_iff.mpr (EarlyProfile.CJets.constant contDiff_const)
  have hr := (actual_regular F ha hb hd hw (τ := 0) le_rfl (by simpa using hT)
    u.positive (bare_track h n) (family_spatial hu _) hv a
    (fun s hs => ⟨bare_periodic h hs,u.periodic s hs,fun _ _ => rfl⟩)).1 t ht
  simp only [add_zero] at hr
  refine ⟨hr,scaled_word ?_ (F.δ_pos hw (Icc_subset_Icc_right hT ht)) hr.1⟩
  rw [bareResidual_eq]
  exact (h.2.2.2.2.2 ⟨t,ht⟩).2.2.2.2.lower hn

theorem bare_frame_residual (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hw : 0 < w)
    (hT : T ≤ S) (hu : TorusFlow.Family (fun s : Icc 0 T => U s))
    (h : bareEstimate (moving F α w d a) u a q m f Ω P)
    (ht : t ∈ Icc 0 T) (hn : n ≤ 40) (D : ℝ) :
    let r := material α d (GlobalEnergy.factor α a (F.δ w t)) (wind F w U t)
      (P t ∘ F.A w t) (pullRate (F.A w t) (F.dA w t) (P t) (time T P t))
    ContDiff ℝ n r ∧ JetBound D n r (2^n*Real.exp (-50000*q^m)) := by
  intro r
  have ht' := Icc_subset_Icc_right hT ht
  obtain ⟨hr,hb'⟩ := bare_residual ha hb hd hw hT hu h ht hn
  have he : bareResidual F T α w d a U P t ∘ F.A w t = r :=
    actual_bare F ha hb hd hw ht' ((h.2.2.2.2.2 ⟨t,ht⟩).1.1.of_le (by simp)) a U _
  rw [← he]
  exact ⟨hr.1.comp (F.A w t).contDiff,
    frame_bound (F.unit _ ht') hr hb' (Real.exp_pos _).le D⟩

end GsqgSingular.BareGlue
