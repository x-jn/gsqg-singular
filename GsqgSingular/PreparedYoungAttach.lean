/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungSlow
public import GsqgSingular.PreparedYoungTrack
public import GsqgSingular.PreparedYoungPlain
public import GsqgSingular.PreparedYoungPrice
public import GsqgSingular.SlowGraphContinuity

@[expose] public section

/-!
# The actual slow graph on a family of moving windows

The same selected graph is restricted to the inverse clocks used
inside the packet. All coefficients, including the mean and the
vertical values at the two endpoints, transfer to the moving space.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
open Set Real Filter
open scoped ENNReal

namespace GsqgSingular.PreparedYoung.Slow
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving)
open LateIteration (Parity Tracked clamp)
open YoungStrip (atom eval)
open Causal (Time)
open StripTimes (epsilon)

variable {T ε K α A B H l lo hi R : ℝ} {m a : ℕ} {G : Grid} {P : Moving}
    {D : SlowGraph.Clock T}
    {S : P.Stretch} {τ : C(P.Time,Time T)} {u : D.Paths G (domain ε) (m+1)}

structure Attached (l : ℝ) (S : P.Stretch) (τ : C(P.Time,Time T))
    (u : D.Paths G (domain ε) (m+1)) (v : P.Paths G K (domain ε) m) : Prop where
  coefficients : Reclock τ (project u) v
  mean : Horizontal.Capped.coeff v 0 = 0
  reflected : Parity (-1) v
  graph : ∀ t, Represents v t (SlowGraph.Clock.plane u (τ t))
  horizontal : ∀ t j y, atom v t y j =
    SlowGraph.Clock.hat G (SlowGraph.Clock.graphPath u) (τ t) j y
  strong : Strong P S (m+1:ℝ) (fun _ => epsilon l ^ 3) v
  ordinary : ‖units P G K (domain ε) m v‖ ≤ epsilon l ^ 3
  physical : ‖S.toPlain v‖ ≤ S.maxScale^m * epsilon l ^ 3

theorem Attached.high {v : P.Paths G K (domain ε) m} (h : Attached l S τ u v)
    (he : epsilon l ≤ 1) :
    Strong P S (m+1:ℝ) (Packet.highSize P l) v := by
  refine h.strong.mono le_rfl (fun t => ?_)
  unfold Packet.highSize
  refine (pow_le_pow_of_le_one (StripTimes.epsilon_pos l).le he
    (by decide : 2 ≤ 3)).trans (le_add_of_nonneg_right ?_)
  split
  · exact le_rfl
  exact (Packet.square_pos ..).le

theorem attach {F : SlowGraph.Strip T H l} {hl : 1 ≤ l}
    {Φ : SlowGraph.Profile α ε (m+1)} {X : C(Time T, PreparedOld.Input α B l)}
    {U : F.Space α ε A hl (m+1)} (h : F.conclusion Φ A R 1 X U)
    (hR : P.base + ((m+1:ℕ):ℝ) ≤ R) (K : ℝ) (τ : C(P.Time,Time T))
    (S : P.Stretch) (hS : ∀ t, S.lam t = F.frequency (τ t)) :
    ∃ v : P.Paths (PreparedOld.grid H l) K (domain ε) (m+1),
      Reclock τ U v ∧ Attached l S τ U (project v) := by
  unfold SlowGraph.Strip.conclusion at h
  obtain ⟨v,hv,hs,hp,hm,he,hf,hw⟩ :=
    order h (fun _ => rfl) (SlowGraph.size_pos l) hR K τ S hS
  obtain ⟨hn,ho⟩ := unit_slow S hw
  refine ⟨v,hv,?_,hm,hp,?_,hf,hs,hn,ho⟩
  · intro i
    refine ContinuousMap.ext fun t => ?_
    rw [ContinuousMap.comp_apply,project_coeff,project_coeff,hv i,ContinuousMap.comp_apply]
  intro t x hx
  have hh := (he t x.1 ⟨x.2,hx⟩).trans
    (SlowGraph.Clock.eval_represents (h.parity.represents (τ t)) x hx)
  rw [Horizontal.value,Compactness.rep_of_mem _ hx,component_eq _ _ (Nat.zero_le m)]
  exact hh

section
variable {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    {F : Z → SlowGraph.Strip T H l} {X : Z → C(Time T, PreparedOld.Input α B l)}
    {Φ : SlowGraph.Profile α ε (m+1)}
    (d : SlowGraph.Parameter.Inputs F X lo hi) (h : SlowGraph.Prepared Φ A H B lo hi R a l)
    (I : Set ℝ) [CompactSpace I] (Q : Z → Moving)
    (σ : ∀ z, C((Q z).Time,Time T)) (S : ∀ z, (Q z).Stretch)

theorem install (K : ℝ) (hR : 1+((m+1:ℕ):ℝ) ≤ R) (ha : m+1 ≤ a)
    (hf : ∀ z, (Q z).base + ((m+1:ℕ):ℝ) ≤ R)
    (hσ : Continuous fun z => (σ z).comp (clamp I (Q z)))
    (hS : ∀ z t, (S z).lam t = (F z).frequency (σ z t)) :
    ∃ v : ∀ z, (Q z).Paths (PreparedOld.grid H l) K (domain ε) m,
      Tracked I v ∧ ∀ z, Attached l (S z) (σ z) (d.response h z) (v z) := by
  let : Nonempty (Time T) := ⟨⟨0,left_mem_Icc.mpr d.time.le⟩⟩
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have hR' : 1 ≤ R := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hR
  have hu (z : Z) : (F z).conclusion Φ A R 1 (X z) (d.response h z) :=
    h.conclusion (F z) (d.lower z) (d.upper z) (X z) le_rfl ha'
  choose w hw he using fun z => attach (hu z) (hf z) K (σ z) (S z) (hS z)
  have hrows (z : Z) : Rows R (SlowGraph.sizeScale l) (d.response h z) := by
    have hz := hu z
    unfold SlowGraph.Strip.conclusion at hz
    exact (one hz (fun _ => rfl)).rows
  have hc : Tracked I w := tracked (Q:=Q) (u:=d.response h) (v:=w)
    (τ:=σ) hR hrows hw (d.coefficients h hR' ha) hσ
  exact ⟨fun z => project (w z),Packet.tracked_project hc,he⟩

end

def reserve (hi : ℝ) (m : ℕ) := max 1 hi + ((m+1:ℕ):ℝ)

theorem reserve_one (hi : ℝ) (m : ℕ) :
    1 + ((m+1:ℕ):ℝ) ≤ reserve hi m :=
  add_le_add (le_max_left _ _) le_rfl

theorem reserve_clock (P : Moving) (hf : P.f ≤ hi) (m : ℕ) :
    P.base + ((m+1:ℕ):ℝ) ≤ reserve hi m := by
  exact add_le_add (le_trans (show P.base ≤ hi by
    unfold Moving.base; linarith only [P.fpos,hf]) (le_max_right _ _)) le_rfl

theorem available (Φ : SlowGraph.Profile α ε (m+1))
    (hA : 0 < A) (hH : 0 ≤ H) (hB : 1 ≤ B) (hlo : 0 < lo) (hi : ℝ) :
    ∀ᶠ l in atTop, SlowGraph.Prepared Φ A H B lo hi (reserve hi m) (m+1) l :=
  SlowGraph.prepared Φ hA hH hB hlo hi (reserve hi m) (m+1)

end GsqgSingular.PreparedYoung.Slow
