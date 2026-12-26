/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowSlab
public import GsqgSingular.OldFlowProjectedWindow

@[expose] public section

/-!
# An alternative at a single finite truncation

If successful windows are available at every length they give one
singularity. Otherwise, at one fixed positive length every sufficiently
large clock and every projected assignment has an agreeing trial, and
each agreeing trial has an actual moving obstruction. The first support,
the propagated supports and the path bounds still hold at that time.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter FrameChain Scales FiniteHistory
open TrialUpdate (Domain Entry agrees)
open TrialChoice (Projected Row spectral charts)
open StripLimit (SymmetricSingularity SingularLimit)
set_option maxRecDepth 4096

variable {α b first c C τ c₀ m A e D κ U β M B : ℝ} {d : WaveBounds} {φ : ℝ → ℝ}

def Stops {K H J : ℕ → ℝ} {s : Domain α b first c C K → ℝ → Path → Prop}
    {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
    (ha : 1 < α) (hu : α < 2) (B Λ M A β m c₀ R : ℝ) (n : ℕ)
    (d : WaveBounds) (o : ℕ → Entry (Domain α b first c C K) b) : Prop :=
  (∃ x, agrees n o x) ∧ ∀ x, agrees n o x →
    let y := fun i => (o i).y x
    let f := fun i => ((o i).wave x).f
    ∃ g W S, Row ha hu B n s r M A m d H J o x g W ∧
      PathWindow ha hu B S Λ β m c₀ R n x y f W ∧
      S < T b ∧ ∃ i < n, Obstruction ha hu B S (β+3) m n x y W i

theorem Stops.positive {K H J : ℕ → ℝ}
    {s : Domain α b first c C K → ℝ → Path → Prop}
    {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
    {ha : 1 < α} {hu : α < 2} {Λ R : ℝ} {n : ℕ}
    {o : ℕ → Entry (Domain α b first c C K) b}
    (h : Stops (s:=s) (r:=r) (H:=H) (J:=J) ha hu B Λ M A β m c₀ R n d o) :
    0 < n := by
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨_,_,_,_,_,_,i,hi,_⟩ := h.2 x hx
  exact (Nat.zero_le i).trans_lt hi

set_option maxHeartbeats 2600000 in
theorem alternative (ha : 1 < α) (hu : α < 2) (hd : d.good)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hβ : 1 ≤ β) (hm : β+5 ≤ m) (he : 0 < e) (he' : e ≤ 1/10)
    (hp : Band.Bump e φ) (hκ : 0 < κ) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (R : ℝ) :
    ∃ Λ > 0, ∀ J : ℕ → ℝ, ∀ᶠ b : ℝ in atTop,
    ∀ {first M : ℝ} {K H : ℕ → ℝ}
      (r : ℕ → ℝ → ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop),
      laws d α b c C τ c₀ → 0 < first → first ≤ 1 → (∀ i, 1 ≤ K i) → M ≤ 2*A →
      let cap := clockCap α b first c C (budget d c₀ C) (β+3)
      let s := fun (n : ℕ) (B : ℝ) => spectral (b:=b) (first:=first) (c:=c) (C:=C)
        (K:=K) ha hu B e D κ φ n
      let p := fun n B => charts e U κ c₀ φ (r n B)
      let system := fun n B => Projected ha hu B n (s n B) (p n B) M A m τ c₀ d H J
      (∀ n, ∃ B > cap n, ∃ o, system n B o) →
      (∃ (Bₙ : ℕ → ℝ) (z : ℕ → Domain α b first c C K),
        SingularLimit α (T b) (fun n => datum n (z n))
          (fun n => Clock.transported ha hu.le (Bₙ n) (datum n (z n))) ∧
        SymmetricSingularity α (T b)) ∨
      ∃ n > 0, (∃ B > cap n, ∃ o, system n B o) ∧
        ∀ B > cap n, ∀ o, system n B o →
          Stops (s:=s n B) (r:=p n B) (H:=H) (J:=J) ha hu B Λ M A β m c₀ R n d o := by
  obtain ⟨Λ,hΛ,h⟩ := projected_window ha hu hd hc hc' hC hA ht ht' h₀ h₀'
    hβ hm he he' hp hκ hD hU R
  refine ⟨Λ,hΛ,?_⟩
  intro J
  filter_upwards [h J,eventually_ge_atTop (800:ℝ),eventually_ge_atTop (2*A)] with b hh hb hb'
  intro first M K H r hl hf hf' hK hM cap s p system hsys
  have hD' : 1 ≤ β+3 := by linarith
  by_cases hall : ∀ n, FullRow ha hu b first c C (budget d c₀ C) τ (β+3) K n
  · exact Or.inl (from_full_rows ha hu (by linarith) hf hf' hc (zero_lt_one.trans_le hC)
      (budget_pos (d := d) (c₀ := c₀) hC) ht (zero_lt_one.trans_le hD') hK hall)
  right
  obtain ⟨n,hn⟩ := not_forall.mp hall
  have stop (B : ℝ) (hB : cap n < B) (o : ℕ → Entry (Domain α b first c C K) b)
      (ho : system n B o) :
      Stops (s:=s n B) (r:=p n B) (H:=H) (J:=J) ha hu B Λ M A β m c₀ R n d o := by
    obtain ⟨hex,hx⟩ := hh B o hl hf hf' hK hM hB ho
    refine ⟨hex,?_⟩
    intro x hfix y f
    obtain ⟨g,W,S,hrow,hs⟩ := hx x hfix
    refine ⟨g,W,S,hrow,hs,?_⟩
    have hM' : M ≤ Q b 0 ^ (1:ℝ) := by
      rw [Real.rpow_one]
      exact (hM.trans hb').trans (RecoveryEnergy.Geometry.Qlarge (by linarith) 0)
    have hne : S ≠ T b := by
      intro heq
      subst S
      exact hn (full_row hb (by linarith) hf hf' hD' hl ho hfix hrow hM' hs.1)
    obtain ⟨htime,_⟩ := hs.1
    exact ⟨htime.2.lt_of_ne hne,hs.2.1.resolve_left hne⟩
  obtain ⟨B,hB,o,ho⟩ := hsys n
  exact ⟨n,(stop B hB o ho).positive,hsys n,stop⟩

end GsqgSingular.OldFlow
end
