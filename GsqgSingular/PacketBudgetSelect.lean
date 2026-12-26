/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetLeading

@[expose] public section

/-!
# Removing prescribed words before estimating the cutoff difference

An excluded word is removed for all joint shifts. Its physical value
is subtracted from the original sum, including its spatial mean.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory
open GraphKernel (Tuple strip)
open scoped Classical

variable {I : Type*} {m a : ℕ} {u K ρ : ℝ} {G : Grid} {C : ℤ → ℂ}

def selected {V : Type*} [Zero V] (omitSet : Finset (ModeWord I))
    (X : ShiftWord I → V) (z : ShiftWord I) : V := if z.1 ∈ omitSet then 0 else X z

theorem selected_norm {V : Type*} [NormedAddCommGroup V] (omitSet : Finset (ModeWord I))
    (X : ShiftWord I → V) (z : ShiftWord I) :
    ‖selected omitSet X z‖ ≤ ‖X z‖ := by
  unfold selected
  split
  · rw [norm_zero]
    exact norm_nonneg _
  · exact le_rfl

theorem selected_continuous {S V : Type*} [TopologicalSpace S] [TopologicalSpace V] [Zero V]
    {X : S → ShiftWord I → V} (hc : ∀ z, Continuous fun t => X t z)
    (omitSet : Finset (ModeWord I)) (z : ShiftWord I) :
    Continuous (fun t => selected omitSet (X t) z) := by
  by_cases hz : z.1 ∈ omitSet
  · simp only [selected,ite_eq_left hz]; exact continuous_const
  · simp only [selected,ite_eq_right hz]; exact hc z

theorem skip_words {X : ShiftWord I → ℂ} {Y : ModeWord I → ℂ} {s : ℂ}
    (hs : Summable X) (h : ∀ w, HasSum (fun v => X ⟨w,v⟩) (Y w))
    (ht : HasSum Y s) (omitSet : Finset (ModeWord I)) :
    HasSum (selected omitSet X) (s - ∑ w ∈ omitSet, Y w) := by
  have h₀ : Summable (selected omitSet X) :=
    Summable.of_norm_bounded hs.norm (selected_norm omitSet X)
  have hy : HasSum (fun w => if w ∈ omitSet then Y w else 0) (∑ w ∈ omitSet, Y w) := by
    have he : ∑ w ∈ omitSet, Y w = ∑ w ∈ omitSet, if w ∈ omitSet then Y w else 0 :=
      Finset.sum_congr rfl fun _ hw => (ite_eq_left hw).symm
    rw [he]
    exact hasSum_sum_of_ne_finset_zero fun _ hw => ite_eq_right hw
  suffices he : HasSum (fun w => Y w - if w ∈ omitSet then Y w else 0)
      (∑' z, selected omitSet X z) by
    rw [← he.unique (ht.sub hy)]
    exact h₀.hasSum
  refine h₀.hasSum.sigma fun w => ?_
  by_cases hw : w ∈ omitSet
  · simp only [selected,ite_eq_left hw,sub_self]
    exact hasSum_zero
  · simpa only [selected,ite_eq_right hw,sub_zero] using h w

set_option maxHeartbeats 550000 in
theorem select_series (T : Tuple I m) (k : I → ℤ) (hk : ∀ i, T.k i = G.freq (k i))
    (j : I → ℕ) (hu : 0 < u) (hm : m ≤ a) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (hs : Summable fun z => ‖commTerm T G C j u z‖)
    (x : ℝ) (y : domain T.ε) (omitSet : Finset (ModeWord I)) :
    let L := coordCLM (domain T.ε) m 0 y
    let V := pushValue (commPitch k) (selected omitSet (commTerm T G C j u))
    let F := commWave T G C k j u x
    HasSum (fun n => GraphKernel.phase (G.freq n*x) * L (V n))
      (L (∑' n, F n) - ∑ w ∈ omitSet, wordError T G C k j u x y w) := by
  intro L V F
  let X := commTerm T G C j u
  let p := commPitch k
  let A := fun z => L (GraphKernel.phase (G.freq (p z)*x) • X z)
  have ha : Summable A := (L.hasSum (push_series G p hs x).1.hasSum).summable
  have hh := (extracted_all T k hk j hu hm hK hρ hc hs x y).2.2
  have hv := skip_words ha (fun w => (word_series T k hk j hu hm hK hρ hc hs x y w).2) hh omitSet
  have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (selected_norm omitSet X) hs
  obtain ⟨hp,hq⟩ := push_series G p hs' x
  have ht := L.hasSum hp.hasSum
  have he := (ht.congr_fun (g := selected omitSet A) (by
    intro z
    simp only [selected,A]
    split <;> simp)).unique hv
  rw [← he]
  refine (L.hasSum hq).congr_fun fun n => ?_
  exact (map_smul L (GraphKernel.phase (G.freq n*x)) (V n)).symm

section
variable {S : Type*} [Nonempty S] {B d Δ Ω R W : ℝ}
    {b : S → ℝ} {Y : I → ℝ}

theorem selected_cost (omitSet : Finset (ModeWord I)) (T : S → Tuple I m)
    (hΩ : 1 ≤ Ω) (h : ∀ t, (T t).ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΔ : 0 < Δ) (hd : 1 ≤ d)
    (hχ : ∀ t r, (T t).χ r ≠ 0 → |r| ≤ d)
    (hc : Summable (windowCost G (a+m+1) K ρ C))
    (hb : ∑' k, windowCost G (a+m+1) K ρ C k ≤ B)
    (hc' : Summable (windowCost G (a+m+1) K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G (a+m+1) K ρ (freqWindow G C) k ≤ B/Δ)
    (hR : ∀ t, mainFactor (T t) Ω ≤ R)
    (k : I → ℤ) (hk : ∀ t i, (T t).k i = G.freq (k i))
    (hu : ∀ t, 0 < b t) (hu₀ : ∀ t, b t ≤ W)
    (hY : ∀ i, 0 ≤ Y i) (ht : ∀ t i, chargedInput (T t) a K ρ Ω i ≤ b t * Y i)
    (j : I → ℕ) (hs : Summable (commMass B j Y))
    (hr : W * ∑' i, commMass B j Y i ≤ 1/2) :
    let X := fun t => selected omitSet (commTerm (T t) G C j (b t))
    let F := jetPeak G a K ρ (fun t => (T t).ω) (commPitch k) X
    (∀ t, Summable fun v => ‖X t v‖) ∧
    (∀ n, BddAbove (Set.range fun t =>
      A (T t).ω (G.freq n) (pushValue (commPitch k) (X t) n))) ∧
    Summable F ∧
    ∑' n, F n ≤ d / Δ * (R * 2^m * (∑' i, commMass B j Y i) * markedMoment m) := by
  intro X F
  obtain ⟨t₀⟩ := ‹Nonempty S›
  have hW := (hu t₀).le.trans (hu₀ t₀)
  have h₀ := (mainFactor_nonneg (T t₀) hΩ).trans (hR t₀)
  have h₁ := mul_nonneg (zero_le_one.trans hd) h₀
  obtain ⟨ha,hb₀⟩ := comm_charge m hW h₁ hY hK hρ hΔ hc hb hc' hb' j hs hr
  have hh (t) := commTerm_bound (T t) hΩ (h t) hK hρ hd (hχ t) (hR t)
    (hu t) (hu₀ t) hY (ht t) k (hk t) j C
  have hh' (t z) : gridWeight G a K ρ (commPitch k z) *
      A (T t).ω (G.freq (commPitch k z)) (X t z) ≤
      commCharge G (a+m+1) m K ρ C j W (d*R) Y z := by
    unfold X selected
    split
    · rw [show A (T t).ω (G.freq (commPitch k z)) (0:Jet (domain (T t).ε) m) = 0 by
        simp [A],mul_zero]
      exact commCharge_nonneg G (a+m+1) m K ρ C j hW h₁ hY z
    · exact hh t z
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := push_peak (D := fun t => domain (T t).ε) (X := X)
    hK hρ (fun t => (T t).scale) (commPitch k) ha hh'
  exact ⟨ha₁,ha₂,ha₃,(ha₄.trans hb₀).trans_eq (by ring)⟩

end

end GsqgSingular.PacketBudget
