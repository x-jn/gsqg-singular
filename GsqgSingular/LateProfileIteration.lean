/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSupport

@[expose] public section

/-!
# The actual finite residual identity with localized corrections

The projected source enters the primitive equation only. At every
point in the central cell we show that the full omitted contribution
survives multiplication by the cutoff, with no further projection.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.LateProfile.Primitive
open GraphLevel Plane

variable {N : ℕ} {l ν : ℝ}

theorem algebra {g H F D A J : ℕ → ℝ}
    (hl : l ≠ 0) (hν : ν ≠ 0)
    (h₀ : H 0 - ν⁻¹*l⁻¹*D 0 = F 0)
    (hf : ∀ i < N, F (i+1) = H (i+1) - H i - g (i+1)*A i)
    (hd : ∀ i < N, D (i+1) = D i + g (i+1)*(ν*l*(A i + J i)))
    (hg : ∀ i < N, g (i+1)*F i = F i) :
    H N - ν⁻¹*l⁻¹*D N =
      F N + ∑ i ∈ Finset.range N, g (i+1)*(F i - J i) := by
  refine PacketBudget.discarded_identity
    (R := fun i => H i - ν⁻¹*l⁻¹*D i) (F := F)
    (D := fun i => g (i+1)*(F i - J i)) h₀ ?_
  intro i hi
  rw [hf i hi,hd i hi,mul_sub (g (i+1)) (F i) (J i),hg i hi]
  field_simp
  ring

variable {I : Set ℝ} {P d e t x y Δ β : ℝ}
  {p : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {Ψ Ψb : Field}
  {η : ℕ → ℝ → ℝ} {u v D : ℕ → Event → ℝ} {b : Event → ℝ}
  {H F A J : ℕ → Field}

theorem derivative_update (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hstep : ∀ i < N, ∀ s ∈ I, u (i+1) ((s,x),y) =
      u i ((s,x),y) + η (i+1) x * v i ((s,x),y))
    (hd : ∀ i ≤ N, HasDerivWithinAt (fun s => u i ((s,x),y)) (D i ((t,x),y)) I t)
    (hv : ∀ i < N, HasDerivWithinAt (fun s => v i ((s,x),y))
      (ν*l*(A i (x,y) + J i (x,y))) I t) :
    ∀ i < N, D (i+1) ((t,x),y) =
      D i ((t,x),y) + η (i+1) x * (ν*l*(A i (x,y) + J i (x,y))) := by
  intro i h
  have h' := ((hd i h.le).add ((hv i h).const_mul (η (i+1) x))).congr_of_mem
    (hstep i h) ht
  exact ((hd (i+1) h).derivWithin (hi _ ht)).symm.trans (h'.derivWithin (hi _ ht))

theorem next_supported (hΔ : 0 < Δ)
    (hη : ∀ i ≤ N, ∀ x, |x| ≤ P → radius Δ i ≤ |x| → η i x = 0)
    (hH : ∀ i ≤ N, Localized P (edge Δ i) (H i) e)
    (h₀ : Localized P (edge Δ 0) (F 0) e)
    (hf : ∀ i < N, ∀ x, |x| ≤ P → ∀ y ∈ bands e,
      F (i+1) (x,y) = H (i+1) (x,y) - H i (x,y) - η (i+1) x * A i (x,y)) :
    ∀ i ≤ N, Localized P (edge Δ i) (F i) e := by
  rintro (_ | i) hi
  · exact h₀
  intro x hx hx' y hy
  have h := ((edge_mono hΔ (Nat.le_succ i)).trans_lt hx)
  rw [hf i hi x hx' y hy,hH (i+1) hi x hx hx' y hy,
    hH i (Nat.le_of_succ_le hi) x h hx' y hy,hη (i+1) hi x hx'
      ((radius_le_edge hΔ _).trans hx.le),zero_mul,sub_zero,sub_zero]

theorem unchanged (hη : ∀ i < N, ∀ x, |x| ≤ P → |x| ≤ edge Δ i → η (i+1) x = 1)
    (hf : ∀ i ≤ N, Localized P (edge Δ i) (F i) e)
    (hx : |x| ≤ P) (hy : y ∈ bands e) :
    ∀ i < N, η (i+1) x * F i (x,y) = F i (x,y) := by
  intro i hi
  rcases le_or_gt |x| (edge Δ i) with h | h
  · rw [hη i hi x hx h,one_mul]
  · rw [hf i hi.le x h hx y hy,mul_zero]

/-- Pointwise (pk:discard), the exact update for every finite count.
Aᵢ is the full-range linear term and Jᵢ the projected source. No norm,
positivity, or commutation with the cutoff is required of them. -/
theorem discarded (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hl : l ≠ 0) (hν : ν ≠ 0) (hΔ : 0 < Δ)
    (hd : 0 ≤ d) (hL : |l| * d ≤ Δ/8) (hP : edge Δ N < P)
    (hk : Range K d) (hp : ∀ y, y ∉ bands e → p y = 0)
    (ho : ∀ x, radius Δ 0 < |x| → |x| ≤ P → ∀ y ∈ bands e,
      Ψ (x/l,y+b ((t,x),y)) = Ψb (x/l,y+b ((t,x),y)))
    (hη : ∀ i ≤ N, ∀ x, |x| ≤ P → radius Δ i ≤ |x| → η i x = 0)
    (hη' : ∀ i < N, ∀ x, |x| ≤ P → |x| ≤ edge Δ i → η (i+1) x = 1)
    (h₀ : ∀ s ∈ I, Localized P (radius Δ 0) (slice (u 0) s) e)
    (hper : ∀ i ≤ N, HorizontalPeriod P (u i) t e)
    (hstep : ∀ i < N, ∀ s ∈ I, ∀ x, ∀ y ∈ bands e,
      u (i+1) ((s,x),y) = u i ((s,x),y) + η (i+1) x * v i ((s,x),y))
    (hD : ∀ i ≤ N, ∀ x, ∀ y ∈ bands e,
      HasDerivWithinAt (fun s => u i ((s,x),y)) (D i ((t,x),y)) I t)
    (hv : ∀ i < N, ∀ x, ∀ y ∈ bands e, HasDerivWithinAt (fun s => v i ((s,x),y))
      (ν*l*(A i (x,y) + J i (x,y))) I t)
    (hF : ∀ x, |x| ≤ P → ∀ y ∈ bands e,
      F 0 (x,y) = error K p l ν β (slice (graph b (u 0)) t) (slice b t) Ψ Ψb (slice (D 0) t) (x,y))
    (hf : ∀ i < N, ∀ x, |x| ≤ P → ∀ y ∈ bands e,
      F (i+1) (x,y) = source K p l ν β (slice (graph b (u (i+1))) t) (slice b t) Ψ Ψb (x,y) -
        source K p l ν β (slice (graph b (u i)) t) (slice b t) Ψ Ψb (x,y) -
        η (i+1) x * A i (x,y)) :
    let R := fun i => error K p l ν β (slice (graph b (u i)) t) (slice b t) Ψ Ψb (slice (D i) t)
    (∀ i ≤ N, Localized P (edge Δ i) (F i) e) ∧
      ∀ x, |x| ≤ P → ∀ y ∈ bands e,
        R N (x,y) = F N (x,y) +
          ∑ i ∈ Finset.range N, η (i+1) x * (F i (x,y) - J i (x,y)) := by
  intro R
  let H := fun i => source K p l ν β (slice (graph b (u i)) t) (slice b t) Ψ Ψb
  have hu (s) (hs : s ∈ I) := supported (v := v) hΔ hη (h₀ s hs)
    (fun i h => hstep i h s hs)
  have hh (i : ℕ) (h : i ≤ N) : Localized P (edge Δ i) (H i) e := by
    have hm := radius_margin hL i
    have hgap := hm.trans_lt ((edge_mono hΔ h).trans_lt hP)
    have h' := source_localized (Ψb := Ψb) (Ψ := Ψ) (b := b)
      (show 0 ≤ radius Δ i by unfold radius; positivity) hgap hk hd hp
      (hper i h) (hu t ht i h)
      (fun x hx => ho x ((radius_mono hΔ (Nat.zero_le i)).trans_lt hx)) ν β
    exact fun x hx => h' x (hm.trans_lt hx)
  have hf₀ : Localized P (edge Δ 0) (F 0) e := by
    have hz := dot_localized hi ht h₀ (hD 0 (Nat.zero_le _))
    intro x hx hx' y hy
    rw [hF x hx' y hy,error,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      hz x ((radius_le_edge hΔ 0).trans_lt hx) hx' y hy,
      mul_zero,sub_zero]
    exact hh 0 (Nat.zero_le N) x hx hx' y hy
  have hfs := next_supported hΔ hη hh hf₀ hf
  refine ⟨hfs,?_⟩
  intro x hx y hy
  have hd' := derivative_update (u := u) (v := v) (D := D)
    (A := A) (J := J) (η := η) (ν := ν) (l := l) (x := x) (y := y) (N := N)
    hi ht (fun i h s hs => hstep i h s hs x y hy)
    (fun i h => hD i h x y hy) (fun i h => hv i h x y hy)
  exact algebra (H := fun i => H i (x,y)) (g := fun i => η i x)
    (F := fun i => F i (x,y)) (D := fun i => D i ((t,x),y))
    (A := fun i => A i (x,y)) (J := fun i => J i (x,y)) hl hν
    (hF x hx y hy).symm (fun i h => hf i h x hx y hy) hd' (unchanged hη' hfs hx hy)

theorem packet_overlap (b : Event → ℝ) (hΔ : 0 < Δ) (hP : edge Δ N < P)
    (hη : ∀ i ≤ N, ∀ x, |x| ≤ P → radius Δ i ≤ |x| → η i x = 0)
    (h₀ : ∀ s ∈ I, Localized P (radius Δ 0) (slice (u 0) s) e)
    (hper : ∀ t ∈ I, HorizontalPeriod P (u N) t e)
    (hstep : ∀ i < N, ∀ s ∈ I, ∀ x, ∀ y ∈ bands e,
      u (i+1) ((s,x),y) = u i ((s,x),y) + η (i+1) x * v i ((s,x),y)) :
    Overlap e I (radius Δ N) P (graph b (u N)) b :=
  overlap b (by unfold radius; positivity) ((radius_le_edge hΔ N).trans_lt hP) hper
    (fun s hs => supported (v := v) hΔ hη (h₀ s hs) (fun i h => hstep i h s hs) N le_rfl)

end GsqgSingular.LateProfile.Primitive
