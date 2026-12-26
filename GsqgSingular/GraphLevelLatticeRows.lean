/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeIncrement
public import GsqgSingular.LateGraphMask
public import GsqgSingular.LateIterationRow
public import GsqgSingular.LateProfilePrimitive

@[expose] public section

/-!
# Reading the finite primitive iteration in physical space

Only the derivative of the primitive carries a time factor. In the
update the spatial cutoff multiplies the complete linear response.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open LateGraph LateIteration

variable {P : Moving} {G : Grid} {K ε Δ B c l ν β : ℝ} {m i N : ℕ}
    {hK : 0 ≤ K} {κ : ℝ → ℝ → ℝ} {p : ℝ → ℝ} {s : P.Time}
    {z z' b Ψ Ψb D : Field}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

theorem read_window (hb : CutBound G Δ i m K P.base B c)
    (u : P.Paths G K (domain ε) m) (hK : 0 ≤ K) (s : P.Time) (x : ℝ) (y : domain ε) :
    Capped.field (LateIteration.window hK Δ i u) s (x,y) =
      eta G Δ i x * Capped.field u s (x,y) := by
  rw [read_eq P.interval,read_eq P.interval,graph_eq,graph_eq,LateIteration.window,
    (P.admissible hK).eta_mask hb,value_at,value_at,map_smul,smul_apply,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

variable (S : Scheme P G (domain ε) m hK Δ) (r : Row P G K (domain ε) m)

def ReadsSource (v : P.Paths G K (domain ε) m) (s : P.Time)
    (κ : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (l ν β : ℝ) (z b Ψ Ψb : Field) : Prop :=
  ∀ x, ∀ y ∈ bands ε, Capped.field (S.potential v) s (x,y) =
    LateProfile.Primitive.source κ p l ν β z b Ψ Ψb (x,y)

def SeedEquation : Prop :=
  r.f = S.potential r.v - (Capped.clock G (ENNReal.ofReal K) P.W (domain ε) m
    (reciprocal S.scale.lam S.scale.pos)).map r.d

theorem read_start (hinit : SeedEquation S r)
    (hlam : S.scale.lam s = l) (hν : ν ≠ 0)
    (hs : ReadsSource S r.v s κ p l ν β z b Ψ Ψb)
    (hD : ∀ x, ∀ y ∈ bands ε, D (x,y) = ν * Capped.field r.d s (x,y))
    (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    Capped.field (S.run r 0).f s (x,y) =
      LateProfile.Primitive.error κ p l ν β z b Ψ Ψb D (x,y) := by
  unfold SeedEquation at hinit
  let y' : domain ε := ⟨y,bands_eq_domain ε ▸ hy⟩
  have he := read_reciprocal P.interval r.d S.scale.lam S.scale.pos s x y'
  dsimp only [y'] at he
  have hsc (w : ℝ) : (ν⁻¹ * l⁻¹) * (ν * w) = l⁻¹ * w := by
    rw [mul_mul_mul_comm,inv_mul_cancel₀ hν,one_mul]
  rw [S.start,hinit,read_sub P.interval,he,hlam,hs x y hy,
    LateProfile.Primitive.error,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hD x y hy,hsc]

def linearValue (i : ℕ) (s : P.Time) : Field :=
  Capped.field (S.full.act G K (S.X (S.run r i).f)) s

theorem read_next (hb : CutBound G Δ (i+1) m K P.base B c)
    (h : ReadsSource S (S.run r i).v s κ p l ν β z b Ψ Ψb)
    (h' : ReadsSource S (S.run r (i+1)).v s κ p l ν β z' b Ψ Ψb)
    (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    Capped.field (S.run r (i+1)).f s (x,y) =
      LateProfile.Primitive.source κ p l ν β z' b Ψ Ψb (x,y) -
      LateProfile.Primitive.source κ p l ν β z b Ψ Ψb (x,y) -
      eta G Δ (i+1) x * linearValue S r i s (x,y) := by
  let y' : domain ε := ⟨y,bands_eq_domain ε ▸ hy⟩
  have hw := read_window hb (S.full.act G K (S.X (S.run r i).f)) hK s x y'
  dsimp only [y'] at hw
  rw [S.source,read_sub P.interval,read_sub P.interval,hw,h' x y hy,h x y hy,linearValue]

/-- The two source hypotheses of the finite primitive equation follow
simultaneously on every central cell. -/
theorem read_rows (hinit : SeedEquation S r) (hlam : S.scale.lam s = l)
    (hν : ν ≠ 0) (hcut : ∀ i < N, CutBound G Δ (i+1) m K P.base B c)
    {Z : ℕ → Field}
    (h : ∀ i ≤ N, ReadsSource S (S.run r i).v s κ p l ν β (Z i) b Ψ Ψb)
    (hD : ∀ x, ∀ y ∈ bands ε, D (x,y) = ν * Capped.field r.d s (x,y))
    (R : ℝ) :
    (∀ x, |x| ≤ R → ∀ y ∈ bands ε, Capped.field (S.run r 0).f s (x,y) =
      LateProfile.Primitive.error κ p l ν β (Z 0) b Ψ Ψb D (x,y)) ∧
    (∀ i < N, ∀ x, |x| ≤ R → ∀ y ∈ bands ε, Capped.field (S.run r (i+1)).f s (x,y) =
      LateProfile.Primitive.source κ p l ν β (Z (i+1)) b Ψ Ψb (x,y) -
      LateProfile.Primitive.source κ p l ν β (Z i) b Ψ Ψb (x,y) -
      eta G Δ (i+1) x * linearValue S r i s (x,y)) := by
  constructor
  · have h₀ := h 0 (Nat.zero_le _)
    rw [S.start] at h₀
    exact fun x _ y hy => read_start S r hinit hlam hν h₀ hD x hy
  · exact fun i hi x _ y hy => read_next S r (hcut i hi)
      (h i hi.le) (h (i+1) hi) x hy

end GsqgSingular.GraphLevel.Lattice
