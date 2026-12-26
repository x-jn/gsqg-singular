/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartFields
public import GsqgSingular.LateStartMask
public import GsqgSingular.LateStartArity
public import GsqgSingular.LateStartQuadratic
public import GsqgSingular.Horizontal.LatticePhysical

@[expose] public section

/-!
# The extracted nonlinear series on the actual integer grid
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1050000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung.Packet

variable {P : Moving} {G : Grid} {K ε Δ B b : ℝ} {m p : ℕ}
    (S : P.Stretch) (D : KernelData ε m) (hK : 0 ≤ K)
    (Z : ℕ → P.Paths G K (domain ε) m)

theorem localized_eq {E : Set ℝ} [CompactSpace E] (Z : ℕ → P.Paths G K E m) (Δ : ℝ) (hp : 1 ≤ p) :
    localized (P.admissible hK) Δ p Z =
      win (P.admissible hK) Δ (Z 1) + series (P.admissible hK) Δ p Z := by
  have hj : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [localized, hj, Finset.sum_insert (by simp), series, layer_succ, layer_zero]

def extractedTerm (Δ : ℝ) (p n : ℕ) :=
  ∑ k ∈ tuples p n,
    layer (P.admissible hK) Δ (∑ i, k i) (S.Qterm D n (fun i => Z (k i)))

def extracted (Δ : ℝ) (p : ℕ) := ∑' n, extractedTerm S D hK Z Δ p n

theorem term_expansion (p n : ℕ) (z : ℂ) :
    S.Qterm D n (fun _ => pureWave p z Z) =
      ∑ k ∈ tuples p n, z^(∑ i, k i) • S.Qterm D n (fun i => Z (k i)) := by
  let F := ((graph G S.plain D S.plain_le).family (n+1)).operator (ENNReal.ofReal K)
  have he := F.map_sum_finset (fun (_ : Fin (n+2)) (j : ℕ) => z^j • S.toPlain (Z j))
    (fun _ => Finset.Icc 1 p)
  simp only [pureWave, Moving.Stretch.Qterm, map_sum, map_smul]
  rw [he, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [F.map_smul_univ (fun i => z^(k i)) (fun i => S.toPlain (Z (k i))),
    map_smul, Finset.prod_pow_eq_pow_sum]


theorem observe_layer (hb : CutBound G Δ 0 m K P.base B b)
    (t : P.Time) (x : ℝ) (y : domain ε) (j : ℕ) (u : P.Paths G K (domain ε) m) :
    observe G (ENNReal.ofReal K) P.W m t x y (layer (P.admissible hK) Δ j u) =
      (eta G Δ 0 x:ℂ)^j * observe G (ENNReal.ofReal K) P.W m t x y u :=
  eval_layer (P.admissible hK) hb x t y j u

theorem observe_term (hb : CutBound G Δ 0 m K P.base B b) (p n : ℕ)
    (t : P.Time) (x : ℝ) (y : domain ε) :
    observe G (ENNReal.ofReal K) P.W m t x y (extractedTerm S D hK Z Δ p n) =
    observe G (ENNReal.ofReal K) P.W m t x y
      (S.Qterm D n (fun _ => pureWave p (eta G Δ 0 x:ℂ) Z)) := by
  rw [term_expansion,extractedTerm,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [observe_layer hK hb,map_smul,smul_eq_mul]

theorem observe_extracted (hb : CutBound G Δ 0 m K P.base B b)
    (hs : Summable (extractedTerm S D hK Z Δ p))
    (t : P.Time) (x : ℝ) (y : domain ε)
    (hz : 8 * ‖S.toPlain (pureWave p (eta G Δ 0 x:ℂ) Z)‖ < 1) :
    observe G (ENNReal.ofReal K) P.W m t x y (extracted S D hK Z Δ p) =
      observe G (ENNReal.ofReal K) P.W m t x y (S.Q D (pureWave p (eta G Δ 0 x:ℂ) Z)) := by
  let e := observe G (ENNReal.ofReal K) P.W m t x y
  exact (e.hasSum hs.hasSum).unique ((e.hasSum (S.Q_hasSum D hz)).congr_fun
    fun n => observe_term S D hK Z hb p n t x y)


theorem observe_ext (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    {u v : P.Paths G K (domain ε) m}
    (h : ∀ t x y, observe G (ENNReal.ofReal K) P.W m t x y u =
      observe G (ENNReal.ofReal K) P.W m t x y v) : u = v := by
  obtain ⟨hl,hd⟩ := domain_geometry h₀ hε
  refine Capped.ext_synth fun x t => ?_
  apply coord_zero_injective _ m hl hd
  exact ContinuousMap.ext (h t x)

def shellMass (U : Set ℝ) (p : ℕ) (A : ℝ) (Z : ℕ → P.Paths G K (domain ε) m) :=
  amount p A (fun j => P.sliceMass U (Z j))

theorem shellMass_nonneg {A : ℝ} (hA : 0 ≤ A) (U : Set ℝ) (p : ℕ) :
    0 ≤ shellMass U p A Z := amount_nonneg hA fun _ => slice_nonneg _ _

variable {U : Set ℝ} {A R L : ℝ}

theorem localized_size (c : Clip P U) (hb : CutBound G Δ 0 m K P.base B b)
    (hB : 0 ≤ B) (ha : B * log 2 ≤ A) (p : ℕ) :
    P.sliceMass U (localized (P.admissible hK) Δ p Z) ≤ shellMass U p A Z := by
  refine (c.slice_sum (Finset.Icc 1 p) (fun j => layer (P.admissible hK) Δ j (Z j))).trans ?_
  refine Finset.sum_le_sum fun j _ => (c.slice_layer hK hb hB _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _)
    (slice_nonneg ..)

theorem pure_size (c : Clip P U) {z : ℂ} (ha : ‖z‖ ≤ A) (p : ℕ) :
    P.sliceMass U (pureWave p z Z) ≤ shellMass U p A Z := by
  refine (c.slice_sum (Finset.Icc 1 p) (fun j => z^j • Z j)).trans ?_
  unfold shellMass amount
  refine Finset.sum_le_sum fun j _ => ?_
  change P.sliceMass U (z^j • Z j) ≤ A^j * P.sliceMass U (Z j)
  rw [← c.exact_norm,← c.exact_norm,Clip.apply,map_smul,norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha _) (norm_nonneg _)


theorem plain_size {u : P.Paths G K (domain ε) m}
    (hL : 1 ≤ L) (hJ : ∀ t : P.Time, (t:ℝ) ∈ P.J → S.lam t ≤ L)
    {a d : ℝ} (hi : P.sliceMass P.I u ≤ a) (hj : P.sliceMass P.J u ≤ d) :
    ‖S.toPlain u‖ ≤ S.maxScale^m * P.re * a + L^m * P.r₀ * d := by
  have h₁ := zero_lt_one.trans_le hL
  have h₂ := P.rpos
  refine (Window.cover S u).trans (add_le_add ?_ ?_)
  · exact ((Window.early P).ordinary_le_view S u).trans
      (((Window.early P).view_le S S.large (fun t _ => S.upper t) u).trans
        (mul_le_mul_of_nonneg_left hi (mul_nonneg (pow_nonneg S.nonneg _) P.re_pos.le)))
  · exact ((Window.late P).ordinary_le_view S u).trans
      (((Window.late P).view_le S hL hJ u).trans (mul_le_mul_of_nonneg_left hj (by positivity)))


theorem waves_small (hb : CutBound G Δ 0 m K P.base B b)
    (hB : 0 ≤ B) (ha : B * log 2 ≤ A) (hA : 1 ≤ A)
    (hL : 1 ≤ L) (hJ : ∀ t : P.Time, (t:ℝ) ∈ P.J → S.lam t ≤ L)
    (hs : S.maxScale^m * P.re * shellMass P.I p A Z +
      L^m * P.r₀ * shellMass P.J p A Z ≤ 1/32) :
    ‖S.toPlain (localized (P.admissible hK) Δ p Z)‖ ≤ 1/32 ∧
    ∀ x, ‖S.toPlain (pureWave p (eta G Δ 0 x:ℂ) Z)‖ ≤ 1/32 := by
  refine ⟨(plain_size S hL hJ (localized_size hK Z (Clip.early P) hb hB ha p)
    (localized_size hK Z (Clip.late P) hb hB ha p)).trans hs, ?_⟩
  intro x
  have hz : ‖(eta G Δ 0 x:ℂ)‖ ≤ A := by
    obtain ⟨h₁,h₂⟩ := eta_range G Δ 0 x
    rw [Complex.norm_real,Real.norm_of_nonneg h₁]
    exact h₂.trans hA
  exact (plain_size S hL hJ (pure_size Z (Clip.early P) hz p)
    (pure_size Z (Clip.late P) hz p)).trans hs

end GsqgSingular.LateStart
