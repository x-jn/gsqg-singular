/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphBounds
public import GsqgSingular.EarlyEnergyMaterial

@[expose] public section

/-!
# Full-interval tracking of the prescribed background

The rate uses only the affine drift, the known old velocity and the
principal value of the slow profile. No early terminal solution is needed.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular

namespace EarlyEnergy.Stream

variable {p : Tuning} {s : Stream} {l T : ℝ}

theorem Slow.track_order (h : s.Slow p l T) {n : ℕ} (hn : n ≤ p.m+1)
    (hχ : ContinuousOn s.χ (Icc 0 T)) (hβ : ContinuousOn s.shear (Icc 0 T))
    (hν : ContinuousOn s.ν (Icc 0 T)) (hO : EarlyProfile.Spatial T n s.O) :
    BareGlue.Track T n s.Wb (s.slowTime p l) := by
  have hW : EarlyProfile.Spatial T (n+1) s.Wb := by
    have hm := Nat.succ_le_succ hn
    exact ⟨fun t ht => (h.slow.1 t ht).of_le (by exact_mod_cast hm),
      fun j hj => h.slow.2 j (hj.trans hm)⟩
  have hB := EarlyProfile.background_spatial p.lower p.upper
    (PacketBudget.radius_pos p.α 20 l) hν hW hO
  have hA := EarlyProfile.affine_regular hχ hβ n
  exact ⟨hW,hW.material (hA.add hB),h.slowEq⟩


theorem Slow.track (h : s.Slow p l T)
    (hχ : ContinuousOn s.χ (Icc 0 T)) (hβ : ContinuousOn s.shear (Icc 0 T))
    (hν : ContinuousOn s.ν (Icc 0 T)) (hO : EarlyProfile.Spatial T p.m s.O) :
    BareGlue.Track T p.m s.Wb (s.slowTime p l) :=
  h.track_order (Nat.le_succ p.m) hχ hβ hν hO

theorem Slow.restrict (h : s.Slow p l T) {S : ℝ} (hS : S ≤ T) : s.Slow p l S := by
  have hsub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hS
  have hW : EarlyProfile.Spatial S (p.m+1+1) s.Wb := by
    refine ⟨fun _ ht => h.slow.1 _ (hsub ht),fun n hn => (h.slow.2 n hn).mono ?_⟩
    exact fun _ h => ⟨hsub h.1,h.2⟩
  exact ⟨hW,⟨(EarlyProfile.spatial_iff.mp hW).continuous,
      fun t ht => h.slowRange.range t (hsub ht)⟩,
    fun t ht => h.slowBound t (hsub ht),fun t ht => h.slowEven t (hsub ht),
    fun t ht => h.slowOne t (hsub ht),fun t ht => h.slowZero t (hsub ht),
    fun t ht z => (h.slowEq t (hsub ht) z).mono hsub⟩

end EarlyEnergy.Stream

namespace SlowGraph
open Causal EarlyEnergy PV.Convolution

variable {T α ε H l A B R b lo hi : ℝ} {m a : ℕ}
    {p : Tuning} {P : Profile p.α ε m}

namespace Strip
variable (S : Strip T H l) {hl : 1 ≤ l}

def stream (P : Profile α ε m) (A : ℝ)
    (u : S.Space α ε A hl m) (O Y : Velocity) : EarlyEnergy.Stream where
  χ := TimeChange.longitudinal S.F
  shear := TimeChange.transverse S.F
  ν := S.speed α
  Wb := S.profile P A u
  O := O
  Y := Y

variable {X : C(Time T, PreparedOld.Input p.α B l)}
    {u : S.Space p.α ε A hl m} {O : Velocity}
    (h : S.conclusion P A R b X u)
    (hn : p.m+1+1+1 ≤ m) (hD : P.levelBound (p.m+1+1) ≤ p.D)
    (hR : (S.clock p.α A hl).Reserve 0 m) (hs : 2^m * sizeScale l ≤ 1)
    (hz : sizeScale l ≤ 1/32) (hρ : P.ρ = taper) (hO : S.Agrees A X O)
    (hΞ : 0 < PreparedOld.cutoff p.α A B l)

include h hn hD hR hs hz hρ hO hΞ


theorem stream_slow (Y : Velocity) : (S.stream P A u O Y).Slow p l T := by
  exact ⟨S.spatial h hn hR hs, S.range h, fun t ht =>
    S.supBound h hn hR hs (by omega) hD ht, fun t ht => S.even h ht,
    fun t _ z hzt => S.plateau h hz t z (by linarith),
    fun t _ => S.exterior h hz t, S.transport h hρ hO hΞ⟩

theorem stream_track (hOld : EarlyProfile.Spatial T p.m O) (Y : Velocity) :
    BareGlue.Track T p.m (S.profile P A u) ((S.stream P A u O Y).slowTime p l) :=
  (S.stream_slow h hn hD hR hs hz hρ hO hΞ Y).track
    S.continuous_chi S.shear_continuous (S.speed_continuous p.α) hOld

end Strip

namespace Prepared

variable (h : Prepared P A H B lo hi R a l) (S : Strip T H l)
    (hlo : lo ≤ S.f) (hhi : S.f ≤ hi) (X : C(Time T, PreparedOld.Input p.α B l))
    (hn : p.m+1+1+1 ≤ m) (ha : m ≤ a) (hR : 0 ≤ R)
    (hD : P.levelBound (p.m+1+1) ≤ p.D) (hρ : P.ρ = taper)
    {O : Velocity} (hO : S.Agrees A X O)

include hn ha hR hD hρ hO

theorem stream_slow (Y : Velocity) :
    (S.stream P A (h.solution S hlo hhi X) O Y).Slow p l T :=
  S.stream_slow (h.conclusion S hlo hhi X (le_refl R) (le_refl (a:ℝ)))
    hn hD (h.moment_order S hlo hR ha) h.toReady.derivative_bound
    h.toReady.size_le hρ hO h.scales.pos Y

theorem stream_track (hOld : EarlyProfile.Spatial T p.m O) (Y : Velocity) :
    let s := S.stream P A (h.solution S hlo hhi X) O Y
    BareGlue.Track T p.m s.Wb (s.slowTime p l) :=
  (h.stream_slow S hlo hhi X hn ha hR hD hρ hO Y).track
    S.continuous_chi S.shear_continuous (S.speed_continuous p.α) hOld

end Prepared

end SlowGraph

end GsqgSingular
