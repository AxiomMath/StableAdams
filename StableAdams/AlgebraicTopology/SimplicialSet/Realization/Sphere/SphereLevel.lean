module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.SmashPower
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized sphere levels: circle specialization and the universe-zero Tau Ceti sphere

* `sphereLevelHomeo_simplex_mk` — on generators, `|[f]|(t) ↦ powMk (circleRealHomeoU ∘ |f ·|(t))`;
* `portSphereIso n : (PointedSSet.circle.smashPow (Fin n)).right ≅ toSSet.obj (circlePow.{0} n)` —
  the Tau Ceti sphere level is the retained universe-zero level, along `SymSp.ptCircleIso`;
* `portSphereLevelHomeo n : |(circle.smashPow (Fin n)).right| ≃ₜ TopSp.powObj circle.{0} (Fin n)`,
  sending `|smashPowMk f|(t)` to `powMk (SimplicialCircleRealization.circleRealizationHomeo ∘ |f ·|(t))` and commuting
  with the coordinate permutations `smashPowReindex`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

universe u

namespace StableAdams.SectionedFibrationClassification.RealizedSmashPower

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.TopSp
open StableAdams.GammaSpaceHomotopyTheory.CircleRealization StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-! ### The circle at universe `u` -/

/-- A simplex of the underlying simplicial set, viewed as a pointed simplex. -/
def unsx {X : PtSSet.{u}} {m : ℕ} (a : (toSSet.obj X) _⦋m⦌) : X.obj (op ⦋m⦌) := a

@[simp] lemma sx_unsx {X : PtSSet.{u}} {m : ℕ} (a : (toSSet.obj X) _⦋m⦌) : sx (unsx a) = a := rfl

lemma sphereLevelHomeo_eq (n : ℕ) :
    sphereLevelHomeo.{u} n =
      realizedPowHomeo ptCircle.{u} circleRealHomeoU.{u} circleRealHomeoU_realBase n := rfl

/-- The generator formula for the realized sphere levels. -/
theorem sphereLevelHomeo_simplex_mk (n : ℕ) {m : ℕ} (f : Fin n → ptCircle.{u}.obj (op ⦋m⦌))
    (t : stdSimplex ℝ (Fin (m + 1))) :
    sphereLevelHomeo.{u} n (simplex (gen ptCircle f) t) =
      powMk (fun i => circleRealHomeoU.{u} (simplex (sx (f i)) t)) :=
  realizedPowHomeo_simplex_mk _ _ _ n f t

/-! ### The universe-zero Tau Ceti sphere -/

/-- The underlying simplicial set of `toSimplicialPointed`-style objects: `forget Pointed` and
`StableAdams.GammaSpaceHomotopyTheory`'s `forgetPt` agree. -/
def forgetCmp (Y : PtSSet.{0}) : Y ⋙ forget Pointed.{0} ≅ toSSet.obj Y :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- **The Tau Ceti sphere level is the retained level**: `(circle.smashPow (Fin n)).right ≅
toSSet (ptCircle.{0}^{∧n})`, along the circle comparison `SymSp.ptCircleIso`. -/
noncomputable def portSphereIso (n : ℕ) :
    (PointedSSet.circle.smashPow (Fin n)).right ≅ toSSet.obj (circlePow.{0} n) :=
  forgetCmp _ ≪≫ toSSet.mapIso
    (Functor.isoWhiskerRight SymSp.ptCircleIso.symm (Pointed.smashPowFunctor (Fin n)))

lemma portSphereIso_hom_smashPowMk (n : ℕ) {m : ℕ}
    (f : Fin n → PointedSSet.circle.right.obj (op ⦋m⦌)) :
    (portSphereIso n).hom.app _ (PointedSSet.smashPowMk f) =
      gen ptCircle.{0} (fun i => unsx (SymSp.circleIsoSSet.hom.app _ (f i))) := by
  change (Pointed.smashPow.map (Fin n) (SymSp.ptCircleIso.inv.app (op ⦋m⦌))).toFun
    (Pointed.smashPow.mk (X := Pointed.of (PointedSSet.circle.point (op ⦋m⦌))) f) = _
  exact Pointed.smashPow.map_mk _ _

lemma portSphereIso_hom_point (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (portSphereIso n).hom.app k ((PointedSSet.circle.smashPow (Fin n)).point k) =
      ((circlePow.{0} n).obj k).point := by
  change (Pointed.smashPow.map (Fin n) (SymSp.ptCircleIso.inv.app k)).toFun
    ((PointedSSet.circle.smashPow (Fin n)).point k) = _
  exact Pointed.Hom.map_point _

/-- **The realized Tau Ceti sphere level**: `|(S¹)^{∧n}| ≃ₜ C_t^{∧n}` at universe `0`
(`SymSp.Sph n = PointedSSet.circle.smashPow (Fin n)`, `TopSp.Sph n = powObj circle (Fin n)`). -/
noncomputable def portSphereLevelHomeo (n : ℕ) :
    |(PointedSSet.circle.smashPow (Fin n)).right| ≃ₜ powObj PtCGWH.circle.{0} (Fin n) :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (portSphereIso n))).trans (sphereLevelHomeo.{0} n)

lemma portSphereLevelHomeo_apply (n : ℕ) (z : |(PointedSSet.circle.smashPow (Fin n)).right|) :
    portSphereLevelHomeo n z = sphereLevelHomeo.{0} n (SSet.toTop.map (portSphereIso n).hom z) :=
  rfl

/-- On generators, through Mathlib's `SSet.S1` and `SimplicialCircleRealization.circleRealizationHomeo`. -/
theorem portSphereLevelHomeo_simplex_mk (n : ℕ) {m : ℕ}
    (f : Fin n → PointedSSet.circle.right.obj (op ⦋m⦌)) (t : stdSimplex ℝ (Fin (m + 1))) :
    portSphereLevelHomeo n (simplex (PointedSSet.smashPowMk f) t) =
      powMk (fun i => SimplicialCircleRealization.circleRealizationHomeo (simplex (f i) t)) := by
  rw [portSphereLevelHomeo_apply, simplex_naturality, portSphereIso_hom_smashPowMk,
    sphereLevelHomeo_simplex_mk]
  congr 1
  funext i
  rw [← circleRealHomeoU_zero_S1, simplex_naturality, sx_unsx]

lemma portSphereLevelHomeo_simplex_point (n : ℕ) {m : ℕ} (t : stdSimplex ℝ (Fin (m + 1))) :
    portSphereLevelHomeo n (simplex ((PointedSSet.circle.smashPow (Fin n)).point (op ⦋m⦌)) t) =
      (powObj PtCGWH.circle.{0} (Fin n)).pt := by
  rw [portSphereLevelHomeo_apply, simplex_naturality, portSphereIso_hom_point]
  exact realizedPowHomeo_simplex_point _ _ _ n m t

/-- The coordinate permutations `smashPowReindex e` correspond to `powReindex e`. -/
theorem portSphereLevelHomeo_reindex {n m : ℕ} (e : Fin n ≃ Fin m)
    (z : |(PointedSSet.circle.smashPow (Fin n)).right|) :
    portSphereLevelHomeo m (SSet.toTop.map (PointedSSet.circle.smashPowReindex e).right z) =
      powReindex PtCGWH.circle.{0} e (portSphereLevelHomeo n z) := by
  obtain ⟨k, s, t, rfl⟩ := exists_simplex z
  rw [simplex_naturality]
  induction s using PointedSSet.smashPowMk_induction with
  | point =>
    rw [PointedSSet.app_point, portSphereLevelHomeo_simplex_point, portSphereLevelHomeo_simplex_point,
      map_pt']
  | mk f =>
    rw [PointedSSet.smashPowReindex_app_smashPowMk, portSphereLevelHomeo_simplex_mk,
      portSphereLevelHomeo_simplex_mk, powReindex_mk]
    rfl

end StableAdams.SectionedFibrationClassification.RealizedSmashPower
