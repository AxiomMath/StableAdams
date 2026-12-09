module

public import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.ClosedHEPUnit
public import Mathlib.Topology.Algebra.Group.Units
public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.TopologicalGroup
public import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.EvenRing
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.PowerMap
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.KernelRestriction
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomologyInvariance
import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.CharacterScalar
import StableAdams.AlgebraicTopology.SingularHomology.Degree.ComplexUnits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic normalizer power and rational restriction to its torus

The analytic part of the Adams operation in Kitchloo, Remark 24,
acts by coordinatewise powers with the permutation unchanged. Restriction
to the diagonal torus coordinates detects its rational cohomology map.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.BorelGroups StableAdams.ConnectiveComplexKTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare

private abbrev analyticTorus (n : ℕ) := Fin n → ℂˣ
private abbrev analyticNormalizer (n : ℕ) := Wreath n ℂˣ

local instance : FirstCountableTopology ℂˣ :=
  polarHomeomorph.isEmbedding.firstCountableTopology

local instance (n : ℕ) : FirstCountableTopology (analyticNormalizer n) :=
  (wreathHomeomorphProd (n := n) (G := ℂˣ)).isEmbedding.firstCountableTopology

private abbrev analyticPerm (n : ℕ) : analyticNormalizer n →* Equiv.Perm (Fin n) :=
  SemidirectProduct.rightHom

private abbrev analyticSection (n : ℕ) : Equiv.Perm (Fin n) →* analyticNormalizer n :=
  SemidirectProduct.inr

private abbrev analyticIncl (n : ℕ) : analyticTorus n →* analyticNormalizer n :=
  SemidirectProduct.inl

private theorem continuous_analyticIncl (n : ℕ) : Continuous (analyticIncl n) :=
  continuous_induced_rng.2 (continuous_id.prodMk continuous_const)

private theorem continuous_analyticPerm (n : ℕ) : Continuous (analyticPerm n) :=
  continuous_snd.comp (wreathHomeomorphProd (n := n) (G := ℂˣ)).continuous

private def analyticTorusKernelEquiv (n : ℕ) : analyticTorus n ≃* (analyticPerm n).ker where
  toFun t := ⟨analyticIncl n t, rfl⟩
  invFun a := a.val.left
  left_inv _ := rfl
  right_inv a := Subtype.ext <| SemidirectProduct.ext rfl
    (MonoidHom.mem_ker.mp a.property).symm
  map_mul' t u := Subtype.ext (map_mul (analyticIncl n) t u)

/-- The bar of the analytic coordinatewise power on the complex torus. -/
def analyticTorusBarPower (n q : ℕ) : singBar (analyticTorus n) ⟶ singBar (analyticTorus n) :=
  singBarMap (powMonoidHom q) (continuous_pow q)

/-- The analytic Adams map on the selected bar of the actual semidirect normalizer. -/
def analyticNormalizerBarPower (n q : ℕ) :
    singBar (analyticNormalizer n) ⟶ singBar (analyticNormalizer n) :=
  singBarMap (normalizerMap (adamsTop q)) (continuous_normalizerMap _ (continuous_pow q))

/-- The selected bar of the torus inclusion in the analytic normalizer. -/
def analyticTorusInclBar (n : ℕ) : singBar (analyticTorus n) ⟶ singBar (analyticNormalizer n) :=
  singBarMap (analyticIncl n) (continuous_analyticIncl n)

/-- The analytic torus inclusion intertwines the actual powers before rationalization. -/
theorem analyticTorusInclBar_power (n q : ℕ) :
    analyticTorusInclBar n ≫ analyticNormalizerBarPower n q =
      analyticTorusBarPower n q ≫ analyticTorusInclBar n := by
  unfold analyticTorusInclBar analyticNormalizerBarPower analyticTorusBarPower
  rw [← singBarMap_comp, ← singBarMap_comp]
  exact singBarMap_congr (MonoidHom.ext fun _ => rfl) _ _

/-- Restriction to the analytic torus detects rational cohomology of the analytic
normalizer by the split finite permutation quotient. -/
theorem HQmap_analyticTorusInclBar_injective (n d : ℕ) :
    Function.Injective (HQmap (analyticTorusInclBar n) d).hom := by
  let e := analyticTorusKernelEquiv n
  have he : Continuous e := (continuous_analyticIncl n).subtype_mk _
  have hei : Continuous e.symm := continuous_fst.comp
    ((wreathHomeomorphProd (n := n) (G := ℂˣ)).continuous.comp continuous_subtype_val)
  let E := singBarIsoOfMulEquiv e he hei
  have h : analyticTorusInclBar n = E.hom ≫ resMap (analyticPerm n) := by
    change singBarMap (analyticIncl n) (continuous_analyticIncl n) =
      singBarMap e.toMonoidHom he ≫ singBarMap (analyticPerm n).ker.subtype continuous_subtype_val
    rw [← singBarMap_comp]
    exact singBarMap_congr (MonoidHom.ext fun _ => rfl) _ _
  rw [h, HQmap_comp]
  intro a b hab
  apply HQmap_res_injective (analyticPerm n) (continuous_analyticPerm n)
    (analyticSection n) (fun _ => rfl) d
  have hinj : Function.Injective (HQmap E.hom d).hom := by
    intro x y hxy
    have hmap := congrArg (HQmap E.inv d).hom hxy
    change (HQmap E.hom d ≫ HQmap E.inv d) x = (HQmap E.hom d ≫ HQmap E.inv d) y at hmap
    rwa [← HQmap_comp, Iso.inv_hom_id, HQmap_id] at hmap
  exact hinj hab

private def radialTorusHom (n : ℕ) : TorusN n →* analyticTorus n :=
  MonoidHom.compLeft Radial.incl (Fin n)

private theorem continuous_radialTorusHom (n : ℕ) : Continuous (radialTorusHom n) :=
  continuous_pi fun i => Radial.continuous_incl.comp (continuous_apply i)

/-- Inclusion of the coordinatewise compact circle torus into the analytic torus. -/
def radialTorusBar (n : ℕ) : BT n ⟶ singBar (analyticTorus n) :=
  singBarMap (radialTorusHom n) (continuous_radialTorusHom n)

/-- The same radial inclusion intertwines the two literal power homomorphisms. -/
theorem radialTorusBar_power (n q : ℕ) :
    radialTorusBar n ≫ analyticTorusBarPower n q = torusBarPower n q ≫ radialTorusBar n := by
  unfold radialTorusBar analyticTorusBarPower torusBarPower
  rw [← singBarMap_comp, ← singBarMap_comp]
  apply singBarMap_congr
  apply MonoidHom.ext
  intro t
  funext i
  exact (map_pow Radial.incl (t i) q).symm

/-- The compact torus bar detects all rational classes on the complex torus bar. -/
theorem HQmap_radialTorusBar_injective (n d : ℕ) :
    Function.Injective (HQmap (radialTorusBar n) d).hom := by
  let : LocallyCompactSpace ℂˣ := units_locallyCompact_of_open
  have h : IsIso (SSet.homologyMap (radialTorusBar n) ratCoeff d) :=
    isIso_homologyMap_singBarMap_of_homotopyEquiv (radialTorusHom n)
      (continuous_radialTorusHom n)
      (ContinuousMap.HomotopyEquiv.piCongrRight fun _ => StableAdams.SuspendedPowerMapDegree.circleUnitsHomotopyEquiv)
      (fun _ => rfl) d
  intro a b hab
  apply cohomology_ext_of_pairQ
  intro z
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso
    (SSet.homologyMap (radialTorusBar n) ratCoeff d)).2 z
  rw [← hw, ← HoMap_eq_homologyMap, pairQ_push, pairQ_push, hab]

private theorem powerScalar_of_restrict {X Y : SSet.{0}} (i : X ⟶ Y)
    (f : X ⟶ X) (g : Y ⟶ Y) (square : i ≫ g = f ≫ i) (d : ℕ) (c : ℚ)
    (hinj : Function.Injective (HQmap i d).hom)
    (hf : ∀ x, HQmap f d x = c • x) (x : HQ Y d) :
    HQmap g d x = c • x := by
  apply hinj
  change HQmap i d (HQmap g d x) = HQmap i d (c • x)
  rw [← ConcreteCategory.comp_apply, ← HQmap_comp, square, HQmap_comp,
    ConcreteCategory.comp_apply, hf, map_smul]

/-- The power acts on rational degree $2k$ of the complex torus bar by $q^k$. -/
theorem HQmap_analyticTorusBarPower_even (n q k : ℕ) (x : HQ (singBar (analyticTorus n)) (2 * k)) :
    HQmap (analyticTorusBarPower n q) (2 * k) x = (q : ℚ) ^ k • x :=
  powerScalar_of_restrict (radialTorusBar n) _ _ (radialTorusBar_power n q) _
    _ (HQmap_radialTorusBar_injective n _) (HQmap_torusBarPower_even n q k) x

/-- The actual analytic normalizer powers act on rational degree $2k$ by $q^k$. -/
theorem HQmap_analyticNormalizerBarPower_even (n q k : ℕ)
    (x : HQ (singBar (analyticNormalizer n)) (2 * k)) :
    HQmap (analyticNormalizerBarPower n q) (2 * k) x = (q : ℚ) ^ k • x :=
  powerScalar_of_restrict (analyticTorusInclBar n) _ _ (analyticTorusInclBar_power n q)
    _ _ (HQmap_analyticTorusInclBar_injective n _) (HQmap_analyticTorusBarPower_even n q k) x

end StableAdams.ArithmeticFractureSquare
