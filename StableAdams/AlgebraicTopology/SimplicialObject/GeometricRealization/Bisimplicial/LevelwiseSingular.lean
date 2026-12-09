module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.RowRealization
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.LevelwiseWeakInvariance
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized levelwise singular sets (`realized-singular-simplicial-space-is-proper`)

For a simplicial space `Z : Δᵒᵖ ⥤ TopCat.{u}`, let `K = R_b Z` (`singBis Z`, `K_{p,q} = (R_b Z_p)_q`)
and `W_n = L_b R_b Z_n` (`singW Z = rowSpace (singBis Z)`):

* `isCGWHSimplicial_singW`, **`isProper_singW`**: `W` is a proper simplicial CGWH space;
* **`counitW Z : W ⟶ Z`**, the actual counit of `sSetTopAdj` levelwise, a levelwise weak homotopy
  equivalence (`isWeak_counitW`);
* **`EZ Z : T(R_b Z) → Q Z`**, `E_Z [σ, u, v] = [σ(v), u]` (`EZ_tmk`), defined as `Q(ε) ∘ (Q W ≅ T K)⁻¹`;
* **`qZ Z = E_Z ∘ d`**, with `q_Z [σ, t] = [σ(t), t]` (`qZ_simplex`);
* naturality of `E` and `q` in maps `Z → Z'` (`EZ_natural`, `qZ_natural`);
* for `Z` proper CGWH, `E_Z` and `q_Z` are weak homotopy equivalences (`isWeak_EZ`, `isWeak_qZ`).

No homotopy inverse of `ε_n` is constructed or claimed.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Topology
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

universe u

namespace StableAdams.SimplicialSpaceRealization

/-- The counit `ε_Y : L_b R_b Y → Y` on a realized singular simplex is evaluation. -/
theorem counit_simplex (Y : TopCat.{u}) {n : ℕ} (σ : (TopCat.toSSet.obj Y) _⦋n⦌)
    (v : stdSimplex ℝ (Fin (n + 1))) :
    sSetTopAdj.counit.app Y (simplex σ v) = Y.toSSetObjEquivSet (op ⦋n⦌) σ v := by
  have h : (TopCat.toSSet.map (sSetTopAdj.counit.app Y)).app (op ⦋n⦌)
      ((sSetTopAdj.unit.app (TopCat.toSSet.obj Y)).app (op ⦋n⦌) σ) = σ := by
    rw [← NatTrans.comp_app_apply, sSetTopAdj.right_triangle_components]
    rfl
  conv_rhs => rw [← h]
  rfl

variable (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u})

/-- `K = R_b Z`, `K_{p,q} = (R_b Z_p)_q`. -/
abbrev singBis : BisSet.{u} := Z ⋙ TopCat.toSSet

/-- `W_n = L_b R_b Z_n`. -/
abbrev singW : SimplexCategoryᵒᵖ ⥤ TopCat.{u} := rowSpace (singBis Z)

theorem isCGWHSimplicial_singW : IsCGWHSimplicial (singW Z) := isCGWHSimplicial_row _

/-- **`W` is proper.** -/
theorem isProper_singW : IsProperSimplicialSpace (singW Z) := isProper_row _

/-- **The actual counit `ε : W ⟶ Z`.** -/
def counitW : singW Z ⟶ Z where
  app n := sSetTopAdj.counit.app (Z.obj n)
  naturality _ _ f := sSetTopAdj.counit.naturality (Z.map f)

/-- **The counit is a levelwise weak homotopy equivalence.** -/
theorem isWeak_counitW (n : SimplexCategoryᵒᵖ) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence ((counitW Z).app n).hom :=
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit (Z.obj n)

variable {Z}

/-- The levelwise singular map of `f : Z ⟶ Z'`. -/
abbrev singMap {Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (f : Z ⟶ Z') : singBis Z ⟶ singBis Z' :=
  Functor.whiskerRight f TopCat.toSSet

variable (Z)

/-- **`E_Z : T(R_b Z) → Q Z`**, `Q(ε)` transported along `Q W ≃ₜ T K`. -/
def EZ : C(T (singBis Z), Q Z) :=
  (map (counitW Z)).comp ((qwHomeo (singBis Z)).symm : C(T (singBis Z), Q (singW Z)))

/-- **`q_Z = E_Z ∘ d : L_b diag(R_b Z) → Q Z`.** -/
def qZ : C(|diag.obj (singBis Z)|, Q Z) :=
  (EZ Z).comp (dHomeo (singBis Z) : C(|diag.obj (singBis Z)|, T (singBis Z)))

variable {Z}

/-- **`E_Z [σ, u, v] = [σ(v), u]`.** -/
theorem EZ_tmk {p q : SimplexCategory} (σ : (TopCat.toSSet.obj (Z.obj (op p))).obj (op q))
    (u : Δ.{u} p) (v : Δ.{u} q) :
    EZ Z (tmk (singBis Z) p q σ u v) =
      mk p ((Z.obj (op p)).toSSetObjEquivSet (op q) σ (SimplexCategory.toTopSet q v)) u := by
  change mk p (sSetTopAdj.counit.app (Z.obj (op p))
    (simplex (n := q.len) σ (SimplexCategory.toTopSet q v))) u = _
  exact congrArg (fun z => mk (Z := Z) p z u)
    (counit_simplex (Z.obj (op p)) (n := q.len) σ (SimplexCategory.toTopSet q v))

/-- **`q_Z [σ, t] = [σ(t), t]`.** -/
theorem qZ_simplex {n : ℕ} (σ : (diag.obj (singBis Z)) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    qZ Z (simplex σ t) =
      mk ⦋n⦌ ((Z.obj (op ⦋n⦌)).toSSetObjEquivSet (op ⦋n⦌) σ t)
        ((SimplexCategory.toTopSet ⦋n⦌).symm t : Δ.{u} ⦋n⦌) := by
  change EZ Z (dHomeo (singBis Z) (simplex σ t)) = _
  rw [dHomeo_simplex]
  exact (EZ_tmk (p := ⦋n⦌) (q := ⦋n⦌) σ _ _).trans
    (congrArg (fun w => mk (Z := Z) ⦋n⦌ ((Z.obj (op ⦋n⦌)).toSSetObjEquivSet (op ⦋n⦌) σ w) _)
      (Homeomorph.apply_symm_apply _ t))

/-- **Naturality of `E`.** -/
theorem EZ_natural {Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (f : Z ⟶ Z') (y : T (singBis Z)) :
    EZ Z' (Tmap (singMap f) y) = map f (EZ Z y) := by
  obtain ⟨p, q, σ, u, v, rfl⟩ := tmk_surjective y
  rw [Tmap_tmk]
  erw [EZ_tmk, EZ_tmk]
  rfl

/-- **Naturality of `q`.** -/
theorem qZ_natural {Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (f : Z ⟶ Z')
    (x : |diag.obj (singBis Z)|) :
    qZ Z' (SSet.toTop.map (diag.map (singMap f)) x) = map f (qZ Z x) := by
  change EZ Z' (dHomeo _ (SSet.toTop.map (diag.map (singMap f)) x)) = map f (EZ Z (dHomeo _ x))
  rw [dHomeo_natural, EZ_natural]

variable (hZ : IsCGWHSimplicial Z) (hP : IsProperSimplicialSpace Z)

include hZ hP in
/-- **For proper CGWH `Z`, `E_Z` is a weak homotopy equivalence.** -/
theorem isWeak_EZ : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (EZ Z) :=
  isWeak_comp (isWeak_map_of_levelwise (counitW Z) (isCGWHSimplicial_singW Z) hZ
    (isProper_singW Z) hP (isWeak_counitW Z)) (isWeak_of_homeomorph (qwHomeo (singBis Z)).symm)

include hZ hP in
/-- **For proper CGWH `Z`, `q_Z` is a weak homotopy equivalence.** -/
theorem isWeak_qZ : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (qZ Z) :=
  isWeak_comp (isWeak_EZ hZ hP) (isWeak_of_homeomorph (dHomeo (singBis Z)))

end StableAdams.SimplicialSpaceRealization
