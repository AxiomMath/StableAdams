module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Discrete
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.GaloisAction.EtaleType
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.GaloisAction.Equivariance
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The étale types of `Spec k` and of discrete simplicial schemes, functorially

The isomorphisms `etSpecIso` and `etDiscreteIso` identify the poset-model étale types of `Spec k` and of a
discrete simplicial scheme `X_k = ∐_X Spec k` with `C(EGal)` and `C(EGal ⊗ X)`. Here they are made
functorial for the maps `etMap`:

* `holimRestrict_evalH` (generic): over trivial
  thin index categories, restriction followed by evaluation is evaluation followed by the diagram's
  transition map;
* `discMap χ : EGal ⊗ X ⟶ EGal ⊗ Y` for any map `χ` of discrete simplicial schemes (the map
  `tupleMap` under `tupleSSetIso`), and **`etDiscreteIso_natural`**:
  `etMap C χ ≫ etDiscreteIso_Y = etDiscreteIso_X ≫ ulift C(discMap χ)`;
* `egalPost f : EGal ⟶ EGal` (postcomposition of geometric points with `f : Spec k ⟶ Spec k`),
  `retOver_specField` and **`etSpecIso_natural`**:
  `etMap C (const f) ≫ etSpecIso = etSpecIso ≫ ulift C(egalPost f)`; in particular
  `specH_etSpecIso`: the Galois action `specH ρ` on `K = ét_C(Spec k)` is `C(egalAct ρ)`.
-/

universe w v₁ u₁ u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories

namespace PointsToEtaleType

open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.HoLim

section holim

variable {J J' : Type u₁} [Category.{v₁} J] [Category.{v₁} J'] [Unique J] [Quiver.IsThin J]
  [Unique J'] [Quiver.IsThin J']

/-- **Restriction followed by evaluation** over trivial thin index categories. -/
@[reassoc]
theorem holimRestrict_evalH (G : J' ⥤ J) (F : J ⥤ SSet.{w}) :
    holimRestrict G F ≫ evalH (G ⋙ F) =
      evalH F ≫ SSet.uliftFunctor.map (F.map (uMap (G.obj default))) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
  let η' : cyl.{w} (J := J) n.unop ⟶ lift F := η
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (η'.naturality (uMap (G.obj default))) n)
    (gen default n)
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  change (η'.app (G.obj default)).app n
      ((((restrictNerve.{w} G).app default) ▷ SSet.stdSimplex.obj n.unop).app n (gen default n)) =
    ((lift F).map (uMap (G.obj default))).app n ((η'.app default).app n (gen default n))
  refine Eq.trans ?_ h
  congr 1
  exact Prod.ext ((subsingleton_overNerve_obj (G.obj default) n).elim _ _) rfl

end holim

variable {k : Type u} [Field k] [IsAlgClosed k] {Ω : Type u} [Field Ω] (C : SSet.{u} ⥤ SSet.{u})

/-! ### Discrete simplicial schemes -/

variable (Ω) in
/-- The map `EGal ⊗ X ⟶ EGal ⊗ Y` induced by a map of discrete simplicial schemes. -/
noncomputable def discMap {X Y : SSet.{u}} (χ : discreteSimplicial k X ⟶ discreteSimplicial k Y) :
    egal k Ω ⊗ X ⟶ egal k Ω ⊗ Y :=
  (tupleSSetIso X).inv ≫ tupleMap k Ω χ ≫ (tupleSSetIso Y).hom

lemma retOver_discrete_iso {X Y : SSet.{u}} (χ : discreteSimplicial k X ⟶ discreteSimplicial k Y)
    (A : SimplicialRigidCover Ω (discreteSimplicial k X))
    (B : SimplicialRigidCover Ω (discreteSimplicial k Y))
    (h : ∀ n : SimplexCategory, RigidCover.HomOver (χ.app (op n)) (A.cover n) (B.cover n)) :
    SimplicialRigidCover.retOver χ A B h ≫ (rigidCechType_discrete_iso Y B).hom =
      (rigidCechType_discrete_iso X A).hom ≫ discMap Ω χ := by
  rw [rigidCechType_discrete_iso, rigidCechType_discrete_iso, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, retOver_discrete, discMap]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

lemma isOver_discrete_iso {X Y : SSet.{u}} (χ : discreteSimplicial k X ⟶ discreteSimplicial k Y)
    {A : SimplicialRigidCover Ω (discreteSimplicial k X)}
    {B : SimplicialRigidCover Ω (discreteSimplicial k Y)}
    (m : (SimplicialRigidCover.rigidCechType Ω (discreteSimplicial k X)).obj A ⟶
      (SimplicialRigidCover.rigidCechType Ω (discreteSimplicial k Y)).obj B)
    (hm : SimplicialRigidCover.IsOver χ m) :
    m ≫ (rigidCechType_discrete_iso Y B).hom = (rigidCechType_discrete_iso X A).hom ≫ discMap Ω χ := by
  obtain ⟨h, rfl⟩ := hm
  exact retOver_discrete_iso χ A B h

/-- An `IsOver (𝟙 ≫ χ)` map is over `χ`. -/
lemma isOver_of_id_comp {X Y : SimplicialObject Scheme.{u}} {χ : Y ⟶ X}
    {A : SimplicialRigidCover Ω Y} {S : SimplicialRigidCover Ω X}
    {m : (SimplicialRigidCover.rigidCechType Ω Y).obj A ⟶ (SimplicialRigidCover.rigidCechType Ω X).obj S}
    (hm : SimplicialRigidCover.IsOver (𝟙 Y ≫ χ) m) : SimplicialRigidCover.IsOver χ m := by
  obtain ⟨h, rfl⟩ := hm
  exact ⟨fun n => (h n).congr (by simp), SimplicialRigidCover.retOver_eq_of_eq (by simp) _ _ _ _⟩

/-- The transition-then-`β` composite of `etMap` at the unique object is over the base map. -/
lemma isOver_res_betaS {X Y : SimplicialObject Scheme.{u}} [∀ n, IsLocallyNoetherian (Y.obj (op n))]
    (χ : Y ⟶ X) (a : PS Ω X) (b : PS Ω Y) (u : b ⟶ (pullS χ).obj a) :
    SimplicialRigidCover.IsOver χ ((retS Ω Y).map u ≫ (betaS χ).app a) :=
  isOver_of_id_comp (SimplicialRigidCover.IsOver.comp (SimplicialRigidCover.isOver_map _)
    (isOver_betaS χ a))

/-- **`etDiscreteIso` is natural for every map of discrete simplicial schemes.** -/
theorem etDiscreteIso_natural {X Y : SSet.{u}} (χ : discreteSimplicial k X ⟶ discreteSimplicial k Y) :
    etMap C χ ≫ (etDiscreteIso (Ω := Ω) C Y).hom =
      (etDiscreteIso (Ω := Ω) C X).hom ≫ SSet.uliftFunctor.map (C.map (discMap Ω χ)) := by
  have hm := isOver_discrete_iso χ _ (isOver_res_betaS (Ω := Ω) χ default default
    (uMap ((pullS (Ω := Ω) χ).obj default)))
  rw [etMap, etDiscreteIso, etDiscreteIso, Iso.trans_hom, Iso.trans_hom, holimTrivialIso_hom,
    holimTrivialIso_hom, Category.assoc, ← Category.assoc ((holim _).map _), evalH_map,
    Category.assoc, holimRestrict_evalH_assoc]
  simp only [Category.assoc, Functor.mapIso_hom, ← Functor.map_comp, Functor.whiskerRight_app]
  congr 3
  simp only [← Functor.map_comp, Functor.comp_map]
  exact congrArg C.map ((Category.assoc _ _ _).symm.trans hm)

/-- The inverse form of `etDiscreteIso_natural`. -/
theorem etDiscreteIso_inv_natural {X Y : SSet.{u}}
    (χ : discreteSimplicial k X ⟶ discreteSimplicial k Y) :
    (etDiscreteIso (Ω := Ω) C X).inv ≫ etMap C χ =
      SSet.uliftFunctor.map (C.map (discMap Ω χ)) ≫ (etDiscreteIso (Ω := Ω) C Y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, etDiscreteIso_natural]

/-! ### `Spec k` -/

variable (Ω) in
/-- Postcomposition of geometric points with `f : Spec k ⟶ Spec k`, on `EGal`. -/
noncomputable def egalPost (f : Spec (.of k) ⟶ Spec (.of k)) : egal k Ω ⟶ egal k Ω where
  app n := TypeCat.ofHom fun a => ⟨fun j => a.1 j ≫ f, fun _ _ => rfl⟩

/-- **Maps of rigid Čech types of `Spec k` over `f`** are postcomposition with `f`. -/
lemma retOver_specField (f : Spec (.of k) ⟶ Spec (.of k))
    (A B : SimplicialRigidCover Ω (constSpec k))
    (h : ∀ n : SimplexCategory,
      RigidCover.HomOver (((Functor.const SimplexCategoryᵒᵖ).map f).app (op n)) (A.cover n) (B.cover n)) :
    SimplicialRigidCover.retOver ((Functor.const SimplexCategoryᵒᵖ).map f) A B h ≫
        (rigidCechType_specField_iso B).hom = (rigidCechType_specField_iso A).hom ≫ egalPost Ω f := by
  ext n : 2
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  obtain ⟨g, hg, hπ⟩ := SimplicialRigidCover.retOver_app_π ((Functor.const SimplexCategoryᵒᵖ).map f) A B h n
  ext c
  obtain ⟨w, rfl⟩ := _root_.ConnectedComponents.surjective_coe (α := (A.cover ⦋n⦌).fiberPow n) c
  have e1 : ((SimplicialRigidCover.retOver ((Functor.const SimplexCategoryᵒᵖ).map f) A B h ≫
        (rigidCechType_specField_iso B).hom).app (op ⦋n⦌)) (_root_.ConnectedComponents.mk w) =
      (rigidCechType_specField_iso B).hom.app (op ⦋n⦌) (_root_.ConnectedComponents.mk (g w)) := by
    rw [NatTrans.comp_app, hg]
    rfl
  refine e1.trans ?_
  apply Subtype.ext
  funext j
  change (B.cover ⦋n⦌).pi0FiberPowEquiv n (_root_.ConnectedComponents.mk (g w)) j =
    (A.cover ⦋n⦌).pi0FiberPowEquiv n (_root_.ConnectedComponents.mk w) j ≫ f
  simp only [RigidCover.pi0FiberPowEquiv, Equiv.coe_fn_mk, Continuous.connectedComponentsLift_apply_coe]
  change (B.cover ⦋n⦌).idx ((WidePullback.π (fun _ => (B.cover ⦋n⦌).totalMap) j) (g w)) =
    (A.cover ⦋n⦌).idx ((WidePullback.π (fun _ => (A.cover ⦋n⦌).totalMap) j) w) ≫ f
  rw [← Scheme.Hom.comp_apply, hπ, Scheme.Hom.comp_apply, RigidCover.idx_total]
  rfl

lemma isOver_specField (f : Spec (.of k) ⟶ Spec (.of k)) {A B : SimplicialRigidCover Ω (constSpec k)}
    (m : (SimplicialRigidCover.rigidCechType Ω (constSpec k)).obj A ⟶
      (SimplicialRigidCover.rigidCechType Ω (constSpec k)).obj B)
    (hm : SimplicialRigidCover.IsOver ((Functor.const SimplexCategoryᵒᵖ).map f) m) :
    m ≫ (rigidCechType_specField_iso B).hom = (rigidCechType_specField_iso A).hom ≫ egalPost Ω f := by
  obtain ⟨h, rfl⟩ := hm
  exact retOver_specField f A B h

/-- **`etSpecIso` is natural for every endomorphism of `Spec k`.** -/
theorem etSpecIso_natural (f : Spec (.of k) ⟶ Spec (.of k)) :
    etMap (Ω := Ω) C ((Functor.const SimplexCategoryᵒᵖ).map f) ≫ (etSpecIso (Ω := Ω) C).hom =
      (etSpecIso (Ω := Ω) C).hom ≫ SSet.uliftFunctor.map (C.map (egalPost Ω f)) := by
  have hm := isOver_specField f _ (isOver_res_betaS (Ω := Ω) ((Functor.const SimplexCategoryᵒᵖ).map f)
    default default (uMap ((pullS (Ω := Ω) ((Functor.const SimplexCategoryᵒᵖ).map f)).obj default)))
  rw [etMap]
  dsimp only [etSpecIso]
  simp only [Iso.trans_hom, holimTrivialIso_hom]
  erw [Category.assoc, ← Category.assoc ((holim _).map _), evalH_map, Category.assoc,
    holimRestrict_evalH_assoc]
  simp only [Category.assoc, Functor.mapIso_hom, ← Functor.map_comp, Functor.whiskerRight_app]
  congr 3
  simp only [← Functor.map_comp, Functor.comp_map]
  exact congrArg C.map ((Category.assoc _ _ _).symm.trans hm)

/-- **The Galois action on `K = ét_C(Spec k)` is `C(egalAct ρ)`** under `etSpecIso`. -/
theorem specH_etSpecIso (ρ : Gal k) :
    specH Ω C ρ ≫ (etSpecIso (Ω := Ω) C).hom =
      (etSpecIso (Ω := Ω) C).hom ≫ SSet.uliftFunctor.map (C.map (egalAct Ω ρ)) :=
  etSpecIso_natural C (galSpec ρ)

end PointsToEtaleType

end StableAdams.AlgebraicPermutativeCategories
