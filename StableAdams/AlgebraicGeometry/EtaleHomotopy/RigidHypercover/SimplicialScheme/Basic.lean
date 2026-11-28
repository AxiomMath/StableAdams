module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Cofiltered
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.MapOver
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.CommonRefinementUniversal
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.CanonicalTerminal
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed rigid hypercoverings of simplicial schemes

Following Isaksen (math/0106158, Def. 6.3), a rigid hypercovering of a simplicial scheme `X_•`
consists of a rigid hypercovering `U_n` of each `X_n` together with rigid maps
`U_n ⟶ U_m` over `X(α) : X_n ⟶ X_m` for every `α : [m] ⟶ [n]`. Here every `U_n` is required to
be pointed (degeneracies send marks to marks; see `proposals/HRR-existence-roadmap.md` for why the
pointed condition is needed in the fixed-`Ω` model). The horizontal maps are unique, so they
compose coherently (`SimplicialRigidHypercover.bisimplicial` is a strict bisimplicial scheme).

`HRRₚ(X_•)` (`SimplicialRigidHypercover Ω X`) is thin, nonempty (degreewise canonical rigid
hypercoverings, `canonical`) and cofiltered (degreewise common refinements, `inter`), for every
simplicial scheme with locally noetherian terms. The rigid hypercover type is
`hyperType Ω X : HRRₚ(X_•) ⥤ SSet`, `U ↦ diag π₀(U_{•,•})`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω]

namespace RigidHypercover.MapOver

variable {X Y : Scheme.{u}} {T : RigidHypercover Ω Y} {R : RigidHypercover Ω X}

/-- Transport of a rigid map along an equality of base maps. -/
def congr {f f' : Y ⟶ X} (h : f = f') (φ : MapOver f T R) : MapOver f' T R where
  ψ := φ.ψ
  hover n := (φ.hover n).trans (by rw [h])
  marks := φ.marks

lemma ψ_eq {f f' : Y ⟶ X} (h : f = f') (φ : MapOver f T R) (φ' : MapOver f' T R) :
    φ.ψ = φ'.ψ := by
  subst h
  rw [Subsingleton.elim φ φ']

end RigidHypercover.MapOver

variable (Ω) in
/-- **A pointed rigid hypercovering of a simplicial scheme** (Isaksen, Def. 6.3). -/
structure SimplicialRigidHypercover (X : SimplicialObject Scheme.{u}) where
  /-- The rigid hypercovering of each term. -/
  hc : ∀ n : SimplexCategory, RigidHypercover Ω (X.obj (op n))
  pointed : ∀ n, (hc n).Pointed
  /-- The horizontal rigid maps. -/
  str : ∀ {m n : SimplexCategory} (α : m ⟶ n), RigidHypercover.MapOver (X.map α.op) (hc n) (hc m)

namespace SimplicialRigidHypercover

variable {X : SimplicialObject Scheme.{u}}

/-- Maps: degreewise maps of rigid hypercoverings (compatibility with the horizontal maps is
automatic by uniqueness of rigid maps). -/
structure Hom (S S' : SimplicialRigidHypercover Ω X) where
  /-- The components. -/
  c : ∀ n, S.hc n ⟶ S'.hc n

lemma Hom.ext' {S S' : SimplicialRigidHypercover Ω X} (f g : Hom S S') : f = g := by
  cases f
  cases g
  congr
  funext n
  exact Subsingleton.elim _ _

instance : Category (SimplicialRigidHypercover Ω X) where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _⟩
  comp f g := ⟨fun n => f.c n ≫ g.c n⟩
  id_comp _ := Hom.ext' _ _
  comp_id _ := Hom.ext' _ _
  assoc _ _ _ := Hom.ext' _ _

instance (S S' : SimplicialRigidHypercover Ω X) : Subsingleton (S ⟶ S') :=
  ⟨fun f g => Hom.ext' f g⟩

/-- **The bisimplicial scheme** of a rigid hypercovering of `X_•`. -/
def bisimplicial (S : SimplicialRigidHypercover Ω X) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Scheme.{u} where
  obj n := (S.hc n.unop).W ⋙ Over.forget _
  map {n m} α := (S.str α.unop).ψ
  map_id n := by
    refine (RigidHypercover.MapOver.ψ_eq (by simp) (S.str (𝟙 n.unop))
      (RigidHypercover.MapOver.id (S.hc n.unop))).trans rfl
  map_comp {n m k} α β := by
    exact RigidHypercover.MapOver.ψ_eq (by simp [← Functor.map_comp]) _
      ((S.str α.unop).comp (S.str β.unop))

variable [∀ n, IsLocallyNoetherian (X.obj n)]

variable (Ω X) in
/-- **Degreewise canonical rigid hypercoverings.** -/
def canonical : SimplicialRigidHypercover Ω X where
  hc n := RigidExistence.rigidHypercover Ω (X.obj (op n))
  pointed _ := RigidExistence.rigidHypercover_pointed
  str _ := (RigidHypercover.exists_mapOver_canonical _ RigidExistence.rigidHypercover_pointed).some

instance : Nonempty (SimplicialRigidHypercover Ω X) := ⟨canonical Ω X⟩

/-- **Degreewise common refinements.** -/
def inter (S S' : SimplicialRigidHypercover Ω X) : SimplicialRigidHypercover Ω X where
  hc n := RigidCofiltered.refinement (S.pointed n) (S'.pointed n)
  pointed _ := RigidCofiltered.refinement_pointed _ _
  str α := (RigidHypercover.exists_mapOver_refinement
    (RigidCofiltered.refinement_pointed _ _) (S.pointed _) (S'.pointed _)
    (((RigidHypercover.MapOver.ofHom (RigidCofiltered.toFst (S.pointed _) (S'.pointed _))).comp
      (S.str α)).congr (Category.id_comp _))
    (((RigidHypercover.MapOver.ofHom (RigidCofiltered.toSnd (S.pointed _) (S'.pointed _))).comp
      (S'.str α)).congr (Category.id_comp _))).some

/-- The projections of the common refinement. -/
def interFst (S S' : SimplicialRigidHypercover Ω X) : inter S S' ⟶ S :=
  ⟨fun n => RigidCofiltered.toFst (S.pointed n) (S'.pointed n)⟩

/-- The projections of the common refinement. -/
def interSnd (S S' : SimplicialRigidHypercover Ω X) : inter S S' ⟶ S' :=
  ⟨fun n => RigidCofiltered.toSnd (S.pointed n) (S'.pointed n)⟩

/-- **`HRRₚ(X_•)` is cofiltered** for every simplicial scheme with locally noetherian terms. -/
instance isCofiltered : IsCofiltered (SimplicialRigidHypercover Ω X) where
  cone_objs S S' := ⟨inter S S', interFst S S', interSnd S S', trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := inferInstance
/-- The map of bisimplicial schemes induced by a map of rigid hypercoverings. -/
def bisimplicialMap {S S' : SimplicialRigidHypercover Ω X} (f : S ⟶ S') :
    bisimplicial S ⟶ bisimplicial S' where
  app n := Functor.whiskerRight (f.c n.unop).f (Over.forget _)
  naturality {n m} α := RigidHypercover.MapOver.ψ_eq (by simp)
    ((S.str α.unop).comp (RigidHypercover.MapOver.ofHom (f.c m.unop)))
    ((RigidHypercover.MapOver.ofHom (f.c n.unop)).comp (S'.str α.unop))

lemma bisimplicialMap_id (S : SimplicialRigidHypercover Ω X) : bisimplicialMap (𝟙 S) = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  exact RigidHypercover.MapOver.ψ_eq rfl
    (RigidHypercover.MapOver.ofHom (𝟙 (S.hc n.unop))) (RigidHypercover.MapOver.id _)

lemma bisimplicialMap_comp {S S' S'' : SimplicialRigidHypercover Ω X} (f : S ⟶ S') (g : S' ⟶ S'') :
    bisimplicialMap (f ≫ g) = bisimplicialMap f ≫ bisimplicialMap g := by
  apply NatTrans.ext
  funext n
  exact RigidHypercover.MapOver.ψ_eq (Category.id_comp _).symm
    (RigidHypercover.MapOver.ofHom (f.c n.unop ≫ g.c n.unop))
    ((RigidHypercover.MapOver.ofHom (f.c n.unop)).comp
      (RigidHypercover.MapOver.ofHom (g.c n.unop)))

variable (Ω X) in
/-- The bisimplicial scheme functor on `HRRₚ(X_•)`. -/
def bisimplicialFunctor :
    SimplicialRigidHypercover Ω X ⥤ (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Scheme.{u}) where
  obj := bisimplicial
  map := bisimplicialMap
  map_id := bisimplicialMap_id
  map_comp := bisimplicialMap_comp

variable (Ω X) in
/-- **The rigid hypercover type** `U ↦ π₀(diag U_{•,•})` on `HRRₚ(X_•)`. -/
def hyperType : SimplicialRigidHypercover Ω X ⥤ SSet.{u} :=
  bisimplicialFunctor Ω X ⋙ StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag ⋙
    (Functor.whiskeringRight _ _ _).obj StableAdams.AlgebraicPermutativeCategories.pi0

end SimplicialRigidHypercover

end StableAdams.EtaleHomotopyType
