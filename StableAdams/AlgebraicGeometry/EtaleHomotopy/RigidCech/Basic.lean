module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Simplicial
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid Cech etale type
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

/-- The connected-components functor on schemes. -/
noncomputable def pi0 : Scheme.{u} ⥤ Type u where
  obj X := _root_.ConnectedComponents X
  map f := TypeCat.ofHom f.continuous.connectedComponentsMap
  map_id X := by
    ext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_comp f g := by
    ext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

/-- The diagonal of a bisimplicial object. -/
def bisimplicialDiag {C : Type*} [Category C] :
    (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ C) ⥤ (SimplexCategoryᵒᵖ ⥤ C) :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

variable {Ω : Type u} [Field Ω]

namespace RigidCover

variable {X Y : Scheme.{u}}

/-- The structure map of the total space of a rigid cover. -/
noncomputable def totalMap (A : RigidCover Ω X) : A.total ⟶ X :=
  Sigma.desc fun x => (A.nbhd x).p

@[reassoc (attr := simp)]
lemma ι_totalMap (A : RigidCover Ω X) (x) :
    Sigma.ι (fun x => (A.nbhd x).U) x ≫ A.totalMap = (A.nbhd x).p :=
  Sigma.ι_desc _ _

/-- The map of total spaces induced by a map over `f`. -/
noncomputable def HomOver.total {f : X ⟶ Y} {A : RigidCover Ω X} {B : RigidCover Ω Y}
    (φ : HomOver f A B) : A.total ⟶ B.total :=
  Sigma.desc fun x => φ.a x ≫ Sigma.ι (fun y => (B.nbhd y).U) (x ≫ f)

@[reassoc (attr := simp)]
lemma ι_HomOver_total {f : X ⟶ Y} {A : RigidCover Ω X} {B : RigidCover Ω Y}
    (φ : HomOver f A B) (x) :
    Sigma.ι (fun x => (A.nbhd x).U) x ≫ φ.total =
      φ.a x ≫ Sigma.ι (fun y => (B.nbhd y).U) (x ≫ f) :=
  Sigma.ι_desc _ _

@[reassoc (attr := simp)]
lemma HomOver.total_totalMap {f : X ⟶ Y} {A : RigidCover Ω X} {B : RigidCover Ω Y}
    (φ : HomOver f A B) : φ.total ≫ B.totalMap = A.totalMap ≫ f := by
  ext x; simp [φ.w]

/-- The map of total spaces induced by a map in `RC(X)`. -/
noncomputable def totalHom {A B : RigidCover Ω X} (h : A ⟶ B) : A.total ⟶ B.total :=
  Sigma.desc fun x => h.a x ≫ Sigma.ι (fun y => (B.nbhd y).U) x

@[reassoc (attr := simp)]
lemma ι_totalHom {A B : RigidCover Ω X} (h : A ⟶ B) (x) :
    Sigma.ι (fun x => (A.nbhd x).U) x ≫ totalHom h = h.a x ≫ Sigma.ι (fun y => (B.nbhd y).U) x :=
  Sigma.ι_desc _ _

@[reassoc (attr := simp)]
lemma totalHom_totalMap {A B : RigidCover Ω X} (h : A ⟶ B) :
    totalHom h ≫ B.totalMap = A.totalMap := by
  ext x; simp

@[simp] lemma totalHom_id (A : RigidCover Ω X) : totalHom (𝟙 A) = 𝟙 _ := by
  ext x; simp

@[simp] lemma totalHom_comp {A B C : RigidCover Ω X} (f : A ⟶ B) (g : B ⟶ C) :
    totalHom (f ≫ g) = totalHom f ≫ totalHom g := by
  ext x; simp

@[reassoc (attr := simp)]
lemma transport_ι (A : RigidCover Ω X) {x y : Spec (.of Ω) ⟶ X} (h : x = y) :
    A.transport h ≫ Sigma.ι (fun z => (A.nbhd z).U) y = Sigma.ι (fun z => (A.nbhd z).U) x := by
  subst h; simp [transport]

/-- A component of a map over `k` followed by its summand inclusion is determined by any
pointed map over `k` into the summand of an equal index. -/
lemma HomOver.a_ι_eq {k : X ⟶ Y} {A : RigidCover Ω X} {B : RigidCover Ω Y}
    (χ : HomOver k A B) (x) {y} (h : y = x ≫ k) (m : (A.nbhd x).U ⟶ (B.nbhd y).U)
    (hm : m ≫ (B.nbhd y).p = (A.nbhd x).p ≫ k) (pm : (A.nbhd x).u ≫ m = (B.nbhd y).u) :
    χ.a x ≫ Sigma.ι (fun z => (B.nbhd z).U) (x ≫ k) = m ≫ Sigma.ι (fun z => (B.nbhd z).U) y := by
  subst h
  rw [SepEtaleNbhd.hom_eq _ _ k (χ.a x) m (χ.w x) hm (χ.pt x) pm]

end RigidCover

namespace SimplicialRigidCover

variable {X : SimplicialObject Scheme.{u}}

/-- The degreewise total-space arrows `U_n ⟶ X_n` of a simplicial rigid cover. -/
noncomputable def arrows (S : SimplicialRigidCover Ω X) : SimplexCategoryᵒᵖ ⥤ Arrow Scheme.{u} where
  obj n := Arrow.mk (S.cover n.unop).totalMap
  map β := Arrow.homMk (S.str β.unop).total (X.map β) (by simp)
  map_id n := by
    refine Arrow.hom_ext _ _ (Sigma.hom_ext _ _ fun x => ?_) (by simp)
    simp only [Arrow.homMk_left, Arrow.id_left]
    rw [RigidCover.ι_HomOver_total]
    refine (RigidCover.HomOver.a_ι_eq _ x (by simp) (𝟙 _) (by simp) (by simp)).trans ?_
    simp
  map_comp {l m n} β γ := by
    refine Arrow.hom_ext _ _ (Sigma.hom_ext _ _ fun x => ?_) (by simp)
    simp only [Arrow.homMk_left, Arrow.comp_left]
    rw [RigidCover.ι_HomOver_total, RigidCover.ι_HomOver_total_assoc,
      RigidCover.ι_HomOver_total]
    refine (RigidCover.HomOver.a_ι_eq _ x (by simp)
      ((S.str β.unop).a x ≫ (S.str γ.unop).a _) (by
        rw [Category.assoc, (S.str γ.unop).w, reassoc_of% (S.str β.unop).w]; simp)
        (by simp [reassoc_of% (S.str β.unop).pt,
      (S.str γ.unop).pt])).trans (Category.assoc _ _ _)

/-- The natural transformation of arrows induced by a map of simplicial rigid covers. -/
noncomputable def arrowsMap {S T : SimplicialRigidCover Ω X} (h : S ⟶ T) : S.arrows ⟶ T.arrows where
  app n := Arrow.homMk (RigidCover.totalHom (h.app n.unop)) (𝟙 _) (by simp [arrows])
  naturality {m n} β := by
    refine Arrow.hom_ext _ _ (Sigma.hom_ext _ _ fun x => ?_) (by simp [arrows])
    simp only [arrows, Arrow.homMk_left, Arrow.comp_left]
    rw [RigidCover.ι_HomOver_total_assoc, RigidCover.ι_totalHom,
      RigidCover.ι_totalHom_assoc, RigidCover.ι_HomOver_total]
    have := SepEtaleNbhd.hom_eq _ _ (X.map β) ((S.str β.unop).a x ≫ (h.app _).a _)
      ((h.app _).a x ≫ (T.str β.unop).a x)
      (by rw [Category.assoc, RigidCover.Hom.w]; exact (S.str β.unop).w x)
      (by rw [Category.assoc, (T.str β.unop).w, RigidCover.Hom.w_assoc]; rfl) (by simp [reassoc_of% (S.str β.unop).pt])
      (by simp [(T.str β.unop).pt])
    rw [← Category.assoc, this, Category.assoc]

/-- The functor sending a simplicial rigid cover to its arrows. -/
noncomputable def arrowsFunctor :
    SimplicialRigidCover Ω X ⥤ (SimplexCategoryᵒᵖ ⥤ Arrow Scheme.{u}) where
  obj := arrows
  map := arrowsMap
  map_id S := NatTrans.ext (funext fun n =>
    Arrow.hom_ext _ _ (by simp [arrowsMap]; rfl) (by simp [arrowsMap]; rfl))
  map_comp f g := NatTrans.ext (funext fun n =>
    Arrow.hom_ext _ _ (by simp [arrowsMap]; rfl) (by simp [arrowsMap]; rfl))

variable (Ω X) in
/-- `X_ret : RC(X_•) ⥤ sSet`, the diagonal of the
bisimplicial scheme of Cech nerves of the total covers, followed by `π₀`. -/
noncomputable def rigidCechType : SimplicialRigidCover Ω X ⥤ SSet.{u} :=
  arrowsFunctor ⋙ (Functor.whiskeringRight _ _ _).obj SimplicialObject.cechNerve ⋙
    bisimplicialDiag ⋙ (Functor.whiskeringRight _ _ _).obj pi0

/-- The degree-`k` simplices of the rigid Cech type are the connected components of the
`(k+1)`-fold fiber power of the degree-`k` total cover. -/
theorem rigidCechType_obj (S : SimplicialRigidCover Ω X) (k : ℕ) :
    ((rigidCechType Ω X).obj S).obj (op ⦋k⦌) =
      _root_.ConnectedComponents ↥(widePullback (C := Scheme.{u}) (X.obj (op ⦋k⦌))
        (fun _ : Fin (k + 1) => (S.cover ⦋k⦌).total) fun _ => (S.cover ⦋k⦌).totalMap) :=
  rfl

end SimplicialRigidCover

end StableAdams.AlgebraicPermutativeCategories
