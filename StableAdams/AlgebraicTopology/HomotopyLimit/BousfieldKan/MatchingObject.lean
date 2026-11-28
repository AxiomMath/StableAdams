module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.ReedyFibrancy
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Fibrant

@[expose] public section

noncomputable section

universe w v₁ u₁

open CategoryTheory MonoidalCategory Opposite Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.Reedy HoLim

variable {I : Type u₁} [Category.{v₁} I] (W : I ⥤ CosimplicialObject SSet.{w})

lemma tupleRel_mapAt {Z Z' : CosimplicialObject SSet.{w}} (e : Z ⟶ Z') (m : ℕ) (l : SimplexCategoryᵒᵖ)
    (t : MatchingTuple (atDegree Z l) m) :
    TupleRel (atDegree Z' l) m (fun j => (e.app ⦋m⦌).app l (t.1 j)) := by
  rcases m with _ | k
  · trivial
  · intro a b hab hb
    have h1 : ((Z'.map (SimplexCategory.σ (⟨a, by omega⟩ : Fin (k + 1)))).app l)
        ((e.app _).app l (t.1 ⟨b, hb⟩)) =
        (e.app _).app l (((Z.map (SimplexCategory.σ (⟨a, by omega⟩ : Fin (k + 1)))).app l) (t.1 ⟨b, hb⟩)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (e.naturality (SimplexCategory.σ
        (⟨a, by omega⟩ : Fin (k + 1)))) l) (t.1 ⟨b, hb⟩)).symm
    have h2 : ((Z'.map (SimplexCategory.σ (⟨b - 1, by omega⟩ : Fin (k + 1)))).app l)
        ((e.app _).app l (t.1 ⟨a, by omega⟩)) =
        (e.app _).app l (((Z.map (SimplexCategory.σ (⟨b - 1, by omega⟩ : Fin (k + 1)))).app l)
          (t.1 ⟨a, by omega⟩)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (e.naturality (SimplexCategory.σ
        (⟨b - 1, by omega⟩ : Fin (k + 1)))) l) (t.1 ⟨a, by omega⟩)).symm
    change ((Z'.map (SimplexCategory.σ (⟨a, by omega⟩ : Fin (k + 1)))).app l)
        ((e.app _).app l (t.1 ⟨b, hb⟩)) =
      ((Z'.map (SimplexCategory.σ (⟨b - 1, by omega⟩ : Fin (k + 1)))).app l)
        ((e.app _).app l (t.1 ⟨a, by omega⟩))
    rw [h1, h2]
    exact congrArg ((e.app _).app l) (t.2 a b hab hb)

/-- The matching tuples of `Z` mapped along `e : Z ⟶ Z'`. -/
def matchingSSetMap {Z Z' : CosimplicialObject SSet.{w}} (e : Z ⟶ Z') (m : ℕ) :
    matchingSSet Z m ⟶ matchingSSet Z' m where
  app l := TypeCat.ofHom fun t => ⟨fun j => (e.app ⦋m⦌).app l (t.1 j), tupleRel_mapAt e m l t⟩
  naturality l l' θ := by
    ext t
    apply Subtype.ext
    funext j
    exact ConcreteCategory.congr_hom ((e.app ⦋m⦌).naturality θ) (t.1 j)

/-- The diagram `i ↦ M^{m+1}(W i)` of matching objects. -/
def matchDiag (m : ℕ) : I ⥤ SSet.{w} where
  obj i := matchingSSet (W.obj i) m
  map g := matchingSSetMap (W.map g) m
  map_id i := by
    ext l t
    apply Subtype.ext
    funext j
    change ((W.map (𝟙 i)).app ⦋m⦌).app l (t.1 j) = t.1 j
    rw [W.map_id]
    rfl
  map_comp g g' := by
    ext l t
    apply Subtype.ext
    funext j
    change ((W.map (g ≫ g')).app ⦋m⦌).app l (t.1 j) = _
    rw [W.map_comp]
    rfl

/-- The matching maps of the `W i`, natural in `i`. -/
def matchNat (m : ℕ) : W.flip.obj ⦋m + 1⦌ ⟶ matchDiag W m where
  app i := matchingMapSSet (W.obj i) m
  naturality i i' g := by
    ext l z
    apply Subtype.ext
    funext j
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((W.map g).naturality
      (SimplexCategory.σ j)) l) z).symm

variable {W} in
lemma tupleRel_eval {m : ℕ} {k : SimplexCategoryᵒᵖ}
    (t : MatchingTuple (atDegree (W.flip ⋙ holim I) k) m) (i : I) (l : SimplexCategoryᵒᵖ)
    (x : ((HoLim.cyl.{w} (J := I) k.unop).obj i).obj l) :
    TupleRel (atDegree (W.obj i) l) m (fun j =>
      (((t.1 j : HoLim.cyl.{w} (J := I) k.unop ⟶ lift (W.flip.obj ⦋m⦌)).app i).app l x).down) := by
  rcases m with _ | m'
  · trivial
  · intro a b hab hb
    exact congrArg (fun θ : HoLim.cyl.{w} (J := I) k.unop ⟶ lift (W.flip.obj ⦋m'⦌) =>
      ((θ.app i).app l x).down) (t.2 a b hab hb)

/-- From a matching tuple of `holim` to a simplex of `holim` of matching tuples. -/
def matchToHolimAt (m : ℕ) (k : SimplexCategoryᵒᵖ)
    (t : MatchingTuple (atDegree (W.flip ⋙ holim I) k) m) :
    HoLim.cyl.{w} (J := I) k.unop ⟶ lift (matchDiag W m) where
  app i :=
    { app := fun l => TypeCat.ofHom fun x =>
        (ULift.up (⟨fun j => (((t.1 j : HoLim.cyl.{w} (J := I) k.unop ⟶ lift (W.flip.obj ⦋m⦌)).app i).app l x).down,
          tupleRel_eval t i l x⟩ : MatchingTuple (atDegree (W.obj i) l) m) :
          ((lift (matchDiag W m)).obj i).obj l)
      naturality := fun l l' f => ConcreteCategory.hom_ext _ _ fun x => by
        refine ULift.ext (Subtype.ext (funext fun j => ?_))
        exact congrArg ULift.down (ConcreteCategory.congr_hom
          (((t.1 j : HoLim.cyl.{w} (J := I) k.unop ⟶ lift (W.flip.obj ⦋m⦌)).app i).naturality f) x) }
  naturality i i' g := NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun x => by
    refine ULift.ext (Subtype.ext (funext fun j => ?_))
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((t.1 j : HoLim.cyl.{w} (J := I) k.unop ⟶ lift (W.flip.obj ⦋m⦌)).naturality g) l) x))

variable {W} in
/-- The `j`-th component of a simplex of `holim` of matching tuples. -/
def holimComp {m : ℕ} {k : SimplexCategoryᵒᵖ}
    (η : HoLim.cyl.{w} (J := I) k.unop ⟶ lift (matchDiag W m)) (j : Fin (m + 1)) :
    HoLim.cyl.{w} (J := I) k.unop ⟶ lift (W.flip.obj ⦋m⦌) where
  app i :=
    { app := fun l => TypeCat.ofHom fun x =>
        (ULift.up (((η.app i).app l x).down.1 j) : ((lift (W.flip.obj ⦋m⦌)).obj i).obj l)
      naturality := fun _ l' f => ConcreteCategory.hom_ext _ _ fun x =>
        congrArg (fun y => (ULift.up (y.down.1 j) : ((lift (W.flip.obj ⦋m⦌)).obj i).obj l'))
          (ConcreteCategory.congr_hom ((η.app i).naturality f) x) }
  naturality _ i' g := NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (fun y => (ULift.up (y.down.1 j) : ((lift (W.flip.obj ⦋m⦌)).obj i').obj l))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality g) l) x))

variable {W} in
lemma tupleRel_holim {m : ℕ} {k : SimplexCategoryᵒᵖ}
    (η : HoLim.cyl.{w} (J := I) k.unop ⟶ lift (matchDiag W m)) :
    TupleRel (atDegree (W.flip ⋙ holim I) k) m
      (fun j => (holimComp η j : ((W.flip ⋙ holim I).obj ⦋m⦌).obj k)) := by
  rcases m with _ | m'
  · trivial
  · intro a b hab hb
    refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _
      fun x => ?_))
    exact congrArg ULift.up (((η.app i).app l x).down.2 a b hab hb)

/-- **Matching objects commute with `holim`**: `M^{m+1}(holim ∘ W.flip) ≅ holim (M^{m+1} ∘ W)`. -/
def matchHolimIso (m : ℕ) :
    matchingSSet (W.flip ⋙ holim I) m ≅ (holim I).obj (matchDiag W m) :=
  NatIso.ofComponents (fun k => Equiv.toIso
    { toFun := fun t => matchToHolimAt W m k t
      invFun := fun η => ⟨fun j => holimComp η j, tupleRel_holim η⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    (fun _ => rfl)

/-- **The matching maps correspond**: the matching map of `holim ∘ W.flip`, followed by
`matchHolimIso`, is `holim` of the matching maps of the `W i`. -/
lemma matchingMapSSet_matchHolimIso (m : ℕ) :
    matchingMapSSet (W.flip ⋙ holim I) m ≫ (matchHolimIso W m).hom = (holim I).map (matchNat W m) :=
  rfl

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- **Reedy fibrancy is preserved by `holim`**: if every `W i` is Reedy fibrant, so is
`holim ∘ W.flip`. -/
theorem reedyFibrant_holim (h : ∀ i, ReedyFibrant (W.obj i)) :
    ReedyFibrant (W.flip ⋙ holim I) := by
  intro n
  rcases n with _ | m
  · have : ∀ i, KanComplex ((W.flip.obj ⦋0⦌).obj i) := fun i => (isFibrant_iff _).2 (h i 0)
    exact (isFibrant_iff _).1 (holim_kanComplex (W.flip.obj ⦋0⦌))
  · have : ∀ i, Fibration ((matchNat W m).app i) := fun i => h i (m + 1)
    have h1 : Fibration ((holim I).map (matchNat W m)) := holim_fibration _
    change Fibration (matchingMapSSet (W.flip ⋙ holim I) m)
    have e : matchingMapSSet (W.flip ⋙ holim I) m =
        (holim I).map (matchNat W m) ≫ (matchHolimIso W m).inv := by
      rw [← matchingMapSSet_matchHolimIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    infer_instance

end HolimTot

end StableAdams.EtaleHomotopyType
