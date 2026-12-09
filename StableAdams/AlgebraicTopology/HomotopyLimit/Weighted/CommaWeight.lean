module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Weighted.OverNerveSimplices
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Restriction
public import Mathlib.Algebra.Group.End
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Aesop.Main
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comma weight `N(G/–)` of a functor

For `G : J' ⥤ J`, `commaNerve G : J ⥤ SSet` is `j ↦ N(G/j)`, the nerve of the comma category
`CostructuredArrow G j`. It carries:

* `kappa`: `J'/a ⥤ G/(G a)`, `(b, f) ↦ (b, G f)`, giving `kappaNerve : N(J'/–) ⟶ G^* N(G/–)`;
* `psi`: `G/j ⥤ J/j`, `(b, f) ↦ (G b, f)`, giving `psiNerve : N(G/–) ⟶ N(J/–)`;
* `restrictNerve_eq`: the restriction map of `holimRestrict` is `kappaNerve ≫ G^* psiNerve`.
-/

noncomputable section

universe w v₁ u₁

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace HoLim

variable {J J' : Type u₁} [Category.{v₁} J] [Category.{v₁} J'] (G : J' ⥤ J)

lemma costructuredMap_id (j : J) : CostructuredArrow.map (S := G) (𝟙 j) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => CostructuredArrow.map_id) (fun _ _ _ => by
    ext; simp)

lemma costructuredMap_comp {j j' j'' : J} (f : j ⟶ j') (g : j' ⟶ j'') :
    CostructuredArrow.map (S := G) (f ≫ g) = CostructuredArrow.map f ⋙ CostructuredArrow.map g :=
  CategoryTheory.Functor.ext (fun _ => CostructuredArrow.map_comp) (fun _ _ _ => by
    ext; simp)

/-- **The comma weight** `j ↦ N(G/j)`. -/
def commaNerve : J ⥤ SSet.{max u₁ v₁ w} where
  obj j := SSet.uliftFunctor.{w}.obj (nerve (CostructuredArrow G j))
  map g := SSet.uliftFunctor.map (nerveMap (CostructuredArrow.map g))
  map_id j := by
    rw [costructuredMap_id]
    exact SSet.uliftFunctor.map_id _
  map_comp f g := by
    rw [costructuredMap_comp, nerveMap_comp, Functor.map_comp]

/-- `J'/a ⥤ G/(G a)`. -/
@[simps]
def kappa (a : J') : Over a ⥤ CostructuredArrow G (G.obj a) where
  obj X := CostructuredArrow.mk (G.map X.hom)
  map f := CostructuredArrow.homMk f.left (by
    change G.map f.left ≫ G.map _ = G.map _
    rw [← G.map_comp, Over.w])

lemma kappa_comp_map {a b : J'} (g : a ⟶ b) :
    Over.map g ⋙ kappa G b = kappa G a ⋙ CostructuredArrow.map (G.map g) :=
  CategoryTheory.Functor.ext (fun X => by
    change CostructuredArrow.mk (G.map (X.hom ≫ g)) = CostructuredArrow.mk (G.map X.hom ≫ G.map g)
    rw [G.map_comp]) (fun X Y f => by
    ext
    simp only [Functor.comp_map, CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)

/-- **`N(J'/–) ⟶ G^* N(G/–)`.** -/
def kappaNerve : overNerve.{w} J' ⟶ G ⋙ commaNerve.{w} G where
  app a := SSet.uliftFunctor.map (nerveMap (kappa G a))
  naturality {a b} g := by
    change SSet.uliftFunctor.map (nerveMap (Over.map g)) ≫ SSet.uliftFunctor.map
        (nerveMap (kappa G b)) =
      SSet.uliftFunctor.map (nerveMap (kappa G a)) ≫
        SSet.uliftFunctor.map (nerveMap (CostructuredArrow.map (G.map g)))
    rw [← Functor.map_comp, ← Functor.map_comp, ← nerveMap_comp, ← nerveMap_comp, kappa_comp_map]

/-- `G/j ⥤ J/j`. -/
@[simps]
def psi (j : J) : CostructuredArrow G j ⥤ Over j where
  obj X := Over.mk X.hom
  map f := Over.homMk (G.map f.left) (CostructuredArrow.w f)

lemma psi_comp_map {j j' : J} (g : j ⟶ j') :
    CostructuredArrow.map g ⋙ psi G j' = psi G j ⋙ Over.map g :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y f => by
    ext
    dsimp
    try simp only [Over.eqToHom_left]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)

/-- **`N(G/–) ⟶ N(J/–)`.** -/
def psiNerve : commaNerve.{w} G ⟶ overNerve.{w} J where
  app j := SSet.uliftFunctor.map (nerveMap (psi G j))
  naturality {j j'} g := by
    change SSet.uliftFunctor.map (nerveMap (CostructuredArrow.map g)) ≫ SSet.uliftFunctor.map
        (nerveMap (psi G j')) =
      SSet.uliftFunctor.map (nerveMap (psi G j)) ≫ SSet.uliftFunctor.map (nerveMap (Over.map g))
    rw [← Functor.map_comp, ← Functor.map_comp, ← nerveMap_comp, ← nerveMap_comp, psi_comp_map]

lemma kappa_comp_psi (a : J') : kappa G a ⋙ psi G (G.obj a) = Over.post (X := a) G :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y f => by
    ext
    dsimp
    try simp only [Over.eqToHom_left]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)

/-- **The restriction map factors through the comma weight.** -/
lemma restrictNerve_eq :
    restrictNerve.{w} G = kappaNerve.{w} G ≫ Functor.whiskerLeft G (psiNerve.{w} G) := by
  ext a : 2
  change SSet.uliftFunctor.map (nerveMap (Over.post (X := a) G)) =
    SSet.uliftFunctor.map (nerveMap (kappa G a)) ≫ SSet.uliftFunctor.map (nerveMap (psi G _))
  rw [← Functor.map_comp, ← nerveMap_comp, kappa_comp_psi]

end HoLim

end StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType

namespace HoLim

namespace CommaW

variable {J J' : Type u₁} [Category.{v₁} J] [Category.{v₁} J'] {G : J' ⥤ J}

/-- The underlying chain in `J'`. -/
abbrev base {j : J} {m : ℕ} (c : ComposableArrows (CostructuredArrow G j) m) :
    ComposableArrows J' m :=
  c ⋙ CostructuredArrow.proj G j

/-- The structure map of the last object. -/
abbrev topc {j : J} {m : ℕ} (c : ComposableArrows (CostructuredArrow G j) m) :
    G.obj ((base c).obj (Fin.last m)) ⟶ j :=
  (c.obj (Fin.last m)).hom

lemma costructured_eta {j : J} (X : CostructuredArrow G j) : X = CostructuredArrow.mk X.hom := by
  rfl

/-- **Every chain in `G/j` is the image of the canonical lift of its base chain.** -/
lemma eq_map_kappa_topLift {j : J} {m : ℕ} (c : ComposableArrows (CostructuredArrow G j) m) :
    c = topLift (base c) ⋙ kappa G _ ⋙ CostructuredArrow.map (topc c) := by
  refine CategoryTheory.Functor.ext (fun k => ?_) (fun k k' φ => ?_)
  · change c.obj k = CostructuredArrow.mk (G.map (c.map (homOfLE (Fin.le_last k))).left ≫
      (c.obj (Fin.last m)).hom)
    rw [CostructuredArrow.w]
    rfl
  · ext
    simp only [Functor.comp_map, CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- The canonical lift is compatible with arbitrary maps of `[m]`, after translating along the
image of the last vertex. -/
lemma topLift_whisker_gen {m m' : ℕ} (c : ComposableArrows J' m) (g : Fin (m' + 1) ⥤ Fin (m + 1)) :
    topLift (g ⋙ c) ⋙ Over.map (c.map (homOfLE (Fin.le_last (g.obj (Fin.last m'))))) =
      g ⋙ topLift c := by
  refine CategoryTheory.Functor.ext (fun k => ?_) (fun k k' φ => ?_)
  · change Over.mk (c.map (g.map (homOfLE (Fin.le_last k))) ≫
        c.map (homOfLE (Fin.le_last (g.obj (Fin.last m'))))) =
      Over.mk (c.map (homOfLE (Fin.le_last (g.obj k))))
    rw [← c.map_comp]
    rfl
  · ext
    dsimp
    simp only [Over.eqToHom_left, Over.comp_left]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

variable {E : J ⥤ SSet.{max u₁ v₁ w}} {K : SSet.{max u₁ v₁ w}}

/-- From `N(G/–) ⊗ K ⟶ E` to `N(J'/–) ⊗ K ⟶ G ⋙ E`. -/
def phiFwd (η : commaNerve.{w} G ⋙ tensorRight K ⟶ E) :
    overNerve.{w} J' ⋙ tensorRight K ⟶ G ⋙ E :=
  Functor.whiskerRight (kappaNerve.{w} G) (tensorRight K) ≫ Functor.whiskerLeft G η

/-- The value of the inverse on a simplex `(σ, x)` of `N(G/j) ⊗ K`. -/
def phiInvVal (η' : overNerve.{w} J' ⋙ tensorRight K ⟶ G ⋙ E) (j : J) {n : SimplexCategoryᵒᵖ}
    (σ : ((commaNerve.{w} G).obj j).obj n) (x : K.obj n) : (E.obj j).obj n :=
  (E.map (topc σ.down)).app n ((η'.app ((base σ.down).obj (Fin.last _))).app n
    (Prod.mk (ULift.up (topLift (base σ.down))) x :
      ((overNerve.{w} J').obj _ ⊗ K).obj n))

lemma phiInvVal_map (η' : overNerve.{w} J' ⋙ tensorRight K ⟶ G ⋙ E) (j : J)
    {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') (σ : ((commaNerve.{w} G).obj j).obj n) (x : K.obj n) :
    phiInvVal η' j (((commaNerve.{w} G).obj j).map f σ) (K.map f x) =
      (E.obj j).map f (phiInvVal η' j σ x) := by
  obtain ⟨⟨d⟩⟩ := n
  obtain ⟨⟨d'⟩⟩ := n'
  obtain ⟨c⟩ := σ
  have e₁ := topLift_whisker_gen (base c) (SimplexCategory.toCat.map f.unop).toFunctor
  have hη := ConcreteCategory.congr_hom (NatTrans.congr_app (η'.naturality
    ((base c).map (homOfLE (Fin.le_last
      ((SimplexCategory.toCat.map f.unop).toFunctor.obj (Fin.last d')))))) (op ⦋d'⦌))
    (Prod.mk (ULift.up (topLift ((SimplexCategory.toCat.map f.unop).toFunctor ⋙ base c)))
      (K.map f x) : ((overNerve.{w} J').obj _ ⊗ K).obj (op ⦋d'⦌))
  have hη₂ := ConcreteCategory.congr_hom ((η'.app ((base c).obj (Fin.last d))).naturality f)
    (Prod.mk (ULift.up (topLift (base c))) x : ((overNerve.{w} J').obj _ ⊗ K).obj (op ⦋d⦌))
  have htop : topc ((SimplexCategory.toCat.map f.unop).toFunctor ⋙ c) =
      G.map ((base c).map (homOfLE (Fin.le_last
        ((SimplexCategory.toCat.map f.unop).toFunctor.obj (Fin.last d'))))) ≫ topc c :=
    (CostructuredArrow.w (c.map _)).symm
  have hnat := ConcreteCategory.congr_hom (((E.map (topc c))).naturality f)
    (((η'.app ((base c).obj (Fin.last d))).app (op ⦋d⦌)) (Prod.mk (ULift.up (topLift (base c))) x))
  refine Eq.trans ?_ hnat
  change (E.map (topc ((SimplexCategory.toCat.map f.unop).toFunctor ⋙ c))).app _ ((η'.app _).app _
      (Prod.mk (ULift.up (topLift ((SimplexCategory.toCat.map f.unop).toFunctor ⋙ base c)))
        (K.map f x))) = _
  rw [htop, Functor.map_comp, NatTrans.comp_app]
  refine congrArg (fun z => ((E.map (topc c)).app (op ⦋d'⦌)) z) ?_
  refine hη.symm.trans ?_
  refine Eq.trans ?_ hη₂
  exact congrArg (fun z => ((η'.app ((base c).obj (Fin.last d))).app (op ⦋d'⦌))
    (Prod.mk z (K.map f x) : ((overNerve.{w} J').obj _ ⊗ K).obj (op ⦋d'⦌))) (ULift.ext e₁)

lemma phiInvVal_natJ (η' : overNerve.{w} J' ⋙ tensorRight K ⟶ G ⋙ E) {j j' : J} (g : j ⟶ j')
    {n : SimplexCategoryᵒᵖ} (σ : ((commaNerve.{w} G).obj j).obj n) (x : K.obj n) :
    phiInvVal η' j' (((commaNerve.{w} G).map g).app n σ) x =
      (E.map g).app n (phiInvVal η' j σ x) := by
  obtain ⟨c⟩ := σ
  change (E.map ((c.obj (Fin.last _)).hom ≫ g)).app n
      ((η'.app ((base c).obj (Fin.last _))).app n (Prod.mk (ULift.up (topLift (base c))) x)) =
    (E.map g).app n ((E.map (topc c)).app n
      ((η'.app ((base c).obj (Fin.last _))).app n (Prod.mk (ULift.up (topLift (base c))) x)))
  rw [Functor.map_comp, NatTrans.comp_app]
  rfl

/-- From `N(J'/–) ⊗ K ⟶ G ⋙ E` to `N(G/–) ⊗ K ⟶ E`. -/
def phiInv (η' : overNerve.{w} J' ⋙ tensorRight K ⟶ G ⋙ E) :
    commaNerve.{w} G ⋙ tensorRight K ⟶ E where
  app j :=
    { app := fun n => TypeCat.ofHom fun y => phiInvVal η' j y.1 y.2
      naturality := fun n n' f => ConcreteCategory.hom_ext _ _ fun y =>
        phiInvVal_map η' j f y.1 y.2 }
  naturality j j' g := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y =>
    phiInvVal_natJ η' g y.1 y.2)

lemma phiInv_phiFwd (η : commaNerve.{w} G ⋙ tensorRight K ⟶ E) : phiInv (phiFwd η) = η := by
  refine NatTrans.ext (funext fun j => NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun y => ?_))
  obtain ⟨⟨c⟩, x⟩ := y
  have hη := ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality (topc c)) n)
    (Prod.mk (ULift.up (topLift (base c) ⋙ kappa G _)) x :
      ((commaNerve.{w} G ⋙ tensorRight K).obj _).obj n)
  refine hη.symm.trans ?_
  exact congrArg (fun z => (η.app j).app n (Prod.mk z x : ((commaNerve.{w} G ⋙ tensorRight K).obj j).obj n))
    (ULift.ext (eq_map_kappa_topLift c).symm)

lemma phiFwd_phiInv (η' : overNerve.{w} J' ⋙ tensorRight K ⟶ G ⋙ E) : phiFwd (phiInv η') = η' := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun y => ?_))
  obtain ⟨⟨ρ⟩, x⟩ := y
  have hη := ConcreteCategory.congr_hom (NatTrans.congr_app (η'.naturality (top ρ)) n)
    (Prod.mk (ULift.up (topLift (forgetC ρ))) x : ((overNerve.{w} J' ⋙ tensorRight K).obj _).obj n)
  refine hη.symm.trans ?_
  exact congrArg (fun z => (η'.app a).app n (Prod.mk z x : ((overNerve.{w} J' ⋙ tensorRight K).obj a).obj n))
    (ULift.ext (eq_map_topLift ρ).symm)

/-- **Maps out of the comma weight** are maps out of `N(J'/–)` into the restricted diagram. -/
def phiEquiv : (commaNerve.{w} G ⋙ tensorRight K ⟶ E) ≃ (overNerve.{w} J' ⋙ tensorRight K ⟶ G ⋙ E)
    where
  toFun := phiFwd
  invFun := phiInv
  left_inv := phiInv_phiFwd
  right_inv := phiFwd_phiInv

end CommaW

end HoLim

end StableAdams.EtaleHomotopyType
