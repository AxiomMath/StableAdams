module

public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.SegalAdjunction
public import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The operadic coend monad `D` on reduced `Π`-diagrams

For a `Π`-diagram `X`
(`UniverseGeneralGammaRectification.PiSegal.PiCat ⥤ PtSSet`),
`(D X)(𝐧) = (∐_m 𝒟(𝐦, 𝐧) × X(𝐦)) / [(d ∘ u, x) ∼ (d, X(u) x)]_{u ∈ Π}`, computed degreewise
(`DSet X n k`, a quotient of `Σ m, 𝒟(𝐦, 𝐧)_k × X(𝐦)_k` by `Rel`); simplicial operators act on both
factors, `Π` acts by postcomposition (`Dobj X : PiCat ⥤ PtSSet`), and `D X` is reduced
(`Dobj_reduced`, for reduced `X`).

* `Dfun : RedPi ⥤ RedPi`, `Dunit : 𝟭 ⟶ D` (`x ↦ [1, x]`), `Dmul : D ⋙ D ⟶ D`
  (`[d, [e, x]] ↦ [e ≫ d, x]`) and `Dmonad : Monad RedPi`.

Universe-general version of `StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.Coend`.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal FinPt PtSSet
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma

/-! ### The degreewise coend -/

section Coend

variable (X : PiCat ⥤ PtSSet.{u})

/-- Representatives `(m, d, x)`, `d ∈ 𝒟(𝐦, 𝐧)_k`, `x ∈ X(𝐦)_k`. -/
abbrev Rep (n : PiCat) (k : SimplexCategoryᵒᵖ) : Type u :=
  Σ m : PiCat, DHom k.unop.len m.obj n.obj × (X.obj m).obj k

/-- The coend relation `(d ∘ u, x) ∼ (d, X(u) x)` for `u ∈ Π`. -/
inductive Rel (n : PiCat) (k : SimplexCategoryᵒᵖ) : Rep X n k → Rep X n k → Prop where
  | mk : ∀ {m' m : PiCat} (u : m' ⟶ m) (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m').obj k),
      Rel n k ⟨m', (piLift _ u.hom).comp d, x⟩ ⟨m, d, ((X.map u).app k).toFun x⟩

/-- **The degreewise coend** `(D X)(𝐧)_k`. -/
def DSet (n : PiCat) (k : SimplexCategoryᵒᵖ) : Type u := Quot (Rel X n k)

variable {X}

/-- The class `[d, x]`. -/
def DSet.mk {n : PiCat} {k : SimplexCategoryᵒᵖ} {m : PiCat} (d : DHom k.unop.len m.obj n.obj)
    (x : (X.obj m).obj k) : DSet X n k := Quot.mk _ ⟨m, d, x⟩

lemma DSet.mk_surjective {n : PiCat} {k : SimplexCategoryᵒᵖ} (y : DSet X n k) :
    ∃ (m : PiCat) (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m).obj k), DSet.mk d x = y := by
  obtain ⟨⟨m, d, x⟩, rfl⟩ := Quot.mk_surjective y
  exact ⟨m, d, x, rfl⟩

lemma DSet.ind {n : PiCat} {k : SimplexCategoryᵒᵖ} {P : DSet X n k → Prop}
    (h : ∀ (m : PiCat) (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m).obj k), P (DSet.mk d x))
    (y : DSet X n k) : P y := by
  obtain ⟨m, d, x, rfl⟩ := DSet.mk_surjective y
  exact h m d x

/-- The coend relation. -/
lemma DSet.mk_rel {n : PiCat} {k : SimplexCategoryᵒᵖ} {m' m : PiCat} (u : m' ⟶ m)
    (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m').obj k) :
    DSet.mk ((piLift _ u.hom).comp d) x = DSet.mk d (((X.map u).app k).toFun x) :=
  Quot.sound (Rel.mk u d x)

/-- Lifting a function on representatives which respects the coend relation. -/
def DSet.lift {n : PiCat} {k : SimplexCategoryᵒᵖ} {β : Sort*}
    (f : ∀ (m : PiCat), DHom k.unop.len m.obj n.obj → (X.obj m).obj k → β)
    (hf : ∀ {m' m : PiCat} (u : m' ⟶ m) (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m').obj k),
      f m' ((piLift _ u.hom).comp d) x = f m d (((X.map u).app k).toFun x)) :
    DSet X n k → β :=
  Quot.lift (fun r => f r.1 r.2.1 r.2.2) fun _ _ h => by
    cases h with
    | mk u d x => exact hf u d x

@[simp] lemma DSet.lift_mk {n : PiCat} {k : SimplexCategoryᵒᵖ} {β : Sort*}
    (f : ∀ (m : PiCat), DHom k.unop.len m.obj n.obj → (X.obj m).obj k → β) (hf)
    {m : PiCat} (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m).obj k) :
    DSet.lift f hf (DSet.mk d x) = f m d x := rfl

/-- The basepoint `[0, *]`. -/
def DSet.pt (n : PiCat) (k : SimplexCategoryᵒᵖ) : DSet X n k :=
  DSet.mk (m := P 0) (default : DHom k.unop.len (FinPt.of 0) n.obj) ((X.obj (P 0)).obj k).point

/-- The map `𝟎 → 𝐦` in `Π`. -/
def zFrom (m : PiCat) : P 0 ⟶ m := ⟨FinPt.fromZero m.obj, isPi_fromZero _⟩

lemma DSet.mk_point {n : PiCat} {k : SimplexCategoryᵒᵖ} {m : PiCat}
    (d : DHom k.unop.len m.obj n.obj) : DSet.mk d ((X.obj m).obj k).point = DSet.pt (X := X) n k := by
  have h := DSet.mk_rel (X := X) (zFrom m) d ((X.obj (P 0)).obj k).point
  rw [((X.map (zFrom m)).app k).map_point] at h
  rw [← h, DSet.pt]
  congr 1
  exact Subsingleton.elim _ _

end Coend

/-! ### `D X` as a `Π`-diagram -/

section Diagram

variable {X : PiCat ⥤ PtSSet.{u}}

/-- Simplicial operators on the coend. -/
def DSet.smap {n : PiCat} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) : DSet X n k → DSet X n l :=
  DSet.lift (fun m d x => DSet.mk (d.map θ.unop) (((X.obj m).map θ).toFun x)) fun u d x => by
    change DSet.mk (((piLift _ u.hom).comp d).map θ.unop) _ = _
    rw [DHom.map_comp', piLift_map, DSet.mk_rel, app_naturality_toFun]

/-- `Π` acts by postcomposition. -/
def DSet.pmap {n n' : PiCat} (v : n ⟶ n') {k : SimplexCategoryᵒᵖ} : DSet X n k → DSet X n' k :=
  DSet.lift (fun _ d x => DSet.mk (d.comp (piLift _ v.hom)) x) fun u d x => by
    change DSet.mk (((piLift _ u.hom).comp d).comp (piLift _ v.hom)) x = _
    rw [DHom.assoc, DSet.mk_rel]

lemma DSet.smap_mk {n : PiCat} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) {m : PiCat}
    (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m).obj k) :
    DSet.smap θ (DSet.mk d x) = DSet.mk (d.map θ.unop) (((X.obj m).map θ).toFun x) := rfl

lemma DSet.pmap_mk {n n' : PiCat} (v : n ⟶ n') {k : SimplexCategoryᵒᵖ} {m : PiCat}
    (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m).obj k) :
    DSet.pmap v (DSet.mk d x) = DSet.mk (d.comp (piLift _ v.hom)) x := rfl

lemma DSet.smap_pt {n : PiCat} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    DSet.smap θ (DSet.pt (X := X) n k) = DSet.pt n l := by
  rw [DSet.pt, DSet.smap_mk, ((X.obj (P 0)).map θ).map_point, DSet.pt]
  rw [Subsingleton.elim (DHom.map θ.unop (default : DHom k.unop.len (FinPt.of 0) n.obj)) default]

lemma DSet.pmap_pt {n n' : PiCat} (v : n ⟶ n') {k : SimplexCategoryᵒᵖ} :
    DSet.pmap v (DSet.pt (X := X) n k) = DSet.pt n' k := by
  rw [DSet.pt, DSet.pmap_mk, DSet.pt]
  congr 1
  exact Subsingleton.elim _ _

variable (X)

/-- `(D X)(𝐧)`, a pointed simplicial set. -/
def DPt (n : PiCat) : PtSSet.{u} where
  obj k := ⟨DSet X n k, DSet.pt n k⟩
  map θ := ⟨DSet.smap θ, DSet.smap_pt θ⟩
  map_id k := Pointed.Hom.ext <| funext <| DSet.ind fun m d x => by
    change DSet.mk (d.map (𝟙 k).unop) (((X.obj m).map (𝟙 k)).toFun x) = DSet.mk d x
    rw [map_id_toFun]
    rfl
  map_comp θ θ' := Pointed.Hom.ext <| funext <| DSet.ind fun m d x => by
    change DSet.mk (d.map (θ ≫ θ').unop) (((X.obj m).map (θ ≫ θ')).toFun x) =
      DSet.mk ((d.map θ.unop).map θ'.unop) (((X.obj m).map θ').toFun (((X.obj m).map θ).toFun x))
    rw [map_comp_toFun]
    rfl

/-- **`D X`, a `Π`-diagram**: `Π` acts by postcomposition. -/
def Dobj : PiCat ⥤ PtSSet.{u} where
  obj n := DPt X n
  map v :=
    { app := fun k => ⟨DSet.pmap v, DSet.pmap_pt v⟩
      naturality := fun _ _ θ => Pointed.Hom.ext <| funext <| DSet.ind fun m d x => by
        change DSet.mk ((d.comp (piLift _ v.hom)).map θ.unop) _ =
          DSet.mk ((d.map θ.unop).comp (piLift _ v.hom)) _
        rw [DHom.map_comp', piLift_map] }
  map_id n := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext <| DSet.ind fun m d x => by
    change DSet.mk (d.comp (piLift _ (𝟙 n.obj))) x = DSet.mk d x
    rw [piLift_id, DHom.comp_id]
  map_comp v v' := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext <|
    DSet.ind fun m d x => by
      change DSet.mk (d.comp (piLift _ (v.hom ≫ v'.hom))) x =
        DSet.mk ((d.comp (piLift _ v.hom)).comp (piLift _ v'.hom)) x
      rw [← piLift_comp v.property v'.property, DHom.assoc]

/-- **`D X` is reduced**, for reduced `X`. -/
theorem Dobj_reduced (hX : redProp X) : redProp (Dobj X) := by
  intro k
  refine ⟨DSet.ind fun m d x => DSet.ind fun m' d' x' => ?_⟩
  have key : ∀ (m : PiCat) (d : DHom k.unop.len m.obj (FinPt.of 0)) (x : (X.obj m).obj k),
      DSet.mk (X := X) (n := P 0) d x = DSet.pt (P 0) k := by
    intro m d x
    have hd : d = (piLift _ (zY m).hom).comp (DHom.id _ (FinPt.of 0)) := Subsingleton.elim _ _
    rw [hd, DSet.mk_rel]
    have := hX k
    rw [Subsingleton.elim (((X.map (zY m)).app k).toFun x) ((X.obj (P 0)).obj k).point,
      DSet.mk_point]
  change DSet.mk d x = DSet.mk d' x'
  rw [key, key]

end Diagram

/-! ### Functoriality, unit and multiplication -/

section Monad

variable {X Y : PiCat ⥤ PtSSet.{u}}

/-- `D φ`: `[d, x] ↦ [d, φ x]`. -/
def DSet.fmap (φ : X ⟶ Y) {n : PiCat} {k : SimplexCategoryᵒᵖ} : DSet X n k → DSet Y n k :=
  DSet.lift (fun _ d x => DSet.mk d (((φ.app _).app k).toFun x)) fun u d x => by
    change DSet.mk ((piLift _ u.hom).comp d) _ = _
    rw [DSet.mk_rel]
    congr 1
    exact congrFun (congrArg Pointed.Hom.toFun (congrArg (fun f => NatTrans.app f k)
      (φ.naturality u))).symm x

/-- `D φ` as a map of `Π`-diagrams. -/
def DmapNat (φ : X ⟶ Y) : Dobj X ⟶ Dobj Y where
  app n :=
    { app := fun k => ⟨DSet.fmap φ, by
        change DSet.mk _ _ = _
        rw [((φ.app (P 0)).app k).map_point]; rfl⟩
      naturality := fun _ _ θ => Pointed.Hom.ext <| funext <| DSet.ind fun m d x => by
        change DSet.mk (d.map θ.unop) (((φ.app m).app _).toFun (((X.obj m).map θ).toFun x)) =
          DSet.mk (d.map θ.unop) (((Y.obj m).map θ).toFun (((φ.app m).app _).toFun x))
        rw [app_naturality_toFun] }
  naturality _ _ _ := NatTrans.ext <| funext fun _ => Pointed.Hom.ext <| funext <|
    DSet.ind fun _ _ _ => rfl

/-- **The functor `D` on reduced `Π`-diagrams.** -/
def Dfun : RedPi ⥤ RedPi where
  obj X := ⟨Dobj X.obj, Dobj_reduced X.obj X.property⟩
  map φ := ObjectProperty.homMk (DmapNat φ.hom)
  map_id _ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => Pointed.Hom.ext <| funext <| DSet.ind fun _ _ _ => rfl
  map_comp _ _ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => Pointed.Hom.ext <| funext <| DSet.ind fun _ _ _ => rfl

variable (X)

/-- The unit `x ↦ [1, x]`. -/
def unitNat : X ⟶ Dobj X where
  app n :=
    { app := fun k => ⟨fun x => DSet.mk (DHom.id _ n.obj) x, DSet.mk_point _⟩
      naturality := fun _ _ θ => Pointed.Hom.ext <| funext fun x => by
        change DSet.mk (DHom.id _ n.obj) (((X.obj n).map θ).toFun x) =
          DSet.mk ((DHom.id _ n.obj).map θ.unop) (((X.obj n).map θ).toFun x)
        rw [DHom.map_id'] }
  naturality n n' v := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun x => by
    change DSet.mk (DHom.id _ n'.obj) (((X.map v).app k).toFun x) =
      DSet.mk ((DHom.id _ n.obj).comp (piLift _ v.hom)) x
    rw [DHom.id_comp, ← DSet.mk_rel, DHom.comp_id]

/-- The multiplication on representatives: `[d, [e, x]] ↦ [e ≫ d, x]`. -/
def DSet.join {n : PiCat} {k : SimplexCategoryᵒᵖ} : DSet (Dobj X) n k → DSet X n k :=
  DSet.lift (fun m d y => DSet.lift (fun _ e x => DSet.mk (e.comp d) x) (fun u e x => by
      change DSet.mk (((piLift _ u.hom).comp e).comp d) x = _
      rw [DHom.assoc, DSet.mk_rel]) y) fun u d y => by
    induction y using DSet.ind with
    | h m e x =>
      change DSet.mk (e.comp ((piLift _ u.hom).comp d)) x =
        DSet.mk ((e.comp (piLift _ u.hom)).comp d) x
      rw [DHom.assoc]

lemma DSet.join_mk {n : PiCat} {k : SimplexCategoryᵒᵖ} {m m' : PiCat}
    (d : DHom k.unop.len m.obj n.obj) (e : DHom k.unop.len m'.obj m.obj) (x : (X.obj m').obj k) :
    DSet.join X (DSet.mk (X := Dobj X) d (DSet.mk e x)) = DSet.mk (e.comp d) x := rfl

/-- The multiplication `D D X ⟶ D X`. -/
def mulNat : Dobj (Dobj X) ⟶ Dobj X where
  app n :=
    { app := fun k => ⟨DSet.join X, by
        change DSet.join X (DSet.mk _ (DSet.pt _ _)) = _
        rw [DSet.pt, DSet.join_mk, DSet.mk_point]
        rfl⟩
      naturality := fun _ _ θ => Pointed.Hom.ext <| funext <| DSet.ind fun m d y => by
        induction y using DSet.ind with
        | h m' e x =>
          change DSet.mk ((e.map θ.unop).comp (d.map θ.unop)) _ = DSet.mk ((e.comp d).map θ.unop) _
          rw [DHom.map_comp'] }
  naturality _ _ v := NatTrans.ext <| funext fun _ => Pointed.Hom.ext <| funext <|
    DSet.ind fun m d y => by
      induction y using DSet.ind with
      | h m' e x =>
        change DSet.mk (e.comp (d.comp (piLift _ v.hom))) x =
          DSet.mk ((e.comp d).comp (piLift _ v.hom)) x
        rw [DHom.assoc]

end Monad

/-- The unit `𝟭 ⟶ D`. -/
def Dunit : 𝟭 RedPi ⟶ Dfun where
  app X := ObjectProperty.homMk (unitNat X.obj)
  naturality _ _ _ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => Pointed.Hom.ext <| funext fun _ => rfl

/-- The multiplication `D ⋙ D ⟶ D`. -/
def Dmul : Dfun ⋙ Dfun ⟶ Dfun where
  app X := ObjectProperty.homMk (mulNat X.obj)
  naturality _ _ φ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => Pointed.Hom.ext <| funext <| DSet.ind fun _ _ y => by
      induction y using DSet.ind with
      | h _ _ _ => rfl

/-- **The coend monad `D` on reduced `Π`-diagrams**: composition and identities of `𝒟`. -/
def Dmonad : Monad RedPi where
  toFunctor := Dfun
  η := Dunit
  μ := Dmul
  assoc X := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => Pointed.Hom.ext <| funext <| DSet.ind fun _ d y => by
      induction y using DSet.ind with
      | h _ e z =>
        induction z using DSet.ind with
        | h _ f x =>
          change DSet.mk ((f.comp e).comp d) x = DSet.mk (f.comp (e.comp d)) x
          rw [DHom.assoc]
  left_unit X := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => Pointed.Hom.ext <| funext <| DSet.ind fun _ d x => by
      change DSet.mk (d.comp (DHom.id _ _)) x = DSet.mk d x
      rw [DHom.comp_id]
  right_unit X := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => Pointed.Hom.ext <| funext <| DSet.ind fun _ d x => by
      change DSet.mk ((DHom.id _ _).comp d) x = DSet.mk d x
      rw [DHom.id_comp]

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend

end
