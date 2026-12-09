module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseMonoidal
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Strict sequential spectra: tensors, mapping simplicial sets and the adjunction

For a simplicial set `K` let `K₊` be `K` with a disjoint basepoint. For a spectrum `E` the
tensor `E ⊗ K` has levels `Eₙ ∧ K₊` and structure maps
`Σ ∧ (Eₙ ∧ K₊) ≅ (Σ ∧ Eₙ) ∧ K₊ → Eₙ₊₁ ∧ K₊`. The mapping simplicial set `Map(E, F)` has as
`m`-simplices the families `φₙ ∈ M(Eₙ, Fₙ)_m` compatible with the structure maps, and there is
a bijection `Hom(E ⊗ K, F) ≃ Hom(K, Map(E, F))`.
-/

open CategoryTheory Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace PtSSet

/-- Adjoining a disjoint basepoint degreewise, `K ↦ K₊`. -/
def plus : SSet.{u} ⥤ PtSSet.{u} := (Functor.whiskeringRight _ _ _).obj typeToPointed

lemma plus_obj_obj (K : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    (plus.obj K).obj m = typeToPointed.obj (K.obj m) := rfl

variable {X : PtSSet.{u}} {K : SSet.{u}}

/-- The pointed map `K₊ → X` extending a map `K → X` of underlying simplicial sets. -/
def plusLift (g : K ⟶ toSSet.obj X) : plus.obj K ⟶ X where
  app m := ⟨fun o => Option.elim o (X.obj m).point (g.app m), rfl⟩
  naturality m m' ρ := by
    apply Pointed.Hom.ext; funext o
    cases o with
    | none => exact ((X.map ρ).map_point).symm
    | some x => exact NatTrans.naturality_apply g ρ x

/-- The map `K → X` of underlying simplicial sets restricted from a pointed map `K₊ → X`. -/
def plusRestrict (f : plus.obj K ⟶ X) : K ⟶ toSSet.obj X where
  app m := TypeCat.ofHom fun x => (f.app m).toFun (some x)
  naturality _ _ ρ := ConcreteCategory.hom_ext _ _ fun x => app_naturality_toFun f ρ (some x)

/-- Pointed maps `K₊ → X` are maps `K → X` of simplicial sets. -/
def plusEquiv : (plus.obj K ⟶ X) ≃ (K ⟶ toSSet.obj X) where
  toFun := plusRestrict
  invFun := plusLift
  left_inv f := by
    refine NatTrans.ext (funext fun m => Pointed.Hom.ext (funext fun o => ?_))
    cases o with
    | none => exact (f.app m).map_point.symm
    | some x => rfl
  right_inv g := rfl

/-- The inverse associator `A ∧ (B ∧ C) → (A ∧ B) ∧ C` of pointed simplicial sets. -/
def assocInv (A B C : PtSSet.{u}) : smash A (smash B C) ⟶ smash (smash A B) C where
  app _ := PointedSmash.assocInv _ _ _
  naturality _ _ _ := PointedSmash.hom_ext_right fun _ _ _ => rfl

end PtSSet

namespace Spectrum

open PtSSet

lemma Hom.comm_apply {X Y : Spectrum.{u}} (f : X ⟶ Y) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (c : ptCircle.obj k) (x : (X.E n).obj k) :
    ((f.f (n + 1)).app k).toFun (((X.σ n).app k).toFun (PointedSmash.mk c x)) =
      ((Y.σ n).app k).toFun (PointedSmash.mk c (((f.f n).app k).toFun x)) :=
  congrFun (congrArg Pointed.Hom.toFun (NatTrans.congr_app (f.comm n) k)) (PointedSmash.mk c x)

/-! ### The tensor `E ⊗ K` -/

/-- The structure map `Σ ∧ (Eₙ ∧ K₊) → (Σ ∧ Eₙ) ∧ K₊ → Eₙ₊₁ ∧ K₊`. -/
def tensorσ (E : Spectrum.{u}) (K : SSet.{u}) (n : ℕ) :
    smash ptCircle (smash (E.E n) (plus.obj K)) ⟶ smash (E.E (n + 1)) (plus.obj K) :=
  PtSSet.assocInv _ _ _ ≫ smashMap (E.σ n) (𝟙 _)

/-- The tensor `E ⊗ K` of a spectrum with a simplicial set, `(E ⊗ K)ₙ = Eₙ ∧ K₊`. -/
def tensor (E : Spectrum.{u}) (K : SSet.{u}) : Spectrum.{u} where
  E n := smash (E.E n) (plus.obj K)
  σ := tensorσ E K

lemma tensor_σ_apply (E : Spectrum.{u}) (K : SSet.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (c : ptCircle.obj k) (a : (E.E n).obj k) (y : (plus.obj K).obj k) :
    (((tensor E K).σ n).app k).toFun (PointedSmash.mk c (PointedSmash.mk a y)) =
      PointedSmash.mk (((E.σ n).app k).toFun (PointedSmash.mk c a)) y := rfl

/-- Functoriality of `E ⊗ K` in the spectrum `E`. -/
def tensorMapLeft {E E' : Spectrum.{u}} (f : E ⟶ E') (K : SSet.{u}) : tensor E K ⟶ tensor E' K :=
  ⟨fun n => smashMap (f.f n) (𝟙 _), fun n =>
    NatTrans.ext <| funext fun k => PointedSmash.hom_ext_right fun c a y =>
      congrArg (fun z => PointedSmash.mk z ((𝟙 (plus.obj K) : _ ⟶ _).app k |>.toFun y))
        (Hom.comm_apply f n k c a)⟩

/-- Functoriality of `E ⊗ K` in the simplicial set `K`. -/
def tensorMapRight (E : Spectrum.{u}) {K K' : SSet.{u}} (g : K ⟶ K') : tensor E K ⟶ tensor E K' :=
  ⟨fun _ => smashMap (𝟙 _) (plus.map g), fun _ =>
    NatTrans.ext <| funext fun _ => PointedSmash.hom_ext_right fun _ _ _ => rfl⟩

/-- The functor `- ⊗ K` on spectra. -/
@[simps]
def tensorLeft (K : SSet.{u}) : Spectrum.{u} ⥤ Spectrum.{u} where
  obj E := tensor E K
  map f := tensorMapLeft f K
  map_id _ := hom_ext fun _ => NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl
  map_comp _ _ := hom_ext fun _ =>
    NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl

/-- The functor `E ⊗ -` from simplicial sets to spectra. -/
@[simps]
def tensorRight (E : Spectrum.{u}) : SSet.{u} ⥤ Spectrum.{u} where
  obj K := tensor E K
  map g := tensorMapRight E g
  map_id K := hom_ext fun n => NatTrans.ext <| funext fun k => PointedSmash.hom_ext fun _ y => by
    cases y <;> rfl
  map_comp f g := hom_ext fun n => NatTrans.ext <| funext fun k => PointedSmash.hom_ext fun _ y => by
    cases y <;> rfl

/-! ### The mapping simplicial set `Map(E, F)` -/

variable {E F : Spectrum.{u}} {m : SimplexCategory}

/-- Postcomposition with `σᶠ` after smashing with the circle: for `φ ∈ M(Eₙ, Fₙ)_m`, the family
`Σₖ ∧ Eₙ,ₖ → Σₖ ∧ Fₙ,ₖ → Fₙ₊₁,ₖ`. -/
def postσ (n : ℕ) (φ : MapFam (E.E n) (F.E n) m) :
    MapFam (smash ptCircle (E.E n)) (F.E (n + 1)) m where
  app k α := PointedSmash.map (𝟙 _) (φ.app k α) ≫ (F.σ n).app k
  nat {k l} θ α z := by
    obtain ⟨c, a, rfl⟩ := PointedSmash.mk_surjective z
    change ((F.σ n).app l).toFun (PointedSmash.mk ((ptCircle.map θ).toFun c)
        ((φ.app l (θ.unop ≫ α)).toFun (((E.E n).map θ).toFun a))) =
      ((F.E (n + 1)).map θ).toFun (((F.σ n).app k).toFun (PointedSmash.mk c ((φ.app k α).toFun a)))
    rw [φ.nat, ← app_naturality_toFun]
    rfl

/-- Precomposition with `σᴱ`: for `ψ ∈ M(Eₙ₊₁, Fₙ₊₁)_m`, the family
`Σₖ ∧ Eₙ,ₖ → Eₙ₊₁,ₖ → Fₙ₊₁,ₖ`. -/
def preσ (n : ℕ) (ψ : MapFam (E.E (n + 1)) (F.E (n + 1)) m) :
    MapFam (smash ptCircle (E.E n)) (F.E (n + 1)) m where
  app k α := (E.σ n).app k ≫ ψ.app k α
  nat {k l} θ α z := by
    change (ψ.app l (θ.unop ≫ α)).toFun (((E.σ n).app l).toFun ((smash ptCircle (E.E n)).map θ
        |>.toFun z)) = _
    rw [app_naturality_toFun, ψ.nat]
    rfl

/-- A family `φₙ ∈ M(Eₙ, Fₙ)_m` is compatible with the structure maps when the two induced
families in `M(Σ ∧ Eₙ, Fₙ₊₁)_m` agree. -/
def Compat (φ : ∀ n, MapFam (E.E n) (F.E n) m) : Prop :=
  ∀ n, postσ n (φ n) = preσ n (φ (n + 1))

lemma compat_iff (φ : ∀ n, MapFam (E.E n) (F.E n) m) :
    Compat φ ↔ ∀ n (k : SimplexCategoryᵒᵖ) (α : k.unop ⟶ m) (c : ptCircle.obj k)
      (a : (E.E n).obj k),
      ((F.σ n).app k).toFun (PointedSmash.mk c (((φ n).app k α).toFun a)) =
        ((φ (n + 1)).app k α).toFun (((E.σ n).app k).toFun (PointedSmash.mk c a)) := by
  constructor
  · intro h n k α c a
    exact congrFun (congrArg Pointed.Hom.toFun
      (congrFun (congrFun (congrArg MapFam.app (h n)) k) α)) (PointedSmash.mk c a)
  · intro h n
    refine MapFam.ext (funext fun k => funext fun α => PointedSmash.hom_ext fun c a => ?_)
    exact h n k α c a

lemma Compat.restrict {φ : ∀ n, MapFam (E.E n) (F.E n) m} (h : Compat φ) {m' : SimplexCategory}
    (ρ : m' ⟶ m) : Compat (fun n => (φ n).restrict ρ) :=
  fun n => congrArg (MapFam.restrict ρ) (h n)

variable (E F)

/-- The mapping simplicial set `Map(E, F)`: its `m`-simplices are the compatible families
`φₙ ∈ M(Eₙ, Fₙ)_m`, and simplicial operators act by restriction. -/
def mapSSet : SSet.{u} where
  obj m := {φ : ∀ n, MapFam (E.E n) (F.E n) m.unop // Compat φ}
  map ρ := TypeCat.ofHom fun φ => ⟨fun n => (φ.1 n).restrict ρ.unop, φ.2.restrict ρ.unop⟩
  map_id m := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext <| funext fun n =>
    MapFam.ext <| funext fun k => funext fun α => by
      change (φ.1 n).app k (α ≫ 𝟙 _) = (φ.1 n).app k α
      rw [Category.comp_id]
  map_comp ρ ρ' := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext <| funext fun n =>
    MapFam.ext <| funext fun k => funext fun α => by
      change (φ.1 n).app k (α ≫ ρ'.unop ≫ ρ.unop) = (φ.1 n).app k ((α ≫ ρ'.unop) ≫ ρ.unop)
      rw [Category.assoc]

/-- The projection `Map(E, F) → M(Eₙ, Fₙ)` onto level `n`. -/
def levelProj (n : ℕ) : mapSSet E F ⟶ toSSet.obj (mapObj (E.E n) (F.E n)) where
  app _ := TypeCat.ofHom fun φ => φ.1 n
  naturality _ _ _ := rfl

/-! ### The adjunction bijection -/

variable {E F} {K : SSet.{u}}

/-- The adjoint of `f : E ⊗ K → F`: `x ↦ (n ↦ (a ↦ fₙ[a, x]))`. -/
def homEquivFun (f : tensor E K ⟶ F) : K ⟶ mapSSet E F where
  app m := TypeCat.ofHom fun x =>
    ⟨fun n => ((curryEquiv (f.f n)).app m).toFun (some x), by
      rw [compat_iff]
      intro n k α c a
      exact (Hom.comm_apply f n k c (PointedSmash.mk a _)).symm⟩
  naturality _ _ ρ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| funext fun n =>
    app_naturality_toFun (curryEquiv (f.f n)) ρ (some x)

/-- The adjoint of `g : K → Map(E, F)`: `fₙ[a, x] = (g x)ₙ(a)`. -/
def homEquivInv (g : K ⟶ mapSSet E F) : tensor E K ⟶ F :=
  ⟨fun n => curryEquiv.symm (plusLift (g ≫ levelProj E F n)), fun n =>
    NatTrans.ext <| funext fun k => PointedSmash.hom_ext_right fun c a o => by
      cases o with
      | none =>
        change ((F.E (n + 1)).obj k).point =
          ((F.σ n).app k).toFun (PointedSmash.mk c ((F.E n).obj k).point)
        rw [PointedSmash.mk_point_right]
        exact ((F.σ n).app k).map_point.symm
      | some x =>
        exact (((compat_iff _).mp (g.app k x).2) n k (𝟙 _) c a).symm⟩

/-- The adjunction bijection `Hom(E ⊗ K, F) ≃ Hom(K, Map(E, F))`. -/
def homEquiv : (tensor E K ⟶ F) ≃ (K ⟶ mapSSet E F) where
  toFun := homEquivFun
  invFun := homEquivInv
  left_inv f := hom_ext fun n => curryEquiv.symm_apply_eq.mpr <|
    NatTrans.ext (funext fun m => Pointed.Hom.ext (funext fun o => by
      cases o with
      | none => exact ((curryEquiv (f.f n)).app m).map_point.symm
      | some x => rfl))
  right_inv g := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext <| funext fun n =>
      congrFun (congrArg Pointed.Hom.toFun (NatTrans.congr_app
        (curryEquiv.apply_symm_apply (plusLift (g ≫ levelProj E F n))) m)) (some x)

lemma homEquiv_apply (f : tensor E K ⟶ F) (m : SimplexCategoryᵒᵖ) (x : K.obj m) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) (α : k.unop ⟶ m.unop) (a : (E.E n).obj k) :
    ((((homEquiv f).app m x).1 n).app k α).toFun a =
      ((f.f n).app k).toFun (PointedSmash.mk a (some (K.map α.op x))) := rfl

lemma homEquiv_symm_apply (g : K ⟶ mapSSet E F) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (a : (E.E n).obj k) (x : K.obj k) :
    (((homEquiv.symm g).f n).app k).toFun (PointedSmash.mk a (some x)) =
      (((g.app k x).1 n).app k (𝟙 _)).toFun a := rfl

/-- Naturality of `homEquiv` in the simplicial set. -/
lemma homEquiv_naturality_left {K' : SSet.{u}} (h : K' ⟶ K) (f : tensor E K ⟶ F) :
    homEquiv (tensorMapRight E h ≫ f) = h ≫ homEquiv f :=
  NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext <| funext fun n => MapFam.ext <| funext fun k => funext fun α =>
      Pointed.Hom.ext <| funext fun a => by
        change ((f.f n).app k).toFun (PointedSmash.mk a (some (h.app k (K'.map α.op x)))) =
          ((f.f n).app k).toFun (PointedSmash.mk a (some (K.map α.op (h.app m x))))
        rw [NatTrans.naturality_apply]

/-! ### Functoriality of `Map(E, F)` -/

/-- Postcomposition `Map(E, F) → Map(E, F')` with a map of spectra `F → F'`. -/
def mapSSetMapRight {F' : Spectrum.{u}} (h : F ⟶ F') : mapSSet E F ⟶ mapSSet E F' where
  app m := TypeCat.ofHom fun φ => ⟨fun n => ((mapObjMap (h.f n)).app m).toFun (φ.1 n), by
    rw [compat_iff]
    intro n k α c a
    change ((F'.σ n).app k).toFun (PointedSmash.mk c (((h.f n).app k).toFun
        (((φ.1 n).app k α).toFun a))) =
      ((h.f (n + 1)).app k).toFun (((φ.1 (n + 1)).app k α).toFun
        (((E.σ n).app k).toFun (PointedSmash.mk c a)))
    rw [← Hom.comm_apply h, (compat_iff _).mp φ.2]⟩
  naturality _ _ _ := rfl

/-- Precomposition `Map(E, F) → Map(E', F)` with a map of spectra `E' → E`. -/
def mapSSetMapLeft {E' : Spectrum.{u}} (e : E' ⟶ E) : mapSSet E F ⟶ mapSSet E' F where
  app m := TypeCat.ofHom fun φ => ⟨fun n =>
    { app := fun k α => (e.f n).app k ≫ (φ.1 n).app k α
      nat := fun θ α a => by
        change ((φ.1 n).app _ _).toFun (((e.f n).app _).toFun _) = _
        rw [app_naturality_toFun, (φ.1 n).nat]
        rfl }, by
    rw [compat_iff]
    intro n k α c a
    change ((F.σ n).app k).toFun (PointedSmash.mk c (((φ.1 n).app k α).toFun
        (((e.f n).app k).toFun a))) =
      ((φ.1 (n + 1)).app k α).toFun (((e.f (n + 1)).app k).toFun
        (((E'.σ n).app k).toFun (PointedSmash.mk c a)))
    rw [Hom.comm_apply e, (compat_iff _).mp φ.2]⟩
  naturality _ _ _ := rfl

/-- Naturality of `homEquiv` in the target spectrum. -/
lemma homEquiv_naturality_right {F' : Spectrum.{u}} (f : tensor E K ⟶ F) (h : F ⟶ F') :
    homEquiv (f ≫ h) = homEquiv f ≫ mapSSetMapRight h := rfl

/-- Naturality of `homEquiv` in the source spectrum. -/
lemma homEquiv_naturality_spectrum {E' : Spectrum.{u}} (e : E' ⟶ E) (f : tensor E K ⟶ F) :
    homEquiv (tensorMapLeft e K ≫ f) = homEquiv f ≫ mapSSetMapLeft e := rfl

end Spectrum

/-! ### The cotensor `F^K` -/

namespace PointedSmash

variable {X Y Z : Pointed.{u}}

/-- The interchange `X ∧ (Y ∧ Z) → Y ∧ (X ∧ Z)`. -/
def swapLeft (X Y Z : Pointed.{u}) : obj X (obj Y Z) ⟶ obj Y (obj X Z) :=
  lift (fun x q => (lift (fun y z => mk y (mk x z)) (fun _ => by simp) (fun _ => by simp)).toFun q)
    (fun q => by
      obtain ⟨y, z, rfl⟩ := mk_surjective q
      simp) (fun x => by
      exact mk_point_left _)

@[simp] lemma swapLeft_mk (x : X) (y : Y) (z : Z) :
    (swapLeft X Y Z).toFun (mk x (mk y z)) = mk y (mk x z) := rfl

end PointedSmash

namespace PtSSet

/-- The interchange `A ∧ (B ∧ C) → B ∧ (A ∧ C)` of pointed simplicial sets. -/
def swapLeft (A B C : PtSSet.{u}) : smash A (smash B C) ⟶ smash B (smash A C) where
  app _ := PointedSmash.swapLeft _ _ _
  naturality _ _ _ := PointedSmash.hom_ext_right fun _ _ _ => rfl

/-- The symmetry `A ∧ B → B ∧ A` of pointed simplicial sets. -/
def braidHom (A B : PtSSet.{u}) : smash A B ⟶ smash B A where
  app _ := (PointedSmash.braid _ _).hom
  naturality _ _ _ := PointedSmash.hom_ext fun _ _ => rfl

@[reassoc (attr := simp)]
lemma braidHom_braidHom (A B : PtSSet.{u}) : braidHom A B ≫ braidHom B A = 𝟙 _ :=
  NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl

/-- The evaluation `A ∧ M(A, X) → X`. -/
def ev (A X : PtSSet.{u}) : smash A (mapObj A X) ⟶ X := curryEquiv.symm (𝟙 _)

/-- The currying bijection with the variables in the other order,
`Hom_*(A ∧ B, X) ≃ Hom_*(A, M(B, X))`, `(g a)(α)(b) = f[A(α) a, b]`. -/
def curryEquivLeft {A B X : PtSSet.{u}} : (smash A B ⟶ X) ≃ (A ⟶ mapObj B X) where
  toFun f := curryEquiv (braidHom B A ≫ f)
  invFun g := braidHom A B ≫ curryEquiv.symm g
  left_inv f := by
    simp only [Equiv.symm_apply_apply, braidHom_braidHom_assoc]
  right_inv g := by
    simp only [braidHom_braidHom_assoc, Equiv.apply_symm_apply]

end PtSSet

namespace Spectrum

open PtSSet

variable {E F : Spectrum.{u}} {K : SSet.{u}}

/-- The structure map `Σ ∧ M(K₊, Fₙ) → M(K₊, Fₙ₊₁)` of the cotensor, adjoint to
`K₊ ∧ (Σ ∧ M(K₊, Fₙ)) → Σ ∧ (K₊ ∧ M(K₊, Fₙ)) → Σ ∧ Fₙ → Fₙ₊₁`. -/
def cotensorσ (F : Spectrum.{u}) (K : SSet.{u}) (n : ℕ) :
    smash ptCircle (mapObj (plus.obj K) (F.E n)) ⟶ mapObj (plus.obj K) (F.E (n + 1)) :=
  curryEquiv (swapLeft _ _ _ ≫ smashMap (𝟙 ptCircle) (ev _ _) ≫ F.σ n)

/-- The cotensor `F^K` of a spectrum with a simplicial set, `(F^K)ₙ = M(K₊, Fₙ)`. -/
def cotensor (F : Spectrum.{u}) (K : SSet.{u}) : Spectrum.{u} where
  E n := mapObj (plus.obj K) (F.E n)
  σ := cotensorσ F K

lemma cotensor_σ_apply (F : Spectrum.{u}) (K : SSet.{u}) (n : ℕ) (m : SimplexCategoryᵒᵖ)
    (c : ptCircle.obj m) (φ : (mapObj (plus.obj K) (F.E n)).obj m) (k : SimplexCategoryᵒᵖ)
    (α : k.unop ⟶ m.unop) (y : (plus.obj K).obj k) :
    (((((cotensor F K).σ n).app m).toFun (PointedSmash.mk c φ)).app k α).toFun y =
      ((F.σ n).app k).toFun (PointedSmash.mk ((ptCircle.map α.op).toFun c)
        ((φ.app k (𝟙 _ ≫ α)).toFun y)) := rfl

/-- Maps `E → F^K` are maps `E ⊗ K → F`. -/
def cotensorTensorEquiv : (E ⟶ cotensor F K) ≃ (tensor E K ⟶ F) where
  toFun h := ⟨fun n => curryEquivLeft.symm (h.f n), fun n =>
    NatTrans.ext <| funext fun k => PointedSmash.hom_ext_right fun c a y => by
      have := congrFun (congrArg Pointed.Hom.toFun
        (congrFun (congrFun (congrArg MapFam.app (Hom.comm_apply h n k c a)) k) (𝟙 _))) y
      change (((((h.f (n + 1)).app k).toFun (((E.σ n).app k).toFun (PointedSmash.mk c a))).app
          k (𝟙 _)).toFun y) = ((F.σ n).app k).toFun (PointedSmash.mk c
            (((((h.f n).app k).toFun a).app k (𝟙 _)).toFun y))
      rw [this]
      change ((F.σ n).app k).toFun (PointedSmash.mk ((ptCircle.map (𝟙 k)).toFun c)
        (((((h.f n).app k).toFun a).app k (𝟙 _ ≫ 𝟙 _)).toFun y)) = _
      rw [map_id_toFun, Category.comp_id]⟩
  invFun f := ⟨fun n => curryEquivLeft (f.f n), fun n =>
    NatTrans.ext <| funext fun k => PointedSmash.hom_ext fun c a =>
      MapFam.ext <| funext fun k' => funext fun α => Pointed.Hom.ext <| funext fun y => by
        change ((f.f (n + 1)).app k').toFun (PointedSmash.mk
            (((E.E (n + 1)).map α.op).toFun (((E.σ n).app k).toFun (PointedSmash.mk c a))) y) =
          ((F.σ n).app k').toFun (PointedSmash.mk ((ptCircle.map α.op).toFun c)
            (((f.f n).app k').toFun (PointedSmash.mk
              (((E.E n).map (𝟙 _ ≫ α).op).toFun a) y)))
        rw [← app_naturality_toFun (E.σ n), Category.id_comp]
        exact Hom.comm_apply f n k' _ (PointedSmash.mk _ y)⟩
  left_inv h := hom_ext fun n => curryEquivLeft.apply_symm_apply (h.f n)
  right_inv f := hom_ext fun n => curryEquivLeft.symm_apply_apply (f.f n)

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
