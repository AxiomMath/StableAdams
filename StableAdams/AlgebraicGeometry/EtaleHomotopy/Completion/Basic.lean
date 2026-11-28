module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.PosetModel
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Restriction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Functoriality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy-limit étale type, strictly functorial, for any coefficient functor

Fix a field `Ω` and a functor `C : SSet ⥤ SSet` (for instance a completion functor; no
homotopical property of `C` is used). For a simplicial scheme `X` with locally Noetherian terms,
let `P(X) = Skeleton RC(X)` be the poset model of the category of simplicial rigid covers
(`Type (u+1)`, homs in `Type u`) and `retS X = X_ret` on it. Define

`ét_C(X) = holim_{P(X)} (X_ret ⋙ C) : SSet.{u+1}`

(Bousfield–Kan homotopy limit). A map `φ : Y ⟶ X` induces `ét_C(φ) : ét_C(Y) ⟶ ét_C(X)`,
restriction along the induced pullback `φ^* : P(X) ⥤ P(Y)` followed by the map
`Y_ret ∘ φ^* ⟶ X_ret` over `φ`. On the poset model, pullback is strictly functorial, and

* `etMap (𝟙 X) = 𝟙`,
* `etMap ψ ≫ etMap φ = etMap (ψ ≫ φ)`

hold on the nose. The paper's `ét_p(X) = holim_{RC(X)} (X_ret)^∧_p` uses `RC(X)` itself;
`RC(X) ≌ P(X)`, and identifying the two homotopy limits is a homotopy-invariance statement
not proved here.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories SimplicialRigidCover HoLim

variable (Ω : Type u) [Field Ω]

/-- The poset model `P(X)` of simplicial rigid covers. -/
abbrev PS (X : SimplicialObject Scheme.{u}) := Skeleton (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X)

/-- The rigid Čech type on the poset model. -/
noncomputable abbrev retS (X : SimplicialObject Scheme.{u}) : PS Ω X ⥤ SSet.{u} :=
  fromSkeleton _ ⋙ StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X

variable {Ω} {X Y Z : SimplicialObject Scheme.{u}}

/-- Pullback on the poset model. -/
noncomputable abbrev pullS [∀ n, IsLocallyNoetherian (Y.obj (op n))] (φ : Y ⟶ X) :
    PS Ω X ⥤ PS Ω Y :=
  (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.pullbackFunctor φ).mapSkeleton

/-- The representative of `φ^* a` is isomorphic to the pullback of the representative of `a`. -/
noncomputable def pullSRep [∀ n, IsLocallyNoetherian (Y.obj (op n))] (φ : Y ⟶ X) (a : PS Ω X) :
    (fromSkeleton _).obj ((pullS φ).obj a) ≅
      (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.pullbackFunctor φ).obj ((fromSkeleton _).obj a) :=
  fromSkeletonToSkeletonIso _

/-- The rigid-cover maps over `φ` from `φ^* a` to `a`. -/
noncomputable def betaSHom [∀ n, IsLocallyNoetherian (Y.obj (op n))] (φ : Y ⟶ X) (a : PS Ω X)
    (n : SimplexCategory) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (φ.app (op n))
      (((fromSkeleton _).obj ((pullS φ).obj a)).cover n) (((fromSkeleton _).obj a).cover n) :=
  ((StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom ((pullSRep φ a).hom.app n)).comp
    (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.pullbackπ φ _ n)).congr (by simp)

/-- The map `Y_ret ∘ φ^* ⟶ X_ret` over `φ` on the poset model. -/
noncomputable def betaS [∀ n, IsLocallyNoetherian (Y.obj (op n))] (φ : Y ⟶ X) :
    pullS (Ω := Ω) φ ⋙ retS Ω Y ⟶ retS Ω X where
  app a := retOver φ _ _ (betaSHom φ a)
  naturality {a b} f := by
    have h₁ := IsOver.comp (isOver_map ((fromSkeleton _).map ((pullS φ).map f)))
      (⟨_, rfl⟩ : IsOver φ (retOver φ _ _ (betaSHom φ b)))
    have h₂ := IsOver.comp (⟨_, rfl⟩ : IsOver φ (retOver φ _ _ (betaSHom φ a)))
      (isOver_map ((fromSkeleton _).map f))
    exact IsOver.eq (by simp) h₁ h₂

lemma isOver_betaS [∀ n, IsLocallyNoetherian (Y.obj (op n))] (φ : Y ⟶ X) (a : PS Ω X) :
    IsOver φ ((betaS (Ω := Ω) φ).app a) :=
  ⟨_, rfl⟩

lemma pullS_id [∀ n, IsLocallyNoetherian (X.obj (op n))] : pullS (Ω := Ω) (𝟙 X) = 𝟭 _ :=
  skeleton_functor_ext (fun a => ⟨(pullSRep (𝟙 X) a).hom ≫ pullbackIdIso.inv.app _⟩)
    (fun a => ⟨pullbackIdIso.hom.app _ ≫ (pullSRep (𝟙 X) a).inv⟩)

lemma pullS_comp [∀ n, IsLocallyNoetherian (Y.obj (op n))] [∀ n, IsLocallyNoetherian (Z.obj (op n))]
    (φ : Y ⟶ X) (ψ : Z ⟶ Y) : pullS (Ω := Ω) φ ⋙ pullS ψ = pullS (ψ ≫ φ) :=
  skeleton_functor_ext
    (fun a => ⟨(pullSRep ψ _).hom ≫ (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.pullbackFunctor ψ).map
      (pullSRep φ a).hom ≫ (pullbackCompIso φ ψ).hom.app _ ≫ (pullSRep (ψ ≫ φ) a).inv⟩)
    (fun a => ⟨(pullSRep (ψ ≫ φ) a).hom ≫ (pullbackCompIso φ ψ).inv.app _ ≫
      (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.pullbackFunctor ψ).map (pullSRep φ a).inv ≫
        (pullSRep ψ _).inv⟩)

variable (Ω) (C : SSet.{u} ⥤ SSet.{u})

/-- **The homotopy-limit étale type with coefficients `C`**: `ét_C(X) = holim_{P(X)} (X_ret ⋙ C)`. -/
noncomputable abbrev etC (X : SimplicialObject Scheme.{u}) : SSet.{u + 1} :=
  (holim (PS Ω X)).obj (retS Ω X ⋙ C)

variable {Ω}

/-- The map of homotopy-limit étale types induced by `φ : Y ⟶ X`. -/
noncomputable def etMap [∀ n, IsLocallyNoetherian (Y.obj (op n))] (φ : Y ⟶ X) :
    etC Ω C Y ⟶ etC Ω C X :=
  holimRestrict (pullS φ) (retS Ω Y ⋙ C) ≫ (holim (PS Ω X)).map (Functor.whiskerRight (betaS φ) C)

/-- Restriction followed by a map over a fixed base depends only on the index functor. -/
lemma res_map_congr' {G₁ G₂ : PS Ω X ⥤ PS Ω Y} (h : G₁ = G₂)
    (γ₁ : G₁ ⋙ retS Ω Y ⟶ retS Ω X) (γ₂ : G₂ ⋙ retS Ω Y ⟶ retS Ω X)
    {χ : Y ⟶ X} (h₁ : ∀ a, IsOver χ (γ₁.app a)) (h₂ : ∀ a, IsOver χ (γ₂.app a)) :
    holimRestrict G₁ (retS Ω Y ⋙ C) ≫ (holim _).map (Functor.whiskerRight γ₁ C) =
      holimRestrict G₂ (retS Ω Y ⋙ C) ≫ (holim _).map (Functor.whiskerRight γ₂ C) := by
  subst h
  have : γ₁ = γ₂ := NatTrans.ext (funext fun a => IsOver.eq rfl (h₁ a) (h₂ a))
  rw [this]

lemma isOver_of_eq' {χ χ' : Y ⟶ X} (h : χ = χ') {A : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω Y}
    {S : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X}
    {m : (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω Y).obj A ⟶
      (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).obj S}
    (hm : IsOver χ m) : IsOver χ' m := h ▸ hm

/-- **Strict unit law.** -/
theorem etMap_id [∀ n, IsLocallyNoetherian (X.obj (op n))] : etMap (Ω := Ω) C (𝟙 X) = 𝟙 _ := by
  have := res_map_congr' C pullS_id (betaS (Ω := Ω) (𝟙 X)) (𝟙 _) (χ := 𝟙 X)
    (fun a => isOver_betaS _ a)
    (fun a => by
      have := isOver_map (Ω := Ω) (𝟙 ((fromSkeleton (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X)).obj a))
      rwa [CategoryTheory.Functor.map_id] at this)
  rw [etMap, this, holimRestrict_id, Functor.whiskerRight_id', Category.id_comp]
  exact (holim _).map_id _

/-- **Strict composition law.** -/
theorem etMap_comp [∀ n, IsLocallyNoetherian (Y.obj (op n))] [∀ n, IsLocallyNoetherian (Z.obj (op n))]
    (ψ : Z ⟶ Y) (φ : Y ⟶ X) :
    etMap (Ω := Ω) C ψ ≫ etMap C φ = etMap C (ψ ≫ φ) := by
  rw [etMap, etMap, etMap, Category.assoc, ← Category.assoc ((holim _).map _),
    ← holimRestrict_naturality, Category.assoc, ← Category.assoc (holimRestrict _ _),
    ← holimRestrict_comp, ← CategoryTheory.Functor.map_comp]
  have e : Functor.whiskerLeft (pullS φ) (Functor.whiskerRight (betaS (Ω := Ω) ψ) C) ≫
      Functor.whiskerRight (betaS φ) C =
      Functor.whiskerRight (Functor.whiskerLeft (pullS φ) (betaS ψ) ≫ betaS φ) C := by
    ext a : 2
    simp
  rw [e]
  exact res_map_congr' C (pullS_comp φ ψ) _ _ (χ := ψ ≫ φ)
    (fun a => (isOver_betaS ψ ((pullS φ).obj a)).comp (isOver_betaS φ a))
    (fun a => isOver_betaS (ψ ≫ φ) a)

end StableAdams.EtaleHomotopyType
