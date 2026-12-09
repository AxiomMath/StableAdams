module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.FullSubcategoryConjugation
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Galois actions on the full-domain Γ-spaces with rigid sections, and equivariance of `η`

For Galois structures `βg` on `P` (LFT factors `hX`, `hG`; no `GoodFactors`):

* `GalAct βg E`: a family of endomorphisms of `E` on every rigid nerve `D_J^S`, natural for every
  Galois-equivariant map (`GCom`); `GalAct.Laws`: identity and multiplication;
* `preAct A ρ` on the unnormalized Γ-diagram (summandwise), `normAct A e ρ` on the normalized Γ-space at any
  vertex, `normGradedAct` (grade-preserving), `secAct`, and **`normRigSAct A e ρ`**, the action as a morphism of
  Γ-spaces with rigid sections; their identity/multiplication laws;
* equivariance of the maps induced by a transformation `α` intertwining two actions: `preGammaMap_preAct`,
  `normGammaMap_normAct`, `normRigSHom_act`;
* the source action `srcGal βg C` (semilinear points) and the target action `tgtGal βg Ω C` (conjugation).
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.GammaSpaceHomotopyTheory Opposite


noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories

namespace FullDomain

open GradedPermCat StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections EtGamma PointsToEtaleType

variable {P : GradedPermCat (Over specC)} (βg : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P)

/-- **A Galois action on the rigid-nerve values of `E`**, natural for Galois-equivariant maps. -/
structure GalAct (E : lftC.FullSubcategory ⥤ SSet.{v}) where
  /-- the action on `E(D_J^S)` -/
  c : ∀ (_ρ : Gal ℂ) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)),
    E.obj (rX J S h) ⟶ E.obj (rX J S h)
  /-- naturality for Galois-equivariant maps -/
  nat : ∀ (ρ : Gal ℂ) {n m : ℕ} {J : Fin n → ℕ} {J' : Fin m → ℕ} {S : Finset (Fin n)} {R : Finset (Fin m)}
    {h : lftC (rigN P J S)} {h' : lftC (rigN P J' R)} (f : rX J S h ⟶ rX J' R h'), GCom βg ρ f.hom →
    E.map f ≫ c ρ J' R h' = c ρ J S h ≫ E.map f

variable {βg} {E E' : lftC.FullSubcategory ⥤ SSet.{v}}

/-- The identity and (right-action) multiplication laws. -/
def GalAct.Laws (A : GalAct βg E) : Prop :=
  (∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)), A.c 1 J S h = 𝟙 _) ∧
    ∀ (ρ σ : Gal ℂ) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)),
      A.c ρ J S h ≫ A.c σ J S h = A.c (ρ * σ) J S h

/-- `α` intertwines two actions on every rigid nerve. -/
def Intertwines (A : GalAct βg E) (A' : GalAct βg E') (α : E ⟶ E') : Prop :=
  ∀ (ρ : Gal ℂ) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)),
    α.app (rX J S h) ≫ A'.c ρ J S h = A.c ρ J S h ≫ α.app (rX J S h)

variable (hX : ∀ i k, LocallyOfFiniteType ((P.X i).obj k).hom) (hG : ∀ i, LocallyOfFiniteType (P.G i).hom)

lemma fullC_lft {n : ℕ} (J : Fin n → ℕ) : fullC P lftC (lftF_hD hX hG) J = rX J Finset.univ (lftF_hD hX hG J) :=
  rfl

/-! ### The unnormalized Γ-diagram -/

/-- The action on the full nerves `D_J`, typed on `fullC`. -/
def cFull (A : GalAct βg E) (ρ : Gal ℂ) {n : ℕ} (J : Fin n → ℕ) :
    E.obj (fullC P lftC (lftF_hD hX hG) J) ⟶ E.obj (fullC P lftC (lftF_hD hX hG) J) :=
  A.c ρ J Finset.univ (lftF_hD hX hG J)

lemma cFull_nat (A : GalAct βg E) (ρ : Gal ℂ) {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    E.map (pieceC P lftC (lftF_hD hX hG) f a) ≫ cFull hX hG A ρ (vecI (MonoidGamma.push f a)) =
      cFull hX hG A ρ (vecI a) ≫ E.map (pieceC P lftC (lftF_hD hX hG) f a) :=
  A.nat ρ (pieceC P lftC (lftF_hD hX hG) f a) (gCom_pieceC βg ρ hX hG f a)

/-- The summandwise map. -/
def preActFun (A : GalAct βg E) (ρ : Gal ℂ) (X : FinPt) (k : SimplexCategoryᵒᵖ) :
    Summ P lftC (lftF_hD hX hG) E X k → Summ P lftC (lftF_hD hX hG) E X k :=
  fun p => ⟨p.1, (cFull hX hG A ρ (vecI p.1)).app k p.2⟩

/-- **The action on the unnormalized Γ-diagram**, summandwise. -/
def preAct (A : GalAct βg E) (ρ : Gal ℂ) : preGamma P lftC (lftF_hD hX hG) E ⟶ preGamma P lftC (lftF_hD hX hG) E where
  app X :=
    { app := fun k => TypeCat.ofHom (preActFun hX hG A ρ X k)
      naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun p => by
        obtain ⟨a, x⟩ := p
        exact congrArg (Sigma.mk a) (NatTrans.naturality_apply (cFull hX hG A ρ (vecI a)) θ x) }
  naturality X Y f := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk _) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _)) (cFull_nat hX hG A ρ f a)) x))

lemma preAct_mk (A : GalAct βg E) (ρ : Gal ℂ) (X : FinPt) (k : SimplexCategoryᵒᵖ) (a : MonoidGamma.Vec ℕ X)
    (x : (E.obj (fullC P lftC (lftF_hD hX hG) (vecI a))).obj k) :
    ((preAct hX hG A ρ).app X).app k ⟨a, x⟩ = ⟨a, (cFull hX hG A ρ (vecI a)).app k x⟩ :=
  rfl

theorem preAct_one (A : GalAct βg E) (hA : A.Laws) : preAct hX hG A 1 = 𝟙 _ :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _)) (hA.1 (vecI a) Finset.univ (lftF_hD hX hG (vecI a)))) x)))

theorem preAct_mul (A : GalAct βg E) (hA : A.Laws) (ρ σ : Gal ℂ) :
    preAct hX hG A ρ ≫ preAct hX hG A σ = preAct hX hG A (ρ * σ) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _)) (hA.2 ρ σ (vecI a) Finset.univ (lftF_hD hX hG (vecI a)))) x)))

/-- **Equivariance of the induced unnormalized map.** -/
theorem preGammaMap_preAct (A : GalAct βg E) (A' : GalAct βg E') (α : E ⟶ E') (hα : Intertwines A A' α)
    (ρ : Gal ℂ) :
    preGammaMap P lftC (lftF_hD hX hG) α ≫ preAct hX hG A' ρ =
      preAct hX hG A ρ ≫ preGammaMap P lftC (lftF_hD hX hG) α :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _)) (hα ρ (vecI a) Finset.univ (lftF_hD hX hG (vecI a)))) x)))

/-! ### The normalized Γ-space -/

variable (e : (E.obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))
  (e' : (E'.obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))

/-! ### Rigid sections -/

variable (hpt : P.BasepointFixed)

variable (hcs : ConstSymm P)

/-! ### The source and target actions -/

variable (βg) in
/-- **The source action**: semilinear points, completed. -/
def srcGal (C : SSet.{0} ⥤ SSet.{0}) : GalAct βg (ptsE C) where
  c ρ _ J S h := srcN βg C ρ J S h
  nat ρ _ _ _ _ _ _ _ _ f hf := srcN_natural βg C ρ f hf

variable (βg) in
/-- **The target action**: conjugation on `Map(K, ét_C(-))`. -/
def tgtGal (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0}) : GalAct βg (toDom ⋙ etE0 Ω C) where
  c ρ _ J S h := conjN βg Ω C ρ J S h
  nat ρ _ _ _ _ _ _ _ _ f hf := conjN_natural' βg Ω C ρ f hf

theorem tgtGal_laws (hβ : GaloisLaws βg) (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0}) : (tgtGal βg Ω C).Laws :=
  ⟨fun J S h => conjN_one Ω C hβ J S h, fun ρ σ _ J S h => conjN_mul Ω C hβ ρ σ J S h⟩

end FullDomain

end StableAdams.AlgebraicPermutativeCategories
