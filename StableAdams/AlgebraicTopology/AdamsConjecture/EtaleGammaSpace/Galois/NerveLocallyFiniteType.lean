module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.PointComparison.FullSubcategoryEquivariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategoryRigidSectionMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The Galois Γ assembly under the stated nerve hypotheses

The comparison requires every full and rigid diagonal nerve to be degreewise
locally of finite type; factorwise LFT is only a sufficient specialization.

Namespace `FullDomain.Nerve`. The hypotheses are the exact memberships
`hD : ∀ {n} (J : Fin n → ℕ), lftC (diagN P J)` and `hR : ∀ {n} J S, lftC (rigN P J S)`. For a
Galois action `A : GalAct βg E` on a functor `E : lftC.FullSubcategory ⥤ SSet`:

* `preAct`, `normAct`, `normRigSAct`: the induced actions on the unnormalized Γ-diagram, on the
  normalized Γ-space and on the Γ-space with rigid sections; under `A.Laws` they are strict right
  actions (`preAct_one`, `preAct_mul`, `normAct_one`, `normAct_mul`, `normRigSAct_one`,
  `normRigSAct_mul`);
* `preGammaMap_preAct`, `normGammaMap_normAct`, `normRigSHom_act`: the maps induced by a
  transformation `α : E ⟶ E'` that intertwines two actions are equivariant;
* `srcGammaLFT`, `srcNormLFT`, `srcRigSLFT`: the normalized source Γ-space of gradewise completed
  complex points, with the actions induced by `srcGal`.
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.GammaSpaceHomotopyTheory Opposite MonoidalCategory MonoidalClosed

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories

namespace FullDomain

namespace Nerve

open GradedPermCat StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections EtGamma PointsToEtaleType StableAdams.ArithmeticFractureSquare.Totalization

/-! ### Equivariance of the full-subcategory maps -/

section symmN

variable {P : GradedPermCat (Over specC)} (βg : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P) (ρ : Gal ℂ)

variable (hD : ∀ {n : ℕ} (J : Fin n → ℕ), lftC (diagN P J))
  (hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), lftC (rigN P J S))
  (hpt : P.BasepointFixed)

include hD hR

lemma gCom_pieceC {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    GCom βg ρ (pieceC P lftC hD f a).hom := by
  change GCom βg ρ (diagMap P (vecI a) (toPtMap f) ≫ CategoryTheory.eqToHom (congrArg (diagN P) (vecI_push f a)))
  exact (gCom_fd βg ρ _ _).comp (GCom.eqToHom (vecI_push f a) rfl _)

lemma gCom_insCF {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)) :
    GCom βg ρ (insCF lftC hD hR hpt J R).hom :=
  gCom_ins βg ρ hpt J R Finset.univ

lemma gCom_rigidNerveC {n : ℕ} (J : Fin n → ℕ) {S T : RS n} (f : S ⟶ T) :
    GCom βg ρ ((rigidNerveC lftC hR hpt J).map f).hom :=
  gCom_rigCoord βg ρ hpt J _ _

end symmN

/-! ### Actions on the Γ-diagrams and rigid sections -/

section gammaN

variable {P : GradedPermCat (Over specC)} {βg : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P}
  {E E' : lftC.FullSubcategory ⥤ SSet.{v}}

variable (hD : ∀ {n : ℕ} (J : Fin n → ℕ), lftC (diagN P J))
  (hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), lftC (rigN P J S))

include hD hR

lemma fullC_lft {n : ℕ} (J : Fin n → ℕ) : fullC P lftC hD J = rX J Finset.univ (hD J) :=
  rfl

/-! ### The unnormalized Γ-diagram -/

/-- The action on the full nerves `D_J`, typed on `fullC`. -/
def cFull (A : GalAct βg E) (ρ : Gal ℂ) {n : ℕ} (J : Fin n → ℕ) :
    E.obj (fullC P lftC hD J) ⟶ E.obj (fullC P lftC hD J) :=
  A.c ρ J Finset.univ (hD J)

lemma cFull_nat (A : GalAct βg E) (ρ : Gal ℂ) {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    E.map (pieceC P lftC hD f a) ≫ cFull hD A ρ (vecI (MonoidGamma.push f a)) =
      cFull hD A ρ (vecI a) ≫ E.map (pieceC P lftC hD f a) :=
  A.nat ρ (pieceC P lftC hD f a) (gCom_pieceC βg ρ hD hR f a)

/-- The summandwise map. -/
def preActFun (A : GalAct βg E) (ρ : Gal ℂ) (X : FinPt) (k : SimplexCategoryᵒᵖ) :
    Summ P lftC hD E X k → Summ P lftC hD E X k :=
  fun p => ⟨p.1, (cFull hD A ρ (vecI p.1)).app k p.2⟩

/-- **The action on the unnormalized Γ-diagram**, summandwise. -/
def preAct (A : GalAct βg E) (ρ : Gal ℂ) : preGamma P lftC hD E ⟶ preGamma P lftC hD E where
  app X :=
    { app := fun k => TypeCat.ofHom (preActFun hD A ρ X k)
      naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun p => by
        obtain ⟨a, x⟩ := p
        exact congrArg (Sigma.mk a) (NatTrans.naturality_apply (cFull hD A ρ (vecI a)) θ x) }
  naturality X Y f := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk _) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _)) (cFull_nat hD hR A ρ f a)) x))

lemma preAct_mk (A : GalAct βg E) (ρ : Gal ℂ) (X : FinPt) (k : SimplexCategoryᵒᵖ) (a : MonoidGamma.Vec ℕ X)
    (x : (E.obj (fullC P lftC hD (vecI a))).obj k) :
    ((preAct hD hR A ρ).app X).app k ⟨a, x⟩ = ⟨a, (cFull hD A ρ (vecI a)).app k x⟩ :=
  rfl

theorem preAct_one (A : GalAct βg E) (hA : A.Laws) : preAct hD hR A 1 = 𝟙 _ :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _)) (hA.1 (vecI a) Finset.univ (hD (vecI a)))) x)))

theorem preAct_mul (A : GalAct βg E) (hA : A.Laws) (ρ σ : Gal ℂ) :
    preAct hD hR A ρ ≫ preAct hD hR A σ = preAct hD hR A (ρ * σ) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _)) (hA.2 ρ σ (vecI a) Finset.univ (hD (vecI a)))) x)))

/-- **Equivariance of the induced unnormalized map.** -/
theorem preGammaMap_preAct (A : GalAct βg E) (A' : GalAct βg E') (α : E ⟶ E') (hα : Intertwines A A' α)
    (ρ : Gal ℂ) :
    preGammaMap P lftC hD α ≫ preAct hD hR A' ρ =
      preAct hD hR A ρ ≫ preGammaMap P lftC hD α :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _)) (hα ρ (vecI a) Finset.univ (hD (vecI a)))) x)))

/-! ### The normalized Γ-space -/

variable (e : (E.obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))
  (e' : (E'.obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))

/-- **The action on the normalized Γ-space** (any vertex). -/
def normAct (A : GalAct βg E) (ρ : Gal ℂ) :
    normGammaC P lftC hD E lft_hT e ⟶ normGammaC P lftC hD E lft_hT e :=
  ObjectProperty.homMk (EtGamma.normMap _ _ (preAct hD hR A ρ))

theorem normAct_one (A : GalAct βg E) (hA : A.Laws) : normAct hD hR e A 1 = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  change EtGamma.normMap _ _ (preAct hD hR A 1) = 𝟙 _
  rw [preAct_one hD hR A hA]
  exact EtGamma.normMap_id _

theorem normAct_mul (A : GalAct βg E) (hA : A.Laws) (ρ σ : Gal ℂ) :
    normAct hD hR e A ρ ≫ normAct hD hR e A σ = normAct hD hR e A (ρ * σ) := by
  refine ObjectProperty.hom_ext _ ?_
  change EtGamma.normMap _ _ (preAct hD hR A ρ) ≫ EtGamma.normMap _ _ (preAct hD hR A σ) =
    EtGamma.normMap _ _ (preAct hD hR A (ρ * σ))
  rw [← EtGamma.normMap_comp, preAct_mul hD hR A hA]

/-- **Equivariance of the induced normalized map** (arbitrary vertices). -/
theorem normGammaMap_normAct (A : GalAct βg E) (A' : GalAct βg E') (α : E ⟶ E') (hα : Intertwines A A' α)
    (ρ : Gal ℂ) :
    normGammaMap P lftC hD α lft_hT e e' ≫ normAct hD hR e' A' ρ =
      normAct hD hR e A ρ ≫ normGammaMap P lftC hD α lft_hT e e' := by
  refine ObjectProperty.hom_ext _ ?_
  change EtGamma.normMap _ _ (preGammaMap P lftC hD α) ≫ EtGamma.normMap _ _ (preAct hD hR A' ρ) =
    EtGamma.normMap _ _ (preAct hD hR A ρ) ≫ EtGamma.normMap _ _ (preGammaMap P lftC hD α)
  rw [← EtGamma.normMap_comp, ← EtGamma.normMap_comp, preGammaMap_preAct hD hR A A' α hα ρ]

lemma normAct_grade (A : GalAct βg E) (ρ : Gal ℂ) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (q : EtGamma.NLevel (preGamma P lftC hD E) (FinPt.of n) k) :
    (normGraded P lftC hD E lft_hT e).grade n k
        ((((normAct hD hR e A ρ).hom.app _).app k).toFun q) =
      (normGraded P lftC hD E lft_hT e).grade n k q := by
  induction q using Quot.ind with | mk p => obtain ⟨a, x⟩ := p; rfl

/-- The grade-preserving action. -/
def normGradedAct (A : GalAct βg E) (ρ : Gal ℂ) :
    GradedHom (normGraded P lftC hD E lft_hT e) (normGraded P lftC hD E lft_hT e) :=
  ⟨normAct hD hR e A ρ, normAct_grade hD hR e A ρ⟩

/-! ### Rigid sections -/

variable (hpt : P.BasepointFixed)

/-- The action on the normalized rigid sections (collapse of the rigid-nerve action). -/
def secAct (A : GalAct βg E) (ρ : Gal ℂ) (n : ℕ) (I : Vec n) :
    normSec lftC E hR hpt n I ⟶ normSec lftC E hR hpt n I where
  app S := (collapseF (I = zv (FinPt.of n))).map (A.c ρ (vecI I) (nz S.carrier) (hR _ _))
  naturality S T f := by
    change (collapseF _).map (E.map _) ≫ (collapseF _).map _ = (collapseF _).map _ ≫ (collapseF _).map (E.map _)
    rw [← Functor.map_comp, ← Functor.map_comp,
      A.nat ρ ((rigidNerveC lftC hR hpt (vecI I)).map f) (gCom_rigidNerveC βg ρ hD hR hpt (vecI I) f)]

lemma secAct_mk (A : GalAct βg E) (ρ : Gal ℂ) (n : ℕ) (I : Vec n) (S : RS n) (k : SimplexCategoryᵒᵖ)
    (x : ((secC lftC E hR hpt n I).obj S).obj k) :
    ((secAct hD hR hpt A ρ n I).app S).app k (Quot.mk _ x) =
      Quot.mk _ ((A.c ρ (vecI I) (nz S.carrier) (hR _ _)).app k x) := rfl

/-- The rigid-nerve action is compatible with the embeddings into the grading fibres. -/
lemma embP_act (A : GalAct βg E) (ρ : Gal ℂ) (n : ℕ) (I : Vec n) (S : RS n) (k : SimplexCategoryᵒᵖ)
    (x : ((secC lftC E hR hpt n I).obj S).obj k) :
    ((embP lftC hD E hR hpt n I S).app k
        ((A.c ρ (vecI I) (nz S.carrier) (hR _ _)).app k x)).1 =
      ((preAct hD hR A ρ).app (FinPt.of n)).app k ((embP lftC hD E hR hpt n I S).app k x).1 := by
  have h := A.nat ρ (insCF lftC hD hR hpt (vecI I) (nz S.carrier))
    (gCom_insCF βg ρ hD hR hpt (vecI I) (nz S.carrier))
  have h' := congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _) x) h
  exact congrArg (Sigma.mk I) h'.symm

theorem secAct_emb (A : GalAct βg E) (ρ : Gal ℂ) (n : ℕ) (I : Vec n) (S : RS n) :
    (secAct hD hR hpt A ρ n I).app S ≫ normEmb lftC hD E lft_hT e hR hpt n I S =
      normEmb lftC hD E lft_hT e hR hpt n I S ≫ (normGradedAct hD hR e A ρ).fiberMap n I :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact Subtype.ext (congrArg (Quot.mk _) (embP_act hD hR hpt A ρ n I S k x)))

variable (hcs : ConstSymm P)

/-- **The Galois action as a morphism of Γ-spaces with rigid sections.** -/
def normRigSAct (A : GalAct βg E) (ρ : Gal ℂ) :
    RigSHom (normRigS lftC hD E lft_hT e hR hpt hcs)
      (normRigS lftC hD E lft_hT e hR hpt hcs) where
  base := normGradedAct hD hR e A ρ
  φ n I S := (secAct hD hR hpt A ρ n I).app S
  φ_emb n I S := secAct_emb hD hR e hpt A ρ n I S
  φ_natural n I _ _ g := (secAct hD hR hpt A ρ n I).naturality g

theorem normRigSAct_one (A : GalAct βg E) (hA : A.Laws) : normRigSAct hD hR e hpt hcs A 1 = RigSHom.id _ :=
  RigSHom.ext (GradedHom.ext (normAct_one hD hR e A hA))

theorem normRigSAct_mul (A : GalAct βg E) (hA : A.Laws) (ρ σ : Gal ℂ) :
    (normRigSAct hD hR e hpt hcs A ρ).comp (normRigSAct hD hR e hpt hcs A σ) = normRigSAct hD hR e hpt hcs A (ρ * σ) :=
  RigSHom.ext (GradedHom.ext (normAct_mul hD hR e A hA ρ σ))

/-- **Equivariance of the induced morphism of Γ-spaces with rigid sections.** -/
theorem normRigSHom_act (A : GalAct βg E) (A' : GalAct βg E') (α : E ⟶ E') (hα : Intertwines A A' α) (ρ : Gal ℂ) :
    (normRigSHom lftC hD hR hpt α lft_hT e e' hcs).comp (normRigSAct hD hR e' hpt hcs A' ρ) =
      (normRigSAct hD hR e hpt hcs A ρ).comp (normRigSHom lftC hD hR hpt α lft_hT e e' hcs) :=
  RigSHom.ext (GradedHom.ext (normGammaMap_normAct hD hR e e' A A' α hα ρ))

end gammaN

/-! ### The normalized source Γ-space -/

section etaN

variable (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω]

variable {P : GradedPermCat (Over specC)}
  (hD : ∀ {n : ℕ} (J : Fin n → ℕ), lftC (diagN P J))
  (hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), lftC (rigN P J S))
  (e : ((etaSrc p).obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))

include hD hR

/-- **The normalized source Γ-space**: gradewise completed complex points, global zero-grade quotient at `e`. -/
abbrev srcGammaLFT : GammaSpace.{1} := normGammaC P lftC hD (etaSrc p) lft_hT e

variable {p} (hpt : P.BasepointFixed) (hcs : ConstSymm P)

end etaN

/-! ### The source Galois action -/

section galN

variable {P : GradedPermCat (Over specC)} (D : IntDescent P) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω]

variable (hD : ∀ {n : ℕ} (J : Fin n → ℕ), lftC (diagN P J))
  (hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), lftC (rigN P J S))
  (e : ((etaSrc p).obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))

include hD hR

/-- The source Galois action on the normalized source Γ-space. -/
abbrev srcNormLFT (ρ : Gal ℂ) : srcGammaLFT p hD e ⟶ srcGammaLFT p hD e :=
  normAct hD hR e (srcGal D.βg (completionFunctor₀ p)) ρ

variable (hpt : P.BasepointFixed) (hcs : ConstSymm P)

/-- The source action on the source Γ-space with rigid sections. -/
abbrev srcRigSLFT (ρ : Gal ℂ) :=
  normRigSAct hD hR e hpt hcs (srcGal D.βg (completionFunctor₀ p)) ρ

end galN

end Nerve

end FullDomain

end StableAdams.AlgebraicPermutativeCategories
