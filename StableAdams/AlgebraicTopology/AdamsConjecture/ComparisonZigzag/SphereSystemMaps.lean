module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLegs
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ConstantSymmetryLabels
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.BasepointFixed
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ZigzagToDGL
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The maps `z` and `τ̃` between the étale Γ-spaces with rigid sections of the three sphere systems

For a functor `F : P ⟶ Q` of graded permutative categories over `Spec ℂ` (good factors, fixed basepoints,
grade-constant symmetry on both sides) and any `E : LFTSimp ⥤ SSet.{1}`:

* `homRC F J S`, `homFC F J`: the actual induced maps of rigid and full diagonal nerves (`homDiag`), and
  their compatibility with the May pieces (`homFC_pieceC`), the rigid insertions into
  the full nerve (`homRC_insCF`, from `homDiag_ins`) and every map of the rigid category (`homRC_rigid`, from
  `homDiag_retr`, `homDiag_ins` through `diagHom_comp`);
* `preHomC F E`: the induced map of the unbased Γ-diagrams, summandwise `E` of `homFC`; `normHomC`, the map
  of normalized Γ-spaces (any vertices), and the grade-preserving `gradedHomC`;
* **`zRigHom F E e e'`**: the actual map of Γ-spaces with rigid sections `etRigObj P E e ⟶ etRigObj Q E e'`, with
  section maps the collapsed `E(homRC F)` (`zRigHom_φ`);
* **naturality**: for every transformation `θ : E ⟶ E'` the square
  `etRigHom θ ≫ zRigHom F E' = zRigHom F E ≫ etRigHom θ` (`zRigHom_natural`), so every row map commutes with `z`
  and `τ̃`;
* the actual paper maps `rigZ = zRigHom (sphereZHom specC)` (`𝓝(𝒟¹) → 𝓝(𝒮)`) and
  `rigTau = zRigHom sphereTauHom` (`𝓝(𝒟¹) → GL(𝒟)`).
-/

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma

noncomputable section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable {P Q : GradedPermCat (Over specC)} (hP : GoodFactors P) (hQ : GoodFactors Q)
  (F : GradedPermCat.Hom P Q)

/-- The induced map of rigid nerves, in `lftC`. -/
abbrev homRC {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) :
    rigC P lftC (lft_hR P hP) J S ⟶ rigC Q lftC (lft_hR Q hQ) J S :=
  ObjectProperty.homMk (homDiag F J S)

/-- The induced map of full nerves, in `lftC`. -/
abbrev homFC {n : ℕ} (J : Fin n → ℕ) :
    fullC P lftC (lft_hD P hP) J ⟶ fullC Q lftC (lft_hD Q hQ) J :=
  ObjectProperty.homMk (homDiag F J Finset.univ)

theorem homFC_pieceC {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    homFC hP hQ F (vecI a) ≫ pieceC Q lftC (lft_hD Q hQ) f a =
      pieceC P lftC (lft_hD P hP) f a ≫ homFC hP hQ F (vecI (MonoidGamma.push f a)) :=
  ObjectProperty.hom_ext _ (by
    show homDiag F (vecI a) Finset.univ ≫ (diagMap Q (vecI a) (toPtMap f) ≫ eqToHom _) =
      (diagMap P (vecI a) (toPtMap f) ≫ eqToHom _) ≫ homDiag F _ Finset.univ
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom _) (homDiag_fd F (vecI a) (toPtMap f))).trans
      ((Category.assoc _ _ _).trans ((congrArg (diagMap P (vecI a) (toPtMap f) ≫ ·)
        (homDiag_eqToHom F (vecI_push f a))).trans (Category.assoc _ _ _).symm))))

variable (hpP : P.BasepointFixed) (hpQ : Q.BasepointFixed)

theorem homRC_insCF {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)) :
    homRC hP hQ F J R ≫ insCF lftC (lft_hD Q hQ) (lft_hR Q hQ) hpQ J R =
      insCF lftC (lft_hD P hP) (lft_hR P hP) hpP J R ≫ homFC hP hQ F J :=
  ObjectProperty.hom_ext _ (homDiag_ins F J hpP hpQ R Finset.univ).symm

theorem homRC_rigid {n : ℕ} (J : Fin n → ℕ) {S T : RS n} (g : S ⟶ T) :
    (rigidNerveC lftC (lft_hR P hP) hpP J).map g ≫ homRC hP hQ F J (nz T.carrier) =
      homRC hP hQ F J (nz S.carrier) ≫ (rigidNerveC lftC (lft_hR Q hQ) hpQ J).map g := by
  apply ObjectProperty.hom_ext
  change (rigCoord P hpP J _ _).diagHom ≫ homDiag F J _ = homDiag F J _ ≫ (rigCoord Q hpQ J _ _).diagHom
  refine (congrArg (· ≫ homDiag F J _) (SimplicialCoordFunctor.diagHom_comp _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (homDiag F J _ ≫ ·) (SimplicialCoordFunctor.diagHom_comp _ _)).symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (homDiag_ins F J hpP hpQ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (homDiag_retr F J _)).trans (Category.assoc _ _ _))))

variable (E : LFTSimp ⥤ SSet.{1})

/-- `E` of the induced nerve maps on the summands. -/
def preHomCFun (X : FinPt) (k : SimplexCategoryᵒᵖ) :
    FullDomain.Summ P lftC (lft_hD P hP) E X k → FullDomain.Summ Q lftC (lft_hD Q hQ) E X k :=
  fun p => ⟨p.1, (E.map (homFC hP hQ F (vecI p.1))).app k p.2⟩

/-- **The induced map of unbased Γ-diagrams.** -/
def preHomC : FullDomain.preGamma P lftC (lft_hD P hP) E ⟶ FullDomain.preGamma Q lftC (lft_hD Q hQ) E where
  app X :=
    { app := fun k => TypeCat.ofHom (preHomCFun hP hQ F E X k)
      naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun p => by
        obtain ⟨a, x⟩ := p
        exact congrArg (fun y => (⟨a, y⟩ : FullDomain.Summ Q lftC (lft_hD Q hQ) E X k'))
          (NatTrans.naturality_apply (E.map (homFC hP hQ F (vecI a))) θ x) }
  naturality X Y f := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    show (⟨MonoidGamma.push f a, (E.map (homFC hP hQ F _)).app k ((E.map (pieceC P lftC _ f a)).app k x)⟩ :
        FullDomain.Summ Q lftC (lft_hD Q hQ) E Y k) =
      ⟨MonoidGamma.push f a, (E.map (pieceC Q lftC _ f a)).app k ((E.map (homFC hP hQ F _)).app k x)⟩
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← E.map_comp, ← E.map_comp, homFC_pieceC])

variable (e : Vtx E)

/-- **The induced map of normalized Γ-spaces.** -/
def normHomC {Q : GradedPermCat (Over specC)} (hQ : GoodFactors Q) (F : GradedPermCat.Hom P Q) (e' : Vtx E) :
    normGammaC P lftC (lft_hD P hP) E lft_hT e ⟶ normGammaC Q lftC (lft_hD Q hQ) E lft_hT e' :=
  ObjectProperty.homMk (EtGamma.normMap (zeroFam P lftC (lft_hD P hP) E lft_hT e)
    (zeroFam Q lftC (lft_hD Q hQ) E lft_hT e') (preHomC hP hQ F E))

/-- **The grade-preserving map.** -/
def gradedHomC (e' : Vtx E) :
    GradedHom (normGraded P lftC (lft_hD P hP) E lft_hT e) (normGraded Q lftC (lft_hD Q hQ) E lft_hT e') :=
  ⟨normHomC hP E e hQ F e', fun n K q => by
    induction q using Quot.ind with
    | mk p => obtain ⟨a, x⟩ := p; rfl⟩

variable (hcsP : ConstSymm P) (hcsQ : ConstSymm Q)

/-- The section maps commute with the embeddings into the normalized grade fibres. -/
theorem zRig_emb (e' : Vtx E) (n : ℕ) (I : Vec n) (S : RS n) :
    (collapseF (I = zv (FinPt.of n))).map (E.map (homRC hP hQ F (vecI I) (nz S.carrier))) ≫
        normEmb lftC (lft_hD Q hQ) E lft_hT e' (lft_hR Q hQ) hpQ n I S =
      normEmb lftC (lft_hD P hP) E lft_hT e (lft_hR P hP) hpP n I S ≫
        (gradedHomC hP hQ F E e e').fiberMap n I :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    have h := congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app (E.map φ) k) : _ → _) x)
      (homRC_insCF hP hQ F hpP hpQ (vecI I) (nz S.carrier))
    simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact Subtype.ext (congrArg (Quot.mk _) (congrArg (Sigma.mk I) h)))

/-- The section maps commute with every map of the rigid category (both rigid directions). -/
theorem zRig_natural (n : ℕ) (I : Vec n) {S T : RS n} (g : S ⟶ T) :
    (normSec lftC E (lft_hR P hP) hpP n I).map g ≫
        (collapseF (I = zv (FinPt.of n))).map (E.map (homRC hP hQ F (vecI I) (nz T.carrier))) =
      (collapseF (I = zv (FinPt.of n))).map (E.map (homRC hP hQ F (vecI I) (nz S.carrier))) ≫
        (normSec lftC E (lft_hR Q hQ) hpQ n I).map g := by
  exact ((collapseF (I = zv (FinPt.of n))).map_comp _ _).symm.trans
    ((congrArg (collapseF (I = zv (FinPt.of n))).map ((E.map_comp _ _).symm.trans
      ((congrArg E.map (homRC_rigid hP hQ F hpP hpQ (vecI I) g)).trans (E.map_comp _ _)))).trans
      ((collapseF (I = zv (FinPt.of n))).map_comp _ _))

/-- **The map of Γ-spaces with rigid sections induced by `F`.** -/
def zRigHom (e' : Vtx E) : etRigObj P hP hpP hcsP E e ⟶ etRigObj Q hQ hpQ hcsQ E e' where
  base := gradedHomC hP hQ F E e e'
  φ n I S := (collapseF (I = zv (FinPt.of n))).map (E.map (homRC hP hQ F (vecI I) (nz S.carrier)))
  φ_emb n I S := zRig_emb hP hQ F hpP hpQ E e e' n I S
  φ_natural n I _ _ g := zRig_natural hP hQ F hpP hpQ E n I g

theorem zRigHom_φ (e' : Vtx E) (n : ℕ) (I : Vec n) (S : RS n) :
    (show RigSHom _ _ from zRigHom hP hQ F hpP hpQ E e hcsP hcsQ e').φ n I S =
      (collapseF (I = zv (FinPt.of n))).map (E.map (homRC hP hQ F (vecI I) (nz S.carrier))) := rfl

/-- **Naturality of the induced map in every transformation**: the rows commute with `z` and `τ̃`. -/
theorem zRigHom_natural {E' : LFTSimp ⥤ SSet.{1}} (θ : E ⟶ E') (e' : Vtx E) (f : Vtx E') (f' : Vtx E') :
    etRigHom hP hpP hcsP θ e f ≫ zRigHom hP hQ F hpP hpQ E' f hcsP hcsQ f' =
      zRigHom hP hQ F hpP hpQ E e hcsP hcsQ e' ≫ etRigHom hQ hpQ hcsQ θ e' f' := by
  refine RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
    NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun q => ?_))))))
  induction q using Quot.ind with
  | mk p =>
    obtain ⟨a, x⟩ := p
    exact congrArg (Quot.mk _) (congrArg (Sigma.mk a)
      (ConcreteCategory.congr_hom (congrArg (fun φ => NatTrans.app φ k)
        (θ.naturality (homFC hP hQ F (vecI a)))) x).symm)

/-! ### The actual paper maps -/

/-- `z : 𝓝(𝒟¹) → 𝓝(𝒮)` on rigid sections. -/
abbrev rigZ (e : Vtx E) (e' : Vtx E) :=
  zRigHom goodFactors_EN goodFactors_SN (sphereZHom specC) (basepointFixed_EN specC) (basepointFixed_SN specC)
    E e (StableAdams.AlgebraicPermutativeCategories.constSymm_EN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) e'

/-- `τ̃ : 𝓝(𝒟¹) → GL(𝒟)` on rigid sections. -/
abbrev rigTau (e : Vtx E) (e' : Vtx E) :=
  zRigHom goodFactors_EN goodFactors_DGL (sphereTauHom (B := specC)) (basepointFixed_EN specC)
    (basepointFixed_DGL specC) E e (StableAdams.AlgebraicPermutativeCategories.constSymm_EN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_DGL specC) e'

end StableAdams.ArithmeticFractureSquare.ModP.Et
