module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategoryRigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Normalization
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.ZeroGrade
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The full-domain algebraic Γ-space with a contractible terminal value

For an arbitrary full subcategory `C` (witnesses `hT`, `hD`, `hR`) and an unbased `E0 : C ⥤ SSet.{v}` whose
terminal value is only given a vertex `e` (no singleton hypothesis):

* `zeroValueIso`: the value of the unbased diagram on `𝟎` is `E0(*)`, by an actual isomorphism;
* `inIm_iff_zero`: the image of the zero value is exactly the zero-rank summand;
* `normGraded`: the zero-summand quotient (`EtGamma.normGamma`, pointed by the vertex) as a `GradedGamma.{v}`
  graded by `ℕ`-vectors (`gradeN`);
* `normRigS : RigS (normGraded …)`: the collapsed rigid pieces (a piece is collapsed to its quotient
  by the total relation exactly at zero rank), every field proved; the embedding of the full piece
  into the quotient fiber is an isomorphism (`isIso_normEmb_full`).
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  StableAdams.GammaSpaceHomotopyTheory Opposite

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace FullDomain

open GradedPermCat StrictPermCat

/-! ### Collapsing a simplicial set under a proposition -/

section collapse

/-- `X` collapsed by the total relation when `c` holds (and unchanged otherwise). -/
def collapse (c : Prop) (X : SSet.{v}) : SSet.{v} where
  obj k := Quot (fun _ _ : X.obj k => c)
  map θ := TypeCat.ofHom (Quot.map (X.map θ) fun _ _ h => h)
  map_id k := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with
    | mk x => exact congrArg (Quot.mk _) (Functor.map_id_apply X k x)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with
    | mk x => exact congrArg (Quot.mk _) (Functor.map_comp_apply X θ θ' x)

/-- The induced map. -/
def collapseMap {c c' : Prop} (h : c → c') {X Y : SSet.{v}} (f : X ⟶ Y) : collapse c X ⟶ collapse c' Y where
  app k := TypeCat.ofHom (Quot.map (f.app k) fun _ _ hc => h hc)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with
    | mk x => exact congrArg (Quot.mk _) (NatTrans.naturality_apply f θ x)

lemma collapseMap_mk {c c' : Prop} (h : c → c') {X Y : SSet.{v}} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    (collapseMap h f).app k (Quot.mk _ x) = Quot.mk _ (f.app k x) := rfl

lemma collapseMap_comp {c c' c'' : Prop} (h : c → c') (h' : c' → c'') {X Y Z : SSet.{v}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    collapseMap h f ≫ collapseMap h' g = collapseMap (h' ∘ h) (f ≫ g) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q; rfl)

/-- Collapsing as a functor. -/
def collapseF (c : Prop) : SSet.{v} ⥤ SSet.{v} where
  obj := collapse c
  map f := collapseMap id f
  map_id X := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with | mk x => rfl)
  map_comp f g := (collapseMap_comp id id f g).symm

/-- When `c` fails nothing is collapsed: an actual isomorphism. -/
def collapseIsoOfNot {c : Prop} (hc : ¬ c) (X : SSet.{v}) : collapse c X ≅ X where
  hom :=
    { app := fun k => TypeCat.ofHom (Quot.lift id fun _ _ h => absurd h hc)
      naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun q => by
        induction q using Quot.ind with | mk x => rfl }
  inv :=
    { app := fun k => TypeCat.ofHom (Quot.mk _)
      naturality := fun _ _ _ => rfl }
  hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with | mk x => rfl)
  inv_hom_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- When `c` holds the collapse is degreewise subsingleton. -/
lemma collapse_subsingleton {c : Prop} (hc : c) (X : SSet.{v}) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((collapse c X).obj k) :=
  ⟨fun q q' => by
    induction q using Quot.ind with
    | mk x => induction q' using Quot.ind with
      | mk y => exact Quot.sound hc⟩

end collapse

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B))
  (hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)) (E0 : C.FullSubcategory ⥤ SSet.{v})

/-! ### Zero-rank maps and the zero value -/

section zero

/-- Maps into a zero-grade full nerve are unique. -/
lemma zero_hom_ext {n : ℕ} {J : Fin n → ℕ} (hJ : ∀ t, J t = 0) {Y : C.FullSubcategory}
    (f g : Y ⟶ fullC P C hD J) : f = g := by
  obtain rfl : J = fun _ => 0 := funext hJ
  exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun s => (isTerminal_diagN_zero P s).hom_ext _ _))

/-- The map into a zero-grade full nerve. -/
noncomputable def toZeroC {n : ℕ} {J : Fin n → ℕ} (hJ : ∀ t, J t = 0) (Y : C.FullSubcategory) :
    Y ⟶ fullC P C hD J := by
  obtain rfl : J = fun _ => 0 := funext hJ
  exact ObjectProperty.homMk
    { app := fun s => (isTerminal_diagN_zero P s).from _
      naturality := fun _ _ _ => (isTerminal_diagN_zero P _).hom_ext _ _ }

/-- **Every map between zero-grade full nerves is an isomorphism.** -/
lemma isIso_zero_map {n n' : ℕ} {J : Fin n → ℕ} {J' : Fin n' → ℕ} (hJ : ∀ t, J t = 0) (hJ' : ∀ t, J' t = 0)
    (f : fullC P C hD J ⟶ fullC P C hD J') : IsIso f :=
  ⟨⟨toZeroC P C hD hJ _, zero_hom_ext P C hD hJ _ _, zero_hom_ext P C hD hJ' _ _⟩⟩

/-- **The image of the zero value is exactly the zero-rank summand.** -/
theorem inIm_iff_zero {X : FinPt} {k : SimplexCategoryᵒᵖ} (p : Summ P C hD E0 X k) :
    EtGamma.InIm (preGamma P C hD E0) X k p ↔ p.1 = zv X := by
  constructor
  · rintro ⟨⟨a, y⟩, rfl⟩
    show MonoidGamma.push (FinPt.fromZero X) a = zv X
    rw [EtGamma.zv_zero_eq a, push_zv]
  · intro h
    obtain ⟨a, x⟩ := p
    obtain rfl : a = zv X := h
    let f := pieceC P C hD (FinPt.fromZero X) (zv (FinPt.of 0)) ≫
      eqToHom (congrArg (fun a => fullC P C hD (vecI a)) (push_zv (FinPt.fromZero X)))
    have hf : IsIso f := isIso_zero_map P C hD (EtGamma.vecI_zv _) (EtGamma.vecI_zv X) f
    obtain ⟨y, hy⟩ := ((isIso_iff_bijective ((E0.map f).app k)).1 inferInstance).2 x
    refine ⟨⟨zv _, y⟩, ?_⟩
    show (⟨MonoidGamma.push (FinPt.fromZero X) (zv _), (E0.map (pieceC P C hD (FinPt.fromZero X) (zv _))).app k y⟩ :
      Summ P C hD E0 X k) = ⟨zv X, x⟩
    refine sigma_ext_C C E0 (fun a => fullC P C hD (vecI a)) (push_zv (FinPt.fromZero X)) _ _ ?_
    rw [← hy, ← NatTrans.comp_app_apply, ← E0.map_comp]

/-- Elements in the image of the zero value have rank zero. -/
lemma grade_of_inIm {X : FinPt} {k : SimplexCategoryᵒᵖ} {p : Summ P C hD E0 X k}
    (h : EtGamma.InIm (preGamma P C hD E0) X k p) : p.1 = zv X :=
  (inIm_iff_zero P C hD E0 p).1 h

variable (hT : C ptSimp)

/-- Maps into the terminal simplicial scheme are unique. -/
lemma term_hom_ext {Y : C.FullSubcategory} (f g : Y ⟶ termC C hT) : f = g :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => isTerminalTensorUnit.hom_ext _ _))

/-- The map to the terminal simplicial scheme. -/
noncomputable def toTermC (Y : C.FullSubcategory) : Y ⟶ termC C hT :=
  ObjectProperty.homMk
    { app := fun _ => isTerminalTensorUnit.from _
      naturality := fun _ _ _ => isTerminalTensorUnit.hom_ext _ _ }

/-- The zero-grade full nerve of `𝟎` is the terminal object. -/
noncomputable def zeroIso0 : fullC P C hD (vecI (zv (FinPt.of 0))) ≅ termC C hT := zeroIsoC P C hD hT 0

/-- **The value of the unbased diagram on `𝟎` is `E0(*)`**, by an actual isomorphism. -/
noncomputable def zeroValueIso : (preGamma P C hD E0).obj (FinPt.of 0) ≅ E0.obj (termC C hT) where
  hom :=
    { app := fun k => TypeCat.ofHom fun p => (E0.map (toTermC C hT _)).app k p.2
      naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun p => by
        obtain ⟨a, x⟩ := p
        exact NatTrans.naturality_apply (E0.map (toTermC C hT (fullC P C hD (vecI a)))) θ x }
  inv :=
    { app := fun k => TypeCat.ofHom fun x =>
        (⟨zv _, (E0.map (zeroIso0 P C hD hT).inv).app k x⟩ : Summ P C hD E0 (FinPt.of 0) k)
      naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun x => by
        show (⟨zv _, (E0.map (zeroIso0 P C hD hT).inv).app k' ((E0.obj (termC C hT)).map θ x)⟩ :
          Summ P C hD E0 (FinPt.of 0) k') = ⟨zv _, (E0.obj _).map θ ((E0.map (zeroIso0 P C hD hT).inv).app k x)⟩
        rw [NatTrans.naturality_apply] }
  hom_inv_id := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    obtain rfl : a = zv _ := EtGamma.zv_zero_eq a
    show (⟨zv _, (E0.map (zeroIso0 P C hD hT).inv).app k ((E0.map (toTermC C hT _)).app k x)⟩ :
      Summ P C hD E0 (FinPt.of 0) k) = ⟨zv _, x⟩
    rw [← NatTrans.comp_app_apply, ← E0.map_comp,
      zero_hom_ext P C hD (EtGamma.vecI_zv _) (toTermC C hT _ ≫ (zeroIso0 P C hD hT).inv) (𝟙 _), E0.map_id]
    rfl)
  inv_hom_id := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    show (E0.map (toTermC C hT _)).app k ((E0.map (zeroIso0 P C hD hT).inv).app k x) = x
    rw [← NatTrans.comp_app_apply, ← E0.map_comp,
      term_hom_ext C hT ((zeroIso0 P C hD hT).inv ≫ toTermC C hT _) (𝟙 _), E0.map_id]
    rfl)

end zero

/-! ### The vertex and its degeneracies -/

section vertex

/-- The unique map `[k] → [0]`, as a map `[0] ⟶ k` of `Δᵒᵖ`. -/
def degTo0 (k : SimplexCategoryᵒᵖ) : op (SimplexCategory.mk 0) ⟶ k :=
  (SimplexCategory.const k.unop (SimplexCategory.mk 0) 0).op

/-- The degenerate family of a vertex. -/
def vertexPt (X : SSet.{v}) (e : X.obj (op (SimplexCategory.mk 0))) (k : SimplexCategoryᵒᵖ) : X.obj k :=
  X.map (degTo0 k) e

end vertex

/-! ### The normalized graded Γ-space -/

section norm

variable (hT : C ptSimp) (e : (E0.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))

/-- The zero family named by the vertex `e` of `E0(*)`. -/
noncomputable def zeroFam (k : SimplexCategoryᵒᵖ) : ((preGamma P C hD E0).obj (FinPt.of 0)).obj k :=
  ((zeroValueIso P C hD E0 hT).inv.app k) (vertexPt _ e k)

/-- **The normalized algebraic Γ-space**: the zero-summand quotient, pointed by the vertex. -/
noncomputable def normGammaC : GammaSpace.{v} :=
  EtGamma.normGamma (preGamma P C hD E0) (zeroFam P C hD E0 hT e)

/-- **The rank grading** on the quotient, in `ℕ`-vectors. -/
def gradeN {X : FinPt} {k : SimplexCategoryᵒᵖ} : EtGamma.NLevel (preGamma P C hD E0) X k → MonoidGamma.Vec ℕ X :=
  Quot.lift (fun p => p.1) fun p q h => (grade_of_inIm P C hD E0 h.1).trans (grade_of_inIm P C hD E0 h.2).symm

lemma gradeN_mk {X : FinPt} {k : SimplexCategoryᵒᵖ} (p : Summ P C hD E0 X k) :
    gradeN P C hD E0 (Quot.mk _ p) = p.1 := rfl

/-- **The normalized graded Γ-space** (`GradedGamma.{v}`, grades in `ℕ`-vectors). -/
noncomputable def normGraded : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.GradedGamma.{v} where
  E := normGammaC P C hD E0 hT e
  grade _ _ q := gradeN P C hD E0 q
  grade_map _ _ _ _ q := by
    induction q using Quot.ind with
    | mk p => obtain ⟨a, x⟩ := p; rfl
  grade_act d K q := by
    induction q using Quot.ind with
    | mk p => exact mapFun_fst P C hD E0 d K p

/-- The normalized fiber. -/
noncomputable abbrev normFiber (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) : SSet.{v} :=
  (normGraded P C hD E0 hT e).fiber n I

/-! #### Collapsed rigid pieces -/

variable (hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S)) {P} (hpt : P.BasepointFixed)

/-- **The normalized rigid pieces**: `E0(D_I^S)`, collapsed to a point class exactly at zero rank. -/
noncomputable def normSec (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n ⥤ SSet.{v} :=
  secC C E0 hR hpt n I ⋙ collapseF (I = zv (FinPt.of n))

lemma embP_val_inIm {n : ℕ} {I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n} (hI : I = zv (FinPt.of n))
    {S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n} {k : SimplexCategoryᵒᵖ} (x : ((secC C E0 hR hpt n I).obj S).obj k) :
    EtGamma.InIm (preGamma P C hD E0) (FinPt.of n) k ((embP C hD E0 hR hpt n I S).app k x).1 :=
  (inIm_iff_zero P C hD E0 _).2 ((((embP C hD E0 hR hpt n I S).app k x).2).trans hI)

/-- The embedding of a normalized rigid piece into the normalized fiber. -/
noncomputable def normEmb (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n) :
    (normSec C E0 hR hpt n I).obj S ⟶ normFiber P C hD E0 hT e n I where
  app k := TypeCat.ofHom (Quot.lift
    (fun x => (⟨Quot.mk _ ((embP C hD E0 hR hpt n I S).app k x).1, ((embP C hD E0 hR hpt n I S).app k x).2⟩ :
      (normFiber P C hD E0 hT e n I).obj k))
    fun x y hI => Subtype.ext (Quot.sound ⟨embP_val_inIm C hD E0 hR hpt hI x, embP_val_inIm C hD E0 hR hpt hI y⟩))
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact Subtype.ext (congrArg (Quot.mk _)
      (congrArg Subtype.val (NatTrans.naturality_apply (embP C hD E0 hR hpt n I S) θ x)))

lemma normEmb_mk (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n) (k : SimplexCategoryᵒᵖ)
    (x : ((secC C E0 hR hpt n I).obj S).obj k) :
    ((normEmb C hD E0 hT e hR hpt n I S).app k (Quot.mk _ x)).1 =
      Quot.mk _ ((embP C hD E0 hR hpt n I S).app k x).1 := rfl

lemma embP_app_injective (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)
    (k : SimplexCategoryᵒᵖ) : Function.Injective ((embP C hD E0 hR hpt n I S).app k) :=
  (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance k)

lemma normEmb_injective (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)
    (k : SimplexCategoryᵒᵖ) : Function.Injective ((normEmb C hD E0 hT e hR hpt n I S).app k) := by
  intro q q' h
  obtain ⟨x, rfl⟩ := Quot.exists_rep q
  obtain ⟨y, rfl⟩ := Quot.exists_rep q'
  have h1 := congrArg Subtype.val h
  rw [normEmb_mk, normEmb_mk] at h1
  rcases (EtGamma.quot_eq_iff (preGamma P C hD E0) _ _).1 h1 with h2 | ⟨h2, -⟩
  · exact congrArg (Quot.mk _) (embP_app_injective C hD E0 hR hpt n I S k (Subtype.ext h2))
  · exact Quot.sound ((((embP C hD E0 hR hpt n I S).app k x).2).symm.trans (grade_of_inIm P C hD E0 h2))

instance mono_normEmb (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n) :
    Mono (normEmb C hD E0 hT e hR hpt n I S) := by
  have : ∀ k, Mono ((normEmb C hD E0 hT e hR hpt n I S).app k) := fun k =>
    (mono_iff_injective _).2 (normEmb_injective C hD E0 hT e hR hpt n I S k)
  exact NatTrans.mono_of_mono_app _

instance isIso_normEmb_full (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) :
    IsIso (normEmb C hD E0 hT e hR hpt n I (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.fullRS n)) := by
  suffices ∀ k, Function.Surjective ((normEmb C hD E0 hT e hR hpt n I (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.fullRS n)).app k) by
    have : ∀ k, IsIso ((normEmb C hD E0 hT e hR hpt n I (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.fullRS n)).app k) := fun k =>
      (isIso_iff_bijective _).2 ⟨normEmb_injective C hD E0 hT e hR hpt n I _ k, this k⟩
    exact NatIso.isIso_of_isIso_app _
  intro k
  rintro ⟨q, hq⟩
  induction q using Quot.ind with
  | mk p =>
    obtain ⟨x, hx⟩ := ((isIso_iff_bijective ((embP C hD E0 hR hpt n I (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.fullRS n)).app k)).1
      inferInstance).2 ⟨p, hq⟩
    exact ⟨Quot.mk _ x, Subtype.ext (congrArg (Quot.mk _) (congrArg Subtype.val hx))⟩

theorem normEmb_incl (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) {S T : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n}
    (h : S.carrier ⊆ T.carrier) :
    (normSec C E0 hR hpt n I).map (StableAdams.SectionedFibrationClassification.RigidSubset.incl h) ≫ normEmb C hD E0 hT e hR hpt n I T =
      normEmb C hD E0 hT e hR hpt n I S :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    have := congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _) x) (embP_incl C hD E0 hR hpt n I h)
    exact Subtype.ext (congrArg (Quot.mk _) (congrArg Subtype.val this)))

/-- The normalized rigid lift. -/
noncomputable def normLift {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    (U : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m) :
    (normSec C E0 hR hpt m I).obj U ⟶
      (normSec C E0 hR hpt n (MonoidGamma.push d I)).obj (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I U) :=
  collapseMap (fun h => (congrArg (MonoidGamma.push d) h).trans (push_zv d)) (liftP C E0 hR hpt d I U)

theorem normLift_emb {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    (U : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m) :
    normLift C E0 hR hpt d I U ≫ normEmb C hD E0 hT e hR hpt n _ (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I U) =
      normEmb C hD E0 hT e hR hpt m I U ≫ (normGraded P C hD E0 hT e).fiberAct d I :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    have := congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _) x) (liftP_emb C hD E0 hR hpt d I U)
    exact Subtype.ext (congrArg (Quot.mk _) (congrArg Subtype.val this)))

include hD in
theorem normLift_raise {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    {U V : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m} (h : U.carrier ⊆ V.carrier) :
    (normSec C E0 hR hpt m I).map (StableAdams.SectionedFibrationClassification.RigidSubset.incl h) ≫ normLift C E0 hR hpt d I V =
      normLift C E0 hR hpt d I U ≫
        (normSec C E0 hR hpt n (MonoidGamma.push d I)).map
          (StableAdams.SectionedFibrationClassification.RigidSubset.incl (imageRS_mono (d := d) (I := I) h)) :=
  (collapseMap_comp _ _ _ _).trans ((congrArg (collapseMap _) (liftP_raise C hD E0 hR hpt d I h)).trans
    (collapseMap_comp _ _ _ _).symm)

theorem normLift_lower (hcs : ConstSymm P) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    {U V : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m} (h : V.carrier ⊆ U.carrier) :
    (normSec C E0 hR hpt m I).map (StableAdams.SectionedFibrationClassification.RigidSubset.retr h) ≫ normLift C E0 hR hpt d I V =
      normLift C E0 hR hpt d I U ≫
        (normSec C E0 hR hpt n (MonoidGamma.push d I)).map
          (StableAdams.SectionedFibrationClassification.RigidSubset.retr (imageRS_mono (d := d) (I := I) h)) :=
  (collapseMap_comp _ _ _ _).trans ((congrArg (collapseMap _) (liftP_lower C E0 hR hpt hcs d I h)).trans
    (collapseMap_comp _ _ _ _).symm)

/-- **Rigid sections of the normalized algebraic Γ-space** (contractible terminal value; every field). -/
noncomputable def normRigS (hcs : ConstSymm P) : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RigS (normGraded P C hD E0 hT e) where
  sec := normSec C E0 hR hpt
  emb := normEmb C hD E0 hT e hR hpt
  mono_emb := mono_normEmb C hD E0 hT e hR hpt
  emb_incl n I _ _ h := normEmb_incl C hD E0 hT e hR hpt n I h
  full := isIso_normEmb_full C hD E0 hT e hR hpt
  lift := normLift C E0 hR hpt
  lift_emb := normLift_emb C hD E0 hT e hR hpt
  lift_raise d I _ _ h := normLift_raise C hD E0 hR hpt d I h
  lift_lower d I _ _ h := normLift_lower C E0 hR hpt hcs d I h

end norm

end FullDomain

end StableAdams.AlgebraicPermutativeCategories
