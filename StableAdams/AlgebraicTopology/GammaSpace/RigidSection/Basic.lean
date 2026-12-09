module

public import StableAdams.AlgebraicTopology.GammaSpace.OverNat
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.RigidImage
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic

@[expose] public section

/-!
# Γ-spaces with rigid sections

**The grading interface.** `GammaSpaceOverNat = Over natGammaSpace` has fibers in `SSet.{0}`.
To keep the general construction universe-polymorphic, `GradedGamma.{u}` records a Γ-space `E : GammaSpace.{u}`
with a grading `E(𝐧)_K → ℕⁿ` that is constant along simplicial operators and sends `d^E` to the pushforward
`d_* = MonoidGamma.push d` of grades. This is exactly the data of a map to `𝒩`: `ofOverNat B` is the
specialization to `B : GammaSpaceOverNat`.

**Rigid sections.** `RigS G` is the structure of definition `RigS`, on the actual grading fibers `G.fiber n I`:

* `sec n I : 𝓕(𝐧) ⥤ SSet` — a functor on the whole rigid category of pointed subsets (inclusions and
  retractions, `StableAdams.SectionedFibrationClassification.RigidSubset`);
* `emb n I S : sec n I S ⟶ E_I(𝐧)`, monic (`mono_emb`), compatible with inclusions (`emb_incl`): the subspaces
  `E_I^R ⊆ E_I^S ⊆ E_I`;
* full support: `emb n I 𝐧` is an isomorphism (`full`);
* for every pointed `d : 𝐦 → 𝐧`: lifts `lift d I U : E_I^U(𝐦) ⟶ E_{d I}^{d_I(U)}(𝐧)` of `d^E` (`lift_emb`), natural
  for raising maps (`lift_raise`) and, separately, for lowering maps (`lift_lower`).

Derived: the split projections `proj` with `emb_proj`.
-/

open CategoryTheory Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

/-- Grade vectors `ℕⁿ = N(𝐧)`. -/
abbrev Vec (n : ℕ) : Type := MonoidGamma.Vec ℕ (FinPt.of n)

/-- Pointed subsets of `𝐧`. -/
abbrev RS (n : ℕ) : Type := RigidSubset (Fin (n + 1)) (0 : Fin (n + 1))

/-- The full support `𝐧`. -/
def fullRS (n : ℕ) : RS n := ⟨Finset.univ, Finset.mem_univ _⟩

/-- The zero support `{0}`. -/
def zeroRS (n : ℕ) : RS n := ⟨{0}, Finset.mem_singleton_self _⟩

theorem zeroRS_le (n : ℕ) (S : RS n) : (zeroRS n).carrier ⊆ S.carrier :=
  Finset.singleton_subset_iff.2 S.base_mem

theorem le_fullRS (n : ℕ) (S : RS n) : S.carrier ⊆ (fullRS n).carrier := Finset.subset_univ _

/-- The graded image `d_I(U)`. -/
abbrev imageRS {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) : RS n :=
  RigidSubset.image d.toFun 0 I.1 U

theorem imageRS_zero {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    (imageRS d I (zeroRS m)).carrier = (zeroRS n).carrier :=
  rigidImage_base (I := I.1) d.map_zero

/-! ### Graded Γ-spaces -/

/-- **A Γ-space graded over `𝒩`.** -/
structure GradedGamma where
  /-- the Γ-space -/
  E : GammaSpace.{u}
  /-- the grading `E(𝐧)_K → ℕⁿ` -/
  grade : ∀ (n : ℕ) (K : SimplexCategoryᵒᵖ), (E.obj.obj (FinPt.of n)).obj K → Vec n
  grade_map : ∀ (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (x : (E.obj.obj (FinPt.of n)).obj K),
    grade n L (((E.obj.obj (FinPt.of n)).map θ).toFun x) = grade n K x
  grade_act : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ) (x : (E.obj.obj (FinPt.of m)).obj K),
    grade n K (E.act d K x) = MonoidGamma.push d (grade m K x)

namespace GradedGamma

variable (G : GradedGamma.{u})

/-- **The grading fiber** `E_I(𝐧)`. -/
def fiber (n : ℕ) (I : Vec n) : SSet.{u} where
  obj K := {x : (G.E.obj.obj (FinPt.of n)).obj K // G.grade n K x = I}
  map θ := TypeCat.ofHom fun x => ⟨((G.E.obj.obj (FinPt.of n)).map θ).toFun x.1, by rw [G.grade_map]; exact x.2⟩
  map_id K := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (PtSSet.map_id_toFun _ x.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (PtSSet.map_comp_toFun _ f g x.1)

/-- `d^E : E_I(𝐦) → E_{d I}(𝐧)`. -/
def fiberAct {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) : G.fiber m I ⟶ G.fiber n (MonoidGamma.push d I) where
  app K := TypeCat.ofHom fun x => ⟨G.E.act d K x.1, by rw [G.grade_act, x.2]⟩
  naturality K L θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (G.E.act_naturality d θ x.1)

theorem fiberAct_val {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (K : SimplexCategoryᵒᵖ)
    (x : (G.fiber m I).obj K) : ((G.fiberAct d I).app K x).1 = G.E.act d K x.1 := rfl

end GradedGamma

/-- **The specialization to `F[sSet_*]/𝒩`.** -/
def ofOverNat (B : GammaSpaceOverNat) : GradedGamma.{0} where
  E := B.left
  grade := B.grade
  grade_map := B.grade_map
  grade_act {m n} d K x := by
    have := congrFun (congrArg Pointed.Hom.toFun (congrArg (fun t => NatTrans.app t K)
      (B.hom.hom.naturality d))) x
    exact this

/-! ### Rigid sections -/

/-- **Rigid sections** on a graded Γ-space (definition `RigS`, objects). -/
structure RigS (G : GradedGamma.{u}) where
  /-- the rigid-section functor `S ↦ E_I^S(𝐧)` on the rigid category `𝓕(𝐧)` -/
  sec : ∀ (n : ℕ) (I : Vec n), RS n ⥤ SSet.{u}
  /-- the embedding `E_I^S(𝐧) ↪ E_I(𝐧)` -/
  emb : ∀ (n : ℕ) (I : Vec n) (S : RS n), (sec n I).obj S ⟶ G.fiber n I
  mono_emb : ∀ n I S, Mono (emb n I S)
  emb_incl : ∀ (n : ℕ) (I : Vec n) {S T : RS n} (h : S.carrier ⊆ T.carrier),
    (sec n I).map (incl h) ≫ emb n I T = emb n I S
  full : ∀ (n : ℕ) (I : Vec n), IsIso (emb n I (fullRS n))
  /-- the lift `d^E : E_I^U(𝐦) → E_{d I}^{d_I(U)}(𝐧)` -/
  lift : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m),
    (sec m I).obj U ⟶ (sec n (MonoidGamma.push d I)).obj (imageRS d I U)
  lift_emb : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m),
    lift d I U ≫ emb n _ (imageRS d I U) = emb m I U ≫ G.fiberAct d I
  lift_raise : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) {U V : RS m} (h : U.carrier ⊆ V.carrier),
    (sec m I).map (incl h) ≫ lift d I V = lift d I U ≫ (sec n _).map (incl (rigidImage_mono h))
  lift_lower : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) {U V : RS m} (h : V.carrier ⊆ U.carrier),
    (sec m I).map (retr h) ≫ lift d I V = lift d I U ≫ (sec n _).map (retr (rigidImage_mono h))

namespace RigS

variable {G : GradedGamma.{u}} (X : RigS G)

attribute [instance] RigS.mono_emb RigS.full

/-- The embedding of the full support is an isomorphism. -/
def fullIso (n : ℕ) (I : Vec n) : (X.sec n I).obj (fullRS n) ≅ G.fiber n I := asIso (X.emb n I (fullRS n))

/-- **The split projection** `E_I(𝐧) → E_I^S(𝐧)`. -/
def proj (n : ℕ) (I : Vec n) (S : RS n) : G.fiber n I ⟶ (X.sec n I).obj S :=
  (X.fullIso n I).inv ≫ (X.sec n I).map (retr (le_fullRS n S))

theorem emb_fullInv (n : ℕ) (I : Vec n) (S : RS n) :
    X.emb n I S ≫ (X.fullIso n I).inv = (X.sec n I).map (incl (le_fullRS n S)) := by
  rw [Iso.comp_inv_eq, fullIso, asIso_hom, X.emb_incl]

theorem incl_retr_self {n : ℕ} {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    (incl h : S ⟶ T) ≫ retr h = 𝟙 S :=
  RigidSubset.hom_ext (by simp [incl, retr])

/-- **`ι_S ≫ r_S = 1`.** -/
theorem emb_proj (n : ℕ) (I : Vec n) (S : RS n) : X.emb n I S ≫ X.proj n I S = 𝟙 _ := by
  rw [proj, ← Category.assoc, emb_fullInv, ← Functor.map_comp, incl_retr_self, CategoryTheory.Functor.map_id]

end RigS

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
