module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Basic

@[expose] public section

/-!
# The rigid collapse quotient and the factorization `p d_s` for any Γ-space with rigid sections

For an arbitrary Γ-space with rigid sections `X : RigS G` (in particular the actual May model `mayRigSK PGL`, whose
lifts `X.lift d I U` are the genuine structural maps `d^E` for every pointed `d : 𝐦 → 𝐧`), a grade `I`, a pointed
`d` and a pointed subset `U` (the block `T_s = d⁻¹{s} ∪ {0}`):

* `rCollapse d I U`: the corrected collapse collection of proper pointed `T ⊂ U` with `d_I(T) = {0}`;
* **`lift_collapse`**: on every collapsed piece `E_I^T(𝐦)` the structural map `d^E : E_I^U(𝐦) → E_{dI}^{d_I U}(𝐧)`
  factors through the base `B_I(𝐦) = E_I^{0}(𝐦)`, the base map `d^B` and the target zero section — derived from the
  `RigS` axioms `lift_raise`/`lift_lower` and the rigid-category identities, nothing assumed;
* `rUnion`: the actual collapse union `L = B ∪ ⋃_{T ∈ 𝒞} E_T ⊆ E_U` (subcomplex); `rQuot = E_U ⊔_L B` with its
  quotient map, zero section and projection (`rQuotSec_proj`: retractive), `rzsec_quotMap`;
* **`rUnion_factor`**: `L ⊆ E_U →d^E` equals `L → B →d^B → target section`, simplex by simplex on the union;
* **`pd`**: the canonical factorization `p d^E : Q → E_{dI}^{d_I U}(𝐧)` of `d^E` through the quotient, with
  `quotMap_pd` (`p d ∘ q = d^E`), `quotSec_pd` (pointed over `d^B`), **`pd_proj`** (over `d^B`), and **`pd_unique`**.
-/

open CategoryTheory Limits Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {G : GradedGamma.{u}} (X : RigS G) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

/-- **The corrected collapse collection**: proper pointed `T ⊂ U` with `d_I(T) = {0}`. -/
def rCollapse : Set (RS m) :=
  {T | T.carrier ⊂ U.carrier ∧ (imageRS d I T).carrier = (zeroRS n).carrier}

/-- The zero section `B_I(𝐦) ⟶ E_I^U(𝐦)`. -/
abbrev rzsec : (X.sec m I).obj (zeroRS m) ⟶ (X.sec m I).obj U := (X.sec m I).map (incl (zeroRS_le m U))

/-- The projection `E_I^U(𝐦) ⟶ B_I(𝐦)`. -/
abbrev rretr : (X.sec m I).obj U ⟶ (X.sec m I).obj (zeroRS m) := (X.sec m I).map (retr (zeroRS_le m U))

theorem rzsec_rretr : rzsec X I U ≫ rretr X I U = 𝟙 _ := by
  rw [← Functor.map_comp, RigS.incl_retr_self, CategoryTheory.Functor.map_id]

theorem incl_rretr {T : RS m} (h : T.carrier ⊆ U.carrier) :
    (X.sec m I).map (incl h) ≫ rretr X I U = (X.sec m I).map (retr (zeroRS_le m T)) := by
  rw [← Functor.map_comp]
  congr 1
  apply RigidSubset.hom_ext
  change T.carrier ∩ (zeroRS m).carrier = (zeroRS m).carrier
  exact Finset.inter_eq_right.2 (zeroRS_le m T)

/-- The target zero section `E_{dI}^{d_I 0}(𝐧) ⟶ E_{dI}^{d_I U}(𝐧)`. -/
abbrev tgtSec : (X.sec n (MonoidGamma.push d I)).obj (imageRS d I (zeroRS m)) ⟶
    (X.sec n (MonoidGamma.push d I)).obj (imageRS d I U) :=
  (X.sec n _).map (incl (rigidImage_mono (zeroRS_le m U)))

/-- The target projection. -/
abbrev tgtRetr : (X.sec n (MonoidGamma.push d I)).obj (imageRS d I U) ⟶
    (X.sec n (MonoidGamma.push d I)).obj (imageRS d I (zeroRS m)) :=
  (X.sec n _).map (retr (rigidImage_mono (zeroRS_le m U)))

theorem tgtSec_tgtRetr : tgtSec X d I U ≫ tgtRetr X d I U = 𝟙 _ := by
  have e : (incl (rigidImage_mono (zeroRS_le m U)) : imageRS d I (zeroRS m) ⟶ imageRS d I U) ≫
      retr (rigidImage_mono (zeroRS_le m U)) = 𝟙 _ := RigidSubset.hom_ext (Finset.inter_self _)
  rw [← Functor.map_comp, e, CategoryTheory.Functor.map_id]

/-- `d^E` restricted to the zero section is `d^B` followed by the target zero section. -/
theorem rzsec_lift : rzsec X I U ≫ X.lift d I U = X.lift d I (zeroRS m) ≫ tgtSec X d I U :=
  X.lift_raise d I (zeroRS_le m U)

/-- `d^E` lies over `d^B`. -/
theorem lift_tgtRetr : X.lift d I U ≫ tgtRetr X d I U = rretr X I U ≫ X.lift d I (zeroRS m) :=
  (X.lift_lower d I (zeroRS_le m U)).symm

variable {X d I U}

/-- **On every collapsed piece, `d^E` factors through the base.** -/
theorem lift_collapse {T : RS m} (hT : T ∈ rCollapse d I U) :
    (X.sec m I).map (incl hT.1.1) ≫ X.lift d I U =
      (X.sec m I).map (retr (zeroRS_le m T)) ≫ X.lift d I (zeroRS m) ≫ tgtSec X d I U := by
  rw [X.lift_raise d I hT.1.1, ← Category.assoc, X.lift_lower d I (zeroRS_le m T), Category.assoc,
    ← Functor.map_comp]
  refine congrArg _ (congrArg _ (RigidSubset.hom_ext ?_))
  change (imageRS d I T).carrier = (imageRS d I (zeroRS m)).carrier ∩ (imageRS d I (zeroRS m)).carrier
  rw [Finset.inter_self, hT.2, imageRS_zero]

variable (X d I U)

/-- **The actual collapse union** `L = B ∪ ⋃_{T ∈ 𝒞} E_T ⊆ E_U`. -/
def rUnion : ((X.sec m I).obj U).Subcomplex :=
  SSet.Subcomplex.range (rzsec X I U) ⊔
    ⨆ T : {T : RS m // T ∈ rCollapse d I U}, SSet.Subcomplex.range ((X.sec m I).map (incl T.2.1.1))

theorem le_rUnion_zsec : SSet.Subcomplex.range (rzsec X I U) ≤ rUnion X d I U := le_sup_left

/-- The retraction of `L` onto the base. -/
abbrev rUnionRetr : (rUnion X d I U : SSet.{u}) ⟶ (X.sec m I).obj (zeroRS m) := (rUnion X d I U).ι ≫ rretr X I U

/-- **The retractive rigid quotient** `Q = E_U ⊔_L B`. -/
abbrev rQuot : SSet.{u} := pushout (rUnion X d I U).ι (rUnionRetr X d I U)

abbrev rQuotMap : (X.sec m I).obj U ⟶ rQuot X d I U := pushout.inl _ _
abbrev rQuotSec : (X.sec m I).obj (zeroRS m) ⟶ rQuot X d I U := pushout.inr _ _

/-- The projection `Q ⟶ B`. -/
def rQuotProj : rQuot X d I U ⟶ (X.sec m I).obj (zeroRS m) :=
  pushout.desc (rretr X I U) (𝟙 _) (by rw [Category.comp_id])

theorem rQuotMap_proj : rQuotMap X d I U ≫ rQuotProj X d I U = rretr X I U := pushout.inl_desc _ _ _

theorem rQuotSec_proj : rQuotSec X d I U ≫ rQuotProj X d I U = 𝟙 _ := pushout.inr_desc _ _ _

theorem rzsec_quotMap : rzsec X I U ≫ rQuotMap X d I U = rQuotSec X d I U := by
  have h : rzsec X I U = SSet.Subcomplex.lift (rzsec X I U) (le_rUnion_zsec X d I U) ≫ (rUnion X d I U).ι := rfl
  rw [h, Category.assoc, pushout.condition, ← Category.assoc, ← Category.assoc, ← h, rzsec_rretr,
    Category.id_comp]

/-- **On the collapse union, `d^E` factors through the base**, simplex by simplex. -/
theorem rUnion_factor :
    (rUnion X d I U).ι ≫ X.lift d I U = rUnionRetr X d I U ≫ X.lift d I (zeroRS m) ≫ tgtSec X d I U := by
  ext k ⟨x, hx⟩
  change x ∈ (SSet.Subcomplex.range (rzsec X I U)).obj _ ∪
    (⨆ T : {T : RS m // T ∈ rCollapse d I U},
      SSet.Subcomplex.range ((X.sec m I).map (incl T.2.1.1))).obj _ at hx
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  change (X.lift d I U).app k x =
    (tgtSec X d I U).app k ((X.lift d I (zeroRS m)).app k ((rretr X I U).app k x))
  rcases hx with ⟨b, rfl⟩ | ⟨⟨T, hT⟩, y, rfl⟩
  · rw [show (rretr X I U).app k ((rzsec X I U).app k b) = b from
      congrArg (fun φ => φ.app k b) (rzsec_rretr X I U)]
    exact congrArg (fun φ => φ.app k b) (rzsec_lift X d I U)
  · rw [show (rretr X I U).app k (((X.sec m I).map (incl hT.1.1)).app k y) =
        ((X.sec m I).map (retr (zeroRS_le m T))).app k y from
      congrArg (fun φ => φ.app k y) (incl_rretr X I U hT.1.1)]
    exact congrArg (fun φ => φ.app k y) (lift_collapse hT)

/-- **The canonical factorization** `p d^E : Q ⟶ E_{dI}^{d_I U}(𝐧)` of the structural map through the quotient. -/
def pd : rQuot X d I U ⟶ (X.sec n (MonoidGamma.push d I)).obj (imageRS d I U) :=
  pushout.desc (X.lift d I U) (X.lift d I (zeroRS m) ≫ tgtSec X d I U) (rUnion_factor X d I U)

theorem quotMap_pd : rQuotMap X d I U ≫ pd X d I U = X.lift d I U := pushout.inl_desc _ _ _

/-- The factorization is pointed over `d^B`. -/
theorem quotSec_pd : rQuotSec X d I U ≫ pd X d I U = X.lift d I (zeroRS m) ≫ tgtSec X d I U :=
  pushout.inr_desc _ _ _

/-- **The factorization lies over `d^B`.** -/
theorem pd_proj : pd X d I U ≫ tgtRetr X d I U = rQuotProj X d I U ≫ X.lift d I (zeroRS m) := by
  refine pushout.hom_ext ?_ ?_
  · rw [← Category.assoc, quotMap_pd, lift_tgtRetr, ← Category.assoc, rQuotMap_proj]
  · rw [← Category.assoc, quotSec_pd, Category.assoc, tgtSec_tgtRetr, Category.comp_id, ← Category.assoc,
      rQuotSec_proj, Category.id_comp]

/-- **Uniqueness**: any `g : Q ⟶ E_{dI}^{d_I U}(𝐧)` with `g ∘ q = d^E` is `p d^E`. -/
theorem pd_unique (g : rQuot X d I U ⟶ (X.sec n (MonoidGamma.push d I)).obj (imageRS d I U))
    (hg : rQuotMap X d I U ≫ g = X.lift d I U) : g = pd X d I U := by
  refine pushout.hom_ext ?_ ?_
  · rw [hg, quotMap_pd]
  · change rQuotSec X d I U ≫ g = rQuotSec X d I U ≫ pd X d I U
    rw [quotSec_pd, ← rzsec_quotMap, Category.assoc, hg, rzsec_lift]

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
