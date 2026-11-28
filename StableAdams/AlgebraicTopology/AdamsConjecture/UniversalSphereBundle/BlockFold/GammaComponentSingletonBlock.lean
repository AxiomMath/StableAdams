module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.GammaMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.FiberMap
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.GammaComponentOneCoordinate
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.FiberMapIso
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.OverSimplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The clause-(3) map `p d^E_s` with its exact target `E^{{0,s}}_{d(I)}(𝐧)`

The clause-(3) map factors through the singleton-block bundle `E^{{0,s}}_{d(I)}(𝐧)`. For a singleton
block `{s}` the corrected collapse collection is `{∅}`, so the collapse union is the zero section and the rigid quotient
`Q_{J,{s}}` is the actual bundle `E^{{s}}_J(𝐧)`:

* `collapseUnion_single`, **`isIso_quotMap_single`**, `zsec_quotMap_single`, `toES`, `toES_proj`, `quotSec_toES`.

For a pointed `d : 𝐦₊ → 𝐧₊`, a grade `I` and `s`, the map **`pdE d I s = quotGam ≫ toES`** has type
`Q_{I,T_s}(𝐦) ⟶ E^{{s}}_{d(I)}(𝐧)`. It satisfies:

* **`pdE_fac`**: `quotMap ≫ pdE = barGamRes`. This is the canonical factorization of the actual restricted Γ map
  `d^E : E^{T_s}_I(𝐦) ⟶ E^{{0,s}}_{d(I)}(𝐧)` through the quotient;
* **`pdE_proj`**: it lies over the actual base Γ map `d^B`;
* **`pdE_sec`**: it preserves the zero sections;
* **`weq_fib_pdE_simplex`**: it is a fibrewise weak equivalence over every simplex.

All of this holds for every `s`, including the empty preimage with its zero-section value, and for every grade.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Single

variable {n : ℕ} (J : Fin n → ℕ) (s : Fin n)

theorem collapseUnion_single :
    collapseUnion J {s} = SSet.Subcomplex.range (zsec (I := J) {s}) := by
  refine le_antisymm (sup_le le_rfl (iSup_le fun T => ?_)) (le_collapseUnion_zsec J {s})
  obtain ⟨T, hT⟩ := T
  have hT' : T = ∅ := by
    rcases Finset.eq_empty_or_nonempty T with h | ⟨t, ht⟩
    · exact h
    · have htS : t = s := Finset.mem_singleton.1 (hT.1.1 ht)
      subst htS
      exact absurd (Finset.singleton_subset_iff.2 ht) (Finset.not_subset.2 (by
        obtain ⟨u, hu, huT⟩ := Finset.exists_of_ssubset hT.1
        exact ⟨u, hu, huT⟩))
  subst hT'
  exact le_rfl

/-- The zero section into the collapse union of a singleton block. -/
def zsecLS : BB J ⟶ (collapseUnion J {s} : SSet.{0}) :=
  SSet.Subcomplex.lift (zsec (I := J) {s}) (by rw [collapseUnion_single])

theorem zsecLS_ι : zsecLS J s ≫ (collapseUnion J {s}).ι = zsec (I := J) {s} := SSet.Subcomplex.lift_ι _ _

theorem zsecLS_unionRetr : zsecLS J s ≫ unionRetr J {s} = 𝟙 _ := by
  rw [unionRetr, ← Category.assoc, zsecLS_ι, zsec_proj]

theorem unionRetr_zsecLS : unionRetr J {s} ≫ zsecLS J s = 𝟙 _ := by
  rw [← cancel_mono (collapseUnion J {s}).ι, Category.assoc, zsecLS_ι, Category.id_comp]
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have hx : x.1 ∈ (SSet.Subcomplex.range (zsec (I := J) {s})).obj k := by
    rw [← collapseUnion_single]; exact x.2
  obtain ⟨y, hy⟩ := hx
  change (zsec (I := J) {s}).app k ((rigidRetrGL (I := J) {s} ∅).app k x.1) = x.1
  rw [← hy, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Category.assoc, zsec_proj, Category.id_comp]

theorem isIso_unionRetr_single : IsIso (unionRetr J {s}) :=
  ⟨⟨zsecLS J s, unionRetr_zsecLS J s, zsecLS_unionRetr J s⟩⟩

/-- **The quotient map of a singleton block is an isomorphism**: `Q_{J,{s}} ≅ E^{{s}}_J`. -/
theorem isIso_quotMap_single : IsIso (quotMap J {s}) := by
  have := isIso_unionRetr_single J s
  exact inferInstanceAs (IsIso (pushout.inl _ _))

theorem zsec_quotMap_single : zsec (I := J) {s} ≫ quotMap J {s} = quotSec J {s} := by
  rw [← zsecLS_ι, Category.assoc, pushout.condition, ← Category.assoc, zsecLS_unionRetr, Category.id_comp]

/-- The inverse `Q_{J,{s}} ⟶ E^{{s}}_J`. -/
def toES : rigidQuot J {s} ⟶ EA J {s} :=
  have := isIso_quotMap_single J s
  inv (quotMap J {s})

theorem quotMap_toES : quotMap J {s} ≫ toES J s = 𝟙 _ := by
  have := isIso_quotMap_single J s
  exact IsIso.hom_inv_id _

theorem toES_quotMap : toES J s ≫ quotMap J {s} = 𝟙 _ := by
  have := isIso_quotMap_single J s
  exact IsIso.inv_hom_id _

instance isIso_toES : IsIso (toES J s) := ⟨⟨quotMap J {s}, toES_quotMap J s, quotMap_toES J s⟩⟩

theorem toES_proj : toES J s ≫ rigidRetrGL (I := J) {s} ∅ = quotProj J {s} ≫ 𝟙 _ := by
  rw [Category.comp_id, ← quotMap_proj J {s}, ← Category.assoc, toES_quotMap, Category.id_comp]

theorem quotSec_toES : quotSec J {s} ≫ toES J s = zsec (I := J) {s} := by
  rw [← zsec_quotMap_single, Category.assoc, quotMap_toES, Category.comp_id]

end Single

variable {m n : ℕ} (d : Fin m → Option (Fin n)) (I : Fin m → ℕ) (s : Fin n)

/-- **The clause-(3) map `p d^E_s : Q_{I,T_s}(𝐦) ⟶ E^{{0,s}}_{d(I)}(𝐧)`.** -/
def pdE : rigidQuot I (gPre d s) ⟶ EA (gamI d I) {s} := quotGam d I s ≫ toES (gamI d I) s

/-- **The canonical factorization** of the restricted actual Γ map `d^E` through the quotient. -/
theorem pdE_fac : quotMap I (gPre d s) ≫ pdE d I s = barGamRes d I s := by
  rw [pdE, ← Category.assoc, quotMap_quotGam, Category.assoc, quotMap_toES, Category.comp_id]

/-- **It lies over the actual base Γ map `d^B`.** -/
theorem pdE_proj : pdE d I s ≫ rigidRetrGL (I := gamI d I) {s} ∅ = quotProj I (gPre d s) ≫ baseGam d I := by
  rw [pdE, Category.assoc, toES_proj, Category.comp_id, quotGam_proj]

/-- **It preserves the zero sections.** -/
theorem pdE_sec : quotSec I (gPre d s) ≫ pdE d I s = baseGam d I ≫ zsec (I := gamI d I) {s} := by
  rw [pdE, ← Category.assoc, quotSec_quotGam, Category.assoc, quotSec_toES]

/-- **Weak simplicial fibres of `p d^E_s` over every simplex.** -/
theorem weq_fib_pdE_simplex {k : ℕ} (b : BB I _⦋k⦌) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (fibMap _ _ (pdE d I s) (baseGam d I) (pdE_proj d I s) (SSet.yonedaEquiv.symm b)) := by
  have h3 : (quotGam d I s ≫ toES (gamI d I) s) ≫ rigidRetrGL (I := gamI d I) {s} ∅ =
      quotProj I (gPre d s) ≫ (baseGam d I ≫ 𝟙 _) := by
    rw [Category.comp_id, Category.assoc, toES_proj, Category.comp_id, quotGam_proj]
  have h2 := weq_fibMap_comp _ _ _ (quotGam_proj d I s) (toES_proj (gamI d I) s) (SSet.yonedaEquiv.symm b) h3
    (weq_fib_quotGam_simplex d I s b) (by
      have := isIso_fibMap_of_isIso (quotProj (gamI d I) {s}) (rigidRetrGL (I := gamI d I) {s} ∅)
        (toES (gamI d I) s) (𝟙 _) (toES_proj (gamI d I) s) (SSet.yonedaEquiv.symm b ≫ baseGam d I)
      exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)
  exact weq_fibMap_congr _ _ _ rfl (Category.comp_id _) h3 (pdE_proj d I s) h2

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
