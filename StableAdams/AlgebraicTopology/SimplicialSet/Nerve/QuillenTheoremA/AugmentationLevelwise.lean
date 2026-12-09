module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.BisimplicialSet
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.NatTransZigzag
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Levelwise weakness of the augmentations of `W`

* For fixed outer degree `q`, the column `p ↦ W_{p,q}` is the degreewise disjoint union, over
  `q`-chains `b` of `B`, of the nerves `N(F ↓ b₀)` (`colMap`, an isomorphism); under it the
  augmentation `w` is the projection to the discrete simplicial set `(N B)_q`. If every `N(F ↓ b)`
  is weakly contractible, `w` is a weak equivalence in each outer degree.
* For fixed inner degree `p`, the row `q ↦ W_{p,q}` is the degreewise disjoint union, over
  `p`-chains `a` of `A`, of the nerves `N(F(a_p) ↓ B)` (`rowMap`); these have the initial object
  `(F(a_p), 1)`, so `v` is a weak equivalence in each inner degree.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace CommaNerve

open SimplicialModel StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SSet

/-! ### Degreewise disjoint unions over the discrete simplicial set -/

section Generic

variable {I : Type u}

/-- The projection `⟨i, x⟩ ↦ i` from a degreewise tagged union to the discrete simplicial set. -/
def sigmaSSetToDiscrete (X : I → SSet.{u}) : sigmaSSet X ⟶ discreteSSet I where
  app _ := ↾fun z => z.1
  naturality _ _ _ := rfl

lemma sigmaSSetToDiscrete_eq (X : I → SSet.{u}) :
    sigmaSSetToDiscrete X = (sigmaIsoSigmaSSet X).inv ≫ sigmaToDiscrete X := by
  refine Cofan.IsColimit.hom_ext (sigmaSSetIsColimit X) _ _ (fun i => ?_)
  change sigmaSSetι X i ≫ _ = sigmaSSetι X i ≫ _
  rw [← ι_sigmaIsoSigmaSSet_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ι_sigmaToDiscrete,
    ι_sigmaIsoSigmaSSet_hom_assoc]
  rfl

/-- A degreewise tagged union of weakly contractible simplicial sets projects by a weak
equivalence onto the discrete simplicial set of its index type. -/
theorem isWeakEquivalence_sigmaSSetToDiscrete {X : I → SSet.{u}}
    (hX : ∀ i, IsWeaklyContractible (X i)) :
    SSetW.IsWeakEquivalence (sigmaSSetToDiscrete X) := by
  rw [sigmaSSetToDiscrete_eq]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_sigmaToDiscrete hX)

end Generic

variable {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B)

/-! ### Chains in comma categories -/

section Chains

variable {n : ℕ}

/-- The chain `(a_i, F(a_{i,n}) ≫ u)` of `F ↓ b` determined by an `a`-chain and `u : F(a_n) ⟶ b`. -/
@[simps]
def chainC {b : B} (a : ComposableArrows A n) (u : F.obj (a.obj (Fin.last n)) ⟶ b) :
    ComposableArrows (CostructuredArrow F b) n where
  obj i := CostructuredArrow.mk (F.map (a.map (homOfLE (Fin.le_last i))) ≫ u)
  map {i j} g := CostructuredArrow.homMk (a.map g) (by
    change F.map (a.map g) ≫ F.map (a.map (homOfLE (Fin.le_last j))) ≫ u =
      F.map (a.map (homOfLE (Fin.le_last i))) ≫ u
    rw [← F.map_comp_assoc, chain_map_comp])
  map_id _ := CostructuredArrow.hom_ext _ _ (by simp)
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (by simp)

lemma chainC_obj_eta {b : B} (x : ComposableArrows (CostructuredArrow F b) n) (i : Fin (n + 1)) :
    (chainC F (x ⋙ CostructuredArrow.proj F b) (x.obj (Fin.last n)).hom).obj i = x.obj i :=
  congrArg CostructuredArrow.mk (CostructuredArrow.w (x.map _))

lemma chainC_eta {b : B} (x : ComposableArrows (CostructuredArrow F b) n) :
    chainC F (x ⋙ CostructuredArrow.proj F b) (x.obj (Fin.last n)).hom = x :=
  CategoryTheory.Functor.ext (chainC_obj_eta F x)
    (fun i j g => CostructuredArrow.hom_ext _ _ (by
      simp [CostructuredArrow.eqToHom_left]
      change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      simp))

/-- The chain `(b_i, u ≫ b_{0,i})` of `X ↓ B` determined by a `b`-chain and `u : X ⟶ b₀`. -/
@[simps]
def chainS {X : B} (b : ComposableArrows B n) (u : X ⟶ b.obj 0) :
    ComposableArrows (StructuredArrow X (𝟭 B)) n where
  obj i := StructuredArrow.mk (T := 𝟭 B) (u ≫ b.map (homOfLE (Fin.zero_le i)))
  map {i j} g := StructuredArrow.homMk (b.map g) (by
    change (u ≫ b.map (homOfLE (Fin.zero_le i))) ≫ b.map g = u ≫ b.map (homOfLE (Fin.zero_le j))
    rw [Category.assoc, chain_map_comp])
  map_id _ := StructuredArrow.hom_ext _ _ (by simp)
  map_comp _ _ := StructuredArrow.hom_ext _ _ (by simp)

lemma chainS_obj_eta {X : B} (x : ComposableArrows (StructuredArrow X (𝟭 B)) n) (i : Fin (n + 1)) :
    (chainS (x ⋙ StructuredArrow.proj X (𝟭 B)) (x.obj 0).hom).obj i = x.obj i :=
  congrArg (StructuredArrow.mk (T := 𝟭 B)) (StructuredArrow.w (x.map _))

lemma chainS_eta {X : B} (x : ComposableArrows (StructuredArrow X (𝟭 B)) n) :
    chainS (x ⋙ StructuredArrow.proj X (𝟭 B)) (x.obj 0).hom = x :=
  CategoryTheory.Functor.ext (chainS_obj_eta x)
    (fun i j g => StructuredArrow.hom_ext _ _ (by
      simp [StructuredArrow.eqToHom_right]
      change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      simp))

end Chains

/-! ### Columns: `w` is a weak equivalence in each outer degree -/

section Column

variable (q : SimplexCategory)

/-- The fibers of the column `W_{•,q}`: `b ↦ N(F ↓ b₀)`. -/
abbrev colFam : ComposableArrows B q.len → SSet.{u} :=
  fun b => nerve (CostructuredArrow F (b.obj 0))

/-- The levelwise bijection `∐_b N(F ↓ b₀)_p ≃ W_{p,q}`. -/
def colEquiv (p : SimplexCategory) : (sigmaSSet (colFam F q)).obj (op p) ≃ Cell F p q where
  toFun z := ⟨(z.2 : ComposableArrows (CostructuredArrow F (z.1.obj 0)) p.len) ⋙
    CostructuredArrow.proj F _, z.1,
    ((z.2 : ComposableArrows (CostructuredArrow F (z.1.obj 0)) p.len).obj (Fin.last _)).hom⟩
  invFun c := ⟨c.b, chainC F c.a c.u⟩
  left_inv z := by
    obtain ⟨b, x⟩ := z
    exact congrArg (Sigma.mk b) (chainC_eta F x)
  right_inv c := by
    obtain ⟨a, b, u⟩ := c
    exact Cell.mk_congr (by
      change F.map (a.map (homOfLE (le_refl _))) ≫ u = u
      rw [chain_map_id, F.map_id, Category.id_comp])

/-- The isomorphism `∐_b N(F ↓ b₀) ⟶ W_{•,q}`. -/
def colMap : sigmaSSet (colFam F q) ⟶ col F q where
  app p := ↾colEquiv F q p.unop
  naturality p p' δ := by
    ext ⟨b, x⟩
    exact Cell.mk_congr (CostructuredArrow.w (x.map _)).symm

instance : IsIso (colMap F q) := by
  have (p : SimplexCategoryᵒᵖ) : IsIso ((colMap F q).app p) :=
    (isIso_iff_bijective _).2 (colEquiv F q p.unop).bijective
  exact NatIso.isIso_of_isIso_app _

lemma colMap_augW : colMap F q ≫ (augW F).app (op q) = sigmaSSetToDiscrete (colFam F q) := rfl

/-- **Columns**: if every `N(F ↓ b)` is weakly contractible, `w` is a weak equivalence in each
outer degree. -/
theorem isWeakEquivalence_augW_app
    (hF : ∀ b : B, IsWeaklyContractible (nerve (CostructuredArrow F b)))
    (q : SimplexCategoryᵒᵖ) : SSetW.IsWeakEquivalence ((augW F).app q) := by
  refine SSetW.IsWeakEquivalence.of_comp_right (f := colMap F q.unop)
    (SSetW.isWeakEquivalence_of_isIso _) ?_
  rw [colMap_augW]
  exact isWeakEquivalence_sigmaSSetToDiscrete fun b => hF (b.obj 0)

end Column

/-! ### Rows: `v` is a weak equivalence in each inner degree -/

section Row

variable (p : SimplexCategory)

/-- The fibers of the row `W_{p,•}`: `a ↦ N(F(a_p) ↓ B)`. -/
abbrev rowFam : ComposableArrows A p.len → SSet.{u} :=
  fun a => nerve (StructuredArrow (F.obj (a.obj (Fin.last p.len))) (𝟭 B))

/-- The levelwise bijection `∐_a N(F(a_p) ↓ B)_q ≃ W_{p,q}`. -/
def rowEquiv (q : SimplexCategory) : (sigmaSSet (rowFam F p)).obj (op q) ≃ Cell F p q where
  toFun z := ⟨z.1,
    (z.2 : ComposableArrows (StructuredArrow (F.obj (z.1.obj (Fin.last p.len))) (𝟭 B)) q.len) ⋙
      StructuredArrow.proj _ _,
    ((z.2 : ComposableArrows (StructuredArrow (F.obj (z.1.obj (Fin.last p.len))) (𝟭 B))
      q.len).obj 0).hom⟩
  invFun c := ⟨c.a, chainS c.b c.u⟩
  left_inv z := by
    obtain ⟨a, x⟩ := z
    exact congrArg (Sigma.mk a) (chainS_eta x)
  right_inv c := by
    obtain ⟨a, b, u⟩ := c
    exact Cell.mk_congr (by
      change u ≫ b.map (homOfLE (le_refl _)) = u
      rw [chain_map_id, Category.comp_id])

/-- The row `W_{p,•}` as a simplicial set: the flip of `W` at `p`. -/
abbrev row : SSet.{u} := ((flipFunctor _ _ _).obj (W F)).obj (op p)

/-- The isomorphism `∐_a N(F(a_p) ↓ B) ⟶ W_{p,•}`. -/
def rowMap : sigmaSSet (rowFam F p) ⟶ row F p where
  app q := ↾rowEquiv F p q.unop
  naturality q q' ε := by
    ext ⟨a, x⟩
    exact Cell.mk_congr (StructuredArrow.w (x.map _)).symm

instance : IsIso (rowMap F p) := by
  have (q : SimplexCategoryᵒᵖ) : IsIso ((rowMap F p).app q) :=
    (isIso_iff_bijective _).2 (rowEquiv F p q.unop).bijective
  exact NatIso.isIso_of_isIso_app _

lemma rowMap_augV :
    rowMap F p ≫ ((flipFunctor _ _ _).map (augV F)).app (op p) =
      sigmaSSetToDiscrete (rowFam F p) := rfl

lemma isWeaklyContractible_rowFam (a : ComposableArrows A p.len) :
    IsWeaklyContractible (rowFam F p a) :=
  isWeakEquivalence_nerveToPoint_of_isInitial (StructuredArrow.mkIdInitial (T := 𝟭 B))

/-- **Rows**: `v` is a weak equivalence in each inner degree (the fibers `N(F(a_p) ↓ B)` have
the initial object `(F(a_p), 1)`). -/
theorem isWeakEquivalence_augV_app (p : SimplexCategoryᵒᵖ) :
    SSetW.IsWeakEquivalence (((flipFunctor _ _ _).map (augV F)).app p) := by
  refine SSetW.IsWeakEquivalence.of_comp_right (f := rowMap F p.unop)
    (SSetW.isWeakEquivalence_of_isIso _) ?_
  rw [rowMap_augV]
  exact isWeakEquivalence_sigmaSSetToDiscrete (isWeaklyContractible_rowFam F p.unop)

end Row

end CommaNerve

end StableAdams.ArithmeticFractureSquare
