module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.ChainPosetResolution
public import StableAdams.AlgebraicTopology.SimplicialComplex.Realization.OrderComplexNerve
public import StableAdams.Topology.CWComplex.Whitehead.Triad
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.LastVertexMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.WellPointed
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.LastVertexResolution
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexIntersection
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Abstract simplicial weak replacement of a simplicial triad

For `S : SSet.{u}` and simplicial subsets `S₀, S₁`, with `C = C(S)` the simplex-occurrence
category (hom-sets lifted to `Type u` by `ULiftHom`, so that it is `u`-small), `D = D(C)` the
height-labelled category, `P = P(D)` its finite-chain poset and `K = K(P)` the order complex,
the map `q = |λ_S| ∘ |N(down)| ∘ |N π| ∘ |N ℓ| ∘ h_P : P_w(K) → |S|` (`q`) is a
weak homotopy equivalence, and so are its restrictions `P_w(L_A) → |A|` for every simplicial
subset `A` (`L_A = fullSub` of the chains supported on `P(D(C(A)))`), and the restriction
`P_w(L₀) ∩ P_w(L₁) → |S₀| ∩ |S₁| = |S₀ ⊓ S₁|`. The restriction for `A` is identified, through
the homeomorphism `homeoSub`, with the realization of `phiSub A : N(P_A) ⟶ A`, which equals
(after the isomorphism `jA A : N P(D_A) ≅ N(P_A)`) the composite `psi A` of the resolutions for
the full subcategories. Cubical and CW-subcomplex forms (`qU`, `Lsub`, `DegreewiseHammockComparison.realSubcomplex`)
are given so that `Serre.cw_triad_weak_equivalence_whitehead` applies directly. No
nonemptiness or cardinality hypotheses.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory Set Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.TriadAbstract

open SimplexOccurrence LastVertex StableAdams.ArithmeticFractureSquare.Realization StableAdams.ArithmeticFractureSquare.OrderComplexNerve

/-! ### Nerve maps between hom-universes `u` and `0` -/

/-- Postcomposition with a functor from a `u`-small to a `0`-hom category. -/
def nerveMapDown {C D : Type u} [Category.{u} C] [Category.{0} D] (F : C ⥤ D) :
    nerve C ⟶ nerve D where
  app _ := ↾fun X => X ⋙ F

/-- Postcomposition with a functor from a `0`-hom to a `u`-small category. -/
def nerveMapUp {C D : Type u} [Category.{0} C] [Category.{u} D] (F : C ⥤ D) :
    nerve C ⟶ nerve D where
  app _ := ↾fun X => X ⋙ F

/-- Functors into a preorder are determined by their objects. -/
theorem functor_ext_preorder {J : Type*} [Category J] {P : Type*} [Preorder P] {F G : J ⥤ P}
    (h : ∀ j, F.obj j = G.obj j) : F = G :=
  CategoryTheory.Functor.ext h (fun _ _ _ => Subsingleton.elim _ _)

variable (S : SSet.{u})

abbrev OccU : Type u := ULiftHom.{u} (Occ S)

abbrev Pos : Type u := ChainPoset.Chain (HeightLabelled.D (OccU S))

instance : IsIso (nerveMapDown (ULiftHom.down : OccU S ⥤ Occ S)) :=
  ⟨⟨nerveMapUp (ULiftHom.up : Occ S ⥤ OccU S), rfl, rfl⟩⟩

/-- The functor `P(D(C(S))) ⥤ C(S)`: last object, then forget the height and the hom lift. -/
abbrev chainFun : Pos S ⥤ Occ S :=
  ChainPoset.heightLabelledLast (OccU S) ⋙ HeightLabelled.π (OccU S) ⋙ ULiftHom.down

def phi : nerve (Pos S) ⟶ S :=
  nerveMap (ChainPoset.heightLabelledLast (OccU S) ⋙ HeightLabelled.π (OccU S)) ≫
    nerveMapDown (ULiftHom.down : OccU S ⥤ Occ S) ≫ lastVertex S

theorem isWeakEquivalence_phi : SSetW.IsWeakEquivalence (phi S) :=
  (ChainPoset.isWeakEquivalence_nerveMap_heightLabelledLast_comp_π (OccU S)).comp
    ((SSetW.isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_lastVertex S))

variable {S}

def occProp (A : S.Subcomplex) : ObjectProperty (OccU S) :=
  fun X => (ULiftHom.objDown X).unop.2 ∈ A.obj (ULiftHom.objDown X).unop.1

def labProp (A : S.Subcomplex) : ObjectProperty (HeightLabelled.D (OccU S)) :=
  HeightLabelled.labelled (occProp A)

def chainSet (A : S.Subcomplex) : Set (Pos S) := {σ | ChainPoset.InFull (labProp A) σ}

variable (S) in
/-- The first two stages of `phi`, `N P(D(C(S))) ⟶ N C(S)`. -/
def phiPre : nerve (Pos S) ⟶ nerve (Occ S) :=
  nerveMap (ChainPoset.heightLabelledLast (OccU S) ⋙ HeightLabelled.π (OccU S)) ≫
    nerveMapDown (ULiftHom.down : OccU S ⥤ Occ S)

variable (S) in
theorem phi_eq : phi S = phiPre S ≫ lastVertex S := rfl

theorem phiPre_obj_last_mem (A : S.Subcomplex) {p : ℕ} (y : (nerve (Pos S)) _⦋p⦌)
    (hy : ∀ i, y.obj i ∈ chainSet A) :
    smp (((phiPre S).app (op ⦋p⦌) y).obj (Fin.last p)) ∈
      A.obj (op (dim (((phiPre S).app (op ⦋p⦌) y).obj (Fin.last p)))) :=
  hy (Fin.last p) (Fin.last _)

theorem phi_app_mem (A : S.Subcomplex) {p : ℕ} (y : (nerve (Pos S)) _⦋p⦌)
    (hy : ∀ i, y.obj i ∈ chainSet A) : (phi S).app (op ⦋p⦌) y ∈ A.obj (op ⦋p⦌) := by
  rw [phi_eq, NatTrans.comp_app, types_comp_apply, lastVertex_app]
  exact A.map (beta _).op (phiPre_obj_last_mem A y hy)

/-- The restricted map `N(P_A) ⟶ A` (same formula as `phi S`). -/
theorem range_le (A : S.Subcomplex) :
    SSet.Subcomplex.range ((nerveSub (chainSet A)).ι ≫ phi S) ≤ A := by
  rintro ⟨n⟩ _ ⟨x, rfl⟩
  induction n using SimplexCategory.rec with | _ n => ?_
  exact phi_app_mem A x.1 x.2

def phiSub (A : S.Subcomplex) :
    ((nerveSub (chainSet A) : (nerve (Pos S)).Subcomplex) : SSet.{u}) ⟶ (A : SSet.{u}) :=
  SSet.Subcomplex.lift _ (range_le A)

theorem phiSub_comp_ι (A : S.Subcomplex) :
    phiSub A ≫ A.ι = (nerveSub (chainSet A)).ι ≫ phi S := rfl

/-! ### The comparison with the composite for `A` -/

/-- The full subcategory `D_A ⊆ D(C(S))`. -/
abbrev DA (A : S.Subcomplex) : Type u := (labProp A).FullSubcategory

/-- `ℓ` for `D_A`. -/
abbrev lastA (A : S.Subcomplex) : ChainPoset.Chain (DA A) ⥤ DA A :=
  ChainPoset.last (fun x : DA A => x.obj.height)
    (ChainPoset.hht_full (labProp A) HeightLabelled.D.height
      (fun f hf => HeightLabelled.height_lt_of_ne_id f hf))

/-- The comparison `C(A) ⊆ C(S)` (lifted homs) to `OccIn A`. -/
def subDown (A : S.Subcomplex) : (occProp A).FullSubcategory ⥤ OccIn A where
  obj X := ⟨X.obj, X.property⟩
  map f := ObjectProperty.homMk f.hom.down

def subUp (A : S.Subcomplex) : OccIn A ⥤ (occProp A).FullSubcategory where
  obj X := ⟨X.obj, X.property⟩
  map f := ObjectProperty.homMk (ULift.up f.hom)

instance (A : S.Subcomplex) : IsIso (nerveMapDown (subDown A)) :=
  ⟨⟨nerveMapUp (subUp A), rfl, rfl⟩⟩

instance (A : S.Subcomplex) :
    IsIso (nerveMap (HeightLabelled.fromLabelled (occProp A))) :=
  ⟨⟨nerveMap (HeightLabelled.toLabelled (occProp A)), rfl, rfl⟩⟩

/-- The composite for `A`: `N P(D_A) ⟶ N D_A ⟶ N D(C_A) ⟶ N C_A ⟶ N C(A) ⟶ A`. -/
def psi (A : S.Subcomplex) : nerve (ChainPoset.Chain (DA A)) ⟶ (A : SSet.{u}) :=
  nerveMap (lastA A) ≫ nerveMap (HeightLabelled.fromLabelled (occProp A)) ≫
    nerveMap (HeightLabelled.π (occProp A).FullSubcategory) ≫ nerveMapDown (subDown A) ≫
      lastVertexIn A

theorem isWeakEquivalence_psi (A : S.Subcomplex) : SSetW.IsWeakEquivalence (psi A) :=
  (ChainPoset.isWeakEquivalence_nerveMap_last _ (ChainPoset.hht_full (labProp A) HeightLabelled.D.height
      (fun f hf => HeightLabelled.height_lt_of_ne_id f hf))).comp
    ((SSetW.isWeakEquivalence_of_isIso (nerveMap (HeightLabelled.fromLabelled (occProp A)))).comp
      ((HeightLabelled.isWeakEquivalence_nerveMap_π _).comp
        ((SSetW.isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_lastVertexIn A))))

/-- `N P(D_A) ≅ N(P_A)`, the nerve of the full subposet. -/
def jA (A : S.Subcomplex) : nerve (ChainPoset.Chain (DA A)) ⟶
    ((nerveSub (chainSet A) : (nerve (Pos S)).Subcomplex) : SSet.{u}) where
  app _ := ↾fun x => ⟨x ⋙ ChainPoset.fullInclusion (labProp A),
    fun i => ChainPoset.inFull_ofFull (labProp A) (x.obj i)⟩

def jAInv (A : S.Subcomplex) :
    ((nerveSub (chainSet A) : (nerve (Pos S)).Subcomplex) : SSet.{u}) ⟶
      nerve (ChainPoset.Chain (DA A)) where
  app _ := ↾fun x => Monotone.functor (f := fun i => ChainPoset.toFull (labProp A) (x.1.obj i) (x.2 i))
    (fun i j hij => (ChainPoset.ofFull_le_ofFull_iff (labProp A) _ _).1 (x.1.map (homOfLE hij)).le)
  naturality n m g := by
    ext x
    rfl

instance (A : S.Subcomplex) : IsIso (jA A) := by
  refine ⟨⟨jAInv A, ?_, ?_⟩⟩
  · ext n x
    rfl
  · ext n x
    exact Subtype.ext (functor_ext_preorder (P := Pos S) fun _ => rfl)

theorem functor_eq (A : S.Subcomplex) :
    ChainPoset.fullInclusion (labProp A) ⋙ chainFun S =
      lastA A ⋙ HeightLabelled.fromLabelled (occProp A) ⋙
        HeightLabelled.π (occProp A).FullSubcategory ⋙ subDown A ⋙ occIncl A := by
  change (ChainPoset.fullInclusion (labProp A) ⋙ ChainPoset.heightLabelledLast (OccU S)) ⋙
    HeightLabelled.π (OccU S) ⋙ ULiftHom.down = _
  rw [ChainPoset.fullInclusion_comp_last]
  rfl

theorem jA_comp_phiSub (A : S.Subcomplex) : jA A ≫ phiSub A = psi A := by
  rw [← cancel_mono A.ι]
  change nerveMap (ChainPoset.fullInclusion (labProp A)) ≫ phiPre S ≫ lastVertex S =
    (nerveMap (lastA A) ≫ nerveMap (HeightLabelled.fromLabelled (occProp A)) ≫
      nerveMap (HeightLabelled.π (occProp A).FullSubcategory) ≫ nerveMapDown (subDown A) ≫
        nerveMap (occIncl A)) ≫ lastVertex S
  rw [← Category.assoc]
  congr 1
  ext n x
  exact congrArg (fun F => x ⋙ F) (functor_eq A)

theorem isWeakEquivalence_phiSub (A : S.Subcomplex) : SSetW.IsWeakEquivalence (phiSub A) :=
  SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso (jA A))
    (by rw [jA_comp_phiSub]; exact isWeakEquivalence_psi A)

/-! ### The topological replacement -/

variable (S) in
/-- The pre-abstract simplicial complex `K = K(P(D(C(S))))`. -/
abbrev K : SimplicialFiltration.AbstractSimplicialComplex (Pos S) := SimplicialFiltration.orderComplex (Pos S)

/-- The full subcomplex `L_A ⊆ K` of chains supported on `P_A`. -/
abbrev L (A : S.Subcomplex) : SimplicialFiltration.AbstractSimplicialComplex (Pos S) :=
  fullSub (chainSet A)

theorem L_le (A : S.Subcomplex) : (L A).faces ⊆ (K S).faces := fullSub_le _

variable (S) in
/-- **The map** `q = |λ_S| ∘ |N π| ∘ |N ℓ| ∘ h_P : P_w(K) → |S|`. -/
def q : C(Pw (K S), SSet.toTop.obj S) :=
  (SSet.toTop.map (phi S)).hom.comp (homeo (Pos S) : C(Pw (K S), SSet.toTop.obj (nerve (Pos S))))

theorem q_apply (x : Pw (K S)) : q S x = SSet.toTop.map (phi S) (homeo (Pos S) x) := rfl

variable (S) in
theorem isWeakHomotopyEquivalence_q : IsWeakHomotopyEquivalence (q S) :=
  IsWeakHomotopyEquivalence.comp (isWeakEquivalence_phi S)
    (IsWeakHomotopyEquivalence.of_homeomorph _)

theorem q_incl (A : S.Subcomplex) (y : Pw (L A)) :
    q S (incl (L_le A) y) =
      SSet.toTop.map A.ι (SSet.toTop.map (phiSub A) (homeoSub (chainSet A) y)) := by
  rw [q_apply, homeo_apply, ← toTop_ι_homeoSub, ← TopCat.comp_app, ← TopCat.comp_app,
    ← Functor.map_comp, ← Functor.map_comp, phiSub_comp_ι]

theorem mapsTo_q (A : S.Subcomplex) :
    MapsTo (q S) (range (incl (L_le A))) (range (SSet.toTop.map A.ι)) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨_, (q_incl A y).symm⟩

/-- Weak homotopy equivalences are invariant under conjugation by homeomorphisms. -/
theorem isWeakHomotopyEquivalence_of_conj {X X' Y Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y'] {φ : C(X, Y)} {ψ : C(X', Y')}
    (h₁ : X ≃ₜ X') (h₂ : Y ≃ₜ Y') (hcomm : ∀ a, h₂ (φ a) = ψ (h₁ a))
    (hψ : IsWeakHomotopyEquivalence ψ) : IsWeakHomotopyEquivalence φ := by
  have hc : (h₂ : C(Y, Y')).comp φ = ψ.comp (h₁ : C(X, X')) := ContinuousMap.ext hcomm
  refine IsWeakHomotopyEquivalence.of_comp_left (IsWeakHomotopyEquivalence.of_homeomorph h₂) ?_
  rw [hc]
  exact hψ.comp (IsWeakHomotopyEquivalence.of_homeomorph h₁)

/-- The restriction `P_w(L_A) → |A|` (as subspaces of `P_w(K)` and `|S|`). -/
abbrev qRestrict (A : S.Subcomplex) :
    C(range (incl (L_le A)), range (SSet.toTop.map A.ι)) :=
  Serre.triadRestrict (q S) _ _ (mapsTo_q A)

theorem isWeakHomotopyEquivalence_qRestrict (A : S.Subcomplex) :
    IsWeakHomotopyEquivalence (qRestrict A) := by
  let e₁ := (isClosedEmbedding_incl (L_le A)).isEmbedding.toHomeomorph
  let e₂ := (RealizationIntersections.isClosedEmbedding_toTop_ι A).isEmbedding.toHomeomorph
  refine isWeakHomotopyEquivalence_of_conj (e₁.symm.trans (homeoSub (chainSet A))) e₂.symm
    (ψ := (SSet.toTop.map (phiSub A)).hom) (fun a => ?_) (isWeakEquivalence_phiSub A)
  apply e₂.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  have ha : incl (L_le A) (e₁.symm a) = a.1 := congrArg Subtype.val (e₁.apply_symm_apply a)
  change q S a.1 = SSet.toTop.map A.ι (SSet.toTop.map (phiSub A) (homeoSub (chainSet A) (e₁.symm a)))
  rw [← q_incl, ha]

/-! ### Intersections -/

theorem chainSet_inf (A B : S.Subcomplex) : chainSet (A ⊓ B) = chainSet A ∩ chainSet B :=
  Set.ext fun _ => forall_and

theorem range_incl_L (A : S.Subcomplex) :
    range (incl (L_le A)) = Set.ofPred fun x : Pw (K S) => (x.1.support : Set (Pos S)) ⊆ chainSet A :=
  range_incl_fullSub _

/-- `L_{A ⊓ B} = L_A ∩ L_B` inside `P_w(K)`. -/
theorem range_incl_L_inf (A B : S.Subcomplex) :
    range (incl (L_le (A ⊓ B))) = range (incl (L_le A)) ∩ range (incl (L_le B)) := by
  rw [range_incl_L, range_incl_L, range_incl_L, chainSet_inf]
  ext x
  exact subset_inter_iff

theorem isWeakHomotopyEquivalence_triadRestrict_congr {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {X₀ X₁ : Set X} {Y₀ Y₁ : Set Y} (hX : X₀ = X₁)
    (hY : Y₀ = Y₁) (h₀ : MapsTo f X₀ Y₀) (h₁ : MapsTo f X₁ Y₁)
    (h : IsWeakHomotopyEquivalence (Serre.triadRestrict f X₀ Y₀ h₀)) :
    IsWeakHomotopyEquivalence (Serre.triadRestrict f X₁ Y₁ h₁) := by
  subst hX hY
  exact h

/-- The same restriction, into `|S₀| ∩ |S₁| = |S₀ ⊓ S₁|`, in the form used for triads. -/
theorem isWeakHomotopyEquivalence_qRestrict_inter (S₀ S₁ : S.Subcomplex) :
    IsWeakHomotopyEquivalence (Serre.triadRestrict (q S) _ _
      ((mapsTo_q S₀).inter_inter (mapsTo_q S₁))) :=
  isWeakHomotopyEquivalence_triadRestrict_congr _ (range_incl_L_inf S₀ S₁)
    (RealizationIntersections.range_toTop_ι_inf S₀ S₁) _ _
    (isWeakHomotopyEquivalence_qRestrict (S₀ ⊓ S₁))

/-! ### Cubical and CW forms -/

/-- `L_A` as a CW subcomplex of `P_w(K)`. -/
abbrev Lsub (A : S.Subcomplex) : Topology.CWComplex.Subcomplex (univ : Set (Pw (K S))) :=
  subcomplex (L_le A)

theorem coe_Lsub (A : S.Subcomplex) :
    ((Lsub A : Topology.CWComplex.Subcomplex (univ : Set (Pw (K S)))) : Set (Pw (K S))) =
      range (incl (L_le A)) := rfl

/-- The homeomorphism `{x : univ | x ∈ R} ≃ₜ R`. -/
def univSubHomeo {X : Type*} [TopologicalSpace X] (R : Set X) :
    (Set.ofPred fun x : (univ : Set X) => (x : X) ∈ R) ≃ₜ R where
  toFun a := ⟨a.1.1, a.2⟩
  invFun b := ⟨⟨b.1, trivial⟩, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The homeomorphism `{x : univ | x ∈ R₁} ∩ {x : univ | x ∈ R₂} ≃ₜ R₁ ∩ R₂`. -/
def univInterHomeo {X : Type*} [TopologicalSpace X] (R₁ R₂ : Set X) :
    ↥((Set.ofPred fun x : (univ : Set X) => (x : X) ∈ R₁) ∩
      (Set.ofPred fun x : (univ : Set X) => (x : X) ∈ R₂)) ≃ₜ ↥(R₁ ∩ R₂) where
  toFun a := ⟨a.1.1, a.2⟩
  invFun b := ⟨⟨b.1, trivial⟩, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (S) in
/-- `q` as a map of the CW complexes `univ ⊆ P_w(K)` and `univ ⊆ |S|`. -/
def qU : C((univ : Set (Pw (K S))), (univ : Set (SSet.toTop.obj S))) :=
  ⟨fun x => ⟨q S x.1, trivial⟩, by fun_prop⟩

theorem mapsTo_qU (A : S.Subcomplex) :
    MapsTo (qU S) (Set.ofPred fun x : (univ : Set (Pw (K S))) => (x : Pw (K S)) ∈ (Lsub A : Set (Pw (K S))))
      (Set.ofPred fun y : (univ : Set (SSet.toTop.obj S)) =>
        (y : SSet.toTop.obj S) ∈ (DegreewiseHammockComparison.realSubcomplex A : Set (SSet.toTop.obj S))) :=
  fun _ hx => mapsTo_q A hx

theorem isCubicalWeakEquivalence_qU (S : SSet.{u}) : Serre.IsCubicalWeakEquivalence (qU S) := by
  rw [SingularCounitTriad.isCubicalWeakEquivalence_iff]
  exact isWeakHomotopyEquivalence_of_conj (Homeomorph.Set.univ _) (Homeomorph.Set.univ _)
    (fun _ => rfl) (isWeakHomotopyEquivalence_q S)

theorem isCubicalWeakEquivalence_qU_restrict (A : S.Subcomplex) :
    Serre.IsCubicalWeakEquivalence (Serre.triadRestrict (qU S) _ _ (mapsTo_qU A)) := by
  rw [SingularCounitTriad.isCubicalWeakEquivalence_iff]
  exact isWeakHomotopyEquivalence_of_conj (univSubHomeo _) (univSubHomeo _)
    (fun _ => rfl) (isWeakHomotopyEquivalence_qRestrict A)

theorem isCubicalWeakEquivalence_qU_restrict_inter (S₀ S₁ : S.Subcomplex) :
    Serre.IsCubicalWeakEquivalence
      (Serre.triadRestrict (qU S) _ _ ((mapsTo_qU S₀).inter_inter (mapsTo_qU S₁))) := by
  rw [SingularCounitTriad.isCubicalWeakEquivalence_iff]
  exact isWeakHomotopyEquivalence_of_conj (univInterHomeo _ _) (univInterHomeo _ _)
    (fun _ => rfl) (isWeakHomotopyEquivalence_qRestrict_inter S₀ S₁)

end StableAdams.ArithmeticFractureSquare.TriadAbstract
