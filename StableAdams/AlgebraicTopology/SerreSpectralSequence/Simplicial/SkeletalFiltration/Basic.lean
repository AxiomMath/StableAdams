module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
import Aesop.Main
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# The skeletal filtration of a simplicial set over a base, and its first page

Let `f : X ⟶ Y` be a morphism of simplicial sets (later `f = Sing p` for a fibration `p`).  We
filter `X` by the subcomplexes
`fil f d := (Y.skeleton d).preimage f`,
consisting of the simplices of `X` that `f` sends to the `d`-skeleton of `Y`, i.e. to degeneracies
of simplices of dimension `< d`.  The successive quotients are described by the cells of `Y`:
for every nondegenerate `d`-simplex `σ` of `Y`, `fibre f σ` (the object `Yσ`) is the pullback of `f`
along the characteristic map `cellMap σ : Δ[d] ⟶ Y` of `σ`, `fibreBoundary f σ` (the subcomplex
`∂Yσ`) is the preimage of `∂Δ[d]`, and `cellPair f σ` is the pair `(∂Yσ ⊆ Yσ)`.

## Main results

* `fil_mono`, `fil_zero`, `mem_fil_of_lt`: the family `fil f d` is an increasing filtration,
  `fil f 0 = ⊥`, and `fil f (d + 1)` contains every simplex of dimension `≤ d`;
  `mem_fil_iff_exists` identifies `fil f d` with the simplices mapped by `f` to degeneracies
  of simplices of dimension `< d`.
* `cellToFil`: the morphism of pairs `(∂Yσ ⊆ Yσ) ⟶ (fil f d ⊆ fil f (d + 1))` induced by the first
  projection of the pullback.
* `isColimitCofanFilChainComplex`, `isColimitCofanFilHomology`, `filHomologyIso`: the relative
  chain complex (resp. the relative homology) of `(fil f d ⊆ fil f (d + 1))` is the coproduct, over
  the nondegenerate `d`-simplices `σ` of `Y`, of those of `(∂Yσ ⊆ Yσ)`, along the maps induced by
  `cellToFil f σ`.  This is the `E¹`-page of the Serre spectral sequence.  The differential `d¹`
  is `filD1`.
* `pair_homologyδ_naturality`, `pair_homologyπ_naturality`: naturality of the long exact homology
  sequence of a pair with respect to morphisms of pairs.

## Strategy

No pushout of simplicial sets is used.  The relative chains of a pair in degree `m` form a
coproduct of copies of the coefficient object indexed by the `m`-simplices of the larger
simplicial set that are not in the smaller one (`RelIndex`, `isColimitRelCofan`).  The
Eilenberg–Zilber lemma shows that the morphisms `cellToFil f σ` induce a bijection from the
disjoint union of these index sets for the cells `σ` onto the index set of
`(fil f d ⊆ fil f (d + 1))` (`cellToFil_bijective`), which gives the decomposition of the chain
complexes (`isColimitCofanChainComplex`); homology commutes with the coproduct in an abelian
category with exact coproducts (`isColimitCofanHomology`).
-/

@[expose] public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

/-! ### Relative chain complexes of pairs: the summands indexed by the complement -/

section RelativeChains

variable {C : Type*} [Category* C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

/-- The relative index set of a pair `P`: the `m`-simplices of `P.right` not in the image of
`P.hom`. -/
def RelIndex (P : SSetPair.{w}) (m : ℕ) : Type w :=
  {b : P.right _⦋m⦌ // b ∉ Set.range (P.hom.app (op ⦋m⦌))}

/-- The inclusion of the summand of the relative `m`-chains of `P` indexed by `b`. -/
noncomputable def relι (P : SSetPair.{w}) (m : ℕ) (b : RelIndex P m) :
    R ⟶ (P.chainComplex R).X m :=
  P.right.ιChainComplex b.1 ≫ (P.chainComplexπ R).f m

/-- The relative `m`-chains of a pair are the coproduct of copies of `R` indexed by
`RelIndex P m`. -/
noncomputable def isColimitRelCofan (P : SSetPair.{w}) (m : ℕ) :
    IsColimit (Cofan.mk ((P.chainComplex R).X m) (relι R P m)) := by
  -- Both `(P.chainComplex R).X m` (with `(P.chainComplexπ R).f m`) and the coproduct of copies of
  -- `R` indexed by `(Set.range f)ᶜ` (with `sigmaConstCokernelCofork R f`) are cokernels of the map
  -- `∐_{P.left _⦋m⦌} R ⟶ ∐_{P.right _⦋m⦌} R` induced by the injection `f := P.hom.app (op ⦋m⦌)`.
  let f := P.hom.app (op ⦋m⦌)
  have hS := isColimitSigmaConstCokernelCofork R f
  have hP := P.isColimitCokernelCoforkChainComplexX R m
  let e : (sigmaConstCokernelCofork R f).pt ≅ (P.cokernelCoforkChainComplexX R m).pt :=
    IsColimit.coconePointUniqueUpToIso hS hP
  have he : (sigmaConstCokernelCofork R f).π ≫ e.hom = (P.cokernelCoforkChainComplexX R m).π :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hS hP WalkingParallelPair.one
  let c₀ : Cofan (fun _ : RelIndex P m => R) :=
    Cofan.mk (sigmaConstCokernelCofork R f).pt
      (fun b => Sigma.ι (fun _ : ((Set.range f)ᶜ : Set _) => R) ⟨b.1, b.2⟩)
  have hc₀ : IsColimit c₀ := coproductIsCoproduct (fun _ : ((Set.range f)ᶜ : Set _) => R)
  refine IsColimit.ofIsoColimit hc₀ (Cofan.ext e (fun b => ?_))
  dsimp [c₀, relι]
  rw [← ι_sigmaConstCokernelCofork_π R f b.1 b.2, Category.assoc]
  exact congrArg (fun g => Sigma.ι (fun _ : P.right _⦋m⦌ => R) b.1 ≫ g) he

/-- The projections `chainComplexπ` from the chain complex of `P.right` to the relative chain
complex of `P` are natural with respect to morphisms of pairs. -/
lemma pair_chainComplexπ_naturality {P P' : SSetPair.{w}} (φ : P ⟶ P') :
    SSet.chainComplexMap φ.right R ≫ P'.chainComplexπ R =
      P.chainComplexπ R ≫ SSetPair.chainComplexMap φ R :=
  ((SSetPair.chainComplexFunctorπ C).app R).naturality φ

/-- Naturality of the summand inclusions `relι` of the relative chains with respect to a morphism
of pairs sending relative simplices to relative simplices. -/
lemma relι_chainComplexMap_f {P P' : SSetPair.{w}} (φ : P ⟶ P') (m : ℕ) (b : RelIndex P m)
    (h : φ.right.app (op ⦋m⦌) b.1 ∉ Set.range (P'.hom.app (op ⦋m⦌))) :
    relι R P m b ≫ (SSetPair.chainComplexMap φ R).f m = relι R P' m ⟨φ.right.app _ b.1, h⟩ := by
  have key := congrArg (fun g => g.f m) (pair_chainComplexπ_naturality R φ)
  simp only [HomologicalComplex.comp_f] at key
  dsimp only [relι]
  rw [Category.assoc, ← key, ← Category.assoc, SSet.ι_chainComplexMap_f]

/-- Cancellation for coproducts: let `c` be a cofan over `X : α → D`, and suppose that each `X a` is
a coproduct of copies of `R` indexed by `β a` (with injections `π a`).  If the injections
`π a b ≫ c.inj a` exhibit `c.pt` as a coproduct of copies of `R` indexed by a type `T` in bijection
with `Σ a, β a`, then `c` is a colimit cofan. -/
noncomputable def isColimitCofanOfSigma {D : Type*} [Category* D] {R : D} {α T : Type*}
    {β : α → Type*} {X : α → D} (c : Cofan X) (π : ∀ a, β a → (R ⟶ X a))
    (hs : ∀ a, IsColimit (Cofan.mk (f := fun _ : β a => R) (X a) (π a)))
    (e : (Σ a, β a) ≃ T) (ρ : T → (R ⟶ c.pt))
    (hd : IsColimit (Cofan.mk (f := fun _ : T => R) c.pt ρ))
    (hρ : ∀ a b, π a b ≫ c.inj a = ρ (e ⟨a, b⟩)) : IsColimit c := by
  refine Cofan.IsColimit.mk c
    (fun s => Cofan.IsColimit.desc hd
      (fun t => π (e.symm t).1 (e.symm t).2 ≫ s.inj (e.symm t).1))
    (fun s a => ?_) (fun s m hm => ?_)
  · refine Cofan.IsColimit.hom_ext (hs a) _ _ (fun b => ?_)
    have := Cofan.IsColimit.fac hd (fun t => π (e.symm t).1 (e.symm t).2 ≫ s.inj (e.symm t).1)
      (e ⟨a, b⟩)
    rw [Equiv.symm_apply_apply] at this
    simp only [cofan_mk_inj] at this ⊢
    rw [← Category.assoc, hρ, this]
  · refine Cofan.IsColimit.hom_ext hd _ _ (fun t => ?_)
    rw [Cofan.IsColimit.fac]
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
    rw [Equiv.symm_apply_apply]
    simp only [cofan_mk_inj]
    rw [← hρ, Category.assoc, hm]

/-- If a family of morphisms of pairs `φ i : P i ⟶ P'` induces a bijection between the disjoint
union of the relative index sets of the `P i` and the relative index set of `P'` in every degree,
then `P'.chainComplex R` is the coproduct of the `(P i).chainComplex R`. -/
noncomputable def isColimitCofanChainComplex {ι : Type w} (P : ι → SSetPair.{w}) (P' : SSetPair.{w})
    (φ : ∀ i, P i ⟶ P')
    (hmap : ∀ (i : ι) (m : ℕ) (b : RelIndex (P i) m),
      (φ i).right.app (op ⦋m⦌) b.1 ∉ Set.range (P'.hom.app (op ⦋m⦌)))
    (hbij : ∀ m : ℕ, Function.Bijective
      (fun p : (Σ i, RelIndex (P i) m) =>
        (⟨(φ p.1).right.app (op ⦋m⦌) p.2.1, hmap p.1 m p.2⟩ : RelIndex P' m))) :
    IsColimit (Cofan.mk (P'.chainComplex R) (fun i => SSetPair.chainComplexMap (φ i) R)) := by
  refine HomologicalComplex.isColimitOfEval _ _ (fun m => ?_)
  refine (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval C (ComplexShape.down ℕ) m)
    (fun i => (P i).chainComplex R) (fun i => SSetPair.chainComplexMap (φ i) R)).symm ?_
  exact isColimitCofanOfSigma
    (Cofan.mk ((P'.chainComplex R).X m) (fun i => (SSetPair.chainComplexMap (φ i) R).f m))
    (fun i => relι R (P i) m) (fun i => isColimitRelCofan R (P i) m)
    (Equiv.ofBijective _ (hbij m)) (relι R P' m) (isColimitRelCofan R P' m)
    (fun i b => relι_chainComplexMap_f R (φ i) m b (hmap i m b))

end RelativeChains

/-! ### Naturality of the homology sequence of a pair -/

section PairNaturality

section Chains

variable {C : Type*} [Category* C] [HasCoproducts.{w} C] [Preadditive C] (R : C)
  {P P' : SSetPair.{w}} (φ : P ⟶ P')

/-- A morphism of pairs `φ : P ⟶ P'` induces a morphism between the short exact sequences of chain
complexes `0 ⟶ C(P.left) ⟶ C(P.right) ⟶ C(P) ⟶ 0` and `0 ⟶ C(P'.left) ⟶ C(P'.right) ⟶ C(P') ⟶ 0`. -/
noncomputable def pairShortComplexMap :
    P.chainComplexShortComplex R ⟶ P'.chainComplexShortComplex R where
  τ₁ := SSet.chainComplexMap φ.left R
  τ₂ := SSet.chainComplexMap φ.right R
  τ₃ := SSetPair.chainComplexMap φ R
  comm₁₂ := by
    dsimp
    rw [← ((SSet.chainComplexFunctor C).obj R).map_comp,
      ← ((SSet.chainComplexFunctor C).obj R).map_comp]
    congr 1
    exact Arrow.w φ.hom
  comm₂₃ := pair_chainComplexπ_naturality R φ

end Chains

section Homology

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {P P' : SSetPair.{w}} (φ : P ⟶ P')

/-- Naturality of the connecting homomorphism `Hₙ(P) ⟶ Hₙ₋₁(P.left)` of the long exact homology
sequence of a pair with respect to morphisms of pairs. -/
lemma pair_homologyδ_naturality (n m : ℕ) (h : m + 1 = n) :
    P.homologyδ R n m h ≫ SSet.homologyMap φ.left R m =
      SSetPair.homologyMap φ R n ≫ P'.homologyδ R n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (pairShortComplexMap R φ)
    (P.shortExact_chainComplexShortComplex R) (P'.shortExact_chainComplexShortComplex R) n m
    (by simpa)

/-- Naturality of the map `Hₙ(P.right) ⟶ Hₙ(P)` of the long exact homology sequence of a pair with
respect to morphisms of pairs. -/
lemma pair_homologyπ_naturality (n : ℕ) :
    SSet.homologyMap φ.right R n ≫ P'.homologyπ R n =
      P.homologyπ R n ≫ SSetPair.homologyMap φ R n := by
  simp only [SSetPair.homologyπ, SSet.homologyMap, SSetPair.homologyMap,
    ← HomologicalComplex.homologyMap_comp, pair_chainComplexπ_naturality]

end Homology

end PairNaturality

/-! ### Homology of coproducts of chain complexes in an abelian category with exact coproducts -/

section AB4Aux

section ShortComplexFunctor

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {J : Type*} [Category* J]
  [HasColimitsOfShape J C] {ι' : Type*} (c : ComplexShape ι') (i : ι')

/-- The functor sending a homological complex to the short complex `K.X (c.prev i) ⟶ K.X i ⟶
K.X (c.next i)` preserves colimits of shape `J` (they are computed degreewise). -/
noncomputable instance preservesColimitsOfShape_shortComplexFunctor :
    PreservesColimitsOfShape J (HomologicalComplex.shortComplexFunctor C c i) where
  preservesColimit := ⟨fun hs => ⟨ShortComplex.isColimitOfIsColimitπ _
    (isColimitOfPreserves (HomologicalComplex.eval C c (c.prev i)) hs)
    (isColimitOfPreserves (HomologicalComplex.eval C c i) hs)
    (isColimitOfPreserves (HomologicalComplex.eval C c (c.next i)) hs)⟩⟩

end ShortComplexFunctor

section ExactColimits

variable {C : Type*} [Category* C] [Abelian C] {J : Type*} [Category* J]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

/-- The natural transformation `(evaluation J C).obj j ⟶ colim` given by the coprojections
`colimit.ι X j` of the colimits of the functors `X : J ⥤ C`. -/
noncomputable def evaluationToColim (j : J) : (evaluation J C).obj j ⟶ colim where
  app X := colimit.ι X j

/-- If colimits of shape `J` are exact in the abelian category `C`, then the homology functor
on short complexes sends the colimit cocone of a diagram of short complexes (computed
termwise) to a colimit cocone.  The point is that the colimit functor `colim : (J ⥤ C) ⥤ C`
is exact, hence preserves homology, while homology of a short complex of functors is
computed pointwise. -/
noncomputable def isColimitMapCoconeHomologyColimitCocone (F : J ⥤ ShortComplex C) :
    IsColimit ((ShortComplex.homologyFunctor C).mapCocone (ShortComplex.colimitCocone F)) := by
  let G : ShortComplex (J ⥤ C) :=
    ShortComplex.mk (Functor.whiskerLeft F ShortComplex.π₁Toπ₂)
      (Functor.whiskerLeft F ShortComplex.π₂Toπ₃) (by ext j; exact (F.obj j).zero)
  let e : F ⋙ ShortComplex.homologyFunctor C ≅ G.homology :=
    NatIso.ofComponents (fun j => G.mapHomologyIso ((evaluation J C).obj j)) (by
      intro j j' α
      have h2 : (G.mapHomologyIso ((evaluation J C).obj j)).hom ≫ G.homology.map α =
          ShortComplex.homologyMap (G.mapNatTrans ((evaluation J C).map α)) ≫
            (G.mapHomologyIso ((evaluation J C).obj j')).hom := by
        rw [ShortComplex.homologyMap_mapNatTrans]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl
      exact h2.symm)
  have key : ∀ j : J, e.hom.app j ≫ colimit.ι G.homology j ≫ (G.mapHomologyIso colim).inv =
      (ShortComplex.homologyFunctor C).map ((ShortComplex.colimitCocone F).ι.app j) := by
    intro j
    exact (ShortComplex.homologyMap_mapNatTrans G (evaluationToColim j)).symm
  refine IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv e (colimit.cocone G.homology)).symm
    (colimit.isColimit _)) (Cocone.ext (G.mapHomologyIso colim).symm ?_)
  intro j
  exact (Category.assoc _ _ _).trans (key j)

/-- In an abelian category with exact colimits of shape `J`, the homology functor on short
complexes preserves colimits of shape `J`. -/
noncomputable instance preservesColimitsOfShape_shortComplexHomologyFunctor :
    PreservesColimitsOfShape J (ShortComplex.homologyFunctor C) where
  preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone
    (ShortComplex.isColimitColimitCocone F) (isColimitMapCoconeHomologyColimitCocone F)

/-- In an abelian category with exact colimits of shape `J`, the homology functor on
homological complexes preserves colimits of shape `J`. -/
noncomputable instance preservesColimitsOfShape_homologyFunctor {ι' : Type*}
    (c : ComplexShape ι') (i : ι') :
    PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor C c i) :=
  preservesColimitsOfShape_of_natIso (HomologicalComplex.homologyFunctorIso C c i).symm

end ExactColimits

end AB4Aux

section AB4

variable {C : Type*} [Category* C] [Abelian C] {ι : Type w} [HasCoproducts.{w} C]
  [HasExactColimitsOfShape (Discrete ι) C]

/-- In an abelian category with exact coproducts, homology in a fixed degree turns a coproduct of
chain complexes into a coproduct of homology objects. -/
noncomputable def isColimitCofanHomology {K : ι → ChainComplex C ℕ} (c : Cofan K) (hc : IsColimit c)
    (n : ℕ) :
    IsColimit (Cofan.mk (c.pt.homology n)
      (fun i => HomologicalComplex.homologyMap (c.inj i) n)) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n) K
    c.inj (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _)))

end AB4

/-! ### The filtration -/

section Filtration

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- A simplex of the form `s^* τ`, where `s : ⦋m⦌ ⟶ ⦋e⦌` is an epimorphism and `τ` is a
nondegenerate `e`-simplex, lies in the `n`-skeleton of `Y` if and only if `e < n`. -/
lemma ez_map_mem_skeleton_iff {m e : ℕ} (s : ⦋m⦌ ⟶ ⦋e⦌) [Epi s] (τ : Y.nonDegenerate e)
    (n : ℕ) : Y.map s.op τ.1 ∈ (Y.skeleton n).obj (op ⦋m⦌) ↔ e < n := by
  rw [← Y.mem_skeleton_obj_iff_of_nonDegenerate τ n]
  refine ⟨fun h => ?_, fun h => (Y.skeleton n).map s.op h⟩
  obtain ⟨⟨hs⟩⟩ := isSplitEpi_of_epi s
  simpa [← Functor.map_comp_apply, ← op_comp, hs.id] using (Y.skeleton n).map hs.section_.op h

/-- A simplex `y` of `Y` lies in the `n`-skeleton if and only if it is of the form `s^* τ` for a
simplex `τ` of dimension `e < n` and a morphism `s : ⦋m⦌ ⟶ ⦋e⦌`, i.e. (taking `s` to be an
epimorphism) if and only if it is a degeneracy of a simplex of dimension `< n`. -/
lemma mem_skeleton_obj_iff_exists {m n : ℕ} (y : Y _⦋m⦌) :
    y ∈ (Y.skeleton n).obj (op ⦋m⦌) ↔
      ∃ (e : ℕ) (_ : e < n) (s : ⦋m⦌ ⟶ ⦋e⦌) (τ : Y _⦋e⦌), Y.map s.op τ = y := by
  constructor
  · intro h
    obtain ⟨e, s, hs, τ, rfl⟩ := Y.exists_nonDegenerate y
    exact ⟨e, (ez_map_mem_skeleton_iff s τ n).1 h, s, τ.1, rfl⟩
  · rintro ⟨e, he, s, τ, rfl⟩
    exact (Y.skeleton n).map s.op (Y.mem_skeleton τ he)

/-- The skeletal filtration of `X` pulled back along `f : X ⟶ Y`: `fil f d` consists of the
simplices of `X` which `f` sends to the `d`-skeleton of `Y`, i.e. to degeneracies of simplices of
dimension `< d`.  (For `f = Sing p` and `p` a fibration, `fil f (p + 1)` is the `p`-th stage of the
Serre filtration.) -/
def fil (d : ℕ) : X.Subcomplex := (Y.skeleton d).preimage f

/-- The filtration `fil f d` is increasing in `d`. -/
lemma fil_mono : Monotone (fil f) :=
  fun _ _ h => SSet.Subcomplex.preimage_monotone f (Y.skeleton.monotone h)

/-- Membership in `fil f d` unfolds to membership of the image under `f` in the `d`-skeleton
of `Y`. -/
lemma mem_fil_iff {d m : ℕ} (x : X _⦋m⦌) :
    x ∈ (fil f d).obj (op ⦋m⦌) ↔ f.app (op ⦋m⦌) x ∈ (Y.skeleton d).obj (op ⦋m⦌) := Iff.rfl

/-- A simplex `x` of `X` lies in `fil f d` iff `f x` is a degeneracy of a simplex of `Y` of
dimension `< d`.  For `d = p + 1`: the simplices mapping to degeneracies of `≤ p`-simplices. -/
lemma mem_fil_iff_exists {d m : ℕ} (x : X _⦋m⦌) :
    x ∈ (fil f d).obj (op ⦋m⦌) ↔
      ∃ (e : ℕ) (_ : e < d) (s : ⦋m⦌ ⟶ ⦋e⦌) (τ : Y _⦋e⦌), Y.map s.op τ = f.app (op ⦋m⦌) x :=
  mem_skeleton_obj_iff_exists _

/-- `fil f 0` is empty: the `0`-skeleton of `Y` is empty. -/
@[simp]
lemma fil_zero : fil f 0 = ⊥ := by
  ext n x
  simp [fil]

/-- Every simplex of dimension `< d` of `X` lies in `fil f d`. -/
lemma mem_fil_of_lt {d m : ℕ} (h : m < d) (x : X _⦋m⦌) : x ∈ (fil f d).obj (op ⦋m⦌) :=
  Y.mem_skeleton (f.app _ x) h

/-- The filtration is compatible with precomposition: the filtration of `W` pulled back along
`g ≫ f` is the preimage under `g` of the filtration of `X` pulled back along `f`. -/
lemma fil_comp {W : SSet.{u}} (g : W ⟶ X) (d : ℕ) :
    fil (g ≫ f) d = (fil f d).preimage g := rfl

/-- The pair `(fil f d ⊆ fil f (d + 1))`, whose relative homology is the `E¹`-term of the
Serre spectral sequence. -/
def filPair (d : ℕ) : SSetPair.{u} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (fil_mono f (Nat.le_succ d)))

/-- The empty subcomplex `fil f 0` has dimension `< 0`. -/
instance hasDimensionLT_fil_zero : (fil f 0 : SSet.{u}).HasDimensionLT 0 := by
  rw [fil_zero]
  infer_instance

section FilZero

variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
  (R : C)

/-- The projection from the homology of `fil f 1` to the relative homology of
`(fil f 0 ⊆ fil f 1)` is an isomorphism, since `fil f 0` is empty. -/
instance isIso_homologyπ_filPair_zero (n : ℕ) : IsIso ((filPair f 0).homologyπ R n) := by
  have : IsIso ((filPair f 0).chainComplexπ R) := by
    have : (filPair f 0).left.HasDimensionLT 0 := hasDimensionLT_fil_zero f
    infer_instance
  infer_instance

end FilZero

/-! The combinatorial heart (Eilenberg–Zilber): the simplices of `X` lying in
`fil f (d + 1)` but not in `fil f d` are in bijection with triples `(σ, x, s)`, where `σ` is a
nondegenerate `d`-simplex of `Y`, `s : ⦋m⦌ ⟶ ⦋d⦌` is an epimorphism and `f x = s^* σ`. -/

variable {d : ℕ}

/-- The data `(x, s)` with `s : ⦋m⦌ ⟶ ⦋d⦌` epi and `f x = s^* σ`. -/
def EZData (σ : Y.nonDegenerate d) (m : ℕ) : Type u :=
  {q : X _⦋m⦌ × (⦋m⦌ ⟶ ⦋d⦌) // Epi q.2 ∧ f.app (op ⦋m⦌) q.1 = Y.map q.2.op σ.1}

/-- If `f x = s^* σ` with `σ` a nondegenerate `d`-simplex and `s` an epimorphism, then `x` lies in
`fil f (d + 1)` but not in `fil f d`. -/
lemma ez_mem (σ : Y.nonDegenerate d) (m : ℕ) (q : EZData f σ m) :
    q.1.1 ∈ (fil f (d + 1)).obj (op ⦋m⦌) ∧ q.1.1 ∉ (fil f d).obj (op ⦋m⦌) := by
  obtain ⟨⟨x, s⟩, hs, hxs⟩ := q
  show f.app _ x ∈ (Y.skeleton (d + 1)).obj _ ∧ f.app _ x ∉ (Y.skeleton d).obj _
  rw [hxs, ez_map_mem_skeleton_iff s σ, ez_map_mem_skeleton_iff s σ]
  simp

/-- Uniqueness in the Eilenberg–Zilber decomposition: the triple `(σ, x, s)` is determined by
`x`. -/
lemma ez_injective (m : ℕ) (p p' : Σ σ : Y.nonDegenerate d, EZData f σ m)
    (h : p.2.1.1 = p'.2.1.1) : p = p' := by
  obtain ⟨σ, ⟨⟨x, s⟩, hs, hxs⟩⟩ := p
  obtain ⟨σ', ⟨⟨x', s'⟩, hs', hxs'⟩⟩ := p'
  dsimp only at h
  subst h
  obtain rfl : σ = σ' := Y.unique_nonDegenerate_simplex _ s σ hxs s' σ' hxs'
  obtain rfl : s = s' := Y.unique_nonDegenerate_map _ s σ hxs s' σ hxs'
  rfl

/-- Existence in the Eilenberg–Zilber decomposition: every simplex `x` of `fil f (d + 1)` not in
`fil f d` comes from a triple `(σ, x, s)`. -/
lemma ez_surjective (m : ℕ) (x : X _⦋m⦌) (hx₁ : x ∈ (fil f (d + 1)).obj (op ⦋m⦌))
    (hx₂ : x ∉ (fil f d).obj (op ⦋m⦌)) :
    ∃ p : Σ σ : Y.nonDegenerate d, EZData f σ m, p.2.1.1 = x := by
  obtain ⟨e, s, hs, τ, hτ⟩ := Y.exists_nonDegenerate (f.app (op ⦋m⦌) x)
  have h₁ : f.app _ x ∈ (Y.skeleton (d + 1)).obj _ := hx₁
  have h₂ : f.app _ x ∉ (Y.skeleton d).obj _ := hx₂
  rw [hτ, ez_map_mem_skeleton_iff s τ] at h₁ h₂
  obtain rfl : e = d := by omega
  exact ⟨⟨τ, ⟨⟨x, s⟩, hs, hτ⟩⟩, rfl⟩

end Filtration

/-! ### The cells and the comparison of pairs -/

section Cells

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ}

/-- The characteristic map `Δ[d] ⟶ Y` of a simplex. -/
noncomputable def cellMap (σ : Y.nonDegenerate d) : (Δ[d] : SSet.{u}) ⟶ Y :=
  SSet.yonedaEquiv.symm σ.1

/-- The pullback of `f` along the characteristic map of a nondegenerate `d`-simplex. -/
noncomputable def fibre (σ : Y.nonDegenerate d) : SSet.{u} := pullback f (cellMap σ)

/-- The preimage of the boundary `∂Δ[d]` in the pullback. -/
noncomputable def fibreBoundary (σ : Y.nonDegenerate d) : (fibre f σ).Subcomplex :=
  (SSet.boundary d : (Δ[d] : SSet.{u}).Subcomplex).preimage (pullback.snd f (cellMap σ))

/-- The pair `(∂Yσ ⊆ Yσ)`. -/
noncomputable def cellPair (σ : Y.nonDegenerate d) : SSetPair.{u} := (fibreBoundary f σ).pair

/-- The image of the pullback `fibre f σ` in `X` lies in `fil f (d + 1)`: it is mapped by `f` into
the image of the characteristic map of `σ`, which lies in the `(d + 1)`-st skeleton of `Y`. -/
lemma range_fibre_fst_le (σ : Y.nonDegenerate d) :
    SSet.Subcomplex.range (pullback.fst f (cellMap σ)) ≤ fil f (d + 1) := by
  rw [fil, ← SSet.Subcomplex.image_le_iff, ← SSet.Subcomplex.range_comp, pullback.condition,
    SSet.Subcomplex.range_comp]
  refine (SSet.Subcomplex.image_le_range _ _).trans ?_
  rw [cellMap, SSet.Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
  exact Y.ofSimplex_le_skeleton _ (Nat.lt_succ_self d)

/-- The image of the boundary `fibreBoundary f σ` of the pullback in `X` lies in `fil f d`: it is
mapped by `f` into the image of `∂Δ[d]` under the characteristic map of `σ`, which lies in the
`d`-th skeleton of `Y`. -/
lemma range_fibreBoundary_fst_le (σ : Y.nonDegenerate d) :
    SSet.Subcomplex.range ((fibreBoundary f σ).ι ≫ pullback.fst f (cellMap σ)) ≤ fil f d := by
  have h : (SSet.boundary d : (Δ[d] : SSet.{u}).Subcomplex) ≤
      (Y.skeleton d).preimage (cellMap σ) := by
    rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]
    rintro n ⟨y, hy₁⟩ hy₂
    have : n < d := SSet.dim_lt_of_nonDegenerate
      (X := (SSet.boundary d : (Δ[d] : SSet.{u}).Subcomplex))
      ⟨⟨y, hy₂⟩, (SSet.Subcomplex.mem_nonDegenerate_iff _ _).2 hy₁⟩ d
    simp [Y.skeleton_obj_eq_top this]
  have key : ∀ {P : SSet.{u}} (g₁ : P ⟶ X) (g₂ : P ⟶ (Δ[d] : SSet.{u}))
      (_ : g₁ ≫ f = g₂ ≫ cellMap σ) (A : P.Subcomplex)
      (_ : A ≤ (SSet.boundary d : (Δ[d] : SSet.{u}).Subcomplex).preimage g₂),
      SSet.Subcomplex.range (A.ι ≫ g₁) ≤ fil f d := by
    intro P g₁ g₂ w A hA
    rw [fil, ← SSet.Subcomplex.image_le_iff, ← SSet.Subcomplex.range_comp, Category.assoc, w,
      ← Category.assoc, SSet.Subcomplex.range_comp, SSet.Subcomplex.image_le_iff]
    refine le_trans ?_ h
    rw [← SSet.Subcomplex.image_eq_range, SSet.Subcomplex.image_le_iff]
    exact hA
  exact key _ _ pullback.condition (fibreBoundary f σ) le_rfl

/-- The morphism of pairs `(∂Yσ ⊆ Yσ) ⟶ (fil f d ⊆ fil f (d + 1))`. -/
noncomputable def cellToFil (σ : Y.nonDegenerate d) : cellPair f σ ⟶ filPair f d :=
  SSetPair.homMk
    (SSet.Subcomplex.lift ((fibreBoundary f σ).ι ≫ pullback.fst f (cellMap σ))
      (range_fibreBoundary_fst_le f σ))
    (SSet.Subcomplex.lift (pullback.fst f (cellMap σ)) (range_fibre_fst_le f σ))
    (by rfl)

/-- The first projection `fibre f σ ⟶ X`, evaluated on an `m`-simplex. -/
noncomputable abbrev fibreFst (σ : Y.nonDegenerate d) {m : ℕ}
    (z : (fibre f σ) _⦋m⦌) : X _⦋m⦌ :=
  (pullback.fst f (cellMap σ)).app (op ⦋m⦌) z

/-- The second projection `fibre f σ ⟶ Δ[d]`, evaluated on an `m`-simplex. -/
noncomputable abbrev fibreSnd (σ : Y.nonDegenerate d) {m : ℕ}
    (z : (fibre f σ) _⦋m⦌) : (Δ[d] : SSet.{u}) _⦋m⦌ :=
  (pullback.snd f (cellMap σ)).app (op ⦋m⦌) z

/-- An `m`-simplex of the pullback `fibre f σ` is determined by its two projections. -/
lemma fibre_simplex_ext {σ : Y.nonDegenerate d} {m : ℕ} {z z' : (fibre f σ) _⦋m⦌}
    (h₁ : fibreFst f σ z = fibreFst f σ z') (h₂ : fibreSnd f σ z = fibreSnd f σ z') : z = z' :=
  Types.ext_of_isPullback
    ((IsPullback.of_hasPullback f (cellMap σ)).map ((evaluation _ _).obj (op ⦋m⦌))) h₁ h₂

/-- Every compatible pair of `m`-simplices is the pair of projections of an `m`-simplex of the
pullback `fibre f σ`. -/
lemma fibre_simplex_exists {σ : Y.nonDegenerate d} {m : ℕ} (x : X _⦋m⦌)
    (s : (Δ[d] : SSet.{u}) _⦋m⦌) (h : f.app (op ⦋m⦌) x = (cellMap σ).app (op ⦋m⦌) s) :
    ∃ z : (fibre f σ) _⦋m⦌, fibreFst f σ z = x ∧ fibreSnd f σ z = s :=
  Types.exists_of_isPullback
    ((IsPullback.of_hasPullback f (cellMap σ)).map ((evaluation _ _).obj (op ⦋m⦌))) x s h

/-- The two projections of an `m`-simplex of the pullback `fibre f σ` are compatible. -/
lemma fibre_simplex_condition {σ : Y.nonDegenerate d} {m : ℕ} (z : (fibre f σ) _⦋m⦌) :
    f.app (op ⦋m⦌) (fibreFst f σ z) = (cellMap σ).app (op ⦋m⦌) (fibreSnd f σ z) :=
  ConcreteCategory.congr_hom
    ((IsPullback.of_hasPullback f (cellMap σ)).map ((evaluation _ _).obj (op ⦋m⦌))).w z

/-- An `m`-simplex of `fibre f σ` lies in the boundary `fibreBoundary f σ` if and only if the
corresponding map `⦋m⦌ ⟶ ⦋d⦌` is not an epimorphism. -/
lemma cellPair_mem_range_iff {σ : Y.nonDegenerate d} {m : ℕ} (z : (fibre f σ) _⦋m⦌) :
    z ∈ Set.range ((cellPair f σ).hom.app (op ⦋m⦌)) ↔
      ¬ Epi (SSet.stdSimplex.objEquiv (fibreSnd f σ z)) := by
  rw [SimplexCategory.epi_iff_surjective]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact hy
  · intro hz
    exact ⟨⟨z, hz⟩, rfl⟩

/-- The value of the characteristic map of `σ` on a simplex of `Δ[d]`. -/
lemma cellMap_app (σ : Y.nonDegenerate d) {m : ℕ} (s : (Δ[d] : SSet.{u}) _⦋m⦌) :
    (cellMap σ).app (op ⦋m⦌) s = Y.map (SSet.stdSimplex.objEquiv s).op σ.1 := rfl

/-- A relative `m`-simplex of the cell pair `(∂Yσ ⊆ Yσ)` gives a pair `(x, s)` with `s : ⦋m⦌ ⟶ ⦋d⦌`
epi and `f x = s^* σ`. -/
private noncomputable def relIndexToEZ (σ : Y.nonDegenerate d) (m : ℕ)
    (b : RelIndex (cellPair f σ) m) : EZData f σ m :=
  ⟨(fibreFst f σ b.1, SSet.stdSimplex.objEquiv (fibreSnd f σ b.1)),
    not_not.1 (fun h => b.2 ((cellPair_mem_range_iff f b.1).2 h)),
    (fibre_simplex_condition f b.1).trans (cellMap_app σ _)⟩

/-- The relative `m`-simplices of the cell pair `(∂Yσ ⊆ Yσ)` are in bijection with the pairs
`(x, s)` with `s : ⦋m⦌ ⟶ ⦋d⦌` epi and `f x = s^* σ`. -/
private lemma relIndexToEZ_bijective (σ : Y.nonDegenerate d) (m : ℕ) :
    Function.Bijective (relIndexToEZ f σ m) := by
  constructor
  · intro b b' h
    have h1 := congr_arg (fun q : EZData f σ m => q.1.1) h
    have h2 := congr_arg (fun q : EZData f σ m => q.1.2) h
    exact Subtype.ext (fibre_simplex_ext f h1 (SSet.stdSimplex.objEquiv.injective h2))
  · rintro ⟨⟨x, s⟩, hs, hxs⟩
    obtain ⟨z, hz₁, hz₂⟩ := fibre_simplex_exists f (σ := σ) x (SSet.stdSimplex.objEquiv.symm s)
      (by rw [cellMap_app, hxs]; simp)
    have hz : z ∉ Set.range ((cellPair f σ).hom.app (op ⦋m⦌)) := fun h =>
      (cellPair_mem_range_iff f z).1 h (by rw [hz₂]; simpa using hs)
    refine ⟨⟨z, hz⟩, Subtype.ext (Prod.ext hz₁ ?_)⟩
    simp [relIndexToEZ, hz₂]

/-- An `m`-simplex of `fil f (d + 1)` lies in the image of `fil f d` if and only if the underlying
simplex of `X` lies in `fil f d`. -/
private lemma filPair_mem_range_iff (m : ℕ) (b : (filPair f d).right _⦋m⦌) :
    b ∈ Set.range ((filPair f d).hom.app (op ⦋m⦌)) ↔ b.1 ∈ (fil f d).obj (op ⦋m⦌) := by
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact hy
  · intro hb
    exact ⟨⟨b.1, hb⟩, rfl⟩

/-- A relative simplex of the cell pair `(∂Yσ ⊆ Yσ)` is sent by `cellToFil` to a relative simplex
of `(fil f d ⊆ fil f (d + 1))`, i.e. to a simplex outside of `fil f d`. -/
lemma cellToFil_hmap (σ : Y.nonDegenerate d) (m : ℕ) (b : RelIndex (cellPair f σ) m) :
    (cellToFil f σ).right.app (op ⦋m⦌) b.1 ∉ Set.range ((filPair f d).hom.app (op ⦋m⦌)) := by
  rw [filPair_mem_range_iff]
  exact (ez_mem f σ m (relIndexToEZ f σ m b)).2

/-- The data `(σ, x, s)` of the Eilenberg–Zilber decomposition gives a relative `m`-simplex of
`(fil f d ⊆ fil f (d + 1))`, namely `x`. -/
private def filRelIndexOfEZ (m : ℕ) (p : Σ σ : Y.nonDegenerate d, EZData f σ m) :
    RelIndex (filPair f d) m :=
  ⟨⟨p.2.1.1, (ez_mem f p.1 m p.2).1⟩, fun h =>
    (ez_mem f p.1 m p.2).2 ((filPair_mem_range_iff f m _).1 h)⟩

/-- The relative `m`-simplices of `(fil f d ⊆ fil f (d + 1))` are in bijection with the triples
`(σ, x, s)` of the Eilenberg–Zilber decomposition. -/
private lemma filRelIndexOfEZ_bijective (m : ℕ) :
    Function.Bijective (filRelIndexOfEZ f (d := d) m) := by
  constructor
  · intro p p' h
    exact ez_injective f m p p' (congr_arg (fun b : RelIndex (filPair f d) m => b.1.1) h)
  · rintro ⟨⟨x, hx₁⟩, h⟩
    have hx₂ : x ∉ (fil f d).obj (op ⦋m⦌) := fun hx =>
      h ((filPair_mem_range_iff f m ⟨x, hx₁⟩).2 hx)
    obtain ⟨p, hp⟩ := ez_surjective f m x hx₁ hx₂
    exact ⟨p, Subtype.ext (Subtype.ext hp)⟩

/-- In every degree `m`, the morphisms `cellToFil f σ` induce a bijection between the disjoint
union, over the nondegenerate `d`-simplices `σ` of `Y`, of the relative index sets of the cell
pairs `(∂Yσ ⊆ Yσ)`, and the relative index set of `(fil f d ⊆ fil f (d + 1))`. -/
theorem cellToFil_bijective (d m : ℕ) : Function.Bijective
    (fun p : (Σ σ : Y.nonDegenerate d, RelIndex (cellPair f σ) m) =>
      (⟨(cellToFil f p.1).right.app (op ⦋m⦌) p.2.1, cellToFil_hmap f p.1 m p.2⟩ :
        RelIndex (filPair f d) m)) := by
  have h : (fun p : (Σ σ : Y.nonDegenerate d, RelIndex (cellPair f σ) m) =>
      (⟨(cellToFil f p.1).right.app (op ⦋m⦌) p.2.1, cellToFil_hmap f p.1 m p.2⟩ :
        RelIndex (filPair f d) m)) =
      filRelIndexOfEZ f m ∘ Sigma.map id (fun σ => relIndexToEZ f σ m) := by
    funext p
    exact Subtype.ext rfl
  rw [h]
  refine (filRelIndexOfEZ_bijective f m).comp ⟨?_, ?_⟩
  · exact Function.Injective.sigma_map (fun _ _ h => h)
      (fun σ => (relIndexToEZ_bijective f σ m).1)
  · exact Function.Surjective.sigma_map (fun a => ⟨a, rfl⟩)
      (fun σ => (relIndexToEZ_bijective f σ m).2)

end Cells

/-! ### The main isomorphisms -/

section MainChains

variable {X Y : SSet.{u}} (f : X ⟶ Y) (d : ℕ)
variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] (R : C)

/-- The relative chain complex of `(fil f d ⊆ fil f (d + 1))` is the coproduct of the relative chain
complexes of the pairs `(∂Yσ ⊆ Yσ)`, `σ` ranging over the nondegenerate `d`-simplices of `Y`. -/
noncomputable def isColimitCofanFilChainComplex :
    IsColimit (Cofan.mk ((filPair f d).chainComplex R)
      (fun σ : Y.nonDegenerate d => SSetPair.chainComplexMap (cellToFil f σ) R)) :=
  isColimitCofanChainComplex R (cellPair f) (filPair f d) (cellToFil f)
    (cellToFil_hmap f) (cellToFil_bijective f d)

end MainChains

section MainHomology

variable {X Y : SSet.{u}} (f : X ⟶ Y) (d : ℕ)
variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)

/-- The relative homology of `(fil f d ⊆ fil f (d + 1))` in degree `n` is the coproduct of the
relative homologies of the pairs `(∂Yσ ⊆ Yσ)`, `σ` ranging over the nondegenerate `d`-simplices of
`Y`, along the maps induced by the morphisms of pairs `cellToFil f σ`. -/
noncomputable def isColimitCofanFilHomology
    [HasExactColimitsOfShape (Discrete (Y.nonDegenerate d)) C] (n : ℕ) :
    IsColimit (Cofan.mk ((filPair f d).homology R n)
      (fun σ : Y.nonDegenerate d => SSetPair.homologyMap (cellToFil f σ) R n)) :=
  isColimitCofanHomology (K := fun σ : Y.nonDegenerate d => (cellPair f σ).chainComplex R)
    (Cofan.mk ((filPair f d).chainComplex R)
      (fun σ : Y.nonDegenerate d => SSetPair.chainComplexMap (cellToFil f σ) R))
    (isColimitCofanFilChainComplex f d R) n

/-- The `E¹`-term of the skeletal filtration: the relative homology of `(fil f d ⊆ fil f (d + 1))`
is the coproduct of the relative homologies `Hₙ(Yσ, ∂Yσ)` over the nondegenerate `d`-simplices `σ`
of `Y`. -/
noncomputable def filHomologyIso
    [HasExactColimitsOfShape (Discrete (Y.nonDegenerate d)) C] (n : ℕ) :
    (filPair f d).homology R n ≅
      ∐ fun σ : Y.nonDegenerate d => (cellPair f σ).homology R n :=
  ((coproductIsCoproduct _).coconePointUniqueUpToIso (isColimitCofanFilHomology f d R n)).symm

/-- The inverse of `filHomologyIso` restricts on the summand of `σ` to the map in relative homology
induced by the morphism of pairs `cellToFil f σ`. -/
@[reassoc (attr := simp)]
lemma ι_filHomologyIso_inv [HasExactColimitsOfShape (Discrete (Y.nonDegenerate d)) C] (n : ℕ)
    (σ : Y.nonDegenerate d) :
    Sigma.ι (fun σ : Y.nonDegenerate d => (cellPair f σ).homology R n) σ ≫
      (filHomologyIso f d R n).inv = SSetPair.homologyMap (cellToFil f σ) R n :=
  (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom
    (isColimitCofanFilHomology f d R n) ⟨σ⟩

/-- The map in relative homology induced by the morphism of pairs `cellToFil f σ`, followed by
`filHomologyIso`, is the inclusion of the summand of `σ`. -/
@[reassoc (attr := simp)]
lemma homologyMap_cellToFil_filHomologyIso_hom
    [HasExactColimitsOfShape (Discrete (Y.nonDegenerate d)) C] (n : ℕ) (σ : Y.nonDegenerate d) :
    SSetPair.homologyMap (cellToFil f σ) R n ≫ (filHomologyIso f d R n).hom =
      Sigma.ι (fun σ : Y.nonDegenerate d => (cellPair f σ).homology R n) σ := by
  rw [← ι_filHomologyIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end MainHomology

/-! ### The differential `d¹` -/

section D1

variable {X Y : SSet.{u}} (f : X ⟶ Y) {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C]
  (R : C)

/-- The differential `d¹` of the spectral sequence of the filtration `fil f`, before any
identification of its source and target: the composite of the connecting homomorphism
`Hₙ(fil f (e + 2), fil f (e + 1)) ⟶ Hₙ₋₁(fil f (e + 1))` with the projection
`Hₙ₋₁(fil f (e + 1)) ⟶ Hₙ₋₁(fil f (e + 1), fil f e)`. -/
noncomputable def filD1 (e n m : ℕ) (h : m + 1 = n) :
    (filPair f (e + 1)).homology R n ⟶ (filPair f e).homology R m :=
  (filPair f (e + 1)).homologyδ R n m h ≫ (filPair f e).homologyπ R m

end D1

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
