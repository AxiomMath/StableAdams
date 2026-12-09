module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.HomotopyCartesian
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.Pushout
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The retractive collapse quotient of a sectioned diagram, and its natural weak comparison

The generic model adapter of `sectioned-retractive-smash-model-comparison`, for an arbitrary functor
`F : RS m ⥤ SSet` of rigid sections (no Γ-space or grading structure), a pointed `d`, a grade `I` and a block `U`
(collapse collection `rCollapse d I U`):

* `fUnion F d I U = B ∪ ⋃_{T ∈ 𝒞} F(T) ⊆ F(U)`, `fQuot = F(U) ⊔_L F(0)`, `fQuotMap`, `fQuotSec`, `fQuotProj`
  (retractive, `fQuotSec_proj`); **`rUnion_eq_fUnion`**, **`rQuot_eq_fQuot`**: for the sections of a Γ-space with
  rigid sections these are literally `rUnion`, `rQuot`;
* `fUnion_eq_sup`: the union is the finite union of its pieces;
* `fQuotHom α`: a natural transformation `α : F ⟶ G` induces the map of quotients, over `α` on bases
  (`fQuotHom_proj`), with `quotMap_fQuotHom`, `quotSec_fQuotHom`;
* **`weq_fQuotHom`**: if `α` is a weak equivalence at every `V ⊆ U`, the induced map of quotients is a weak
  equivalence (finite intersections of pieces are pieces; mono gluing);
* `fPd`: the factorization of a collapsing structural map `L : F(U) ⟶ E` through the quotient, `fPd_proj` over the
  base map, and **`fQuotHom_fPd`**: it is natural in compatible maps of collapsing data.
-/

open CategoryTheory Limits MonoidalCategory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

open scoped Classical

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

universe u

variable {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

section Def

variable (F : RS m ⥤ SSet.{u})

abbrev fzsec : F.obj (zeroRS m) ⟶ F.obj U := F.map (incl (zeroRS_le m U))
abbrev fretr : F.obj U ⟶ F.obj (zeroRS m) := F.map (retr (zeroRS_le m U))

theorem fzsec_fretr : fzsec U F ≫ fretr U F = 𝟙 _ := by
  rw [← Functor.map_comp, RigS.incl_retr_self, CategoryTheory.Functor.map_id]

/-- **The collapse union** of a sectioned diagram. -/
def fUnion : (F.obj U).Subcomplex :=
  SSet.Subcomplex.range (fzsec U F) ⊔
    ⨆ T : {T : RS m // T ∈ rCollapse d I U}, SSet.Subcomplex.range (F.map (incl T.2.1.1))

abbrev fUnionRetr : (fUnion d I U F : SSet.{u}) ⟶ F.obj (zeroRS m) := (fUnion d I U F).ι ≫ fretr U F

/-- **The retractive collapse quotient** `F(U) ⊔_L F(0)`. -/
abbrev fQuot : SSet.{u} := pushout (fUnion d I U F).ι (fUnionRetr d I U F)

abbrev fQuotMap : F.obj U ⟶ fQuot d I U F := pushout.inl _ _
abbrev fQuotSec : F.obj (zeroRS m) ⟶ fQuot d I U F := pushout.inr _ _

def fQuotProj : fQuot d I U F ⟶ F.obj (zeroRS m) :=
  pushout.desc (fretr U F) (𝟙 _) (by rw [Category.comp_id])

theorem fQuotMap_proj : fQuotMap d I U F ≫ fQuotProj d I U F = fretr U F := pushout.inl_desc _ _ _
theorem fQuotSec_proj : fQuotSec d I U F ≫ fQuotProj d I U F = 𝟙 _ := pushout.inr_desc _ _ _

theorem le_fUnion_zsec : SSet.Subcomplex.range (fzsec U F) ≤ fUnion d I U F := le_sup_left

/-- **For Γ-spaces with rigid sections these are collapse union and quotient.** -/
theorem rUnion_eq_fUnion {G : GradedGamma.{u}} (X : RigS G) : rUnion X d I U = fUnion d I U (X.sec m I) := rfl

theorem rQuot_eq_fQuot {G : GradedGamma.{u}} (X : RigS G) : rQuot X d I U = fQuot d I U (X.sec m I) := rfl

theorem rQuotProj_eq {G : GradedGamma.{u}} (X : RigS G) : rQuotProj X d I U = fQuotProj d I U (X.sec m I) := rfl

/-- **The collapse union is the finite union of its pieces.** -/
theorem fUnion_eq_sup : fUnion d I U F = (collapseIdx d I U).sup (piece F U) := by
  refine le_antisymm (sup_le ?_ (iSup_le fun T => ?_)) (Finset.sup_le fun c hc => ?_)
  · have hmem : (zeroRS m).carrier ∈ collapseIdx d I U :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (zeroRS_le m U), (zeroRS m).base_mem, Or.inl rfl⟩
    refine le_trans (le_of_eq ?_) (Finset.le_sup hmem)
    rw [piece_of _ U _ (zeroRS m).base_mem (zeroRS_le m U)]
  · have hmem : T.1.carrier ∈ collapseIdx d I U :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 T.2.1.1, T.1.base_mem, Or.inr T.2⟩
    refine le_trans (le_of_eq ?_) (Finset.le_sup hmem)
    rw [piece_of _ U _ T.1.base_mem T.2.1.1]
  · obtain ⟨h1, h0, hP⟩ := Finset.mem_filter.1 hc
    have hcU := Finset.mem_powerset.1 h1
    rw [piece_of _ U c h0 hcU]
    rcases hP with hz | hT
    · have hc0 : c = (zeroRS m).carrier := congrArg RigidSubset.carrier hz
      subst hc0
      exact le_fUnion_zsec d I U F
    · exact le_sup_of_le_right (le_iSup (fun T : {T : RS m // T ∈ rCollapse d I U} =>
        SSet.Subcomplex.range (F.map (incl T.2.1.1))) ⟨⟨c, h0⟩, hT⟩)

theorem mem_fUnion_cases {k : SimplexCategoryᵒᵖ} {x : (F.obj U).obj k} (hx : x ∈ (fUnion d I U F).obj k) :
    (∃ b, (fzsec U F).app k b = x) ∨
      ∃ (T : RS m) (hT : T ∈ rCollapse d I U) (y : (F.obj T).obj k), (F.map (incl hT.1.1)).app k y = x := by
  change x ∈ (SSet.Subcomplex.range (fzsec U F)).obj _ ∪
    (⨆ T : {T : RS m // T ∈ rCollapse d I U}, SSet.Subcomplex.range (F.map (incl T.2.1.1))).obj _ at hx
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  rcases hx with ⟨b, rfl⟩ | ⟨⟨T, hT⟩, y, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr ⟨T, hT, y, rfl⟩

end Def

section Hom

variable {F G : RS m ⥤ SSet.{u}} (α : F ⟶ G)

theorem fUnion_le : SSet.Subcomplex.range ((fUnion d I U F).ι ≫ α.app U) ≤ fUnion d I U G := by
  intro k y hy
  obtain ⟨⟨x, hx⟩, rfl⟩ := hy
  change x ∈ (SSet.Subcomplex.range (fzsec U F)).obj _ ∪
    (⨆ T : {T : RS m // T ∈ rCollapse d I U}, SSet.Subcomplex.range (F.map (incl T.2.1.1))).obj _ at hx
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  change (α.app U).app k x ∈ (SSet.Subcomplex.range (fzsec U G)).obj _ ∪
    (⨆ T : {T : RS m // T ∈ rCollapse d I U}, SSet.Subcomplex.range (G.map (incl T.2.1.1))).obj _
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion]
  rcases hx with ⟨b, rfl⟩ | ⟨T, z, rfl⟩
  · exact Or.inl ⟨(α.app _).app k b, (congrArg (fun φ => φ.app k b) (α.naturality (incl (zeroRS_le m U)))).symm⟩
  · exact Or.inr ⟨T, (α.app _).app k z, (congrArg (fun φ => φ.app k z) (α.naturality (incl T.2.1.1))).symm⟩

def fUnionMap : (fUnion d I U F : SSet.{u}) ⟶ (fUnion d I U G : SSet.{u}) :=
  SSet.Subcomplex.lift ((fUnion d I U F).ι ≫ α.app U) (fUnion_le d I U α)

theorem fUnionMap_ι : fUnionMap d I U α ≫ (fUnion d I U G).ι = (fUnion d I U F).ι ≫ α.app U := rfl

theorem fretr_natural : fretr U F ≫ α.app (zeroRS m) = α.app U ≫ fretr U G := α.naturality _

/-- **The induced map of collapse quotients.** -/
def fQuotHom : fQuot d I U F ⟶ fQuot d I U G :=
  pushout.map _ _ _ _ (α.app U) (α.app (zeroRS m)) (fUnionMap d I U α) (fUnionMap_ι d I U α).symm
    (by rw [fUnionRetr, Category.assoc, fretr_natural, ← Category.assoc, ← fUnionMap_ι, Category.assoc])

theorem quotMap_fQuotHom : fQuotMap d I U F ≫ fQuotHom d I U α = α.app U ≫ fQuotMap d I U G :=
  pushout.inl_desc _ _ _

theorem quotSec_fQuotHom : fQuotSec d I U F ≫ fQuotHom d I U α = α.app (zeroRS m) ≫ fQuotSec d I U G :=
  pushout.inr_desc _ _ _

theorem fQuotHom_proj : fQuotHom d I U α ≫ fQuotProj d I U G = fQuotProj d I U F ≫ α.app (zeroRS m) := by
  refine pushout.hom_ext ?_ ?_
  · rw [← Category.assoc, quotMap_fQuotHom, Category.assoc, fQuotMap_proj, ← Category.assoc, fQuotMap_proj,
      fretr_natural]
  · rw [← Category.assoc, quotSec_fQuotHom, Category.assoc, fQuotSec_proj, ← Category.assoc, fQuotSec_proj,
      Category.comp_id, Category.id_comp]

theorem weakOn_fUnion (hw : ∀ V : RS m, V.carrier ⊆ U.carrier → SSetW.IsWeakEquivalence (α.app V)) :
    WeakOn (α.app U) (fUnion d I U F) (fUnion d I U G) := by
  refine (weakOn_finset_sup (collapseIdx d I U) (piece F U) (piece G U) ?_).congr
    (fUnion_eq_sup d I U F).symm (fUnion_eq_sup d I U G).symm
  intro t ht hn
  have hall : ∀ c ∈ t, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier := fun c hc => mem_collapseIdx d I U (ht hc)
  rw [inf_piece _ U hn hall, inf_piece _ U hn hall]
  have h0 := inf_mem_zero (t := t) fun c hc => (hall c hc).1
  have hU := inf_sub U hn fun c hc => (hall c hc).2
  rw [piece_of _ U _ h0 hU, piece_of _ U _ h0 hU]
  exact weakOn_range (α.app U) _ _ (α.app ⟨t.inf id, h0⟩) (hw _ hU) (α.naturality (incl hU))

/-- **A natural map weak on every section `V ⊆ U` induces a weak map of collapse quotients.** -/
theorem weq_fQuotHom (hw : ∀ V : RS m, V.carrier ⊆ U.carrier → SSetW.IsWeakEquivalence (α.app V)) :
    SSetW.IsWeakEquivalence (fQuotHom d I U α) := by
  obtain ⟨_, w⟩ := weakOn_fUnion d I U α hw
  unfold fQuotHom
  exact StableAdams.SectionedFibrationClassification.Univ.MonoGlueU.pushout_weq _ _ _ _ _ _ _ _ _ (hw U subset_rfl) (hw (zeroRS m) (zeroRS_le m U)) w

end Hom

section Pd

variable (F : RS m ⥤ SSet.{u}) {E B' : SSet.{u}} (L : F.obj U ⟶ E) (L0 : F.obj (zeroRS m) ⟶ B') (σ : B' ⟶ E)

/-- A structural map `L` **collapses** if it factors through the base on the zero section and every piece. -/
def Collapses : Prop :=
  fzsec U F ≫ L = L0 ≫ σ ∧
    ∀ T (hT : T ∈ rCollapse d I U), F.map (incl hT.1.1) ≫ L = F.map (retr (zeroRS_le m T)) ≫ L0 ≫ σ

variable {F L L0 σ}

theorem fUnion_factor (h : Collapses d I U F L L0 σ) :
    (fUnion d I U F).ι ≫ L = fUnionRetr d I U F ≫ L0 ≫ σ := by
  ext k ⟨x, hx⟩
  change x ∈ (SSet.Subcomplex.range (fzsec U F)).obj _ ∪
    (⨆ T : {T : RS m // T ∈ rCollapse d I U}, SSet.Subcomplex.range (F.map (incl T.2.1.1))).obj _ at hx
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  change L.app k x = σ.app k (L0.app k ((fretr U F).app k x))
  rcases hx with ⟨b, rfl⟩ | ⟨⟨T, hT⟩, y, rfl⟩
  · rw [show (fretr U F).app k ((fzsec U F).app k b) = b from congrArg (fun φ => φ.app k b) (fzsec_fretr U F)]
    exact congrArg (fun φ => φ.app k b) h.1
  · have e : F.map (incl hT.1.1) ≫ fretr U F = F.map (retr (zeroRS_le m T)) := by
      rw [← Functor.map_comp]
      congr 1
      apply RigidSubset.hom_ext
      change T.carrier ∩ (zeroRS m).carrier = (zeroRS m).carrier
      exact Finset.inter_eq_right.2 (zeroRS_le m T)
    rw [show (fretr U F).app k ((F.map (incl hT.1.1)).app k y) = (F.map (retr (zeroRS_le m T))).app k y from
      congrArg (fun φ => φ.app k y) e]
    exact congrArg (fun φ => φ.app k y) (h.2 T hT)

/-- **The factorization through the quotient.** -/
def fPd (h : Collapses d I U F L L0 σ) : fQuot d I U F ⟶ E :=
  pushout.desc L (L0 ≫ σ) (fUnion_factor d I U h)

theorem quotMap_fPd (h : Collapses d I U F L L0 σ) : fQuotMap d I U F ≫ fPd d I U h = L := pushout.inl_desc _ _ _

theorem quotSec_fPd (h : Collapses d I U F L L0 σ) : fQuotSec d I U F ≫ fPd d I U h = L0 ≫ σ :=
  pushout.inr_desc _ _ _

theorem fPd_proj (h : Collapses d I U F L L0 σ) (ρ : E ⟶ B') (hσ : σ ≫ ρ = 𝟙 _) (hL : L ≫ ρ = fretr U F ≫ L0) :
    fPd d I U h ≫ ρ = fQuotProj d I U F ≫ L0 := by
  refine pushout.hom_ext ?_ ?_
  · rw [← Category.assoc, quotMap_fPd, hL, ← Category.assoc, fQuotMap_proj]
  · rw [← Category.assoc, quotSec_fPd, Category.assoc, hσ, Category.comp_id, ← Category.assoc, fQuotSec_proj,
      Category.id_comp]

/-- **The factorization is natural** in compatible maps of collapsing data. -/
theorem fQuotHom_fPd {G : RS m ⥤ SSet.{u}} {E₂ B₂ : SSet.{u}} {L₂ : G.obj U ⟶ E₂} {L0₂ : G.obj (zeroRS m) ⟶ B₂}
    {σ₂ : B₂ ⟶ E₂} (h : Collapses d I U F L L0 σ) (h₂ : Collapses d I U G L₂ L0₂ σ₂) (α : F ⟶ G) (β : E ⟶ E₂)
    (γ : B' ⟶ B₂) (hL : L ≫ β = α.app U ≫ L₂) (hL0 : L0 ≫ γ = α.app (zeroRS m) ≫ L0₂) (hσ : σ ≫ β = γ ≫ σ₂) :
    fQuotHom d I U α ≫ fPd d I U h₂ = fPd d I U h ≫ β := by
  refine pushout.hom_ext ?_ ?_
  · rw [← Category.assoc, quotMap_fQuotHom, Category.assoc, quotMap_fPd, ← Category.assoc, quotMap_fPd, hL]
  · conv_lhs => rw [← Category.assoc, quotSec_fQuotHom, Category.assoc, quotSec_fPd]
    conv_rhs => rw [← Category.assoc, quotSec_fPd, Category.assoc, hσ, ← Category.assoc, hL0, Category.assoc]

end Pd

/-! ### The clause-(3) square of collapsing data and its transfer -/

section Square

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- **Collapsing structural data** for a sectioned diagram `F` at `(d, I, U)`: the structural map `L` into a target
`E` with section `σ` and projection `ρ` onto the target base `B'`, over the base map `L0`. -/
structure C3Data (F : RS m ⥤ SSet.{u}) where
  E : SSet.{u}
  B' : SSet.{u}
  L : F.obj U ⟶ E
  L0 : F.obj (zeroRS m) ⟶ B'
  σ : B' ⟶ E
  ρ : E ⟶ B'
  hcoll : Collapses d I U F L L0 σ
  hσρ : σ ≫ ρ = 𝟙 _
  hL : L ≫ ρ = fretr U F ≫ L0

variable {d I U}

/-- **The clause-(3) square** `p d^E : Q → E` over `d^B : F(0) → B'`, homotopy cartesian. -/
def C3HC {F : RS m ⥤ SSet.{u}} (D : C3Data d I U F) : Prop :=
  StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact D.ρ D.L0 (fPd d I U D.hcoll) (fQuotProj d I U F)
    (fPd_proj d I U D.hcoll D.ρ D.hσρ D.hL)

variable (d I U) in
/-- The actual collapsing data of a Γ-space with rigid sections. -/
def rigSData {G : GradedGamma.{u}} (X : RigS G) : C3Data d I U (X.sec m I) where
  E := (X.sec n (MonoidGamma.push d I)).obj (imageRS d I U)
  B' := (X.sec n (MonoidGamma.push d I)).obj (imageRS d I (zeroRS m))
  L := X.lift d I U
  L0 := X.lift d I (zeroRS m)
  σ := tgtSec X d I U
  ρ := tgtRetr X d I U
  hcoll := ⟨rzsec_lift X d I U, fun _ hT => lift_collapse hT⟩
  hσρ := tgtSec_tgtRetr X d I U
  hL := lift_tgtRetr X d I U

variable (d I U) in
/-- **clause (3) is the clause-(3) square of the actual collapsing data.** -/
theorem clause3HC_iff_C3HC {G : GradedGamma.{u}} (X : RigS G) : Clause3HC X d I U ↔ C3HC (rigSData d I U X) :=
  Iff.rfl

/-- A map of collapsing data over a natural transformation of sectioned diagrams. -/
structure C3Hom {F G : RS m ⥤ SSet.{u}} (D : C3Data d I U F) (D' : C3Data d I U G) where
  α : F ⟶ G
  β : D.E ⟶ D'.E
  γ : D.B' ⟶ D'.B'
  hL0 : D.L0 ≫ γ = α.app (zeroRS m) ≫ D'.L0
  hσ : D.σ ≫ β = γ ≫ D'.σ
  hρ : D.ρ ≫ γ = β ≫ D'.ρ

/-- **Strict transfer** of the clause-(3) square along a map of collapsing data commuting with the structural maps,
weak on every section `V ⊆ U` and on the targets. -/
theorem C3HC_iff_of_hom {F G : RS m ⥤ SSet.{u}} {D : C3Data d I U F} {D' : C3Data d I U G} (φ : C3Hom D D')
    (hL : D.L ≫ φ.β = φ.α.app U ≫ D'.L)
    (hw : ∀ V : RS m, V.carrier ⊆ U.carrier → SSetW.IsWeakEquivalence (φ.α.app V))
    (hβ : SSetW.IsWeakEquivalence φ.β) (hγ : SSetW.IsWeakEquivalence φ.γ) : C3HC D ↔ C3HC D' :=
  StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _ φ.β (φ.α.app (zeroRS m)) φ.γ
    (fQuotHom d I U φ.α) φ.hρ φ.hL0 (fQuotHom_fPd d I U D.hcoll D'.hcoll φ.α φ.β φ.γ hL φ.hL0 φ.hσ).symm
    (fQuotHom_proj d I U φ.α).symm hβ (hw _ (zeroRS_le m U)) hγ (weq_fQuotHom d I U φ.α hw)

end Square

end StableAdams.SectionedFibrationClassification.FracQ
