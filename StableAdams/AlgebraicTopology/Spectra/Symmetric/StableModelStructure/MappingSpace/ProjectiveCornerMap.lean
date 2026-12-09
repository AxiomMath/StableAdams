module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvariance
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.TrivialOverSimplex
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvarianceCovariant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Projective SM7 for underlying mapping complexes, and cofibrancy of mapping cylinders

* `projMapU_sm7`: SM7 for the underlying mapping complexes `MapU(A, X) = U Map(A, X)` in the
  projective level model (`ProjLevel.projLevelModel`), from `ProjLevel.pp_cof`,
  `ProjLevel.pp_trivCof`, exactly as `Inj.mapU_sm7` is proved for the
  injective model.  Hence the generic `MapInv` consequences apply projectively.
* Edge lifting (`edge_lift_triv`, `edge_lift_fib`): lifting an edge of `Map(A, Y)` with prescribed
  endpoints (resp. end) along `Map(A, p)` for a level trivial fibration (resp. level fibration) `p`
  and a projectively cofibrant `A`.
* `cylIncl_cof`: for projectively cofibrant `A`, `B` and any `f : A ⟶ B`, the bottom inclusion
  `A ⟶ Cyl f` is a projective cofibration; `cylTop_trivCof`: the top inclusion `B ⟶ Cyl f` is a
  projective trivial cofibration; `cylRetr_levelW`: the retraction `Cyl f ⟶ B` is level weak.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra MonoidalCategory

set_option linter.style.haveILetI false

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj

/-! ### Edges of simplicial sets -/

section SSetEdges

open SSet

/-- The vertex `i` of `Δ[1]`. -/
abbrev vtx (i : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

lemma const_eq_const_iff {M : SSet.{0}} (x y : M _⦋0⦌) :
    (SSet.const x : (Δ[0] : SSet.{0}) ⟶ M) = SSet.const y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this

lemma δ_comp_eq_const {M : SSet.{0}} (γ : (Δ[1] : SSet.{0}) ⟶ M) (i : Fin 2) :
    stdSimplex.δ i ≫ γ = SSet.const (γ.app _ (vtx (1 - i))) := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sub_zero]
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
  · simp only [Fin.mk_one, Fin.isValue, sub_self]
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp]

/-- Edge lifting along a trivial fibration with both endpoints prescribed. -/
lemma sset_edge_lift_triv {M N : SSet.{0}} (P : M ⟶ N) (hP : modelCategoryQuillen.I.rlp P)
    (κ : (Δ[1] : SSet.{0}) ⟶ N) (m₀ m₁ : M _⦋0⦌) (h₀ : κ.app _ (vtx 0) = P.app _ m₀)
    (h₁ : κ.app _ (vtx 1) = P.app _ m₁) :
    ∃ γ : (Δ[1] : SSet.{0}) ⟶ M, γ.app _ (vtx 0) = m₀ ∧ γ.app _ (vtx 1) = m₁ ∧ γ ≫ P = κ := by
  obtain ⟨φ, hφ₁, hφ₀⟩ := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor.boundary₁_exists_desc m₀ m₁
  have sq : CommSq φ (∂Δ[1]).ι P κ := ⟨by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, δ_comp_eq_const]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, sub_zero]
      rw [hφ₀, SSet.const_comp, h₁]
    · simp only [Fin.mk_one, Fin.isValue, sub_self]
      rw [hφ₁, SSet.const_comp, h₀]⟩
  have : HasLiftingProperty (∂Δ[1]).ι P := hP _ (by
    simpa using (modelCategoryQuillen.boundary_ι_mem_I 1))
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · have e := δ_comp_eq_const sq.lift 1
    rw [← boundary.ι_ι, Category.assoc, sq.fac_left, hφ₁] at e
    simpa using ((const_eq_const_iff _ _).1 e).symm
  · have e := δ_comp_eq_const sq.lift 0
    rw [← boundary.ι_ι, Category.assoc, sq.fac_left, hφ₀] at e
    simpa using ((const_eq_const_iff _ _).1 e).symm

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- Edge lifting along a Kan fibration with the end prescribed. -/
lemma sset_edge_lift_fib {M N : SSet.{0}} (P : M ⟶ N) (hP : modelCategoryQuillen.J.rlp P)
    (κ : (Δ[1] : SSet.{0}) ⟶ N) (m₁ : M _⦋0⦌) (h₁ : κ.app _ (vtx 1) = P.app _ m₁) :
    ∃ γ : (Δ[1] : SSet.{0}) ⟶ M, γ.app _ (vtx 1) = m₁ ∧ γ ≫ P = κ := by
  have : Fibration P := (HomotopicalAlgebra.fibration_iff P).2
    (by rw [modelCategoryQuillen.fibrations_eq]; exact hP)
  obtain ⟨T, hT₁, hTP⟩ := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.exists_path_lift₁ P (L := Δ[0]) (SSet.const m₁)
    (CartesianMonoidalCategory.snd _ _ ≫ κ) (by
      rw [← Category.assoc, ι₁_snd, SSet.const_comp, SSet.const_comp, h₁])
  let s : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  refine ⟨s ≫ T, ?_, ?_⟩
  · have e : stdSimplex.δ 0 ≫ s = ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp only [s, Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
          ι₁_snd]
        exact stdSimplex.δ_zero_eq_const
    have e2 := δ_comp_eq_const (s ≫ T) 0
    rw [← Category.assoc, e, hT₁] at e2
    simpa using ((const_eq_const_iff _ _).1 e2).symm
  · rw [Category.assoc, hTP, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.id_comp]

end SSetEdges

/-! ### Projective SM7 for `MapU` -/

/-- **SM7 for `MapU` in the projective level model** (same proof as `Inj.mapU_sm7`). -/
theorem projMapU_sm7 :
    letI := projLevelModel
    MapInv.SM7 MapU := by
  letI := projLevelModel
  intro A A' X Y i _ p _ sq
  have hi : genI.rlp.llp i := (HomotopicalAlgebra.cofibration_iff i).1 ‹_›
  have hp : levelF p := (HomotopicalAlgebra.fibration_iff p).1 ‹_›
  refine ⟨fun _ _ h hh => ?_, fun hwi _ _ h hh => ?_, fun hwp _ _ h hh => ?_⟩
  · simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hh
    obtain ⟨m, ⟨a⟩⟩ := hh
    rw [← lift_mapU_iff i _ p sq]
    have hm := plus_right_mono_weak (SSet.horn.{0} (m + 1) a).ι
    exact (pp_cof i hi _ hm.1).2 (hm.2 (horn_mono_weak m a)) _ ((rlp_genJ0_iff p).2 hp)
  · obtain ⟨m⟩ := hh
    rw [← lift_mapU_iff i _ p sq]
    have hm := plus_right_mono_weak (∂Δ[m]).ι
    have hi' : genJ0.rlp.llp i := by
      rw [← trivCof_eq]
      exact ⟨hi, (HomotopicalAlgebra.weakEquivalence_iff i).1 hwi⟩
    exact pp_trivCof i hi' _ hm.1 _ ((rlp_genJ0_iff p).2 hp)
  · obtain ⟨m⟩ := hh
    rw [← lift_mapU_iff i _ p sq]
    have hm := plus_right_mono_weak (∂Δ[m]).ι
    have hw : levelW p := (HomotopicalAlgebra.weakEquivalence_iff p).1 hwp
    exact (pp_cof i hi _ hm.1).1 _ ((rlp_genI_iff p).2 ((levelF_levelW_iff p).1 ⟨hp, hw⟩))

/-- `Map(A, p)` is a Kan fibration for projectively cofibrant `A` and a level fibration `p`. -/
theorem mapU_rlpJ (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A))
    {X Y : SymmetricSpectrum} (p : X ⟶ Y) (hp : levelF p) :
    SSet.modelCategoryQuillen.J.rlp ((MapU.obj (op A)).map p) := by
  letI := projLevelModel
  haveI : Cofibration (initial.to A) := (HomotopicalAlgebra.cofibration_iff _).2 hA
  haveI : Fibration p := (HomotopicalAlgebra.fibration_iff _).2 hp
  exact (projMapU_sm7 (initial.to A) p
    (Functor.PullbackObjObj.ofIsInitial MapU (initial.to A) p initialIsInitial)).1

/-- `Map(A, p)` is a trivial Kan fibration for projectively cofibrant `A` and a level trivial
fibration `p`. -/
theorem mapU_rlpI (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A))
    {X Y : SymmetricSpectrum} (p : X ⟶ Y) (hp : levelT p) :
    SSet.modelCategoryQuillen.I.rlp ((MapU.obj (op A)).map p) := by
  letI := projLevelModel
  haveI : Cofibration (initial.to A) := (HomotopicalAlgebra.cofibration_iff _).2 hA
  have hp' := (levelF_levelW_iff p).2 hp
  haveI : Fibration p := (HomotopicalAlgebra.fibration_iff _).2 hp'.1
  haveI : WeakEquivalence p := (HomotopicalAlgebra.weakEquivalence_iff _).2 hp'.2
  exact (projMapU_sm7 (initial.to A) p
    (Functor.PullbackObjObj.ofIsInitial MapU (initial.to A) p initialIsInitial)).2.2 ‹_›

/-! ### Pointed maps out of `S⁰` and `I₊` -/

/-- The value of a based map `S⁰ ⟶ M` on the non-basepoint vertex. -/
noncomputable abbrev unitVal {M : PointedSSet.{0}} (g : 𝟙_ PointedSSet.{0} ⟶ M) : M.right _⦋0⦌ :=
  g.right.app _ (PointedSSet.tensorUnitSimplex _)

lemma toZero_zero : toZero (op ⦋0⦌) = 𝟙 _ := by
  apply Quiver.Hom.unop_inj
  ext i
  exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

lemma unit_hom_ext {M : PointedSSet.{0}} {g g' : 𝟙_ PointedSSet.{0} ⟶ M}
    (h : unitVal g = unitVal g') : g = g' := by
  apply Under.UnderMorphism.ext
  ext n (o : Option PUnit)
  rcases o with _ | ⟨⟨⟩⟩
  · exact (PointedSSet.app_point g n).trans (PointedSSet.app_point g' n).symm
  · have e : ∀ g'' : 𝟙_ PointedSSet.{0} ⟶ M, g''.right.app n (some PUnit.unit) =
        M.right.map (toZero n) (unitVal g'') := fun g'' => by
      rw [unitVal, ← NatTrans.naturality_apply]
      rfl
    exact (e g).trans ((congrArg _ h).trans (e g').symm)

lemma unitVal_endpt_comp {M : PointedSSet.{0}} (g : Iplus ⟶ M) (i : Fin 2) :
    unitVal (endpt i ≫ g) =
      g.right.app _ ((coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]).app _ (vtx i)) := by
  change g.right.app _ (Iplus.right.map (toZero (op ⦋0⦌)) _) = _
  erw [toZero_zero, CategoryTheory.Functor.map_id]
  rfl

/-- The tensor `A ⊗ - = spTensor A` is left adjoint to `Map(A, -)`. -/
noncomputable def adjT (A : SymmetricSpectrum) : spTensor.obj A ⊣ spMap A :=
  (spTensorMapAdj A).ofNatIsoLeft (tkIso.app A)

lemma mapU_map_eq (A : SymmetricSpectrum) {X Y : SymmetricSpectrum} (p : X ⟶ Y) :
    (MapU.obj (op A)).map p = ((spMap A).map p).right := rfl

lemma plusAdj_symm_inr {K : SSet.{0}} {M : PointedSSet.{0}} (γ : K ⟶ M.right)
    (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    ((Inj.plusAdj.homEquiv K M).symm γ).right.app n ((coprod.inr : K ⟶ Δ[0] ⨿ K).app n x) =
      γ.app n x := by
  have h : (coprod.inr : K ⟶ Δ[0] ⨿ K) ≫ ((Inj.plusAdj.homEquiv K M).symm γ).right = γ :=
    (Inj.plusAdj.homEquiv K M).apply_symm_apply γ
  exact ConcreteCategory.congr_hom (congr_app h n) x

/-! ### Edge lifting for spectra -/

/-- **Edge lifting, both ends** (`A` cofibrant, `p` a level trivial fibration). -/
theorem edge_lift_triv (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A))
    {X Y : SymmetricSpectrum} (p : X ⟶ Y) (hp : levelT p)
    (a₀ a₁ : (spTensor.obj A).obj (𝟙_ PointedSSet.{0}) ⟶ X) (K : (spTensor.obj A).obj Iplus ⟶ Y)
    (h₀ : (spTensor.obj A).map (endpt 0) ≫ K = a₀ ≫ p)
    (h₁ : (spTensor.obj A).map (endpt 1) ≫ K = a₁ ≫ p) :
    ∃ H : (spTensor.obj A).obj Iplus ⟶ X, (spTensor.obj A).map (endpt 0) ≫ H = a₀ ∧
      (spTensor.obj A).map (endpt 1) ≫ H = a₁ ∧ H ≫ p = K := by
  let adj := adjT A
  let P := ((spMap A).map p).right
  let κ : (Δ[1] : SSet.{0}) ⟶ _ := coprod.inr ≫ (adj.homEquiv _ _ K).right
  have hv : ∀ (i : Fin 2) (a : (spTensor.obj A).obj (𝟙_ PointedSSet.{0}) ⟶ X),
      (spTensor.obj A).map (endpt i) ≫ K = a ≫ p →
        κ.app _ (vtx i) = P.app _ (unitVal (adj.homEquiv _ _ a)) := fun i a h => by
    have e := congrArg (fun φ => unitVal (adj.homEquiv _ _ φ)) h
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at e
    rw [unitVal_endpt_comp] at e
    exact e
  obtain ⟨γ, hγ₀, hγ₁, hγP⟩ := sset_edge_lift_triv P (mapU_rlpI A hA p hp) κ _ _
    (hv 0 a₀ h₀) (hv 1 a₁ h₁)
  let g : Iplus ⟶ (spMap A).obj X := (Inj.plusAdj.homEquiv _ _).symm γ
  refine ⟨(adj.homEquiv _ _).symm g, ?_, ?_, ?_⟩
  · apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    apply unit_hom_ext
    rw [unitVal_endpt_comp, plusAdj_symm_inr]
    exact hγ₀
  · apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    apply unit_hom_ext
    rw [unitVal_endpt_comp, plusAdj_symm_inr]
    exact hγ₁
  · apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply (Inj.plusAdj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right]
    simp only [g]
    erw [Equiv.apply_symm_apply]
    exact hγP

/-- **Edge lifting, one end** (`A` cofibrant, `p` a level fibration). -/
theorem edge_lift_fib (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A))
    {X Y : SymmetricSpectrum} (p : X ⟶ Y) (hp : levelF p)
    (a₁ : (spTensor.obj A).obj (𝟙_ PointedSSet.{0}) ⟶ X) (K : (spTensor.obj A).obj Iplus ⟶ Y)
    (h₁ : (spTensor.obj A).map (endpt 1) ≫ K = a₁ ≫ p) :
    ∃ H : (spTensor.obj A).obj Iplus ⟶ X,
      (spTensor.obj A).map (endpt 1) ≫ H = a₁ ∧ H ≫ p = K := by
  let adj := adjT A
  let P := ((spMap A).map p).right
  let κ : (Δ[1] : SSet.{0}) ⟶ _ := coprod.inr ≫ (adj.homEquiv _ _ K).right
  have hv : κ.app _ (vtx 1) = P.app _ (unitVal (adj.homEquiv _ _ a₁)) := by
    have e := congrArg (fun φ => unitVal (adj.homEquiv _ _ φ)) h₁
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at e
    rw [unitVal_endpt_comp] at e
    exact e
  obtain ⟨γ, hγ₁, hγP⟩ := sset_edge_lift_fib P (mapU_rlpJ A hA p hp) κ _ hv
  let g : Iplus ⟶ (spMap A).obj X := (Inj.plusAdj.homEquiv _ _).symm γ
  refine ⟨(adj.homEquiv _ _).symm g, ?_, ?_⟩
  · apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    apply unit_hom_ext
    rw [unitVal_endpt_comp, plusAdj_symm_inr]
    exact hγ₁
  · apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply (Inj.plusAdj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right]
    simp only [g]
    erw [Equiv.apply_symm_apply]
    exact hγP

/-! ### Mapping cylinders -/

/-- The top inclusion `B ⟶ Cyl f`. -/
noncomputable abbrev cylTop {A B : SymmetricSpectrum} (f : A ⟶ B) : B ⟶ Cyl f := pushout.inr _ _

lemma cylTop_cylRetr {A B : SymmetricSpectrum} (f : A ⟶ B) : cylTop f ≫ cylRetr f = 𝟙 B :=
  pushout.inr_desc _ _ _

/-- **The bottom inclusion of a mapping cylinder of cofibrant spectra is a cofibration.** -/
theorem cylIncl_cof {A B : SymmetricSpectrum} (f : A ⟶ B) (hA : genI.rlp.llp (initial.to A))
    (hB : genI.rlp.llp (initial.to B)) : genI.rlp.llp (cylIncl f) := by
  intro X Y p hp
  have hpT := (rlp_genI_iff p).1 hp
  refine ⟨fun {u v} sq => ?_⟩
  have := hB _ hp
  have sqw : CommSq (initial.to X) (initial.to B) p (pushout.inr _ _ ≫ v) :=
    ⟨initial.hom_ext _ _⟩
  let w := sqw.lift
  have hw : w ≫ p = pushout.inr _ _ ≫ v := sqw.fac_right
  have e := sq.w
  rw [cylIncl, Category.assoc, Category.assoc] at e
  obtain ⟨H, H₀, H₁, Hp⟩ := edge_lift_triv A hA p hpT ((tensorUnitIso A).hom ≫ u)
    ((tensorUnitIso A).hom ≫ f ≫ w) (pushout.inl _ _ ≫ v)
    (by rw [Category.assoc, e, Iso.hom_inv_id_assoc])
    (by rw [pushout.condition_assoc, Category.assoc, Category.assoc, Category.assoc, hw])
  refine ⟨⟨⟨pushout.desc H w (by rw [H₁, Category.assoc]), ?_, ?_⟩⟩⟩
  · rw [cylIncl, Category.assoc, Category.assoc, pushout.inl_desc, H₀, Iso.inv_hom_id_assoc]
  · apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, Hp]
    · rw [pushout.inr_desc_assoc, hw]

/-- **The top inclusion of a mapping cylinder with cofibrant source is a trivial cofibration.** -/
theorem cylTop_trivCof {A B : SymmetricSpectrum} (f : A ⟶ B) (hA : genI.rlp.llp (initial.to A)) :
    genJ0.rlp.llp (cylTop f) := by
  intro X Y p hp
  have hpF := (rlp_genJ0_iff p).1 hp
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨H, H₁, Hp⟩ := edge_lift_fib A hA p hpF ((tensorUnitIso A).hom ≫ f ≫ u)
    (pushout.inl _ _ ≫ v)
    (by rw [pushout.condition_assoc, Category.assoc, Category.assoc, Category.assoc, ← sq.w])
  refine ⟨⟨⟨pushout.desc H u (by rw [H₁, Category.assoc]), pushout.inr_desc _ _ _, ?_⟩⟩⟩
  apply pushout.hom_ext
  · rw [pushout.inl_desc_assoc, Hp]
  · rw [pushout.inr_desc_assoc]; exact sq.w

/-- **The cylinder retraction is a level weak equivalence** (cofibrant source). -/
theorem cylRetr_levelW {A B : SymmetricSpectrum} (f : A ⟶ B) (hA : genI.rlp.llp (initial.to A)) :
    levelW (cylRetr f) := by
  have h₁ : levelW (cylTop f) := genJ0_cof_levelW _ (cylTop_trivCof f hA)
  refine levelW.of_precomp _ _ h₁ ?_
  rw [cylTop_cylRetr]
  exact levelW.id_mem _

end StableAdams.SectionedFibrationClassification.SymStab
