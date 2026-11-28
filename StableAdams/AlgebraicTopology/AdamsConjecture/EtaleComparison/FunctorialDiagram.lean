module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.Naturality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.BousfieldKan
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLeg
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.ContractibleSource
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.FiniteType
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The extra-leg comparison as a strict functorial diagram on the LFT domain

Strict identity and composition laws for the maps of the comparison objects:
`setMap_id`, `setMap_comp`, `singTargetMap_id`, `singTargetMap_comp`, `Hmap_id`, `Hmap_comp`,
`realMap_id`, `realMap_comp`, `liftMap_id`, `liftMap_comp`.

With these, the comparison objects are functors `LFTSimp ⥤ SSet.{1}`: `setF` (`SÉt_C`), `etF`
(`ét_C`), `tgtF` (`H`), `liftF` (`L`), `singularAnalyticRealization` (`R`). The legs are natural transformations: `alphaN`,
`betaN`, `tgtN` (the composite target leg, including `constComp`) and `realN`. After `Map(K, -)` they
give the strict zigzag `Map(K, SÉt) ⟶ Map(K, H) ⟵ Map(K, L) ⟶ Map(K, R)` (`betaTildeN`, `tgtTildeN`,
`realTildeN`), and `betaEN e` is `β` evaluated at a specified vertex `e` of `K`.

Every Γ-structure map of the paper (the May maps `pieceL`, rigid insertions `insL`, retractions
`retrL`, `homL` of `z` and `τ̃`) is a morphism of `LFTSimp`, so naturality binds the whole diagram
at once. The weak legs hold objectwise where proved: `tgtN_isWeak` at every object, for the literal
completion; evaluation at any vertex of `ét_p(Spec ℂ)` is a weak equivalence (`evalN_isWeak`), so
the evaluated `β` is a weak equivalence iff `β` is (`betaE_isWeak_iff`). No inverse of `tgtN` is
taken.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
  MonoidalClosed

namespace StableAdams.EtaleHomotopyType

namespace RigidNerveEtaleComparison

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover EtaLift HoLim AnalyticMiddle
  Generality

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable (C : SSet.{0} ⥤ SSet.{0})

section Laws

variable {Zo Yo Xo : SimplicialObject (Over SpecC)}
  [∀ n, IsLocallyNoetherian ((Zo ⋙ Over.forget SpecC).obj (op n))]
  [∀ n, IsLocallyNoetherian ((Yo ⋙ Over.forget SpecC).obj (op n))]
  [∀ n, IsLocallyNoetherian ((Xo ⋙ Over.forget SpecC).obj (op n))]

/-- Restriction followed by a map of singular Čech types over a fixed base map depends only on the
index functor. -/
lemma setRes_congr {G₁ G₂ : PS ℂ (Xo ⋙ Over.forget SpecC) ⥤ PS ℂ (Yo ⋙ Over.forget SpecC)}
    (h : G₁ = G₂) {χ : Yo ⟶ Xo}
    (γ₁ : G₁ ⋙ singRetS ℂ Yo ⟶ singRetS ℂ Xo) (γ₂ : G₂ ⋙ singRetS ℂ Yo ⟶ singRetS ℂ Xo)
    (h₁ : ∀ a, ∃ k, γ₁.app a = singOver χ _ _ k) (h₂ : ∀ a, ∃ k, γ₂.app a = singOver χ _ _ k) :
    holimRestrict G₁ (singRetS ℂ Yo ⋙ C) ≫ (holim _).map (Functor.whiskerRight γ₁ C) =
      holimRestrict G₂ (singRetS ℂ Yo ⋙ C) ≫ (holim _).map (Functor.whiskerRight γ₂ C) := by
  subst h
  have : γ₁ = γ₂ := NatTrans.ext (funext fun a => by
    obtain ⟨k₁, e₁⟩ := h₁ a
    obtain ⟨k₂, e₂⟩ := h₂ a
    rw [e₁, e₂, Subsingleton.elim k₁ k₂])
  rw [this]

lemma fgt_id : fgt (𝟙 Xo) = 𝟙 _ := Functor.whiskerRight_id' _

lemma fgt_comp (ψ : Zo ⟶ Yo) (φ : Yo ⟶ Xo) : fgt (ψ ≫ φ) = fgt ψ ≫ fgt φ :=
  Functor.whiskerRight_comp _ _ _

lemma pullS_fgt_id : pullS (Ω := ℂ) (fgt (𝟙 Xo)) = 𝟭 _ := by
  rw [fgt_id]; exact pullS_id

lemma pullS_fgt_comp (ψ : Zo ⟶ Yo) (φ : Yo ⟶ Xo) :
    pullS (Ω := ℂ) (fgt φ) ⋙ pullS (fgt ψ) = pullS (fgt (ψ ≫ φ)) := by
  rw [fgt_comp]; exact pullS_comp _ _

/-- **Strict unit law for the singular Čech middle objects.** -/
theorem setMap_id : setMap (Ω := ℂ) (𝟙 Xo) C = 𝟙 _ := by
  have := setRes_congr C (pullS_fgt_id (Xo := Xo)) (singBetaS (𝟙 Xo)) (𝟙 _) (χ := 𝟙 Xo)
    (fun a => ⟨_, rfl⟩)
    (fun a => ⟨_, by
      have := singCech_map_eq (Ω := ℂ) (Xo := Xo) (𝟙 ((fromSkeleton _).obj a))
      rw [CategoryTheory.Functor.map_id] at this
      exact this⟩)
  rw [setMap, this, holimRestrict_id, Functor.whiskerRight_id', Category.id_comp]
  exact (holim _).map_id _

/-- **Strict composition law for the singular Čech middle objects.** -/
theorem setMap_comp (ψ : Zo ⟶ Yo) (φ : Yo ⟶ Xo) :
    setMap (Ω := ℂ) ψ C ≫ setMap (Ω := ℂ) φ C = setMap (Ω := ℂ) (ψ ≫ φ) C := by
  rw [setMap, setMap, setMap, Category.assoc, ← Category.assoc ((holim _).map _),
    ← holimRestrict_naturality, Category.assoc, ← Category.assoc (holimRestrict _ _),
    ← holimRestrict_comp, ← CategoryTheory.Functor.map_comp]
  have e : Functor.whiskerLeft (pullS (fgt φ)) (Functor.whiskerRight (singBetaS (Ω := ℂ) ψ) C) ≫
      Functor.whiskerRight (singBetaS φ) C =
      Functor.whiskerRight (Functor.whiskerLeft (pullS (fgt φ)) (singBetaS ψ) ≫ singBetaS φ) C := by
    ext a : 2
    simp
  rw [e]
  exact setRes_congr C (pullS_fgt_comp ψ φ) _ _ (χ := ψ ≫ φ)
    (fun a => ⟨_, singOver_comp_singOver _ _ _ _ _ _ _⟩) (fun a => ⟨_, rfl⟩)

/-- The diagram of constant `β`-targets on the poset model. -/
abbrev tgtD (Zo : SimplicialObject (Over SpecC)) : PS ℂ (Zo ⋙ Over.forget SpecC) ⥤ SSet.{0} :=
  (fromSkeleton _ ⋙ (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj Zo)) ⋙ C

/-- Restriction followed by a componentwise constant map of target diagrams depends only on the
index functor. -/
lemma tgtRes_congr {G₁ G₂ : PS ℂ (Xo ⋙ Over.forget SpecC) ⥤ PS ℂ (Yo ⋙ Over.forget SpecC)}
    (h : G₁ = G₂) {g : C.obj ((singBisimp ⋙ bisimplicialDiag).obj Yo) ⟶
      C.obj ((singBisimp ⋙ bisimplicialDiag).obj Xo)}
    (γ₁ : G₁ ⋙ tgtD C Yo ⟶ tgtD C Xo) (γ₂ : G₂ ⋙ tgtD C Yo ⟶ tgtD C Xo)
    (h₁ : ∀ a, γ₁.app a = g) (h₂ : ∀ a, γ₂.app a = g) :
    holimRestrict G₁ (tgtD C Yo) ≫ (holim _).map γ₁ = holimRestrict G₂ (tgtD C Yo) ≫ (holim _).map γ₂ := by
  subst h
  have : γ₁ = γ₂ := NatTrans.ext (funext fun a => (h₁ a).trans (h₂ a).symm)
  rw [this]

/-- **Strict unit law for the `β`-target maps.** -/
theorem singTargetMap_id : singTargetMap (Ω := ℂ) (𝟙 Xo) C = 𝟙 _ := by
  have := tgtRes_congr C (pullS_fgt_id (Xo := Xo)) (singTargetNat (𝟙 Xo) C) (𝟙 _)
    (g := C.map ((singBisimp ⋙ bisimplicialDiag).map (𝟙 Xo))) (fun a => rfl)
    (fun a => by simp)
  rw [singTargetMap, this, holimRestrict_id, Category.id_comp]
  exact (holim _).map_id _

/-- **Strict composition law for the `β`-target maps.** -/
theorem singTargetMap_comp (ψ : Zo ⟶ Yo) (φ : Yo ⟶ Xo) :
    singTargetMap (Ω := ℂ) ψ C ≫ singTargetMap (Ω := ℂ) φ C = singTargetMap (Ω := ℂ) (ψ ≫ φ) C := by
  rw [singTargetMap, singTargetMap, singTargetMap, Category.assoc, ← Category.assoc ((holim _).map _),
    ← holimRestrict_naturality, Category.assoc, ← Category.assoc (holimRestrict _ _),
    ← holimRestrict_comp, ← CategoryTheory.Functor.map_comp]
  exact tgtRes_congr C (pullS_fgt_comp ψ φ) _ _
    (g := C.map ((singBisimp ⋙ bisimplicialDiag).map (ψ ≫ φ)))
    (fun a => by simp [singTargetNat]) (fun a => rfl)

/-- **Strict unit law for `Hmap`.** -/
theorem Hmap_id : Hmap (𝟙 Xo) C = 𝟙 _ := by
  rw [Hmap, singTargetMap_id]
  erw [Category.id_comp]
  exact Iso.inv_hom_id _

/-- **Strict composition law for `Hmap`.** -/
theorem Hmap_comp (ψ : Zo ⟶ Yo) (φ : Yo ⟶ Xo) : Hmap ψ C ≫ Hmap φ C = Hmap (ψ ≫ φ) C := by
  rw [Hmap, Hmap, Hmap, ← singTargetMap_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The map of lifted completed diagonal singular objects. -/
abbrev liftMap (φ : Yo ⟶ Xo) : liftTarget C Yo ⟶ liftTarget C Xo :=
  SSet.uliftFunctor.map (C.map ((singBisimp ⋙ bisimplicialDiag).map φ))

theorem liftMap_id : liftMap C (𝟙 Xo) = 𝟙 _ := by
  simp only [liftMap, CategoryTheory.Functor.map_id]

theorem liftMap_comp (ψ : Zo ⟶ Yo) (φ : Yo ⟶ Xo) : liftMap C ψ ≫ liftMap C φ = liftMap C (ψ ≫ φ) := by
  simp only [liftMap, CategoryTheory.Functor.map_comp]

/-- **Strict unit law for the realization maps.** -/
theorem realMap_id : realMap (𝟙 Xo) C = 𝟙 _ := by
  rw [realMap, Functor.whiskerRight_id', StableAdams.SimplicialSpaceRealization.map_id]
  change SSet.uliftFunctor.map (C.map (TopCat.toSSet.map (𝟙 _))) = _
  simp only [CategoryTheory.Functor.map_id]

/-- **Strict composition law for the realization maps.** -/
theorem realMap_comp (ψ : Zo ⟶ Yo) (φ : Yo ⟶ Xo) : realMap ψ C ≫ realMap φ C = realMap (ψ ≫ φ) C := by
  rw [realMap, realMap, realMap, Functor.whiskerRight_comp, StableAdams.SimplicialSpaceRealization.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  rfl

end Laws

/-! ### The comparison objects as functors on the LFT domain -/

section Diagram

/-- The termwise local noetherianity of an LFT simplicial complex scheme. -/
instance lftNoeth (A : LFTSimp) (n : SimplexCategory) :
    IsLocallyNoetherian ((A.obj ⋙ Over.forget SpecC).obj (op n)) :=
  isLocallyNoetherian_of_lft A.obj (fun m => A.property (op ⦋m⦌)) (op n)

/-- `A ↦ SÉt_C(A)`, the singular Čech middle object. -/
def setF : LFTSimp ⥤ SSet.{1} where
  obj A := setC ℂ C A.obj
  map f := setMap (Ω := ℂ) f.hom C
  map_id A := setMap_id C
  map_comp f g := (setMap_comp C f.hom g.hom).symm

/-- `A ↦ ét_C(A)`. -/
def etF : LFTSimp ⥤ SSet.{1} where
  obj A := etC ℂ C (A.obj ⋙ Over.forget SpecC)
  map f := etMap C (fgt f.hom)
  map_id A := by
    change etMap (Ω := ℂ) C (fgt (𝟙 A.obj)) = _
    rw [fgt_id]; exact etMap_id C
  map_comp f g := by
    change etMap (Ω := ℂ) C (fgt (f.hom ≫ g.hom)) = _
    rw [fgt_comp]; exact (etMap_comp C _ _).symm

/-- `A ↦ H_A = holim const C(diag Sing P(A))`, the target of `β`. -/
def tgtF : LFTSimp ⥤ SSet.{1} where
  obj A := singTargetC ℂ C A.obj
  map f := Hmap f.hom C
  map_id A := Hmap_id C
  map_comp f g := (Hmap_comp C f.hom g.hom).symm

/-- `A ↦ L_A = ulift C(diag Sing P(A))`. -/
def liftF : LFTSimp ⥤ SSet.{1} where
  obj A := liftTarget C A.obj
  map f := liftMap C f.hom
  map_id A := liftMap_id C
  map_comp f g := (liftMap_comp C f.hom g.hom).symm

/-- `A ↦ R_A = ulift C(Sing |A^{an}|)`. -/
def singularAnalyticRealization : LFTSimp ⥤ SSet.{1} where
  obj A := SSet.uliftFunctor.{1, 0}.obj (C.obj (TopCat.toSSet.obj (realAn A.obj)))
  map f := realMap f.hom C
  map_id A := realMap_id C
  map_comp f g := (realMap_comp C f.hom g.hom).symm

/-- **`α` as a natural transformation** `SÉt_C ⟶ ét_C` on the LFT domain. -/
def alphaN : setF C ⟶ etF C where
  app A := alphaC ℂ C A.obj
  naturality _ _ f := setMap_alphaC f.hom C

/-- **`β` as a natural transformation** `SÉt_C ⟶ H`. -/
def betaN : setF C ⟶ tgtF C where
  app A := betaC ℂ C A.obj
  naturality _ _ f := betaC_natural f.hom C

/-- **The composite target leg as a natural transformation** `L ⟶ H` (including `constComp`). -/
def tgtN : liftF C ⟶ tgtF C where
  app A := tgtLeg A.obj C
  naturality _ _ f := (tgtLeg_natural f.hom C).symm

/-- **The realization leg as a natural transformation** `L ⟶ R`. -/
def realN : liftF C ⟶ singularAnalyticRealization C where
  app A := realLeg A.obj C
  naturality _ _ f := (realLeg_natural f.hom C).symm

local notation "Kt" C => etC ℂ C (constSpec ℂ)

/-- **The strict extra-leg zigzag on the LFT domain**, after `Map(K, -)`:
`Map(K, SÉt) ⟶ Map(K, H) ⟵ Map(K, L) ⟶ Map(K, R)` (and `α̃ : Map(K, SÉt) ⟶ Map(K, ét)`), as natural
transformations of functors `LFTSimp ⥤ SSet.{1}`. -/
abbrev betaTildeN := Functor.whiskerRight (betaN C) (ihom (Kt C))
abbrev tgtTildeN := Functor.whiskerRight (tgtN C) (ihom (Kt C))
abbrev realTildeN := Functor.whiskerRight (realN C) (ihom (Kt C))
abbrev alphaTildeN := Functor.whiskerRight (alphaN C) (ihom (Kt C))

theorem betaTildeN_app (A : LFTSimp) : (betaTildeN C).app A = betaTilde A.obj C := rfl
theorem alphaTildeN_app (A : LFTSimp) : (alphaTildeN C).app A = alphaTilde A.obj C := rfl

/-- Evaluation at a vertex `e` of `E`, as a natural transformation `Map(E, -) ⟶ 𝟭`. -/
def evalN {E : SSet.{1}} (e : 𝟙_ SSet.{1} ⟶ E) : ihom E ⟶ 𝟭 SSet.{1} where
  app F := evalAt E F e
  naturality _ _ g := evalAt_natural e g

/-- **The evaluated `β` as a natural transformation** `Map(K, SÉt) ⟶ H` at a specified vertex. -/
def betaEN (e : 𝟙_ SSet.{1} ⟶ Kt C) : setF C ⋙ ihom (Kt C) ⟶ tgtF C :=
  betaTildeN C ≫ Functor.whiskerLeft (tgtF C) (evalN e) ≫ (Functor.rightUnitor _).hom

theorem betaEN_app (e : 𝟙_ SSet.{1} ⟶ Kt C) (A : LFTSimp) : (betaEN C e).app A = betaE C A.obj e := by
  simp [betaEN, betaE, evalN]
  rfl

end Diagram

/-! ### The weak legs at their valid premises -/

section Weak

open StableAdams.ArithmeticFractureSquare.Totalization

variable (p : ℕ) [Fact p.Prime]

/-- **The target leg is objectwise a weak equivalence** for the literal completion, at every object of
the LFT domain. -/
theorem tgtN_isWeak (A : LFTSimp) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((tgtN (completionFunctor₀ p)).app A) :=
  tgtLeg_isWeak A.obj p

local notation "Kp" p => etC ℂ (completionFunctor₀ p) (constSpec ℂ)

/-- **Evaluation at any vertex of `ét_p(Spec ℂ)` is a weak equivalence**, for every target (from the
proved weak contractibility of the Kan complex `ét_p(Spec ℂ)`). -/
theorem evalN_isWeak (e : 𝟙_ SSet.{1} ⟶ Kp p) (F : SSet.{1}) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((evalN e).app F) := by
  have := SimplicialZigzag.etC_kanComplex ℂ (constSpec ℂ) (completionFunctor₀ p)
  exact (constMap_isWeakEquivalence_of_contractible (F := F) e
    (etC_specField_contractible_bk p ℂ ⟨RingHom.id ℂ⟩)).2

/-- The evaluated `β` is evaluation followed by `β`. -/
theorem betaE_eq_evalAt (Zo : SimplicialObject (Over SpecC))
    [∀ n, IsLocallyNoetherian ((Zo ⋙ Over.forget SpecC).obj (op n))] (e : 𝟙_ SSet.{1} ⟶ Kp p) :
    betaE (completionFunctor₀ p) Zo e = evalAt _ _ e ≫ betaC ℂ (completionFunctor₀ p) Zo :=
  evalAt_natural e _

/-- **At any vertex, the evaluated `β` is a weak equivalence iff `β` is.** -/
theorem betaE_isWeak_iff (Zo : SimplicialObject (Over SpecC))
    [∀ n, IsLocallyNoetherian ((Zo ⋙ Over.forget SpecC).obj (op n))] (e : 𝟙_ SSet.{1} ⟶ Kp p) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (betaE (completionFunctor₀ p) Zo e) ↔
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (betaC ℂ (completionFunctor₀ p) Zo) := by
  rw [betaE_eq_evalAt]
  exact ⟨fun h => StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right (evalN_isWeak p e _) h,
    fun h => (evalN_isWeak p e _).comp h⟩

end Weak

end RigidNerveEtaleComparison

end StableAdams.EtaleHomotopyType
