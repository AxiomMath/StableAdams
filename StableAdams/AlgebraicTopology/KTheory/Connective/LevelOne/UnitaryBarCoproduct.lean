module

public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.FrameActionToGrassmannian
public import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryInclusionSingularNerve
public import StableAdams.AlgebraicTopology.GammaSpace.May.LevelOne
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The geometric binding of `KGeom(𝟏)`

* `barInc n : B U(n) → 𝒰`, the inclusion of the one-object category of `U(n)` at the object `n`;
* `sigmaSSet X`: the levelwise disjoint union `∐ₙ Xₙ` of simplicial sets;
* **`sigmaUIso : ∐ₙ singBar U(n) ≅ B_sing 𝒰`**, induced by the `barInc n`: a singular simplex of `B_sing 𝒰` has
  constant object (its object path is a continuous map from a connected simplex to the discrete `ℕ`, and every arrow
  of `𝒰` is an endomorphism), so it lies in exactly one summand;
* **`kgeomOneIso : KGeom(𝟏) ≅ ∐ₙ singBar U(n)`** (with the rank-one identification `oneSingIso`), and
  **`kgeomOne_geometric`**: each summand `singBar U(n)` is joined to `Sing Gr_n(ℂ^∞)` by the classifying zigzag
  `singBar U(n) ← W_n → Sing G∞(n)` of weak equivalences (`classifyingComparison`);
* **`rank_kgeomOne`**: under `kgeomOneIso`, the rank grading of `KGeom(𝟏)` is the summand index.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.ContArrowCat StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### The summand inclusions -/

/-- The one-object category of `U(n)`. -/
abbrev BarU (n : ℕ) : ContArrowCat.{0} := barCat (UG (Fin n))

/-- **The inclusion `B U(n) → 𝒰` at the object `n`.** -/
def barInc (n : ℕ) : ContArrowFunctor (BarU n) UC where
  obMap _ := (n : ℕ)
  morMap p := (⟨n, (show PUnit × UG (Fin n) from p).2⟩ : UMor)
  continuous_obMap := continuous_const
  continuous_morMap := continuous_sigmaMk.comp (continuous_snd.comp continuous_kspace_val)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-! ### Disjoint unions of simplicial sets -/

/-- **The levelwise disjoint union** `∐ₙ Xₙ`. -/
def sigmaSSet (X : ℕ → SSet.{0}) : SSet.{0} where
  obj K := Σ n, (X n).obj K
  map θ := TypeCat.ofHom fun p => ⟨p.1, (X p.1).map θ p.2⟩
  map_id K := by
    ext ⟨n, x⟩
    · rfl
    · exact heq_of_eq (Functor.map_id_apply (X n) K x)
  map_comp θ θ' := by
    ext ⟨n, x⟩
    · rfl
    · exact heq_of_eq (Functor.map_comp_apply (X n) θ θ' x)

/-- The map `∐ₙ singBar U(n) → B_sing 𝒰` induced by the summand inclusions. -/
def sigmaU : sigmaSSet (fun n => singBar (UG (Fin n))) ⟶ UC.singNerve where
  app K := TypeCat.ofHom fun p => (barInc p.1).singNerveMap.app K p.2
  naturality K L θ := by
    ext ⟨n, x⟩
    exact (NatTrans.naturality_apply (barInc n).singNerveMap θ x).symm

theorem sigmaU_apply (K : SimplexCategoryᵒᵖ) (n : ℕ) (x : (singBar (UG (Fin n))).obj K) :
    sigmaU.app K ⟨n, x⟩ = (barInc n).singNerveMap.app K x := rfl

/-! ### Objects of strings in `𝒰` -/

instance : DiscreteTopology UC.Obj := inferInstanceAs (DiscreteTopology ℕ)

instance instTopLevelUC (k : ℕ) : TopologicalSpace (UC.Level k) := ContArrowCat.instTopologicalSpaceLevel UC k

theorem uLevel_obj_succ {k : ℕ} (F : UC.Level k) (j : Fin k) : (F.obj j.succ : ℕ) = F.obj j.castSucc :=
  (((F.map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq).symm.trans
    ((F.map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq

/-- Every object of a string in `𝒰` is its first object. -/
theorem uLevel_obj {k : ℕ} (F : UC.Level k) (i : Fin (k + 1)) : (F.obj i : ℕ) = F.obj 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => exact (uLevel_obj_succ F j).trans ih

theorem uLevel_arr_fst {k : ℕ} (F : UC.Level k) (j : Fin k) : ((UC.coords k F).2 j).1 = (F.obj 0 : ℕ) :=
  (((F.map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq).trans (uLevel_obj F j.castSucc)

/-- The object path of a singular simplex of `B_sing 𝒰` is constant. -/
theorem simplex_obj_const {m : ℕ} (s : C(Simp m, UC.Level m)) (t t' : Simp m) :
    ((s t).obj 0 : ℕ) = (s t').obj 0 := by
  have hc : Continuous fun t => ((s t).obj 0 : ℕ) :=
    (ContArrowCat.continuous_obj (A := UC) 0).comp s.continuous
  exact PreconnectedSpace.constant inferInstance hc

/-! ### Lifting through a summand -/

/-- The label of a sigma element, transported to a known index. -/
def liftSig {Y : ℕ → Type} (n : ℕ) (p : Σ i, Y i) (h : p.1 = n) : Y n := h ▸ p.2

theorem mk_liftSig {Y : ℕ → Type} (n : ℕ) (p : Σ i, Y i) (h : p.1 = n) : (⟨n, liftSig n p h⟩ : Σ i, Y i) = p := by
  obtain ⟨i, y⟩ := p
  subst h
  rfl

theorem continuous_liftSig {X : Type} [TopologicalSpace X] {Y : ℕ → Type} [∀ i, TopologicalSpace (Y i)]
    (f : X → Σ i, Y i) (hf : Continuous f) (n : ℕ) (h : ∀ x, (f x).1 = n) :
    Continuous fun x => liftSig n (f x) (h x) := by
  rw [(Topology.IsEmbedding.sigmaMk (σ := Y) (i := n)).continuous_iff]
  convert hf using 1
  funext x
  exact mk_liftSig n (f x) (h x)

/-- The bar simplex with continuous labels `g`. -/
def mkB {n m : ℕ} (g : Simp m → Fin m → UG (Fin n)) (hg : Continuous g) : singBar (UG (Fin n)) _⦋m⦌ :=
  (sEquiv (barCat (UG (Fin n))) m).symm ⟨fun t => (pointAction (UG (Fin n))).toLevel (PUnit.unit, g t), by
    refine (pointAction (UG (Fin n))).continuous_toLevel.comp ?_
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (Simp m) (PUnit.{1} × (Fin m → UG (Fin n))) _).1
      (continuous_const.prodMk hg)⟩

theorem labs_mkB {n m : ℕ} (g : Simp m → Fin m → UG (Fin n)) (hg : Continuous g) (t : Simp m) :
    labs (UG (Fin n)) (mkB g hg) t = g t := by
  change ((pointAction (UG (Fin n))).ofLevel (sEquiv (barCat (UG (Fin n))) m (mkB g hg) t)).2 = g t
  rw [mkB, Equiv.apply_symm_apply]
  exact congrArg Prod.snd ((pointAction (UG (Fin n))).ofLevel_toLevel (PUnit.unit, g t))

/-! ### `∐ₙ singBar U(n) ≅ B_sing 𝒰` -/

/-- The common object of a simplex of `B_sing 𝒰`. -/
def idx {m : ℕ} (σ : UC.singNerve _⦋m⦌) : ℕ := (sEquiv UC m σ (Classical.arbitrary _)).obj 0

theorem arr_fst_idx {m : ℕ} (σ : UC.singNerve _⦋m⦌) (t : Simp m) (j : Fin m) :
    ((UC.coords m (sEquiv UC m σ t)).2 j).1 = idx σ :=
  (uLevel_arr_fst _ j).trans (simplex_obj_const _ t _)

/-- The unitary labels of a simplex of `B_sing 𝒰`, in its summand. -/
def labsU {m : ℕ} (σ : UC.singNerve _⦋m⦌) (t : Simp m) (j : Fin m) : UG (Fin (idx σ)) :=
  liftSig (Y := fun i => U i) (idx σ) ((UC.coords m (sEquiv UC m σ t)).2 j) (arr_fst_idx σ t j)

theorem continuous_labsU {m : ℕ} (σ : UC.singNerve _⦋m⦌) : Continuous (labsU σ) :=
  continuous_pi fun j => continuous_liftSig (Y := fun i => U i)
    (fun t => (UC.coords m (sEquiv UC m σ t)).2 j)
    ((continuous_apply j).comp (continuous_snd.comp
      ((ContArrowCat.continuous_coords (A := UC) m).comp (sEquiv UC m σ).continuous))) _ _

theorem sigmaU_surj {m : ℕ} (σ : UC.singNerve _⦋m⦌) :
    sigmaU.app _ ⟨idx σ, mkB (labsU σ) (continuous_labsU σ)⟩ = σ := by
  apply (sEquiv UC m).injective
  refine ContinuousMap.ext fun t => UC.coords_injective m (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · exact ((uLevel_obj _ i).trans (simplex_obj_const _ t _)).symm
  · change (⟨idx σ, labs (UG (Fin (idx σ))) (mkB (labsU σ) (continuous_labsU σ)) t j⟩ : UMor) = _
    rw [labs_mkB]
    exact mk_liftSig (Y := fun i => U i) _ _ _

theorem sigmaU_inj {m : ℕ} (p q : (sigmaSSet fun n => singBar (UG (Fin n))).obj (op ⦋m⦌))
    (h : sigmaU.app _ p = sigmaU.app _ q) : p = q := by
  obtain ⟨n, b⟩ := p
  obtain ⟨n', b'⟩ := q
  have t0 : Simp m := Classical.arbitrary _
  have hn : n = n' := congrArg (fun σ : UC.singNerve _⦋m⦌ => ((sEquiv UC m σ t0).obj 0 : ℕ)) h
  subst hn
  refine Sigma.ext rfl (heq_of_eq (bar_ext fun t => funext fun j => ?_))
  have := congrArg (fun σ : UC.singNerve _⦋m⦌ => (UC.coords m (sEquiv UC m σ t)).2 j) h
  change (⟨n, labs (UG (Fin n)) b t j⟩ : UMor) = ⟨n, labs (UG (Fin n)) b' t j⟩ at this
  exact eq_of_heq (Sigma.mk.inj this).2

instance isIso_sigmaU : IsIso sigmaU := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  induction K using Opposite.rec with | op K =>
  induction K using SimplexCategory.rec with | _ m =>
  rw [isIso_iff_bijective]
  exact ⟨fun p q h => sigmaU_inj p q h, fun σ => ⟨_, sigmaU_surj σ⟩⟩

/-- **`∐ₙ singBar U(n) ≅ B_sing 𝒰`.** -/
def sigmaUIso : sigmaSSet (fun n => singBar (UG (Fin n))) ≅ UC.singNerve := asIso sigmaU

/-- **`KGeom(𝟏) ≅ ∐ₙ singBar U(n)`.** -/
def kgeomOneIso :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (KGeom.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) ≅ sigmaSSet (fun n => singBar (UG (Fin n))) :=
  GammaSpaceRigidSections.oneSingIso uContPermCat ≪≫ sigmaUIso.symm

/-- **The summand index is the rank**: a simplex of `KGeom(𝟏)` lies in the summand `singBar U(n)` of its rank `n`. -/
theorem rank_kgeomOne {m : ℕ} (x : (KGeom.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)).obj (op ⦋m⦌)) :
    (((rankHom.hom.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)).app (op ⦋m⦌)).toFun x).1 1 = (kgeomOneIso.hom.app (op ⦋m⦌) x).1 := by
  have hp : sigmaU.app _ (kgeomOneIso.hom.app _ x) = (GammaSpaceRigidSections.epsOne uContPermCat).singNerveMap.app _ x :=
    congrArg (fun f => f.app (op ⦋m⦌) ((GammaSpaceRigidSections.epsOne uContPermCat).singNerveMap.app _ x)) sigmaUIso.inv_hom_id
  refine Eq.trans ?_ (congrArg idx hp).symm
  exact StableAdams.SectionedFibrationClassification.extGrade_coe _ GammaSpaceRigidSections.oneS

/-- **The geometric binding of `KGeom(𝟏)`**: `KGeom(𝟏) ≅ ∐ₙ singBar U(n)`, and each summand is joined to
`Sing Gr_n(ℂ^∞)` by the classifying zigzag `singBar U(n) ← W_n → Sing G∞(n)` of Kan–Quillen weak equivalences. -/
theorem kgeomOne_geometric :
    Nonempty (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (KGeom.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) ≅
      sigmaSSet (fun n => singBar (UG (Fin n)))) ∧
    ∀ n, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (bundleProj (frameAction n)) ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rightLeg n) :=
  ⟨⟨kgeomOneIso⟩, classifyingComparison⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
