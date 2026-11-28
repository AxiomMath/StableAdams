module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.PointComparison.GaloisEquivariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.PointComparison.GammaMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.Action
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.ActionNerveLocallyFiniteType
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Galois equivariance of the prescribed `η` on the general locally-finite-type full domain

No `GoodFactors`. The input is descent of the entire pointed graded data from `ℤ`: an integral form
`β₀ : BCHom πZ P P₀` whose object and group components are pullback squares over `πZ` (`hpX`, `hpG`, the
componentwise base-change isomorphisms), and Galois structures `βg ρ : BCHom (galSpec ρ) P P` lying over
the identity of the integral form (`hXρ`, `hGρ`: `β₀ ∘ βg ρ = β₀`). Then:

* `gDN βg ρ J S h`: the Galois symmetry of any rigid nerve `D_J^S` in the domain (any membership
  proof), with `gDN_one`, `gDN_mul` under `GaloisLaws βg`; equivariance `GCom` of every insertion,
  retraction, May map, rigid coordinate map, summand map `pieceC` and map of `rigidNerveC`;
* `conjN`: the conjugation action `pre(specH ρ⁻¹) ≫ (ét_C gDN)_*` on `Ét_C(D_J^S)`, a strict right
  action under `GaloisLaws βg` (`conjN_one`, `conjN_mul`); `srcN`: the semilinear point action on
  the completed complex points; both are natural for `GCom` maps;
* `etaN_conj`: **`η ≫ conjN ρ = srcN ρ ≫ η` on every rigid nerve**, from `eta_conj_of_intertwine` with the
  actual `intBCIso β₀`, the locally-Noetherian conditions derived from LFT.
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.GammaSpaceHomotopyTheory Opposite MonoidalCategory MonoidalClosed

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories

namespace FullDomain

open GradedPermCat StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections EtGamma PointsToEtaleType

variable {P : GradedPermCat (Over specC)}

/-- A rigid nerve `D_J^S` as an object of the locally-finite-type domain (any membership proof). -/
abbrev rX {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) : lftC.FullSubcategory :=
  ⟨rigN P J S, h⟩

/-! ### The Galois symmetries of the rigid nerves -/

section symm

variable (βg : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P) (ρ : Gal ℂ)

/-- **The Galois symmetry of `D_J^S`**, as a (non-`ℂ`-linear) map of the domain. -/
def gDN {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) :
    toDom.obj (rX J S h) ⟶ toDom.obj (rX J S h) :=
  InducedCategory.homMk (gDhom J S (βg ρ))

lemma gDN_app {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) (s : SimplexCategoryᵒᵖ) :
    (gDN βg ρ J S h).hom.app s = (diagBC (βg ρ) J S s).left := rfl

lemma gDN_str {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) :
    (gDN βg ρ J S h).hom ≫ strOf (rX J S h) =
      strOf (rX J S h) ≫ (Functor.const SimplexCategoryᵒᵖ).map (galSpec ρ) := by
  ext s : 2
  exact Over.w (diagBC (βg ρ) J S s)

variable {βg} in
attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
theorem gDN_one (hβ : GaloisLaws βg) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) :
    gDN βg 1 J S h = 𝟙 _ :=
  InducedCategory.hom_ext (NatTrans.ext (funext fun s =>
    nerveBC_left_id (βg 1) galSpec_one hβ.1 hβ.2.1 J S s _))

variable {βg} in
attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
theorem gDN_mul (hβ : GaloisLaws βg) (ρ σ : Gal ℂ) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))
    (h : lftC (rigN P J S)) : gDN βg (ρ * σ) J S h = gDN βg ρ J S h ≫ gDN βg σ J S h :=
  InducedCategory.hom_ext (NatTrans.ext (funext fun s =>
    nerveBC_left_comp (βg ρ) (βg σ) (βg (ρ * σ)) (galSpec_mul ρ σ) (hβ.2.2.1 ρ σ) (hβ.2.2.2 ρ σ) J S s _))

/-- **Galois-equivariance of a map of rigid nerves**: it commutes with the diagonal maps over `Spec ρ`. -/
def GCom {n m : ℕ} {J : Fin n → ℕ} {J' : Fin m → ℕ} {S : Finset (Fin n)} {R : Finset (Fin m)}
    (f : rigN P J S ⟶ rigN P J' R) : Prop :=
  ∀ s, (Over.map (galSpec ρ)).map (f.app s) ≫ diagBC (βg ρ) J' R s = diagBC (βg ρ) J S s ≫ f.app s

variable {βg ρ}

lemma GCom.comp {n m l : ℕ} {J : Fin n → ℕ} {J' : Fin m → ℕ} {J'' : Fin l → ℕ} {S : Finset (Fin n)}
    {R : Finset (Fin m)} {T : Finset (Fin l)} {f : rigN P J S ⟶ rigN P J' R} {g : rigN P J' R ⟶ rigN P J'' T}
    (hf : GCom βg ρ f) (hg : GCom βg ρ g) : GCom βg ρ (f ≫ g) := fun s => by
  rw [NatTrans.comp_app, Functor.map_comp, Category.assoc, hg s, ← Category.assoc, hf s, Category.assoc]

lemma GCom.id {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) : GCom βg ρ (𝟙 (rigN P J S)) := fun s => by
  rw [NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

lemma GCom.eqToHom {n : ℕ} {J J' : Fin n → ℕ} {S S' : Finset (Fin n)} (hJ : J = J') (hS : S = S')
    (e : rigN P J S = rigN P J' S') : GCom βg ρ (CategoryTheory.eqToHom e) := by
  subst hJ hS
  exact GCom.id J S

variable (βg ρ)

lemma gCom_ins (hpt : P.BasepointFixed) {n : ℕ} (J : Fin n → ℕ) (R S : Finset (Fin n)) :
    GCom βg ρ (insSimpCoord P J hpt R S).diagHom := fun s => diagBC_ins (βg ρ) J hpt hpt R S s

lemma gCom_retr {n : ℕ} (J : Fin n → ℕ) {R S : Finset (Fin n)} (h : R ⊆ S) :
    GCom βg ρ (retrSimpCoord P J h).diagHom := fun s => diagBC_retr (βg ρ) J h s

lemma gCom_fd {m n : ℕ} (J : Fin m → ℕ) (d : PtMap m n) : GCom βg ρ (fdSimpCoord P J d).diagHom :=
  fun s => diagBC_fd (βg ρ) J d s

lemma gCom_rigCoord (hpt : P.BasepointFixed) {n : ℕ} (J : Fin n → ℕ) {S T U : Finset (Fin n)} (hUS : U ⊆ S)
    (hUT : U ⊆ T) : GCom βg ρ (rigCoord P hpt J hUS hUT).diagHom := by
  rw [rigCoord, SimplicialCoordFunctor.diagHom_comp]
  exact (gCom_retr βg ρ J hUS).comp (gCom_ins βg ρ hpt J U T)

variable (hX : ∀ i k, LocallyOfFiniteType ((P.X i).obj k).hom) (hG : ∀ i, LocallyOfFiniteType (P.G i).hom)
  (hpt : P.BasepointFixed)

lemma gCom_pieceC {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    GCom βg ρ (pieceC P lftC (lftF_hD hX hG) f a).hom := by
  change GCom βg ρ (diagMap P (vecI a) (toPtMap f) ≫ CategoryTheory.eqToHom (congrArg (diagN P) (vecI_push f a)))
  exact (gCom_fd βg ρ _ _).comp (GCom.eqToHom (vecI_push f a) rfl _)

lemma gCom_rigidNerveC {n : ℕ} (J : Fin n → ℕ) {S T : RS n} (f : S ⟶ T) :
    GCom βg ρ ((rigidNerveC lftC (lftF_hR hX hG) hpt J).map f).hom :=
  gCom_rigCoord βg ρ hpt J _ _

end symm

/-- A `GCom` map of rigid nerves commutes with the Galois symmetries in the domain. -/
lemma gDN_comm (βg : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P) (ρ : Gal ℂ) {n m : ℕ} {J : Fin n → ℕ}
    {J' : Fin m → ℕ} {S : Finset (Fin n)} {R : Finset (Fin m)} {h : lftC (rigN P J S)} {h' : lftC (rigN P J' R)}
    (f : rX J S h ⟶ rX J' R h') (hf : GCom βg ρ f.hom) :
    toDom.map f ≫ gDN βg ρ J' R h' = gDN βg ρ J S h ≫ toDom.map f :=
  InducedCategory.hom_ext (NatTrans.ext (funext fun s => congrArg Over.Hom.left (hf s)))

/-! ### The actions on `Ét_C` and on the completed complex points -/

section actions

variable (βg : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P) (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

/-- **The conjugation action** on `Ét_C(D_J^S) = Map(K, ét_C(D_J^S))`. -/
def conjN (ρ : Gal ℂ) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) :
    (ihom (Kt Ω C)).obj (StableAdams.EtaleHomotopyType.etC Ω C (EtDom.U (toDom.obj (rX J S h)))) ⟶
      (ihom (Kt Ω C)).obj (StableAdams.EtaleHomotopyType.etC Ω C (EtDom.U (toDom.obj (rX J S h)))) :=
  (pre (StableAdams.EtaleHomotopyType.specH Ω C ρ⁻¹)).app _ ≫
    (ihom (Kt Ω C)).map (StableAdams.EtaleHomotopyType.etMap C (gDN βg ρ J S h).hom)

variable {βg} in
theorem conjN_one (hβ : GaloisLaws βg) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) :
    conjN βg Ω C 1 J S h = 𝟙 _ := by
  rw [conjN, inv_one, StableAdams.EtaleHomotopyType.specH_one, gDN_one hβ, pre_id]
  change 𝟙 _ ≫ (ihom (Kt Ω C)).map (StableAdams.EtaleHomotopyType.etMap C (𝟙 _)) = 𝟙 _
  rw [StableAdams.EtaleHomotopyType.etMap_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable {βg} in
/-- **The conjugation action is a strict right action.** -/
theorem conjN_mul (hβ : GaloisLaws βg) (ρ σ : Gal ℂ) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))
    (h : lftC (rigN P J S)) : conjN βg Ω C ρ J S h ≫ conjN βg Ω C σ J S h = conjN βg Ω C (ρ * σ) J S h := by
  have hm : StableAdams.EtaleHomotopyType.etMap (Ω := Ω) C (gDN βg ρ J S h).hom ≫
      StableAdams.EtaleHomotopyType.etMap (Ω := Ω) C (gDN βg σ J S h).hom =
      StableAdams.EtaleHomotopyType.etMap (Ω := Ω) C (gDN βg (ρ * σ) J S h).hom := by
    rw [StableAdams.EtaleHomotopyType.etMap_comp, gDN_mul hβ]; rfl
  rw [conjN, conjN, conjN, Category.assoc, ← Category.assoc ((ihom _).map _),
    (pre (StableAdams.EtaleHomotopyType.specH Ω C σ⁻¹)).naturality, Category.assoc, ← CategoryTheory.Functor.map_comp,
    hm, ← Category.assoc, ← NatTrans.comp_app, ← pre_map, StableAdams.EtaleHomotopyType.specH_mul, mul_inv_rev]

/-- **Conjugation is natural for Galois-equivariant maps.** -/
theorem conjN_natural (ρ : Gal ℂ) {n m : ℕ} {J : Fin n → ℕ} {J' : Fin m → ℕ} {S : Finset (Fin n)}
    {R : Finset (Fin m)} {h : lftC (rigN P J S)} {h' : lftC (rigN P J' R)} (f : rX J S h ⟶ rX J' R h')
    (hf : GCom βg ρ f.hom) :
    (ihom (Kt Ω C)).map (etM Ω C (toDom.map f)) ≫ conjN βg Ω C ρ J' R h' =
      conjN βg Ω C ρ J S h ≫ (ihom (Kt Ω C)).map (etM Ω C (toDom.map f)) := by
  rw [conjN, conjN, ← Category.assoc, (pre (StableAdams.EtaleHomotopyType.specH Ω C ρ⁻¹)).naturality]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, etM, StableAdams.EtaleHomotopyType.etMap_comp]
  congr 3
  exact congrArg InducedCategory.Hom.hom (gDN_comm βg ρ f hf)

/-- The same, for `Ét_C` of the domain map. -/
theorem conjN_natural' (ρ : Gal ℂ) {n m : ℕ} {J : Fin n → ℕ} {J' : Fin m → ℕ} {S : Finset (Fin n)}
    {R : Finset (Fin m)} {h : lftC (rigN P J S)} {h' : lftC (rigN P J' R)} (f : rX J S h ⟶ rX J' R h')
    (hf : GCom βg ρ f.hom) :
    (toDom ⋙ etE0 Ω C).map f ≫ conjN βg Ω C ρ J' R h' = conjN βg Ω C ρ J S h ≫ (toDom ⋙ etE0 Ω C).map f :=
  conjN_natural βg Ω C ρ f hf

/-- **The semilinear point action** on the completed complex points of `D_J^S`. -/
def srcN (ρ : Gal ℂ) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) :
    (ptsE C).obj (rX J S h) ⟶ (ptsE C).obj (rX J S h) :=
  SSet.uliftFunctor.map (C.map (gPts (strOf (rX J S h)) ρ (gDN βg ρ J S h).hom (gDN_str βg ρ J S h)))

/-- **The point action is natural for Galois-equivariant maps.** -/
theorem srcN_natural (ρ : Gal ℂ) {n m : ℕ} {J : Fin n → ℕ} {J' : Fin m → ℕ} {S : Finset (Fin n)}
    {R : Finset (Fin m)} {h : lftC (rigN P J S)} {h' : lftC (rigN P J' R)} (f : rX J S h ⟶ rX J' R h')
    (hf : GCom βg ρ f.hom) :
    (ptsE C).map f ≫ srcN βg C ρ J' R h' = srcN βg C ρ J S h ≫ (ptsE C).map f := by
  simp only [ptsE, srcN, ← CategoryTheory.Functor.map_comp]
  congr 2
  exact gPts_natural _ ρ _ _ _ _ _ (strOf_natural _) (congrArg InducedCategory.Hom.hom (gDN_comm βg ρ f hf))

end actions

/-! ### Equivariance of `η` on every rigid nerve -/

section eta

variable {P₀ : GradedPermCat (Over specZ)} (β₀ : BCHom πZ P P₀)
  (hpX : ∀ i s, IsPullback (β₀.φX i s).left ((P.X i).obj s).hom ((P₀.X i).obj s).hom πZ)
  (hpG : ∀ i, IsPullback (β₀.φG i).left (P.G i).hom (P₀.G i).hom πZ)
  (βg : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P)
  (hXρ : ∀ ρ i s, (β₀.φX i s).left = ((βg ρ).φX i s).left ≫ (β₀.φX i s).left)
  (hGρ : ∀ ρ i, (β₀.φG i).left = ((βg ρ).φG i).left ≫ (β₀.φG i).left)

/-- The integral nerve `D_{ℤ,J}^S`. -/
abbrev XZN {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) : SimplicialObject Scheme.{0} :=
  rigN P₀ J S ⋙ Over.forget specZ

include β₀ hpX hpG in
/-- The base change of the integral nerve is locally Noetherian: it is isomorphic to the LFT complex nerve. -/
lemma noeth_bc {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) (s : SimplexCategoryᵒᵖ) :
    IsLocallyNoetherian ((baseChange ℂ (XZN (P₀ := P₀) J S)).obj s) := by
  have : IsLocallyNoetherian ((und (rX J S h)).obj s) := EtDom.isLocallyNoetherian (toDom.obj (rX J S h)) s
  exact isLocallyNoetherian_of_isOpenImmersion ((intBCIso β₀ hpX hpG J S).inv.app s)

lemma intBCIso_strN {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) :
    (intBCIso β₀ hpX hpG J S).hom ≫ StableAdams.EtaleHomotopyType.baseChangeStr (XZN (P₀ := P₀) J S) = strOf (rX J S h) := by
  ext s : 2
  exact prod.lift_snd _ _

include hXρ hGρ in
lemma intBCIso_gDN (ρ : Gal ℂ) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) :
    (gDN βg ρ J S h).hom ≫ (intBCIso β₀ hpX hpG J S).hom =
      (intBCIso β₀ hpX hpG J S).hom ≫ galAct (XZN (P₀ := P₀) J S) ρ :=
  intBCIso_gDhom hpX hpG J S ρ (βg ρ) (hXρ ρ) (hGρ ρ)

variable (Ω : Type) [Field Ω] {C : SSet.{0} ⥤ SSet.{0}} (pp : ProductPairing C)

include β₀ hpX hpG hXρ hGρ in
/-- **`η` intertwines the source and target Galois actions on every rigid nerve.** -/
theorem etaN_conj (ρ : Gal ℂ) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (h : lftC (rigN P J S)) :
    (etaNat (Ω := Ω) pp).app (rX J S h) ≫ conjN βg Ω C ρ J S h =
      srcN βg C ρ J S h ≫ (etaNat (Ω := Ω) pp).app (rX J S h) := by
  have : ∀ s, IsLocallyNoetherian ((und (rX J S h)).obj s) := fun s =>
    EtDom.isLocallyNoetherian (toDom.obj (rX J S h)) s
  have : ∀ s, IsLocallyNoetherian ((baseChange ℂ (XZN (P₀ := P₀) J S)).obj s) := noeth_bc β₀ hpX hpG J S h
  exact eta_conj_of_intertwine pp (strOf (rX J S h)) (XZN J S) (intBCIso β₀ hpX hpG J S)
    (intBCIso_strN β₀ hpX hpG J S h) ρ _ (intBCIso_gDN β₀ hpX hpG βg hXρ hGρ ρ J S h)

variable (C)

end eta

end FullDomain

end StableAdams.AlgebraicPermutativeCategories
