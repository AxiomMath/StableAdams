module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.UnitLevel
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.SimplicialLoopTower
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.NaiveStableGroups
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.SimplicialOmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `R^∞` tower of a symmetric spectrum is the inner simplicial-loop tower of `U E`

* `Lc_natural`: the level identification `Lc n Z : (R Z)_n ≅ Map_*(C, Z_{n+1})` is natural in `Z`.
* `pLoopF i`: the inner-first iterated loop functor `Ωsⁱ⁺¹ = Ωs ⋙ Ωsⁱ`; `Lam i Z n :
  (Rⁱ Z)_n ≅ Ωsⁱ Z_{n+i}` (iterated `Lc`), natural in `Z` (`Lam_natural`), and the transitions:
  `(Rⁱ r_Z)_n ≫ Lam (i+1) = Lam i ≫ Ωsⁱ (adjStruct Z (n+i))` (`Lam_trans`).
* `thetaP X : U(Ωs X) ≅ Ωₛ (U X)`: the pointed form of `theta`; `adjStruct_thetaP`:
  it carries `adjStruct E m` to the curried structure map of `forgetSeq E`.
* `Th i X : U (Ωsⁱ X) ≅ Ωₛⁱ (U X)` (inner-first on both sides), natural.
* **`towerNat`**, `towerNat_isIso`: an isomorphism `rTower E ⋙ ev_n ⋙ U ⟶ inTower (forgetSeq E) n`
  of `ℕ`-diagrams of pointed simplicial sets; `levelRInfIso`: the induced identification of
  `(R^∞ E)_n` with the colimit of `inTower (forgetSeq E) n`.
* **`piSeqBridge`**: `PiSeqBridge` holds, from `inTower_colimit_contractible`.
* **`WOmega_of_piSeq`**: for every map `f` of symmetric spectra, if every `(piSeq k).map f` is an
  isomorphism then `f ∈ W_Ω` (`WOmega_of_piSeq_of_bridge`). The converse is not claimed.
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed Opposite

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open IhomComp

noncomputable section

/- Generic lemmas must elaborate morphism binders through `CategoryStruct.toQuiver`. -/
attribute [-instance] CategoryTheory.catToReflQuiver

/-- Inverting the components of a naturality square of isomorphisms (generic). -/
lemma inv_square {C : Type*} [Category C] {A B A' B' : C} (e : A ≅ B) (e' : A' ≅ B') {u : A ⟶ A'}
    {v : B ⟶ B'} (h : u ≫ e'.hom = e.hom ≫ v) : v ≫ e'.inv = e.inv ≫ u := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- A functor carries a commutative square to a commutative square (generic). -/
lemma map_square {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B A' B' : C}
    {u : A ⟶ B} {v : B ⟶ B'} {w : A ⟶ A'} {x : A' ⟶ B'} (h : u ≫ v = w ≫ x) :
    F.map u ≫ F.map v = F.map w ≫ F.map x := by
  rw [← F.map_comp, h, F.map_comp]

/-- Pasting five naturality squares (generic). -/
lemma nat5 {C : Type*} [Category C] {A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 : C}
    {x1 : A0 ⟶ A1} {x2 : A1 ⟶ A2} {x3 : A2 ⟶ A3} {x4 : A3 ⟶ A4} {x5 : A4 ⟶ A5}
    {y1 : B0 ⟶ B1} {y2 : B1 ⟶ B2} {y3 : B2 ⟶ B3} {y4 : B3 ⟶ B4} {y5 : B4 ⟶ B5}
    {m0 : A0 ⟶ B0} {m1 : A1 ⟶ B1} {m2 : A2 ⟶ B2} {m3 : A3 ⟶ B3} {m4 : A4 ⟶ B4} {m5 : A5 ⟶ B5}
    (h1 : m0 ≫ y1 = x1 ≫ m1) (h2 : m1 ≫ y2 = x2 ≫ m2) (h3 : m2 ≫ y3 = x3 ≫ m3)
    (h4 : m3 ≫ y4 = x4 ≫ m4) (h5 : m4 ≫ y5 = x5 ≫ m5) :
    m0 ≫ y1 ≫ y2 ≫ y3 ≫ y4 ≫ y5 = (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5) ≫ m5 := by
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5]

/-- Naturality of a component of a natural transformation (generic). -/
lemma nat_app_square {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (α : F ⟶ G) {X Y : C}
    (f : X ⟶ Y) : F.map f ≫ α.app Y = α.app X ≫ G.map f := α.naturality f

/-- Transport an equation along equalities of both sides' last factors (generic). -/
lemma nat_of_eqs {C : Type*} [Category C] {X Y W W' : C} {m : X ⟶ Y} {L : Y ⟶ W'} {L' : Y ⟶ W'}
    {K : X ⟶ W} {K' : X ⟶ W} {n : W ⟶ W'} (hL : L = L') (hK : K = K') (h : m ≫ L' = K' ≫ n) :
    m ≫ L = K ≫ n := hL ▸ hK ▸ h

/-- Naturality of the level identification `Lc`. -/
theorem Lc_natural (n : ℕ) {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z') :
    (evSpectrum n).map ((ihom F1C).map f) ≫ (Lc n Z').hom =
      (Lc n Z).hom ≫ Ωs.map ((evSpectrum (n + 1)).map f) := by
  have hL := fun W => hom_trans5 _ _ _ _ _ (symm_hom' (iota n ((ihom F1C).obj W)))
    (asIso_hom' (phiB (evSpectrum 0) MapG MapG_eq_mapR F1C (Wa n) W))
    (bif_mapIso_symm_hom MapG (lamWA1 n) W) (iso_app_hom (phiG (0 + n + 1) PointedSSet.circle) W)
    (mapIso_hom' Ωs (evCast (by omega : 0 + n + 1 = n + 1) W))
  have s1 := inv_square (iota n ((ihom F1C).obj Z)) (iota n ((ihom F1C).obj Z'))
    (iota_natural n ((ihom F1C).map f))
  have s2 := phiB_natural (evSpectrum 0) MapG MapG_eq_mapR F1C (Wa n) f
  have s3 := nat_app_square (MapG.map (lamWA1 n).inv.op) f
  have s4 := nat_app_square (phiG (0 + n + 1) PointedSSet.circle).hom f
  have s5 := map_square Ωs (evCast_natural (by omega : 0 + n + 1 = n + 1) f)
  exact nat_of_eqs (hL Z') (hL Z) (nat5 s1 s2 s3 s4 s5)

/-! ### Iterated levels -/

/-- Inner-first iterated loops on `PointedSSet`, `Ωs⁰ = 𝟭`, `Ωsⁱ⁺¹ = Ωs ⋙ Ωsⁱ`. -/
def pLoopF (i : ℕ) : PointedSSet.{0} ⥤ PointedSSet.{0} :=
  Nat.rec (motive := fun _ => PointedSSet.{0} ⥤ PointedSSet.{0}) (𝟭 _) (fun _ F => Ωs ⋙ F) i

/-- `(Rⁱ Z)_n ≅ Ωsⁱ Z_{n+i}`. -/
def Lam (i : ℕ) : ∀ (Z : SymmetricSpectrum) (n : ℕ),
    (evSpectrum n).obj ((Rpow i).obj Z) ≅ (pLoopF i).obj ((evSpectrum (n + i)).obj Z) :=
  Nat.rec (motive := fun i => ∀ (Z : SymmetricSpectrum) (n : ℕ),
      (evSpectrum n).obj ((Rpow i).obj Z) ≅ (pLoopF i).obj ((evSpectrum (n + i)).obj Z))
    (fun _ _ => Iso.refl _)
    (fun i L Z n => L ((ihom F1C).obj Z) n ≪≫ (pLoopF i).mapIso (Lc (n + i) Z)) i

theorem Lam_natural (i : ℕ) : ∀ {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z') (n : ℕ),
    (evSpectrum n).map ((Rpow i).map f) ≫ (Lam i Z' n).hom =
      (Lam i Z n).hom ≫ (pLoopF i).map ((evSpectrum (n + i)).map f) := by
  induction i with
  | zero => intro Z Z' f n; exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ i ih =>
    intro Z Z' f n
    change (evSpectrum n).map ((Rpow i).map ((ihom F1C).map f)) ≫
        (Lam i ((ihom F1C).obj Z') n).hom ≫ (pLoopF i).map (Lc (n + i) Z').hom =
      ((Lam i ((ihom F1C).obj Z) n).hom ≫ (pLoopF i).map (Lc (n + i) Z).hom) ≫
        (pLoopF i).map (Ωs.map ((evSpectrum (n + i + 1)).map f))
    rw [← Category.assoc, ih, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, Lc_natural]

/-- **The transitions of the `R`-tower in level `n`.** -/
theorem Lam_trans (i : ℕ) (Z : SymmetricSpectrum) (n : ℕ) :
    (evSpectrum n).map ((Rpow i).map (rMap Z)) ≫ (Lam (i + 1) Z n).hom =
      (Lam i Z n).hom ≫ (pLoopF i).map (adjStruct Z (n + i)) := by
  change (evSpectrum n).map ((Rpow i).map (rMap Z)) ≫
      (Lam i ((ihom F1C).obj Z) n).hom ≫ (pLoopF i).map (Lc (n + i) Z).hom = _
  rw [← Category.assoc, Lam_natural, Category.assoc, ← Functor.map_comp, rMap_level]

/-! ### Pointed `theta` -/

/-- `U(Ωs X) ⟶ Ωₛ (U X)`, the pointed form of `theta`. -/
def thetaP (X : PointedSSet.{0}) :
    PointedSSet.toSimplicialPointed.obj (Ωs.obj X) ⟶
      StableAdams.GammaSpaceHomotopyTheory.PtSSet.loop (PointedSSet.toSimplicialPointed.obj X) where
  app k := ⟨fun y => (theta X).app k y, by
    apply StableAdams.GammaSpaceHomotopyTheory.PtSSet.MapFam.ext
    funext j α
    apply Pointed.Hom.ext
    funext c
    exact PointedSSet.ihom_obj_point_coe_app_apply (X := PointedSSet.circle) (Y := X) α.op _⟩
  naturality k l g := by
    apply Pointed.Hom.ext
    funext y
    exact ConcreteCategory.congr_hom ((theta X).naturality g) y

/-- The inverse of `thetaP`. -/
def thetaPInv (X : PointedSSet.{0}) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.loop (PointedSSet.toSimplicialPointed.obj X) ⟶
      PointedSSet.toSimplicialPointed.obj (Ωs.obj X) where
  app k := ⟨fun y => (thetaInv X).app k y, by
    apply PointedSSet.ihom_obj_right_ext
    intro m f x
    exact (PointedSSet.ihom_obj_point_coe_app_apply (X := PointedSSet.circle) (Y := X) f x).symm⟩
  naturality k l g := by
    apply Pointed.Hom.ext
    funext y
    exact ConcreteCategory.congr_hom ((thetaInv X).naturality g) y

lemma toSSet_thetaP (X : PointedSSet.{0}) : StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (thetaP X) = theta X := rfl

lemma toSSet_thetaPInv (X : PointedSSet.{0}) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (thetaPInv X) = thetaInv X := rfl

instance (X : PointedSSet.{0}) : IsIso (thetaP X) :=
  ⟨⟨thetaPInv X, StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.ptSSet_hom_ext (by
      rw [Functor.map_comp, CategoryTheory.Functor.map_id]; exact theta_thetaInv X),
    StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.ptSSet_hom_ext (by
      rw [Functor.map_comp, CategoryTheory.Functor.map_id]; exact thetaInv_theta X)⟩⟩

lemma thetaP_natural {X X' : PointedSSet.{0}} (g : X ⟶ X') :
    PointedSSet.toSimplicialPointed.map (Ωs.map g) ≫ thetaP X' =
      thetaP X ≫ StableAdams.GammaSpaceHomotopyTheory.PtSSet.mapObjMap (A := StableAdams.GammaSpaceHomotopyTheory.ptCircle)
        (PointedSSet.toSimplicialPointed.map g) :=
  StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.ptSSet_hom_ext (by
    rw [Functor.map_comp, Functor.map_comp, toSSet_thetaP, toSSet_thetaP]
    exact theta_natural g)

lemma adjStruct_thetaP (E : SymmetricSpectrum) (m : ℕ) :
    PointedSSet.toSimplicialPointed.map (adjStruct E m) ≫ thetaP ((evSpectrum (m + 1)).obj E) =
      StableAdams.GammaSpaceHomotopyTheory.PtSSet.curryEquiv ((forgetSeq.obj E).σ m) :=
  StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.ptSSet_hom_ext (by
    rw [Functor.map_comp, toSSet_thetaP]
    exact adjStruct_theta E m)

/-! ### From loops on `PointedSSet` to retained loops -/

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
lemma inLoopMap_comp (i : ℕ) : ∀ {K L M : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{0}} (f : K ⟶ L) (g : L ⟶ M),
    inLoopMap i (f ≫ g) = inLoopMap i f ≫ inLoopMap i g := by
  induction i with
  | zero => intro K L M f g; rfl
  | succ i ih =>
    intro K L M f g
    exact ih (StableAdams.GammaSpaceHomotopyTheory.PtSSet.mapObjMap (A := StableAdams.GammaSpaceHomotopyTheory.ptCircle) f)
      (StableAdams.GammaSpaceHomotopyTheory.PtSSet.mapObjMap (A := StableAdams.GammaSpaceHomotopyTheory.ptCircle) g)

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
lemma inLoopMap_id (i : ℕ) : ∀ (K : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{0}), inLoopMap i (𝟙 K) = 𝟙 _ := by
  induction i with
  | zero => intro K; rfl
  | succ i ih => intro K; exact ih _

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
instance inLoopMap_isIso (i : ℕ) {K L : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{0}} (f : K ⟶ L) [IsIso f] :
    IsIso (inLoopMap i f) :=
  ⟨⟨inLoopMap i (inv f), by rw [← inLoopMap_comp, IsIso.hom_inv_id, inLoopMap_id],
    by rw [← inLoopMap_comp, IsIso.inv_hom_id, inLoopMap_id]⟩⟩

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
/-- `U (Ωsⁱ X) ⟶ Ωₛⁱ (U X)`. -/
def Th (i : ℕ) : ∀ X : PointedSSet.{0},
    PointedSSet.toSimplicialPointed.obj ((pLoopF i).obj X) ⟶
      inLoop i (PointedSSet.toSimplicialPointed.obj X) :=
  Nat.rec (motive := fun i => ∀ X : PointedSSet.{0},
      PointedSSet.toSimplicialPointed.obj ((pLoopF i).obj X) ⟶
        inLoop i (PointedSSet.toSimplicialPointed.obj X))
    (fun _ => 𝟙 _) (fun i T X => T (Ωs.obj X) ≫ inLoopMap i (thetaP X)) i

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
theorem Th_natural (i : ℕ) : ∀ {X X' : PointedSSet.{0}} (g : X ⟶ X'),
    PointedSSet.toSimplicialPointed.map ((pLoopF i).map g) ≫ Th i X' =
      Th i X ≫ inLoopMap i (PointedSSet.toSimplicialPointed.map g) := by
  induction i with
  | zero => intro X X' g; exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ i ih =>
    intro X X' g
    change PointedSSet.toSimplicialPointed.map ((pLoopF i).map (Ωs.map g)) ≫
        Th i (Ωs.obj X') ≫ inLoopMap i (thetaP X') =
      (Th i (Ωs.obj X) ≫ inLoopMap i (thetaP X)) ≫
        inLoopMap i (StableAdams.GammaSpaceHomotopyTheory.PtSSet.mapObjMap (A := StableAdams.GammaSpaceHomotopyTheory.ptCircle)
          (PointedSSet.toSimplicialPointed.map g))
    rw [← Category.assoc, ih, Category.assoc, Category.assoc, ← inLoopMap_comp, ← inLoopMap_comp,
      thetaP_natural]

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
instance Th_isIso (i : ℕ) (X : PointedSSet.{0}) : IsIso (Th i X) := by
  induction i generalizing X with
  | zero => exact inferInstanceAs (IsIso (𝟙 _))
  | succ i ih =>
    have := ih (Ωs.obj X)
    exact inferInstanceAs (IsIso (Th i (Ωs.obj X) ≫ inLoopMap i (thetaP X)))

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
/-- The stage comparison `U((Rⁱ E)_n) ⟶ Ωₛⁱ (U E)_{n+i}`. -/
abbrev sigmaT (i : ℕ) (E : SymmetricSpectrum) (n : ℕ) :
    PointedSSet.toSimplicialPointed.obj ((evSpectrum n).obj ((Rpow i).obj E)) ⟶
      inLoop i ((forgetSeq.obj E).E (n + i)) :=
  PointedSSet.toSimplicialPointed.map (Lam i E n).hom ≫ Th i ((evSpectrum (n + i)).obj E)

/-- The algebra of the stage transitions (generic). -/
lemma sig_alg {C : Type*} [Category C] {A B B' P Q T T' : C} {u1 : A ⟶ B} {u2 : B ⟶ P}
    {t : P ⟶ T} {lt : T ⟶ T'} {v1 : A ⟶ B'} {v2 : B' ⟶ P} {t0 : B' ⟶ Q} {la : Q ⟶ T}
    {lc : Q ⟶ T'} (H1 : u1 ≫ u2 = v1 ≫ v2) (H2 : v2 ≫ t = t0 ≫ la) (H3 : la ≫ lt = lc) :
    u1 ≫ u2 ≫ t ≫ lt = (v1 ≫ t0) ≫ lc := by
  rw [reassoc_of% H1, reassoc_of% H2, H3, Category.assoc]

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
theorem sigmaT_trans (i : ℕ) (E : SymmetricSpectrum) (n : ℕ) :
    PointedSSet.toSimplicialPointed.map ((evSpectrum n).map (rTrans E i)) ≫ sigmaT (i + 1) E n =
      sigmaT i E n ≫ inLoopMap i (StableAdams.GammaSpaceHomotopyTheory.PtSSet.curryEquiv ((forgetSeq.obj E).σ (n + i))) :=
  sig_alg (map_square PointedSSet.toSimplicialPointed (Lam_trans i E n))
    (Th_natural i (adjStruct E (n + i)))
    ((inLoopMap_comp i _ _).symm.trans (congrArg (inLoopMap i) (adjStruct_thetaP E (n + i))))

/-- Transport a square along equalities of its vertical sides (generic). -/
lemma sq_of_eqs {C : Type*} [Category C] {A B A' B' : C} {a a' : A ⟶ A'} {b b' : B ⟶ B'}
    {x : A' ⟶ B'} {y : A ⟶ B} (ha : a = a') (hb : b = b') (h : a' ≫ x = y ≫ b') :
    a ≫ x = y ≫ b := ha ▸ hb ▸ h

/-- The successor maps of a whiskered sequence (generic). -/
lemma ofSeq_comp_map {C D : Type*} [Category C] [Category D] {X : ℕ → C}
    (f : ∀ i, X i ⟶ X (i + 1)) (H : C ⥤ D) (i : ℕ) :
    (Functor.ofSequence f ⋙ H).map (homOfLE (Nat.le_add_right i 1)) = H.map (f i) := by
  rw [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ]

lemma ofSeq_map {C : Type*} [Category C] {X : ℕ → C} (f : ∀ i, X i ⟶ X (i + 1)) (i : ℕ) :
    (Functor.ofSequence f).map (homOfLE (Nat.le_add_right i 1)) = f i :=
  Functor.ofSequence_map_homOfLE_succ f i

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
/-- **The `R`-tower in level `n`, as a tower of retained pointed simplicial sets, is the inner loop
tower of `U E`.** -/
def towerNat (E : SymmetricSpectrum) (n : ℕ) :
    rTower E ⋙ evSpectrum n ⋙ PointedSSet.toSimplicialPointed ⟶ inTower (forgetSeq.obj E) n :=
  NatTrans.ofSequence (fun i => sigmaT i E n) (fun i =>
    sq_of_eqs (ofSeq_comp_map (rTrans E) (evSpectrum n ⋙ PointedSSet.toSimplicialPointed) i)
      (ofSeq_map (fun i => inLoopMap i (StableAdams.GammaSpaceHomotopyTheory.PtSSet.curryEquiv ((forgetSeq.obj E).σ (n + i)))) i)
      (sigmaT_trans i E n))

instance towerNat_isIso (E : SymmetricSpectrum) (n : ℕ) : IsIso (towerNat E n) := by
  have : ∀ i, IsIso ((towerNat E n).app i) := fun i =>
    @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) (Th_isIso i _)
  exact NatIso.isIso_of_isIso_app _

/-! ### The colimit and the bridge -/

instance toSimplicialPointed_preservesColimits :
    PreservesColimits PointedSSet.toSimplicialPointed.{0} :=
  PointedSSet.simplicialPointedEquivalence.toAdjunction.leftAdjoint_preservesColimits

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
/-- `U (R^∞ E)_n ≅ colim_i Ωₛⁱ (U E)_{n+i}`. -/
def levelRInfIso (E : SymmetricSpectrum) (n : ℕ) :
    PointedSSet.toSimplicialPointed.obj ((evSpectrum n).obj (RInf E)) ≅
      colimit (inTower (forgetSeq.obj E) n) :=
  preservesColimitIso (evSpectrum n ⋙ PointedSSet.toSimplicialPointed) (rTower E) ≪≫
    HasColimit.isoOfNatIso (asIso (towerNat E n))

open StableAdams.GammaSpaceHomotopyTheory in
/-- **`PiSeqBridge`**: a level-Kan symmetric spectrum whose naive stable groups `π_q^{seq}` all vanish
has level-contractible `R^∞`. -/
theorem piSeqBridge : PiSeqBridge := by
  intro C hK hC n
  have hE : ∀ m, SSet.KanComplex (PtSSet.toSSet.obj ((forgetSeq.obj C).E m)) := fun m =>
    kanComplex_of_isLevelKan hK m
  have hz : ∀ q : ℤ, IsZero ((forgetSeq.obj C).stableHomotopyGroup q) := fun q => by
    exact @AddCommGrpCat.isZero_of_subsingleton _ (hC q)
  have h1 := Qs.inTower_colimit_contractible (forgetSeq.obj C) hE hz n
  have h2 : SSetW.IsWeakEquivalence
      (terminal.from (PtSSet.toSSet.obj (PointedSSet.toSimplicialPointed.obj
        ((evSpectrum n).obj (RInf C))))) := by
    rw [show terminal.from (PtSSet.toSSet.obj (PointedSSet.toSimplicialPointed.obj
        ((evSpectrum n).obj (RInf C)))) = (PtSSet.toSSet.mapIso (levelRInfIso C n)).hom ≫
          terminal.from _ from terminal.hom_ext _ _]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp h1
  have hT : IsIso (terminal.from ((ProjLevel.levF n).obj (⊤_ SymmetricSpectrum))) :=
    isIso_of_isTerminal (isTerminal_lev_terminal n) terminalIsTerminal _
  have h3 : ProjLevel.lev n (terminal.from (RInf C)) ≫
      terminal.from ((ProjLevel.levF n).obj (⊤_ SymmetricSpectrum)) =
      terminal.from (PtSSet.toSSet.obj (PointedSSet.toSimplicialPointed.obj
        ((evSpectrum n).obj (RInf C)))) := terminal.hom_ext _ _
  rw [← h3] at h2
  exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _) h2

/-- **The raw `π^{seq}`-criterion.** Every map of symmetric spectra inducing isomorphisms on all naive
stable groups `π_q^{seq} = π_q U(-)` is a stable equivalence `W_Ω`. -/
theorem WOmega_of_piSeq {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    (hf : ∀ q : ℤ, IsIso ((piSeq q).map f)) : WOmega f :=
  WOmega_of_piSeq_of_bridge piSeqBridge f hf

end

end StableAdams.ConnectiveComplexKTheory.SymStab
