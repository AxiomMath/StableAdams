module

public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Parametrized
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of `G_A^s` in `A`, and the Segal maps of `S ↦ A_S`

Naturality of the comparison in maps of
special Γ-spaces, and the first input of the specialness of `G_A^s`:

* `GAsFunctor : GammaSpace ⥤ GammaSpace`, `A ↦ G_A^s`, and `unitGNat : 𝟭 ⟶ GAsFunctor`, the
  unit `A → G_A^s` as a natural transformation (`unitG_naturality`);
* `segR A n T : A(𝐧 ∧ T) → A(𝟏 ∧ T)ⁿ`, with components `A(pᵢ ∧ T)`, is a weak equivalence for
  special `A` (`segR_weak`): the Segal maps in the parameter variable of `S ↦ A_S`.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

/-! ### Functoriality in `A` -/

/-- `φ_S : A_S ⟶ A'_S` induced by `φ : A ⟶ A'`. -/
def shiftNat {A A' : GammaSpace.{u}} (φ : A ⟶ A') (S : FinPt) : shift A S ⟶ shift A' S :=
  ObjectProperty.homMk (Functor.whiskerLeft (smashLeftFunctor S) φ.hom)

lemma shiftNat_app {A A' : GammaSpace.{u}} (φ : A ⟶ A') (S T : FinPt) :
    (shiftNat φ S).hom.app T = φ.hom.app (FinPt.smashObj S T) := rfl

lemma shiftNat_id (A : GammaSpace.{u}) (S : FinPt) : shiftNat (𝟙 A) S = 𝟙 _ := rfl

lemma shiftNat_comp {A A' A'' : GammaSpace.{u}} (φ : A ⟶ A') (ψ : A' ⟶ A'') (S : FinPt) :
    shiftNat (φ ≫ ψ) S = shiftNat φ S ≫ shiftNat ψ S := rfl

lemma shiftNat_shiftMap {A A' : GammaSpace.{u}} (φ : A ⟶ A') {S S' : FinPt} (f : S ⟶ S') :
    shiftMap A f ≫ shiftNat φ S' = shiftNat φ S ≫ shiftMap A' f :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => φ.hom.naturality _))

/-- `G^s(φ) : G_A^s ⟶ G_{A'}^s`. -/
def GAsMap {A A' : GammaSpace.{u}} (φ : A ⟶ A') : GAs A ⟶ GAs A' :=
  ObjectProperty.homMk
    { app S := Spectrum.qMap (GammaSpace.nablaMap (shiftNat φ S)) 0
      naturality S S' f := by
        change Spectrum.qMap (GammaSpace.nablaMap (shiftMap A f)) 0 ≫
            Spectrum.qMap (GammaSpace.nablaMap (shiftNat φ S')) 0 =
          Spectrum.qMap (GammaSpace.nablaMap (shiftNat φ S)) 0 ≫
            Spectrum.qMap (GammaSpace.nablaMap (shiftMap A' f)) 0
        rw [← Spectrum.qMap_comp, ← Spectrum.qMap_comp]
        congr 1
        change nablaFunctor.map (shiftMap A f) ≫ nablaFunctor.map (shiftNat φ S') =
          nablaFunctor.map (shiftNat φ S) ≫ nablaFunctor.map (shiftMap A' f)
        rw [← Functor.map_comp, ← Functor.map_comp, shiftNat_shiftMap] }

lemma GAsMap_app {A A' : GammaSpace.{u}} (φ : A ⟶ A') (S : FinPt) :
    (GAsMap φ).hom.app S = Spectrum.qMap (GammaSpace.nablaMap (shiftNat φ S)) 0 := rfl

/-- **The functor `A ↦ G_A^s`.** -/
@[simps]
def GAsFunctor : GammaSpace.{u} ⥤ GammaSpace.{u} where
  obj := GAs
  map := GAsMap
  map_id _ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => Spectrum.qMap_id 0))
  map_comp φ ψ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S =>
    Spectrum.qMap_comp (GammaSpace.nablaMap (shiftNat φ S)) (GammaSpace.nablaMap (shiftNat ψ S)) 0))

/-- **The unit `A → G_A^s` is natural in `A`.** -/
theorem unitG_naturality {A A' : GammaSpace.{u}} (φ : A ⟶ A') :
    φ ≫ unitG A' = unitG A ≫ GAsMap φ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S => ?_))
  change φ.hom.app S ≫ unitGApp A' S =
    unitGApp A S ≫ Spectrum.qMap (GammaSpace.nablaMap (shiftNat φ S)) 0
  have h1 : sR A S ≫ (shiftNat φ S).hom.app (FinPt.of 1) = φ.hom.app S ≫ sR A' S :=
    φ.hom.naturality (FinPt.smashRight S (FinPt.of 1) 1)
  have h2 := nablaZeroIso_inv_naturality (shiftNat φ S)
  have h3 : GammaSpace.nablaLevelMap (shiftNat φ S) 0 ≫ qU A' S =
      qU A S ≫ Spectrum.qMap (GammaSpace.nablaMap (shiftNat φ S)) 0 :=
    Spectrum.qUnit_naturality (GammaSpace.nablaMap (shiftNat φ S)) 0
  unfold unitGApp
  rw [← Category.assoc, ← h1, Category.assoc, ← Category.assoc _ _ (qU A' S), ← h2,
    Category.assoc, h3]
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

/-! ### The Segal maps in the parameter variable -/

/-- The reindexing `Fin n × Fin (1·m) ≃ Fin (n·m)`, `(i, (0, b)) ↦ (i, b)`. -/
def fIdx (n m : ℕ) : Fin n × Fin (1 * m) ≃ Fin (n * m) :=
  (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv.symm.trans (Equiv.uniqueProd _ _))).trans
    finProdFinEquiv

@[simp] lemma fIdx_apply (n m : ℕ) (i : Fin n) (z : Fin 1) (b : Fin m) :
    fIdx n m (i, finProdFinEquiv (z, b)) = finProdFinEquiv (i, b) := by
  simp [fIdx]

/-- `(pᵢ ∧ T) ≫ p_{(0,b)} = p_{(i,b)}`. -/
lemma smash_proj_proj_right (T : FinPt) (n : ℕ) (i : Fin n) (k : Fin (1 * T.n)) :
    FinPt.smashHom (FinPt.proj n i) (𝟙 T) ≫ FinPt.proj (1 * T.n) k =
      FinPt.proj (n * T.n) (fIdx n T.n (i, k)) := by
  obtain ⟨⟨z, b⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain rfl := fin_one_eq_zero z
  refine FinPt.smash_hom_ext fun s t => ?_
  rw [FinPt.comp_toFun, Function.comp_apply, FinPt.smashHom_smashPair, fIdx_apply]
  change (FinPt.proj (1 * T.n) _).toFun (FinPt.smashPair (m := 1) (n := T.n) _ t) =
    (FinPt.proj (n * T.n) _).toFun (FinPt.smashPair (m := n) (n := T.n) s t)
  rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩
  · simp [proj_apply]
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
  · simp [proj_apply]
  rw [proj_apply i s.succ, proj_apply, proj_apply]
  by_cases hs : s = i
  · subst hs
    rw [ite_eq_left rfl, show (1 : Fin (1 + 1)) = (0 : Fin 1).succ from rfl,
      FinPt.smashPair_succ_succ, FinPt.smashPair_succ_succ]
    simp only [Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and]
  · have h1 : ¬ s.succ = i.succ := fun h => hs (Fin.succ_injective _ h)
    have h2 : ¬ (finProdFinEquiv (s, t)).succ = (finProdFinEquiv (i, b)).succ := by
      rw [Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      exact fun h => hs h.1
    rw [ite_eq_right h1, FinPt.smashPair_zero_left, FinPt.smashPair_succ_succ,
      ite_eq_right (Fin.succ_ne_zero _).symm, ite_eq_right h2]

/-- The reindexing `Xⁿᵐ → (X^{1·m})ⁿ` along `fIdx`. -/
def reidxR (X : SSet.{u}) (n m : ℕ) : SSetPow X (n * m) ⟶ SSetPow (SSetPow X (1 * m)) n where
  app _ := TypeCat.ofHom fun x i k => x (fIdx n m (i, k))
  naturality _ _ _ := rfl

instance isIso_reidxR (X : SSet.{u}) (n m : ℕ) : IsIso (reidxR X n m) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun x y h => funext fun j => ?_, fun y => ⟨fun j => y ((fIdx n m).symm j).1
    ((fIdx n m).symm j).2, ?_⟩⟩
  · obtain ⟨⟨i, k⟩, rfl⟩ := (fIdx n m).surjective j
    exact congrFun (congrFun h i) k
  · funext i k
    change y ((fIdx n m).symm (fIdx n m (i, k))).1 ((fIdx n m).symm (fIdx n m (i, k))).2 = y i k
    rw [Equiv.symm_apply_apply]

/-- **The parameter Segal map** `A(𝐧 ∧ T) → A(𝟏 ∧ T)ⁿ`, components `A(pᵢ ∧ T)`. -/
def segR (A : GammaSpace.{u}) (n : ℕ) (T : FinPt) :
    PtSSet.toSSet.obj ((shift A (FinPt.of n)).obj.obj T) ⟶
      SSetPow (PtSSet.toSSet.obj ((shift A (FinPt.of 1)).obj.obj T)) n where
  app K := TypeCat.ofHom fun x i => A.act (FinPt.smashHom (FinPt.proj n i) (𝟙 T)) K x
  naturality K L θ := by
    ext x
    funext i
    exact A.act_naturality _ θ x

lemma segR_app (A : GammaSpace.{u}) (n : ℕ) (T : FinPt) (K : SimplexCategoryᵒᵖ) (x) (i : Fin n) :
    (segR A n T).app K x i = ((shiftMap A (FinPt.proj n i)).hom.app T).app K x := rfl

lemma segR_comp (A : GammaSpace.{u}) (n : ℕ) (T : FinPt) :
    segR A n T ≫ powMap (A.segalMap (1 * T.n)) n = A.segalMap (n * T.n) ≫ reidxR _ n T.n := by
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro x
  funext i k
  change A.act (FinPt.proj (1 * T.n) k) K
      (A.act (FinPt.smashHom (FinPt.proj n i) (𝟙 T)) K x) =
    A.act (FinPt.proj (n * T.n) (fIdx n T.n (i, k))) K x
  exact (A.act_comp _ _ K x).symm.trans
    (congrArg (fun f => A.act f K x) (smash_proj_proj_right T n i k))

/-- **The parameter Segal maps of a special Γ-space are weak equivalences**: for special `A`,
`A_𝐧 → (A_𝟏)ⁿ` is an objectwise weak equivalence. -/
theorem segR_weak (A : GammaSpace.{u}) (hA : A.IsSpecial) (n : ℕ) (T : FinPt) :
    SSetW.IsWeakEquivalence (segR A n T) := by
  have h : SSetW.IsWeakEquivalence (segR A n T ≫ powMap (A.segalMap (1 * T.n)) n) := by
    rw [segR_comp]
    exact (hA _).comp (SSetW.isWeakEquivalence_of_isIso _)
  exact SSetW.IsWeakEquivalence.of_comp_left (isWeakEquivalence_powMap (hA _) n) h

end StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification
