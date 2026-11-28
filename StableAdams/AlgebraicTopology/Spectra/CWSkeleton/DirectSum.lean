module

public import StableAdams.AlgebraicTopology.Spectra.Hurewicz.PLocalVanishing
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.WedgeSplitting
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.CofiberSquare
import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.SmashHomotopyGroups
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy groups of finite coproducts of cofibrant spectra

* **`pm`**: `π_k` of a point-set map of cofibrant spectra; `pm_comp`, `pm_id`, **`pm_zero`** (a zero map factors
  through the zero spectrum, whose groups vanish);
* **`binary_bij`**: `π_k X × π_k Y → π_k (X ⨿ Y)`, `(a, b) ↦ inl_* a + inr_* b`, is bijective (`strictExact_target`
  on `coprod_quot_square`, with the retractions `coprod.desc 𝟙 0`, `coprod.desc 0 𝟙`);
* **`fin_sum_bij`**: for every colimit cofan of `n` cofibrant spectra, `∏_j π_k (f j) → π_k (pt)`,
  `x ↦ ∑_j (inj j)_* (x j)`, is bijective (Mathlib `extendCofanIsColimit`);
* **`finite_sum_bij`**, **`sumEquiv`**: the same for every finite index type (Mathlib `Sigma.reindex`,
  `Cofan.isColimitOfIsIsoSigmaDesc`), as an additive equivalence.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Topology Set
open StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.PLocalPicardGroup.InvertibleSpectra HomotopicalAlgebra StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open scoped ZeroObject
open StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

section Pm

variable (k : ℤ)

/-- `π_k` of a point-set map of cofibrant spectra. -/
abbrev pm {X Y : CofSp} (f : X.obj ⟶ Y.obj) : piH k (ob X) →+ piH k (ob Y) :=
  pmap k (cofibrantToMonoidalHo.map (cofHom (X := X) (Y := Y) f))

theorem pm_comp {X Y Z : CofSp} (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) (x : piH k (ob X)) :
    pm k (X := X) (Y := Z) (f ≫ g) x = pm k (X := Y) (Y := Z) g (pm k (X := X) (Y := Y) f x) := by
  unfold pm
  rw [cofHom_comp, Functor.map_comp, pmap_comp]

theorem pm_id (X : CofSp) (x : piH k (ob X)) : pm k (X := X) (Y := X) (𝟙 X.obj) x = x := by
  unfold pm
  rw [cofHom_id, CategoryTheory.Functor.map_id, pmap_id]

/-- The zero spectrum as a cofibrant spectrum. -/
abbrev zeroCof : CofSp := ⟨0, (GoodT.of_isZero 0 (isZero_zero SymmetricSpectrum)).1⟩

theorem zeroCof_subsingleton : Subsingleton (piH k (ob zeroCof)) :=
  (sub_Phi k zeroCof).2 (true_subsingleton_of_isZero k (isZero_zero _))

theorem pm_zero {X Y : CofSp} (x : piH k (ob X)) : pm k (X := X) (Y := Y) 0 x = 0 := by
  have e : (0 : X.obj ⟶ Y.obj) = (0 : X.obj ⟶ zeroCof.obj) ≫ (0 : zeroCof.obj ⟶ Y.obj) := by simp
  rw [e, pm_comp k (Y := zeroCof)]
  have := zeroCof_subsingleton k
  rw [Subsingleton.elim (pm k (X := X) (Y := zeroCof) 0 x) 0, map_zero]

end Pm

section Binary

/-- A cofibrant spectrum as an object of `CofSp`. -/
abbrev cofOf (X : SymmetricSpectrum) (hX : IsCof X) : CofSp := ⟨X, hX⟩

/-- The coproduct of two cofibrant spectra. -/
abbrev cofCoprod {X Y : SymmetricSpectrum} (hX : IsCof X) (hY : IsCof Y) : CofSp := ⟨X ⨿ Y, coprod_cof hX hY⟩

variable (k : ℤ) {X Y : SymmetricSpectrum} (hX : IsCof X) (hY : IsCof Y)

/-- `inl_*`. -/
abbrev pInl : piH k (ob (cofOf X hX)) →+ piH k (ob (cofCoprod hX hY)) :=
  pm k (X := cofOf X hX) (Y := cofCoprod hX hY) coprod.inl

/-- `inr_*`. -/
abbrev pInr : piH k (ob (cofOf Y hY)) →+ piH k (ob (cofCoprod hX hY)) :=
  pm k (X := cofOf Y hY) (Y := cofCoprod hX hY) coprod.inr

/-- The first retraction. -/
abbrev pRl : piH k (ob (cofCoprod hX hY)) →+ piH k (ob (cofOf X hX)) :=
  pm k (X := cofCoprod hX hY) (Y := cofOf X hX) (coprod.desc (𝟙 X) 0)

/-- The second retraction. -/
abbrev pRr : piH k (ob (cofCoprod hX hY)) →+ piH k (ob (cofOf Y hY)) :=
  pm k (X := cofCoprod hX hY) (Y := cofOf Y hY) (coprod.desc 0 (𝟙 Y))

theorem pRl_inl (a : piH k (ob (cofOf X hX))) : pRl k hX hY (pInl k hX hY a) = a := by
  rw [pRl, pInl, ← pm_comp, coprod.inl_desc, pm_id]

theorem pRl_inr (b : piH k (ob (cofOf Y hY))) : pRl k hX hY (pInr k hX hY b) = 0 := by
  rw [pRl, pInr, ← pm_comp, coprod.inr_desc, pm_zero]

theorem pRr_inl (a : piH k (ob (cofOf X hX))) : pRr k hX hY (pInl k hX hY a) = 0 := by
  rw [pRr, pInl, ← pm_comp, coprod.inl_desc, pm_zero]

theorem pRr_inr (b : piH k (ob (cofOf Y hY))) : pRr k hX hY (pInr k hX hY b) = b := by
  rw [pRr, pInr, ← pm_comp, coprod.inr_desc, pm_id]

/-- **Binary coproducts**: `(a, b) ↦ inl_* a + inr_* b` is bijective. -/
theorem binary_bij :
    Function.Bijective (fun p : piH k (ob (cofOf X hX)) × piH k (ob (cofOf Y hY)) =>
      pInl k hX hY p.1 + pInr k hX hY p.2) := by
  have ex := strictExact_target (A := cofOf X hX) (B := cofCoprod hX hY) (C := cofOf Y hY)
    (coprod.inl : X ⟶ X ⨿ Y) (coprod_inl_cof hY) (coprod_quot_square X Y) k
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only at h
    have hb := congrArg (pRr k hX hY) h
    simp only [map_add, pRr_inl, pRr_inr, zero_add] at hb
    have ha := congrArg (pRl k hX hY) h
    simp only [map_add, pRl_inl, pRl_inr, add_zero] at ha
    rw [ha, hb]
  · intro z
    have hw : pRr k hX hY (z - pInl k hX hY (pRl k hX hY z) - pInr k hX hY (pRr k hX hY z)) = 0 := by
      simp only [map_sub, pRr_inl, pRr_inr, sub_zero, sub_self]
    obtain ⟨a', ha'⟩ := (ex _).1 hw
    have h2 := congrArg (pRl k hX hY) ha'
    change pRl k hX hY (pInl k hX hY a') = _ at h2
    simp only [map_sub, pRl_inl, pRl_inr, sub_self] at h2
    refine ⟨(pRl k hX hY z, pRr k hX hY z), ?_⟩
    change pInl k hX hY a' = _ at ha'
    rw [h2, map_zero, sub_sub, eq_comm, sub_eq_zero] at ha'
    exact ha'.symm

end Binary

section Finite

variable (k : ℤ)

/-- **The sum map of a cofan** `x ↦ ∑_j (inj j)_* (x j)`. -/
def sumMap {ι : Type} [Fintype ι] {f : ι → SymmetricSpectrum} (hf : ∀ j, IsCof (f j)) (c : Cofan f)
    (hp : IsCof c.pt) : (∀ j, piH k (ob (cofOf (f j) (hf j)))) →+ piH k (ob (cofOf c.pt hp)) :=
  ∑ j, (pm k (X := cofOf (f j) (hf j)) (Y := cofOf c.pt hp) (c.inj j)).comp (Pi.evalAddMonoidHom _ j)

theorem sumMap_apply {ι : Type} [Fintype ι] {f : ι → SymmetricSpectrum} (hf : ∀ j, IsCof (f j)) (c : Cofan f)
    (hp : IsCof c.pt) (x : ∀ j, piH k (ob (cofOf (f j) (hf j)))) :
    sumMap k hf c hp x = ∑ j, pm k (X := cofOf (f j) (hf j)) (Y := cofOf c.pt hp) (c.inj j) (x j) := by
  simp [sumMap]

theorem pm_iso_bijective {X Y : CofSp} (e : X.obj ≅ Y.obj) :
    Function.Bijective (pm k (X := X) (Y := Y) e.hom) :=
  pmap_iso_bijective k (cofibrantToMonoidalHo.mapIso (cofIso (X := X) (Y := Y) e))

/-- **Finite cofans indexed by `Fin n`.** -/
theorem fin_sum_bij (n : ℕ) : ∀ (f : Fin n → SymmetricSpectrum) (hf : ∀ j, IsCof (f j)) (c : Cofan f)
    (_ : IsColimit c) (hp : IsCof c.pt), Function.Bijective (sumMap k hf c hp) := by
  induction n with
  | zero =>
    intro f hf c hc hp
    have hI : IsInitial c.pt := IsInitial.ofUniqueHom
      (fun Y => hc.desc (Cofan.mk Y (fun j => Fin.elim0 j)))
      (fun Y g => hc.hom_ext (fun ⟨j⟩ => Fin.elim0 j))
    have hZ : IsZero c.pt := IsZero.of_iso (isZero_zero _) (hI.uniqueUpToIso HasZeroObject.zeroIsInitial)
    have : Subsingleton (piH k (ob (cofOf c.pt hp))) :=
      (sub_Phi k (cofOf c.pt hp)).2 (true_subsingleton_of_isZero k hZ)
    refine ⟨fun x y _ => funext fun j => Fin.elim0 j, fun y => ⟨fun j => Fin.elim0 j, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    intro f hf c hc hp
    let tail : Fin n → SymmetricSpectrum := fun j => f j.succ
    have htl : ∀ j, IsCof (tail j) := fun j => hf j.succ
    have hT : IsCof (∐ tail) := sigma_cof tail htl
    have t₁ := coproductIsCoproduct tail
    have t₂ := coprodIsCoprod (f 0) (∐ tail)
    have ht := extendCofanIsColimit f t₁ t₂
    let e := ht.coconePointUniqueUpToIso hc
    have he : ∀ j, (extendCofan _ _).inj j ≫ e.hom = c.inj j := fun j =>
      ht.comp_coconePointUniqueUpToIso_hom hc ⟨j⟩
    have h0 : c.inj 0 = coprod.inl ≫ e.hom := by rw [← he 0]; rfl
    have hs : ∀ j : Fin n, c.inj j.succ = Sigma.ι tail j ≫ coprod.inr ≫ e.hom := fun j => by
      rw [← he j.succ]; exact Category.assoc _ _ _
    have IH := ih tail htl (Cofan.mk (∐ tail) (Sigma.ι tail)) t₁ hT
    have key : ∀ x, sumMap k hf c hp x = pm k (X := cofCoprod (hf 0) hT) (Y := cofOf c.pt hp) e.hom
        (pInl k (hf 0) hT (x 0) + pInr k (hf 0) hT (sumMap k htl (Cofan.mk (∐ tail) (Sigma.ι tail)) hT
          (fun j => x j.succ))) := fun x => by
      rw [sumMap_apply, sumMap_apply, Fin.sum_univ_succ, map_add, map_sum, map_sum]
      congr 1
      · rw [h0]; erw [pm_comp k (Y := cofCoprod (hf 0) hT)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs j]
        erw [pm_comp k (Y := cofOf (∐ tail) hT), pm_comp k (Y := cofCoprod (hf 0) hT)]
        rfl
    have hfun : (sumMap k hf c hp : (∀ j, piH k (ob (cofOf (f j) (hf j)))) → _) =
        (pm k (X := cofCoprod (hf 0) hT) (Y := cofOf c.pt hp) e.hom) ∘
          (fun q : piH k (ob (cofOf (f 0) (hf 0))) × piH k (ob (cofOf (∐ tail) hT)) =>
            pInl k (hf 0) hT q.1 + pInr k (hf 0) hT q.2) ∘
          (Prod.map id (sumMap k htl (Cofan.mk (∐ tail) (Sigma.ι tail)) hT)) ∘
          (fun x => (x 0, fun j => x j.succ)) := by
      funext x
      exact key x
    rw [hfun]
    refine (pm_iso_bijective k (X := cofCoprod (hf 0) hT) (Y := cofOf c.pt hp) e).comp ((binary_bij k (hf 0) hT).comp
      ((Function.bijective_id.prodMap IH).comp ?_))
    exact (Fin.consEquiv (fun j => piH k (ob (cofOf (f j) (hf j))))).symm.bijective

/-- **Finite cofans indexed by any finite type.** -/
theorem finite_sum_bij {ι : Type} [Fintype ι] (g : ι → SymmetricSpectrum) (hg : ∀ j, IsCof (g j)) (c : Cofan g)
    (hc : IsColimit c) (hp : IsCof c.pt) : Function.Bijective (sumMap k hg c hp) := by
  let e := Fintype.equivFin ι
  let c' : Cofan (g ∘ e.symm) := Cofan.mk c.pt fun j => c.inj (e.symm j)
  have : IsIso (Sigma.desc c.inj) := (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc c).1 ⟨hc⟩
  have hd : Sigma.desc c'.inj = (Sigma.reindex e.symm g).hom ≫ Sigma.desc c.inj := by
    ext j
    simp [c', Sigma.ι_reindex_hom_assoc]
  have : IsIso (Sigma.desc c'.inj) := by rw [hd]; infer_instance
  have hc' : IsColimit c' := Cofan.isColimitOfIsIsoSigmaDesc c'
  have hb := fin_sum_bij k _ (g ∘ e.symm) (fun j => hg _) c' hc' hp
  have hfun : (sumMap k hg c hp : (∀ j, piH k (ob (cofOf (g j) (hg j)))) → _) =
      (sumMap k (fun j => hg _) c' hp) ∘ (Equiv.piCongrLeft' (fun j => piH k (ob (cofOf (g j) (hg j)))) e) := by
    funext x
    rw [Function.comp_apply, sumMap_apply, sumMap_apply]
    exact (Equiv.sum_comp e.symm (fun i => pm k (X := cofOf (g i) (hg i)) (Y := cofOf c.pt hp) (c.inj i) (x i))).symm
  rw [hfun]
  exact hb.comp (Equiv.bijective _)

/-- **The direct-sum decomposition** `π_k (pt) ≃+ ∏_j π_k (g j)`. -/
def sumEquiv {ι : Type} [Fintype ι] (g : ι → SymmetricSpectrum) (hg : ∀ j, IsCof (g j)) (c : Cofan g)
    (hc : IsColimit c) (hp : IsCof c.pt) : (∀ j, piH k (ob (cofOf (g j) (hg j)))) ≃+ piH k (ob (cofOf c.pt hp)) :=
  AddEquiv.ofBijective (sumMap k hg c hp) (finite_sum_bij k g hg c hc hp)

end Finite

section Step

variable {P Q : TopCat.{0}} {φ : P ⟶ Q} (x₀ : P) (E : CofSp)

/-- The smashed cell wedge as a direct sum of its summands. -/
def wedgeSumEquiv {ι : Type} [Fintype ι] (Qs : ι → TopCat.{0}) (qs : ∀ j, Qs j) (i₀ : ι) (k : ℤ) :
    (∀ j, piH k (ob (E ⊗ (fzF).obj (sK Qs qs j)))) ≃+ piH k (ob (E ⊗ (fzF).obj (sC Qs qs i₀))) :=
  sumEquiv k (fun j => (smashF E.obj).obj (sK Qs qs j)) (fun j => (E ⊗ (fzF).obj (sK Qs qs j)).property) _
    ((isColimitMapCoconeCofanMkEquiv (smashF E.obj) _ _) (isColimit_smash_psi Qs qs i₀ E.obj))
    (E ⊗ (fzF).obj (sC Qs qs i₀)).property

end Step

end StableAdams.ConnectiveComplexKTheory.CWTransport
