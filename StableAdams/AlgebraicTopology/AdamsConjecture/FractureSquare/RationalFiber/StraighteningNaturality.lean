module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Straightening
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.LadderFunctoriality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

private theorem span_conj {C : Type*} [Category C] {H N M A : C}
    (q : H ≅ N) (r : H ≅ M) (i : A ≅ M)
    (fH : H ⟶ H) (fN : N ⟶ N) (fM : M ⟶ M) (fA : A ⟶ A)
    (hq : fH ≫ q.hom = q.hom ≫ fN)
    (hr : fH ≫ r.hom = r.hom ≫ fM)
    (hi : fA ≫ i.hom = i.hom ≫ fM) :
    fN ≫ (q.symm ≪≫ r ≪≫ i.symm).hom = (q.symm ≪≫ r ≪≫ i.symm).hom ≫ fA := by
  apply (cancel_epi q.hom).1
  apply (cancel_mono i.hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc q.hom fN, ← hq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hi]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using hr

variable {A B D : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) (hg : RigSObj.IsEquiv g₀)
  (hA : ∀ n S, DSub ((A.X.sec n (zv (FinPt.of n))).obj S))
  (hB : ∀ n S, DSub ((B.X.sec n (zv (FinPt.of n))).obj S))
  (n : ℕ) (J : Vec n) {S T : RS n} (ρ : S ⟶ T)
  (R : Type u) [CommRing R] (k : ℕ)
  [SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj T))]
  (a : A ⟶ A) (b : B ⟶ B) (d : D ⟶ D)
  (sqf : a ≫ f₀ = f₀ ≫ b) (sqg : d ≫ g₀ = g₀ ≫ b)
  (bN : rationalSourceRealization.obj (((nObj f₀ g₀).X.sec n J).obj T))
  (bH : rationalSourceRealization.obj ((hat (secNat f₀ n J) (secNat g₀ n J)).obj T))
  (bM : rationalSourceRealization.obj ((mid (secNat f₀ n J)).obj T))
  (bA : rationalSourceRealization.obj ((A.X.sec n J).obj T))

theorem normalizedHatRationalFibreHomologyIso_equivariant :
    letI : SimplyConnectedSpace (((rationalDiagramFunctor (RS n)).obj (A.X.sec n J)).obj T) :=
      inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj T)))
    letI : SimplyConnectedSpace (((rationalDiagramFunctor (RS n)).obj ((nObj f₀ g₀).X.sec n J)).obj T) :=
      normalizedHatRationalNormalized_sc f₀ g₀ hg hA hB n J T
    diagramFibreMap R k ((rationalDiagramFunctor (RS n)).map
        (secNat (nObjMap f₀ g₀ f₀ g₀ a b d sqf sqg) n J)) ρ bN bN ≫
      (normalizedHatRationalFibreHomologyIso f₀ g₀ hg hA hB n J T R k ρ bN bH bM bA).hom =
    (normalizedHatRationalFibreHomologyIso f₀ g₀ hg hA hB n J T R k ρ bN bH bM bA).hom ≫
      diagramFibreMap R k ((rationalDiagramFunctor (RS n)).map (secNat a n J)) ρ bA bA := by
  let Q := rationalDiagramFunctor (RS n)
  let _ : SimplyConnectedSpace ((Q.obj (A.X.sec n J)).obj T) :=
    inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj T)))
  let _ : SimplyConnectedSpace ((Q.obj (mid (secNat f₀ n J))).obj T) :=
    normalizedHatRationalMid_sc f₀ n J T
  let _ : SimplyConnectedSpace ((Q.obj (hat (secNat f₀ n J) (secNat g₀ n J))).obj T) :=
    normalizedHatRationalHat_sc f₀ g₀ hg n J T
  let _ : SimplyConnectedSpace ((Q.obj ((nObj f₀ g₀).X.sec n J)).obj T) :=
    normalizedHatRationalNormalized_sc f₀ g₀ hg hA hB n J T
  let _ : SimplyConnectedSpace ((Q.obj (nhat f₀ g₀ n J)).obj T) :=
    normalizedHatRationalNormalized_sc f₀ g₀ hg hA hB n J T
  let φH := hatMap f₀ g₀ f₀ g₀ a b d sqf sqg n J
  let φM := Straighten.midMap (secNat a n J) (secNat b n J) (secNat_sqF sqf n J)
  let φN := secNat (nObjMap f₀ g₀ f₀ g₀ a b d sqf sqg) n J
  let φA := secNat a n J
  have hq₀ : φH ≫ nq f₀ g₀ n J = nq f₀ g₀ n J ≫ φN :=
    (nq_nhatMap f₀ g₀ f₀ g₀ a b d sqf sqg n J).symm
  have hr₀ : φH ≫ prM (secNat f₀ n J) (secNat g₀ n J) =
      prM (secNat f₀ n J) (secNat g₀ n J) ≫ φM := by
    dsimp only [φH, φM]
    rw [hatMap_eq_straighten]
    exact Straighten.hatMap_prM _ _ _ _ _
  have hi₀ : φA ≫ iM (secNat f₀ n J) = iM (secNat f₀ n J) ≫ φM :=
    (iM_midMap (secNat a n J) (secNat b n J) (secNat_sqF sqf n J)).symm
  have mapped {F G : RS n ⥤ SSet.{u}} (t : F ⟶ G) (f : F ⟶ F) (g : G ⟶ G)
      (h : f ≫ t = t ≫ g) : Q.map f ≫ Q.map t = Q.map t ≫ Q.map g := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  have hq := diagramFibreMap_equivariant R k (Q.map (nq f₀ g₀ n J))
    (Q.map φH) (Q.map φN) (mapped _ _ _ hq₀) ρ bH bH bN bN
  have hr := diagramFibreMap_equivariant R k (Q.map (prM (secNat f₀ n J) (secNat g₀ n J)))
    (Q.map φH) (Q.map φM) (mapped _ _ _ hr₀) ρ bH bH bM bM
  have hi := diagramFibreMap_equivariant R k (Q.map (iM (secNat f₀ n J)))
    (Q.map φA) (Q.map φM) (mapped _ _ _ hi₀) ρ bA bA bM bM
  let qI := diagramFibreHomologyIso R k (Q.map (nq f₀ g₀ n J)) ρ bH bN
    (rationalDiagramFunctor_map_weak _ S (weq_nq f₀ g₀ hg hA hB n J S))
    (rationalDiagramFunctor_map_weak _ T (weq_nq f₀ g₀ hg hA hB n J T))
  let rI := diagramFibreHomologyIso R k (Q.map (prM (secNat f₀ n J) (secNat g₀ n J))) ρ bH bM
    (rationalDiagramFunctor_map_weak _ S (weq_prM _ _ (objWeak_secNat hg n J) S))
    (rationalDiagramFunctor_map_weak _ T (weq_prM _ _ (objWeak_secNat hg n J) T))
  let iI := diagramFibreHomologyIso R k (Q.map (iM (secNat f₀ n J))) ρ bA bM
    (rationalDiagramFunctor_map_weak _ S (weq_iM _ S))
    (rationalDiagramFunctor_map_weak _ T (weq_iM _ T))
  let θN := diagramFibreMap R k (Q.map φN) ρ bN bN
  let θA := diagramFibreMap R k (Q.map φA) ρ bA bA
  change θN ≫ (qI.symm ≪≫ rI ≪≫ iI.symm).hom =
    (qI.symm ≪≫ rI ≪≫ iI.symm).hom ≫ θA
  exact span_conj qI rI iI (diagramFibreMap R k (Q.map φH) ρ bH bH) θN
    (diagramFibreMap R k (Q.map φM) ρ bM bM) θA hq hr hi

end StableAdams.RankOneFiberDegree
