module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TriangularColimit.Iso
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sequential stable Mayer–Vietoris sequence of a pushout square (exactness) and stable excision

For an actual pushout square of strict sequential pointed simplicial spectra
`A → B` (levelwise monomorphic, `fi`), `A → C` (`fg`), `C → D` (`fi'`), `B → D` (`fg'`), and every
integer `q`, on the ORIGINAL sequential stable homotopy groups
`π_q^{seq} = StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroup` with the ORIGINAL induced maps
`StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap`:

* the connecting map `deltaSeq q : π_q^{seq} D → π_{q-1}^{seq} A` is the colimit of the corrected
  boundaries over the valid region, transported along the identifications
  `triColimIso` (`deltaSeq`; on representatives `deltaSeq_ι`);
* the segment
  `π_q A --(i_*, -f_*)--> π_q B ⊕ π_q C --(g_* + h_*)--> π_q D --δ_q--> π_{q-1} A
     --(i_*, -f_*)--> π_{q-1} B ⊕ π_{q-1} C`
  is exact at the three interior terms (`seq_exact₁`, `seq_exact₂`, `seq_exact₃`);
* **stable excision**: if moreover `A → C` induces isomorphisms on `π_q^{seq}` for every integer
  `q` (`IsStableWeakEquivalence fg`), then so does `B → D` (`sequentialStableMonoPushoutExcision`);
  no Kan, connectivity, bounded-below, cofibrancy or injectivity hypotheses.

The pushout hypothesis is either levelwise (`h`) or an actual pushout square in the category
`StableAdams.GammaSpaceHomotopyTheory.Spectrum` (`hP`, levelwise by `isPushout_level`).

The naturality of `δ_q` in strict maps of pushout squares is not proved here.
-/

open CategoryTheory Limits Set Topology
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision StableAdams.GammaSpaceHomotopyTheory.Spectrum

/-- Exactness is transported along additive isomorphisms of the three terms. -/
theorem exact_of_addEquiv {X Y Z X' Y' Z' : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup Z']
    {f : X →+ Y} {g : Y →+ Z} {f' : X' →+ Y'} {g' : Y' →+ Z'} (eX : X ≃+ X') (eY : Y ≃+ Y')
    (eZ : Z ≃+ Z') (hf : ∀ x, f' (eX x) = eY (f x)) (hg : ∀ y, g' (eY y) = eZ (g y))
    (h : Function.Exact f g) : Function.Exact f' g' := by
  intro y'
  obtain ⟨y, rfl⟩ := eY.surjective y'
  rw [hg, map_eq_zero_iff eZ eZ.injective, h y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨eX x, hf x⟩
  · rintro ⟨x', hx'⟩
    obtain ⟨x, rfl⟩ := eX.surjective x'
    exact ⟨x, eY.injective ((hf x).symm.trans hx')⟩

/-- The original stable map is the colimit map conjugated by the identification. -/
theorem stableHomotopyGroupMap_triColimIso {E E' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (f : E ⟶ E') (q : ℤ)
    (x : ToType (colimit (triFunctor E q))) :
    stableHomotopyGroupMap f q ((triColimIso E q).hom x) = (triColimIso E' q).hom (colimMap (triNat f q) x) := by
  rw [← ConcreteCategory.comp_apply, triColimIso_natural, ConcreteCategory.comp_apply]

variable {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D)
  (fg' : B ⟶ D) [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))]
  (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n)) (hw : fi ≫ fg' = fg ≫ fi')

omit hm in
/-- `(i_*, -f_*) : π_q^{seq} A → π_q^{seq} B ⊕ π_q^{seq} C`, with the original maps. -/
def phiSeq (q : ℤ) : ToType (A.stableHomotopyGroup q) →+
    ToType (B.stableHomotopyGroup q) × ToType (C.stableHomotopyGroup q) :=
  (stableHomotopyGroupMap fi q).hom.prod (-(stableHomotopyGroupMap fg q).hom)

omit hm in
/-- `g_* + h_* : π_q^{seq} B ⊕ π_q^{seq} C → π_q^{seq} D`, with the original maps. -/
def psiSeq (q : ℤ) : ToType (B.stableHomotopyGroup q) × ToType (C.stableHomotopyGroup q) →+
    ToType (D.stableHomotopyGroup q) :=
  (stableHomotopyGroupMap fg' q).hom.coprod (stableHomotopyGroupMap fi' q).hom

/-- **The connecting map** `δ_q : π_q^{seq} D → π_{q-1}^{seq} A`. -/
def deltaSeq (q : ℤ) : D.stableHomotopyGroup q ⟶ A.stableHomotopyGroup (q - 1) :=
  (triColimIso D q).inv ≫ cdelta fi fg fi' fg' h hw q ≫ (triColimIso A (q - 1)).hom

/-- `δ_q` on a representative at a valid index is the corrected boundary `δ_{n,m}`. -/
theorem deltaSeq_ι (q : ℤ) {n m : ℕ} (hp : (n, m) ∈ Vq q) (z : triG D q n m) :
    deltaSeq fi fg fi' fg' h hw q ((triColimIso D q).hom (colimit.ι (triFunctor D q) (vT hp) z)) =
      (triColimIso A (q - 1)).hom (colimit.ι (triFunctor A (q - 1)) (vT' hp)
        (deltaG fi fg fi' fg' h hw q n m hp z)) := by
  change (triColimIso A (q - 1)).hom (cdelta fi fg fi' fg' h hw q
    ((triColimIso D q).inv ((triColimIso D q).hom _))) = _
  rw [← ConcreteCategory.comp_apply (triColimIso D q).hom, Iso.hom_inv_id]
  exact congrArg (triColimIso A (q - 1)).hom.hom (cdelta_ι fi fg fi' fg' h hw q hp z)

omit hm in
theorem phiSeq_conj (q : ℤ) (x : ToType (colimit (triFunctor A q))) :
    phiSeq fi fg q ((triColimIso A q).hom x) =
      ((triColimIso B q).addCommGroupIsoToAddEquiv.prodCongr
        (triColimIso C q).addCommGroupIsoToAddEquiv) (cPhi fi fg q x) := by
  refine Prod.ext (stableHomotopyGroupMap_triColimIso fi q x) ?_
  change -(stableHomotopyGroupMap fg q) ((triColimIso A q).hom x) =
    (triColimIso C q).hom (-(colimMap (triNat fg q)) x)
  rw [map_neg, stableHomotopyGroupMap_triColimIso]

omit hm in
theorem psiSeq_conj (q : ℤ)
    (y : ToType (colimit (triFunctor B q)) × ToType (colimit (triFunctor C q))) :
    psiSeq fi' fg' q (((triColimIso B q).addCommGroupIsoToAddEquiv.prodCongr
        (triColimIso C q).addCommGroupIsoToAddEquiv) y) =
      (triColimIso D q).hom (cPsi fi' fg' q y) := by
  change stableHomotopyGroupMap fg' q ((triColimIso B q).hom y.1) + stableHomotopyGroupMap fi' q ((triColimIso C q).hom y.2) =
    (triColimIso D q).hom (colimMap (triNat fg' q) y.1 + colimMap (triNat fi' q) y.2)
  rw [map_add, stableHomotopyGroupMap_triColimIso, stableHomotopyGroupMap_triColimIso]

theorem deltaSeq_conj (q : ℤ) (z : ToType (colimit (triFunctor D q))) :
    deltaSeq fi fg fi' fg' h hw q ((triColimIso D q).hom z) =
      (triColimIso A (q - 1)).hom (cdelta fi fg fi' fg' h hw q z) := by
  change (triColimIso A (q - 1)).hom (cdelta fi fg fi' fg' h hw q
    ((triColimIso D q).inv ((triColimIso D q).hom z))) = _
  rw [← ConcreteCategory.comp_apply (triColimIso D q).hom, Iso.hom_inv_id]
  rfl

include h hw in
/-- **Exactness at `π_q^{seq} B ⊕ π_q^{seq} C`.** -/
theorem seq_exact₁ (q : ℤ) : Function.Exact (phiSeq fi fg q) (psiSeq fi' fg' q) :=
  exact_of_addEquiv (triColimIso A q).addCommGroupIsoToAddEquiv
    ((triColimIso B q).addCommGroupIsoToAddEquiv.prodCongr
      (triColimIso C q).addCommGroupIsoToAddEquiv)
    (triColimIso D q).addCommGroupIsoToAddEquiv (phiSeq_conj fi fg q) (psiSeq_conj fi' fg' q)
    (colim_exact₁ fi fg fi' fg' h hw q)

/-- **Exactness at `π_q^{seq} D`.** -/
theorem seq_exact₂ (q : ℤ) :
    Function.Exact (psiSeq fi' fg' q) (deltaSeq fi fg fi' fg' h hw q) :=
  exact_of_addEquiv
    ((triColimIso B q).addCommGroupIsoToAddEquiv.prodCongr
      (triColimIso C q).addCommGroupIsoToAddEquiv)
    (triColimIso D q).addCommGroupIsoToAddEquiv (triColimIso A (q - 1)).addCommGroupIsoToAddEquiv
    (f := cPsi fi' fg' q) (g := (cdelta fi fg fi' fg' h hw q).hom)
    (psiSeq_conj fi' fg' q) (deltaSeq_conj fi fg fi' fg' h hw q)
    (colim_exact₂ fi fg fi' fg' h hw q)

/-- **Exactness at `π_{q-1}^{seq} A`.** -/
theorem seq_exact₃ (q : ℤ) :
    Function.Exact (deltaSeq fi fg fi' fg' h hw q) (phiSeq fi fg (q - 1)) :=
  exact_of_addEquiv (triColimIso D q).addCommGroupIsoToAddEquiv
    (triColimIso A (q - 1)).addCommGroupIsoToAddEquiv
    ((triColimIso B (q - 1)).addCommGroupIsoToAddEquiv.prodCongr
      (triColimIso C (q - 1)).addCommGroupIsoToAddEquiv)
    (f := (cdelta fi fg fi' fg' h hw q).hom) (g := cPhi fi fg (q - 1))
    (deltaSeq_conj fi fg fi' fg' h hw q) (phiSeq_conj fi fg (q - 1))
    (colim_exact₃ fi fg fi' fg' h hw q)

/-! ### Stable excision -/

include h hw in
/-- **Stable excision from the exact segment** (levelwise pushout hypothesis). -/
theorem excision_of_level (hC : IsStableWeakEquivalence fg) : IsStableWeakEquivalence fg' := by
  rw [RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective] at hC ⊢
  have hsq : ∀ q (a : ToType (A.stableHomotopyGroup q)),
      stableHomotopyGroupMap fg' q (stableHomotopyGroupMap fi q a) = stableHomotopyGroupMap fi' q (stableHomotopyGroupMap fg q a) := by
    intro q a
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp,
      ← stableHomotopyGroupMap_comp, hw]
  intro q
  refine ⟨fun b b' hbb => ?_, fun d => ?_⟩
  · -- injectivity
    have h0 : psiSeq fi' fg' q (b - b', 0) = 0 := by
      change stableHomotopyGroupMap fg' q (b - b') + stableHomotopyGroupMap fi' q 0 = 0
      rw [map_sub, hbb, sub_self, map_zero, add_zero]
    obtain ⟨a, ha⟩ := ((seq_exact₁ fi fg fi' fg' h hw q) _).1 h0
    have ha2 : -(stableHomotopyGroupMap fg q) a = 0 := congrArg Prod.snd ha
    have ha0 : a = 0 := (hC q).1 (by rw [map_zero]; exact neg_eq_zero.1 ha2)
    have ha1 : stableHomotopyGroupMap fi q a = b - b' := congrArg Prod.fst ha
    rw [ha0, map_zero] at ha1
    exact sub_eq_zero.1 ha1.symm
  · -- surjectivity
    set δ := deltaSeq fi fg fi' fg' h hw q
    have h1 : phiSeq fi fg (q - 1) (δ d) = 0 :=
      ((seq_exact₃ fi fg fi' fg' h hw q) _).2 ⟨d, rfl⟩
    have h2 : -(stableHomotopyGroupMap fg (q - 1)) (δ d) = 0 := congrArg Prod.snd h1
    have h3 : δ d = 0 := (hC (q - 1)).1 (by rw [map_zero]; exact neg_eq_zero.1 h2)
    obtain ⟨⟨b, c⟩, hbc⟩ := ((seq_exact₂ fi fg fi' fg' h hw q) d).1 h3
    obtain ⟨a, rfl⟩ := (hC q).2 c
    refine ⟨b + stableHomotopyGroupMap fi q a, ?_⟩
    rw [map_add, hsq]
    exact hbc

/-- **Stable excision for monomorphic pushouts.** For every actual pushout square of strict
sequential pointed simplicial spectra (in the category `StableAdams.GammaSpaceHomotopyTheory.Spectrum`)
`A → C`, `A → B`, `C → D`, `B → D`, if `A → B` is a levelwise monomorphism and `A → C` induces
isomorphisms on `π_q^{seq}` for every integer `q`, then the actual map `B → D` induces those
isomorphisms for every integer `q`. No Kan, connectivity, bounded-below, strict-cofibrancy or
injectivity assumptions on the structure maps. -/
theorem sequentialStableMonoPushoutExcision (hP : IsPushout fg fi fi' fg')
    (hC : IsStableWeakEquivalence fg) : IsStableWeakEquivalence fg' :=
  excision_of_level fi fg fi' fg' (isPushout_level hP) (hw_of_level (isPushout_level hP)) hC

end StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
