module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Exactness
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sequential stable Mayer–Vietoris sequence of a pushout of spectra

Hypothesis in both: an actual pushout square `IsPushout fg fi fi' fg'` in the project's category
`StableAdams.GammaSpaceHomotopyTheory.Spectrum` of strict sequential pointed simplicial spectra (`fi : A ⟶ B` levelwise
monomorphic, `fg : A ⟶ C`, `fi' : C ⟶ D`, `fg' : B ⟶ D`). The levelwise squares are pushouts
(`isPushout_level`), and the connecting map is `deltaP hP q`.

* `sequentialStablePushoutMayerVietoris`: exactness of
  `π_q A → π_q B ⊕ π_q C → π_q D → π_{q-1} A → π_{q-1} B ⊕ π_{q-1} C` with the original maps
  `(i_*, -f_*)`, `g_* + h_*`, its value on valid representatives, and naturality of all maps in
  strict maps of such pushout squares.
* `sequentialStableMonoPushoutExcision`: stable excision.
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision StableAdams.GammaSpaceHomotopyTheory.Spectrum

variable {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}}
  {fi : A ⟶ B} {fg : A ⟶ C} {fi' : C ⟶ D} {fg' : B ⟶ D}

/-- The connecting map `δ_q : π_q^{seq} D → π_{q-1}^{seq} A` of an actual pushout of spectra. -/
def deltaP [∀ n, Mono (PtSSet.toSSet.map (fi.f n))] (hP : IsPushout fg fi fi' fg') (q : ℤ) :
    D.stableHomotopyGroup q ⟶ A.stableHomotopyGroup (q - 1) :=
  deltaSeq fi fg fi' fg' (isPushout_level hP) (hw_of_level (isPushout_level hP)) q

/-- **`sequential-stable-pushout-mayer-vietoris`.** For every actual pushout square of strict
sequential pointed simplicial spectra with `A → B` levelwise monomorphic and every integer `q`,
the original stable-group maps fit into the exact segment
`π_q A --(i_*, -f_*)--> π_q B ⊕ π_q C --(g_* + h_*)--> π_q D --δ_q--> π_{q-1} A
  --(i_*, -f_*)--> π_{q-1} B ⊕ π_{q-1} C`;
`δ_q` is the colimit of the corrected boundaries `(-1)^m ∂ e_d⁻¹ j_D` at valid indices; and all
maps are natural in strict maps `(a, b, c, d)` of such pushout squares. -/
theorem sequentialStablePushoutMayerVietoris [∀ n, Mono (PtSSet.toSSet.map (fi.f n))]
    (hP : IsPushout fg fi fi' fg') (q : ℤ) :
    Function.Exact (phiSeq fi fg q) (psiSeq fi' fg' q) ∧
    Function.Exact (psiSeq fi' fg' q) (deltaP hP q) ∧
    Function.Exact (deltaP hP q) (phiSeq fi fg (q - 1)) ∧
    (∀ (n m : ℕ) (hp : (n, m) ∈ Vq q) (z : triG D q n m),
      deltaP hP q ((triColimIso D q).hom (colimit.ι (triFunctor D q) (vT hp) z)) =
        (triColimIso A (q - 1)).hom (colimit.ι (triFunctor A (q - 1)) (vT' hp)
          (deltaG fi fg fi' fg' (isPushout_level hP) (hw_of_level (isPushout_level hP))
            q n m hp z))) ∧
    (∀ {A' B' C' D' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}}
      {fi₂ : A' ⟶ B'} {fg₂ : A' ⟶ C'} {fi₂' : C' ⟶ D'} {fg₂' : B' ⟶ D'}
      [∀ n, Mono (PtSSet.toSSet.map (fi₂.f n))] (hP₂ : IsPushout fg₂ fi₂ fi₂' fg₂')
      (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D'),
      fi ≫ b = a ≫ fi₂ → fg ≫ c = a ≫ fg₂ → fi' ≫ d = c ≫ fi₂' → fg' ≫ d = b ≫ fg₂' →
      (∀ x, phiSeq fi₂ fg₂ q (stableHomotopyGroupMap a q x) =
        (stableHomotopyGroupMap b q (phiSeq fi fg q x).1, stableHomotopyGroupMap c q (phiSeq fi fg q x).2)) ∧
      (∀ y, psiSeq fi₂' fg₂' q (stableHomotopyGroupMap b q y.1, stableHomotopyGroupMap c q y.2) =
        stableHomotopyGroupMap d q (psiSeq fi' fg' q y)) ∧
      (∀ x, deltaP hP₂ q (stableHomotopyGroupMap d q x) = stableHomotopyGroupMap a (q - 1) (deltaP hP q x))) :=
  ⟨seq_exact₁ fi fg fi' fg' (isPushout_level hP) (hw_of_level (isPushout_level hP)) q,
    seq_exact₂ fi fg fi' fg' _ _ q, seq_exact₃ fi fg fi' fg' _ _ q,
    fun _ _ hp z => deltaSeq_ι fi fg fi' fg' _ _ q hp z,
    fun {_ _ _ _ fi₂ fg₂ fi₂' fg₂'} _ _ a b c d hab hac hcd hbd =>
      ⟨phiSeq_natural fi fg fi₂ fg₂ a b c hab hac q,
        psiSeq_natural fi' fg' fi₂' fg₂' b c d hcd hbd q,
        deltaSeq_natural fi fg fi' fg' fi₂ fg₂ fi₂' fg₂' a b c d _ _ _ _ hab hcd hbd q⟩⟩

end StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
