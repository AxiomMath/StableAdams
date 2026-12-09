module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.SingularLoopComparison
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Limits
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The spectrum `Q E`

The levels `Q Eₙ = colim_i Sing Ωⁱ |E_{n+i}|` carry structure maps adjoint to
`Q Eₙ → Ωₛ Q Eₙ₊₁`, induced on the `i`-th term by
`Sing Ωⁱ |E_{n+i}| → Sing Ωⁱ⁺¹ |E_{n+i+1}| = Sing Ω (Ωⁱ |E_{n+1+i}|) → Ωₛ Sing Ωⁱ |E_{n+1+i}|`
(the transition map followed by the loop comparison `ν`). This makes `Q E` a simplicial
spectrum.
-/

open CategoryTheory Limits Opposite Simplicial Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace PtTop

lemma iterLoopFunctor_succ' (i : ℕ) :
    iterLoopFunctor.{u} (i + 1) = iterLoopFunctor i ⋙ loopFunctor := by
  induction i with
  | zero => rfl
  | succ i ih =>
    conv_lhs => rw [iterLoopFunctor_succ, ih]
    rw [iterLoopFunctor_succ i]
    rfl

open LoopComparison

lemma nu_naturality {W W' : PtTop.{u}} (g : W ⟶ W') :
    singMap (loopMap g) ≫ nu W' = nu W ≫ PtSSet.mapObjMap (singMap g) := by
  refine NatTrans.ext (funext fun K => ?_)
  obtain ⟨⟨m⟩⟩ := K
  apply Pointed.Hom.ext
  funext γ
  apply PtSSet.MapFam.ext
  funext k α
  apply Pointed.Hom.ext
  funext c
  rfl

end PtTop

namespace Spectrum

open PtTop LoopComparison

variable (E : Spectrum.{u})

/-- `B_{j,i} = Sing Ωⁱ |E_j|`. -/
noncomputable def bTerm (j i : ℕ) : PtSSet.{u} := sing ((iterLoopFunctor i).obj (E.realPt j))

/-- `T_{j,i} = Sing Ωⁱ α_j : B_{j,i} → B_{j+1,i+1}`. -/
noncomputable def bTrans (j i : ℕ) : E.bTerm j i ⟶ E.bTerm (j + 1) (i + 1) :=
  singMap ((iterLoopFunctor i).map (E.alphaHom j))

lemma qTerm_eq (n i : ℕ) : E.qTerm n i = E.bTerm (n + i) i := rfl

lemma qTrans_eq (n i : ℕ) : E.qTrans n i = E.bTrans (n + i) i := rfl

lemma bTerm_succ (j i : ℕ) :
    E.bTerm j (i + 1) = sing (loop ((iterLoopFunctor i).obj (E.realPt j))) := by
  unfold bTerm
  rw [iterLoopFunctor_succ']
  rfl

/-- `L_{j,i} : B_{j,i+1} = Sing Ω (Ωⁱ |E_j|) → Ωₛ B_{j,i}`. -/
noncomputable def bLoop (j i : ℕ) : E.bTerm j (i + 1) ⟶ PtSSet.mapObj ptCircle (E.bTerm j i) :=
  eqToHom (E.bTerm_succ j i) ≫ nu ((iterLoopFunctor i).obj (E.realPt j))

lemma sing_map_congr {F G : PtTop.{u} ⥤ PtTop.{u}} (h : F = G) {Y Y' : PtTop.{u}} (f : Y ⟶ Y') :
    singMap (F.map f) ≫ eqToHom (congrArg (fun H : PtTop.{u} ⥤ PtTop.{u} => sing (H.obj Y')) h) =
      eqToHom (congrArg (fun H : PtTop.{u} ⥤ PtTop.{u} => sing (H.obj Y)) h) ≫ singMap (G.map f) := by
  subst h
  simp

/-- The key square `T_{j,i+1} ≫ L_{j+1,i+1} = L_{j,i} ≫ Ωₛ T_{j,i}`. -/
lemma bTrans_bLoop (j i : ℕ) :
    E.bTrans j (i + 1) ≫ E.bLoop (j + 1) (i + 1) =
      E.bLoop j i ≫ PtSSet.mapObjMap (E.bTrans j i) := by
  have key := sing_map_congr (iterLoopFunctor_succ'.{u} i) (E.alphaHom j)
  have nat := nu_naturality ((iterLoopFunctor i).map (E.alphaHom j))
  unfold bTrans bLoop
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ nu ((iterLoopFunctor (i + 1)).obj (E.realPt (j + 1)))) key) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (eqToHom (congrArg (fun H : PtTop.{u} ⥤ PtTop.{u} =>
    sing (H.obj (E.realPt j))) (iterLoopFunctor_succ' i)) ≫ ·) nat) ?_
  exact (Category.assoc _ _ _).symm

/-- Reindexing `B_{j,i} = B_{j',i}` along `j = j'`. -/
noncomputable def castB {j j' : ℕ} (h : j = j') (i : ℕ) : E.bTerm j i ⟶ E.bTerm j' i :=
  eqToHom (by rw [h])

lemma castB_bTrans {j j' : ℕ} (h : j = j') (i : ℕ) :
    E.castB h i ≫ E.bTrans j' i = E.bTrans j i ≫ E.castB (congrArg (· + 1) h) (i + 1) := by
  subst h
  simp [castB]

lemma qDiagram_map_succ (n i : ℕ) :
    (E.qDiagram n).map (homOfLE (Nat.le_add_right i 1)) = E.qTrans n i :=
  Functor.ofSequence_map_homOfLE_succ _ i

lemma ι_qTrans (n i : ℕ) :
    E.qTrans n i ≫ colimit.ι (E.qDiagram n) (i + 1) = colimit.ι (E.qDiagram n) i := by
  rw [← E.qDiagram_map_succ]
  exact colimit.w (E.qDiagram n) _

/-- The `i`-th component `A_{n,i} → Ωₛ Q Eₙ₊₁` of the adjoint structure map. -/
noncomputable def qLoopTerm (n i : ℕ) :
    E.qTerm n i ⟶ PtSSet.mapObj ptCircle (E.qLevel (n + 1)) :=
  E.bTrans (n + i) i ≫ E.bLoop (n + i + 1) i ≫
    PtSSet.mapObjMap (E.castB (by omega : n + i + 1 = n + 1 + i) i ≫
      colimit.ι (E.qDiagram (n + 1)) i)

lemma qTrans_qLoopTerm (n i : ℕ) :
    E.qTrans n i ≫ E.qLoopTerm n (i + 1) = E.qLoopTerm n i := by
  have sq := E.bTrans_bLoop (n + i + 1) i
  have c := E.castB_bTrans (by omega : n + i + 1 = n + 1 + i) i
  have w := E.ι_qTrans (n + 1) i
  have Z : E.bTrans (n + i + 1) i ≫ E.castB (by omega : n + i + 1 + 1 = n + 1 + (i + 1)) (i + 1) ≫
      colimit.ι (E.qDiagram (n + 1)) (i + 1) =
      E.castB (by omega : n + i + 1 = n + 1 + i) i ≫ colimit.ι (E.qDiagram (n + 1)) i := by
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ colimit.ι (E.qDiagram (n + 1)) (i + 1)) c.symm) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    exact congrArg (E.castB (by omega : n + i + 1 = n + 1 + i) i ≫ ·) w
  have X : E.bTrans (n + i + 1) (i + 1) ≫ E.bLoop (n + i + 1 + 1) (i + 1) ≫
      PtSSet.mapObjMap (E.castB (by omega : n + i + 1 + 1 = n + 1 + (i + 1)) (i + 1) ≫
        colimit.ι (E.qDiagram (n + 1)) (i + 1)) =
      E.bLoop (n + i + 1) i ≫ PtSSet.mapObjMap (E.castB (by omega : n + i + 1 = n + 1 + i) i ≫
        colimit.ι (E.qDiagram (n + 1)) i) := by
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ PtSSet.mapObjMap (E.castB (by omega :
      n + i + 1 + 1 = n + 1 + (i + 1)) (i + 1) ≫ colimit.ι (E.qDiagram (n + 1)) (i + 1))) sq) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine congrArg (E.bLoop (n + i + 1) i ≫ ·) ?_
    exact congrArg PtSSet.mapObjMap Z
  exact congrArg (E.bTrans (n + i) i ≫ ·) X

/-- The adjoint structure map `Q Eₙ → Ωₛ Q Eₙ₊₁`. -/
noncomputable def qStructAdj (n : ℕ) : E.qLevel n ⟶ PtSSet.mapObj ptCircle (E.qLevel (n + 1)) :=
  colimit.desc (E.qDiagram n)
    { pt := PtSSet.mapObj ptCircle (E.qLevel (n + 1))
      ι := NatTrans.ofSequence (F := E.qDiagram n)
        (G := (Functor.const ℕ).obj (PtSSet.mapObj ptCircle (E.qLevel (n + 1))))
        (E.qLoopTerm n) (fun i =>
          (congrArg (· ≫ E.qLoopTerm n (i + 1)) (E.qDiagram_map_succ n i)).trans
            ((E.qTrans_qLoopTerm n i).trans (Category.comp_id _).symm)) }

lemma ι_qStructAdj (n i : ℕ) :
    colimit.ι (E.qDiagram n) i ≫ E.qStructAdj n = E.qLoopTerm n i :=
  colimit.ι_desc _ _

/-- The structure maps `Σ ∧ Q Eₙ → Q Eₙ₊₁`. -/
noncomputable def qσ (n : ℕ) : PtSSet.smash ptCircle (E.qLevel n) ⟶ E.qLevel (n + 1) :=
  (PtSSet.curryEquiv).symm (E.qStructAdj n)

/-- The spectrum `Q E`, with `(Q E)ₙ = colim_i Sing Ωⁱ |E_{n+i}|`. -/
noncomputable def qSpectrum : Spectrum.{u} where
  E := E.qLevel
  σ := E.qσ

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
