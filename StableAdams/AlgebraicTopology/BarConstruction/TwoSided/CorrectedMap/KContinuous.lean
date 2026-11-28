module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CorrectedMap.CompactlyGenerated
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.SingularNerve
public import Mathlib.Tactic.Linter.Style
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CorrectedMap.CGWH
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Corrected maps of `KBar` two-sided bars with `k`-continuous object maps

Identical to `KCorr.KCorrData` except that the object map `φ` is only required to be continuous on
`k`-ifications (`k X → k X'`); this is exactly what the internal functor of two-sided categories
needs (its object and arrow spaces are `k`-products).

* **`KCorrK`**, `plain_φ`, **`KCorrK.functor`**, `idData`, **`comp`**, **`functor_comp`**,
  `functor_id`, `singNerveMap_comp_corr`, `singNerveMap_id_corr`: strict identity and composition;
* `ofKCorr`: every `KCorr.KCorrData` is a `KCorrK` with the same functor (`ofKCorr_functor`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification.KBar

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar.KCK

variable {X G Y X' G' Y' X'' G'' Y'' : Type u}
  [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [Monoid G]
  [TopologicalSpace X'] [TopologicalSpace G'] [TopologicalSpace Y'] [Monoid G']
  [TopologicalSpace X''] [TopologicalSpace G''] [TopologicalSpace Y''] [Monoid G'']

/-- **Corrected maps of two-sided bar data** (`KBar` convention). -/
structure KCorrK (α : KRightAction X G) (β : KLeftAction G Y) (α' : KRightAction X' G')
    (β' : KLeftAction G' Y') where
  φ : X → X'
  ψ : X → G → G'
  Q : X → Y → Y'
  continuous_φ : Continuous fun x : KSpace X => (show KSpace X' from φ (show X from x))
  continuous_ψ : Continuous fun p : KSpace (X × G) => ψ (show X × G from p).1 (show X × G from p).2
  continuous_Q : Continuous fun p : KSpace (X × Y) => Q (show X × Y from p).1 (show X × Y from p).2
  endpoint : ∀ x g, φ (α.act x g) = α'.act (φ x) (ψ x g)
  label_one : ∀ x, ψ x 1 = 1
  cocycle : ∀ x g h, ψ x (g * h) = ψ x g * ψ (α.act x g) h
  lastFace : ∀ x g y, Q x (β.act g y) = β'.act (ψ x g) (Q (α.act x g) y)

namespace KCorrK

variable {α : KRightAction X G} {β : KLeftAction G Y} {α' : KRightAction X' G'}
  {β' : KLeftAction G' Y'} {α'' : KRightAction X'' G''} {β'' : KLeftAction G'' Y''}

open StableAdams.SectionedFibrationClassification.CBar.CorrData (continuous_toKSpace_pair)

theorem plain_φ (D : KCorrK α β α' β') {Z : Type u} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    {g : Z → X} (hg : Continuous g) : Continuous fun z => D.φ (g z) :=
  continuous_kspace_val.comp (D.continuous_φ.comp ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff Z X _).1 hg))

theorem comp_aux (D : KCorrK α β α' β') (x : X) (a b : G) (y : Y) :
    ((D.φ x, D.ψ x (a * b), D.Q (α.act x (a * b)) y) : X' × (G' × Y')) =
      (D.φ x, D.ψ x a * D.ψ (α.act x a) b, D.Q (α.act (α.act x a) b) y) := by
  rw [D.cocycle, α.act_mul]

/-- **A corrected map is a continuous internal functor of two-sided categories.** -/
def functor (D : KCorrK α β α' β') : KArrowFunctor (α.twoSidedCat β) (α'.twoSidedCat β') where
  obMap o := show X' × Y' from (D.φ (show X × Y from o).1, D.Q (show X × Y from o).1 (show X × Y from o).2)
  morMap m := show X' × (G' × Y') from (D.φ (show X × (G × Y) from m).1,
    D.ψ (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1,
    D.Q (α.act (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1) (show X × (G × Y) from m).2.2)
  continuous_obMap := by
    show Continuous fun o : KSpace (X × Y) => (show KSpace (X' × Y') from
      (D.φ (show X × Y from o).1, D.Q (show X × Y from o).1 (show X × Y from o).2))
    have hv := continuous_kspace_val (Y := X × Y)
    exact continuous_toKSpace_pair (D.plain_φ (continuous_fst.comp hv)) D.continuous_Q
  continuous_morMap := by
    show Continuous fun m : KSpace (X × (G × Y)) => (show KSpace (X' × (G' × Y')) from
      (D.φ (show X × (G × Y) from m).1, D.ψ (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1,
        D.Q (α.act (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1) (show X × (G × Y) from m).2.2))
    have hv := continuous_kspace_val (Y := X × (G × Y))
    have h1 : Continuous fun m : KSpace (X × (G × Y)) => (show X × (G × Y) from m).1 := continuous_fst.comp hv
    have h21 : Continuous fun m : KSpace (X × (G × Y)) => (show X × (G × Y) from m).2.1 :=
      continuous_fst.comp (continuous_snd.comp hv)
    have h22 : Continuous fun m : KSpace (X × (G × Y)) => (show X × (G × Y) from m).2.2 :=
      continuous_snd.comp (continuous_snd.comp hv)
    have hψ := D.continuous_ψ.comp (continuous_toKSpace_pair h1 h21)
    have hα := α.continuous_act.comp (continuous_toKSpace_pair h1 h21)
    have hQ := D.continuous_Q.comp (continuous_toKSpace_pair hα h22)
    exact continuous_toKSpace_pair (D.plain_φ h1) (hψ.prodMk hQ)
  src_morMap m := by
    change ((D.φ _, β'.act (D.ψ _ _) (D.Q _ _)) : X' × Y') = (D.φ _, D.Q _ (β.act _ _))
    rw [D.lastFace]; rfl
  tgt_morMap m := by
    change ((α'.act (D.φ _) (D.ψ _ _), D.Q _ _) : X' × Y') = (D.φ (α.act _ _), D.Q _ _)
    rw [D.endpoint]; rfl
  morMap_ident o := by
    change ((D.φ _, D.ψ _ 1, D.Q (α.act _ 1) _) : X' × (G' × Y')) = (D.φ _, 1, D.Q _ _)
    rw [D.label_one, α.act_one]; rfl
  morMap_comp f g h := by
    have h1 : α.act (show X × (G × Y) from f).1 (show X × (G × Y) from f).2.1 = (show X × (G × Y) from g).1 :=
      congrArg (fun o : X × Y => o.1) h
    refine (D.comp_aux (show X × (G × Y) from f).1 (show X × (G × Y) from f).2.1
      (show X × (G × Y) from g).2.1 (show X × (G × Y) from g).2.2).trans ?_
    exact congrArg (fun z : X => ((D.φ (show X × (G × Y) from f).1,
      D.ψ (show X × (G × Y) from f).1 (show X × (G × Y) from f).2.1 * D.ψ z (show X × (G × Y) from g).2.1,
      D.Q (α.act z (show X × (G × Y) from g).2.1) (show X × (G × Y) from g).2.2) : X' × (G' × Y'))) h1

/-- The identity corrected map. -/
def idData (α : KRightAction X G) (β : KLeftAction G Y) : KCorrK α β α β where
  φ x := x
  ψ _ g := g
  Q _ y := y
  continuous_φ := continuous_id
  continuous_ψ := continuous_snd.comp continuous_kspace_val
  continuous_Q := continuous_snd.comp continuous_kspace_val
  endpoint _ _ := rfl
  label_one _ := rfl
  cocycle _ _ _ := rfl
  lastFace _ _ _ := rfl

/-- **The composite of corrected maps.** -/
def comp (D₂ : KCorrK α' β' α'' β'') (D₁ : KCorrK α β α' β') : KCorrK α β α'' β'' where
  φ x := D₂.φ (D₁.φ x)
  ψ x g := D₂.ψ (D₁.φ x) (D₁.ψ x g)
  Q x y := D₂.Q (D₁.φ x) (D₁.Q x y)
  continuous_φ := D₂.continuous_φ.comp D₁.continuous_φ
  continuous_ψ := D₂.continuous_ψ.comp (continuous_toKSpace_pair
    (D₁.plain_φ (continuous_fst.comp continuous_kspace_val)) D₁.continuous_ψ)
  continuous_Q := D₂.continuous_Q.comp (continuous_toKSpace_pair
    (D₁.plain_φ (continuous_fst.comp continuous_kspace_val)) D₁.continuous_Q)
  endpoint x g := by
    rw [D₁.endpoint, D₂.endpoint]
  label_one x := by
    rw [D₁.label_one, D₂.label_one]
  cocycle x g h := by
    rw [D₁.cocycle, D₂.cocycle, ← D₁.endpoint]
  lastFace x g y := by
    rw [D₁.lastFace, D₂.lastFace, ← D₁.endpoint]

/-- **Strict composition on objects.** -/
theorem functor_comp_obMap (D₂ : KCorrK α' β' α'' β'') (D₁ : KCorrK α β α' β') (o : (α.twoSidedCat β).Ob) :
    (comp D₂ D₁).functor.obMap o = D₂.functor.obMap (D₁.functor.obMap o) := rfl

/-- **Strict composition on arrows** (the terminal-vertex correction composes). -/
theorem functor_comp_morMap (D₂ : KCorrK α' β' α'' β'') (D₁ : KCorrK α β α' β')
    (m : (α.twoSidedCat β).Mor) :
    (comp D₂ D₁).functor.morMap m = D₂.functor.morMap (D₁.functor.morMap m) :=
  congrArg (fun z : X' => ((D₂.φ (D₁.φ (show X × (G × Y) from m).1),
    D₂.ψ (D₁.φ (show X × (G × Y) from m).1) (D₁.ψ (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1),
    D₂.Q z (D₁.Q (α.act (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1)
      (show X × (G × Y) from m).2.2)) : X'' × (G'' × Y'')))
    (D₁.endpoint (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1)

/-- The identity corrected map gives the identity on objects and arrows. -/
theorem functor_id_obMap (o : (α.twoSidedCat β).Ob) : (idData α β).functor.obMap o = o := rfl

theorem functor_id_morMap (m : (α.twoSidedCat β).Mor) : (idData α β).functor.morMap m = m := rfl

theorem functor_ext {A B : KArrowCat.{u}} {F F' : KArrowFunctor A B} (hob : F.obMap = F'.obMap)
    (hmor : F.morMap = F'.morMap) : F = F' := by
  cases F; cases F'; cases hob; cases hmor; rfl

/-- **Strict composition of the induced functors.** -/
theorem functor_comp (D₂ : KCorrK α' β' α'' β'') (D₁ : KCorrK α β α' β') :
    (comp D₂ D₁).functor = D₁.functor.comp D₂.functor :=
  functor_ext (funext fun o => functor_comp_obMap D₂ D₁ o) (funext fun m => functor_comp_morMap D₂ D₁ m)

/-- **The identity corrected map induces the identity functor.** -/
theorem functor_id : (idData α β).functor = KArrowFunctor.id _ := rfl

/-- **Strict composition on singular two-sided bars.** -/
theorem singNerveMap_comp_corr (D₂ : KCorrK α' β' α'' β'') (D₁ : KCorrK α β α' β') :
    (comp D₂ D₁).functor.singNerveMap = D₁.functor.singNerveMap ≫ D₂.functor.singNerveMap := by
  rw [functor_comp]; exact KArrowFunctor.singNerveMap_comp _ _

/-- **Identity on singular two-sided bars.** -/
theorem singNerveMap_id_corr : (idData α β).functor.singNerveMap = 𝟙 _ := by
  rw [functor_id]; exact KArrowFunctor.singNerveMap_id

/-- Every `KCorrData` (plainly continuous object map) is a `KCorrK`. -/
def ofKCorr (D : StableAdams.SectionedFibrationClassification.CBar.KCorr.KCorrData α β α' β') : KCorrK α β α' β' where
  φ := D.φ
  ψ := D.ψ
  Q := D.Q
  continuous_φ := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace X) X' _).1
    (D.continuous_φ.comp continuous_kspace_val)
  continuous_ψ := D.continuous_ψ
  continuous_Q := D.continuous_Q
  endpoint := D.endpoint
  label_one := D.label_one
  cocycle := D.cocycle
  lastFace := D.lastFace

theorem ofKCorr_functor (D : StableAdams.SectionedFibrationClassification.CBar.KCorr.KCorrData α β α' β') : (ofKCorr D).functor = D.functor := rfl

end KCorrK

end StableAdams.SectionedFibrationClassification.CBar.KCK
