module

public import StableAdams.AlgebraicTopology.SimplicialSet.Join.Faces
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeEquiv
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.IntervalMapsPullback
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplices of the right mapping space of a suffix slice

An `n`-simplex `σ` of `Map^R_{Q_d}(u, v)` is a map `Δ[n + 1] ⋆ K → N_hc C` restricting to `d` on `K`,
constant at the cone `u` on `Δ[n] ⋆ K`, and equal to the cone `v` on `{n + 1} ⋆ K`. Its vertex objects are
`A` on the initial block, `P` at the vertex `n + 1` and `d_j` at the suffix vertices (`ob_σ`); its
interval system, transported to these objects, is `Sσ`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone OrdJoin MappingSpace

section LJdef

universe w

/-- The face complex `Δ[n + 1] ⋆ K`. -/
abbrev LJ {m : ℕ} (K : (Δ[m] : SSet.{w}).Subcomplex) (n : ℕ) : (Δ[n + 1 + 1 + m] : SSet.{w}).Subcomplex :=
  join (⊤ : (Δ[n + 1] : SSet.{w}).Subcomplex) K

end LJdef

variable {O : Type u} [EnrichedCategory SSet.{v} O] {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex}
  {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}

/-- The cone of a cone vertex, as a vertex of `Q_d`. -/
noncomputable abbrev xQ (g : (G K d A) _⦋0⦌) : (Q K d) _⦋0⦌ := (gToCone g).1

/-- **`Map^R_{Q_d}(u, v)`**. -/
noncomputable abbrev RM (uA : (G K d A) _⦋0⦌) (vP : (G K d P) _⦋0⦌) : SSet.{max u v} := RMap (xQ uA) (xQ vP)


variable {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌} {n : ℕ}

/-- The underlying map `Δ[n + 1] ⋆ K → N_hc C` of a simplex of `Map^R`. -/
abbrev φσ (σ : (RM uA vP).obj (op ⦋n⦌)) : (LJ K n : SSet.{max u v}) ⟶ hcNerve.{v, u} O := σ.1.1

lemma φσ_suf (σ : (RM uA vP).obj (op ⦋n⦌)) : sufIncl ⊤ K ≫ φσ σ = d := σ.1.2

lemma φσ_ini (σ : (RM uA vP).obj (op ⦋n⦌)) :
    jMap K (ini n) ≫ φσ σ = jMap K (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ (xQ uA).1 :=
  congrArg Subtype.val σ.2.1

lemma φσ_fin (σ : (RM uA vP).obj (op ⦋n⦌)) : jMap K (fin n) ≫ φσ σ = (xQ vP).1 :=
  congrArg Subtype.val σ.2.2

/-! ### The canonical vertex objects -/

lemma sv_bound {a : Fin (n + 1 + 1 + m + 1)} (h : ¬ a.val < n + 2) : a.val - (n + 2) < m + 1 := by omega

variable (K d A P) in
open scoped Classical in
/-- **The canonical objects**: `A` on the initial block, `P` at `n + 1`, `d_j` at the suffix vertex `j`. -/
noncomputable def Xc (n : ℕ) (a : Fin (n + 1 + 1 + m + 1)) : O :=
  if a.val < n + 1 then A else if h : a.val < n + 2 then P else
    if hj : stdSimplex.face {(⟨a.val - (n + 2), sv_bound h⟩ : Fin (m + 1))} ≤ K then ob K d _ hj else A

lemma Xc_pv {i : Fin (n + 1 + 1)} (hi : i ≠ Fin.last _) : Xc K d A P n (pv m i) = A := by
  have : i.val < n + 1 := by
    have := i.2; have : i.val ≠ n + 1 := fun e => hi (Fin.ext e); omega
  exact ite_eq_left this

lemma Xc_pv' {i : Fin (n + 1 + 1)} (hi : i.val < n + 1) : Xc K d A P n (pv m i) = A := ite_eq_left hi

lemma Xc_P : Xc K d A P n (pv m (Fin.last _)) = P := by
  unfold Xc
  rw [ite_eq_right (by simp [pv, OrdJoin.pre]), dite_eq_left (by simp [pv, OrdJoin.pre])]

lemma Xc_sv (j : Fin (m + 1)) (hj : stdSimplex.face {j} ≤ K) : Xc K d A P n (sv (n + 1) j) = ob K d j hj := by
  have h1 : ¬ (sv (n + 1) j : Fin (n + 1 + 1 + m + 1)).val < n + 1 := by simp [sv, OrdJoin.suf]; omega
  have h2 : ¬ (sv (n + 1) j : Fin (n + 1 + 1 + m + 1)).val < n + 2 := by simp [sv, OrdJoin.suf]
  have h3 : (⟨(sv (n + 1) j : Fin (n + 1 + 1 + m + 1)).val - (n + 2), sv_bound h2⟩ : Fin (m + 1)) = j :=
    Fin.ext (by simp [sv, OrdJoin.suf])
  unfold Xc
  rw [ite_eq_right h1, dite_eq_right h2, dite_eq_left (by rw [h3]; exact hj)]
  exact ob_congr h3 _ _

/-! ### Vertex objects of a simplex -/

lemma ini_apply (i : Fin (n + 1)) : (ini n).toOrderHom i = i.castSucc := congrFun Fin.succAbove_last i

lemma joinHom_pv {p r : ℕ} (g : ⦋p⦌ ⟶ ⦋r⦌) (i : Fin (p + 1)) :
    (joinHom m g).toOrderHom (pv m i) = pv m (g.toOrderHom i) := joinFun_pre _ i

lemma joinHom_sv {p r : ℕ} (g : ⦋p⦌ ⟶ ⦋r⦌) (j : Fin (m + 1)) :
    (joinHom m g).toOrderHom (sv p j) = sv r j := joinFun_suf _ j

lemma sufHom_apply {r : ℕ} (j : Fin (m + 1)) : (sufHom (m := m) r).toOrderHom j = sv r j := rfl

/-- **The vertex objects of a simplex of `Map^R` are the canonical objects.** -/
theorem ob_σ (σ : (RM uA vP).obj (op ⦋n⦌)) (a : Fin (n + 1 + 1 + m + 1)) (ha : stdSimplex.face {a} ≤ LJ K n) :
    ob (LJ K n) (φσ σ) a ha = Xc K d A P n a := by
  rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · by_cases hi : i = Fin.last _
    · subst hi
      rw [Xc_P]
      have e1 : pv m (Fin.last (n + 1)) = (joinHom m (fin n)).toOrderHom (pv m (0 : Fin 1)) := by
        rw [joinHom_pv]; rfl
      rw [ob_congr e1 ha (vert_pull (jMap_ι K (fin n)) (vert_pv (K := K) (0 : Fin 1))),
        ← ob_pullF (jMap_ι K (fin n)) (φσ σ) _ (vert_pv (K := K) (0 : Fin 1)),
        ob_map_congr (φσ_fin σ)]
      exact (gToCone vP).apex
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hi
      rw [Xc_pv hi]
      have e1 : pv m i'.castSucc = (joinHom m (ini n)).toOrderHom (pv m i') := by rw [joinHom_pv, ini_apply]
      rw [ob_congr e1 ha (vert_pull (jMap_ι K (ini n)) (vert_pv (K := K) i')),
        ← ob_pullF (jMap_ι K (ini n)) (φσ σ) _ (vert_pv (K := K) i'), ob_map_congr (φσ_ini σ),
        ob_pullF (jMap_ι K _) _ _ (vert_pv (K := K) i')]
      have e2 : (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (pv m i') = pv m (0 : Fin 1) := by
        rw [joinHom_pv]; rfl
      rw [ob_congr e2 _ (vert_pv (K := K) (0 : Fin 1))]
      exact (gToCone uA).apex
  · have hj : stdSimplex.face {j} ≤ K := vert_of_sv ha
    rw [Xc_sv j hj]
    rw [ob_congr (sufHom_apply (r := n + 1) j).symm ha (vert_pull (sufIncl_ι ⊤ K) hj),
      ← ob_pullF (sufIncl_ι ⊤ K) (φσ σ) j hj, ob_map_congr (φσ_suf σ)]

/-- **The interval system of a simplex of `Map^R`**, with the canonical vertex objects. -/
noncomputable def Sσ (σ : (RM uA vP).obj (op ⦋n⦌)) : ISys O (LJ K n) :=
  isysTr (ISys.ofMap (φσ σ)) (fun a _ => Xc K d A P n a) (ob_σ σ)

lemma Sσ_Φ_app (σ : (RM uA vP).obj (op ⦋n⦌)) (a b M h) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    ((Sσ σ).Φ a b M h).app U c =
      (eqToHom (homEq (ob_σ σ a h.va) (ob_σ σ b h.vb))).app U ((Iv (LJ K n) (φσ σ) a b M h).app U c) := rfl

end SufComma

end StableAdams.SectionedFibrationClassification
