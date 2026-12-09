import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Ring.Real

open scoped BigOperators Matrix

/-- A fort is nonempty and no vertex outside it has exactly one neighbor in it. -/
def MojallalQ61.IsFort {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) : Prop :=
  F.Nonempty ∧ ∀ v ∉ F, ((Finset.univ.filter (G.Adj v)) ∩ F).card ≠ 1

/-- Feasible weights for the fort-cover linear program in equation (2.1). -/
def MojallalQ61.FeasibleWeight {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ F, MojallalQ61.IsFort G F → 1 ≤ ∑ v ∈ F, w v

/-- The infimum of feasible total weights is the attained LP minimum. -/
noncomputable def MojallalQ61.fractionalZeroForcing {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf {z | ∃ w : V → ℝ, MojallalQ61.FeasibleWeight G w ∧ z = ∑ v, w v}

/-- Real symmetric matrices with exact off-diagonal edge support. -/
def MojallalQ61.SymGraphMatrices {V : Type} (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {A | A.IsSymm ∧ ∀ u v : V, u ≠ v → (A u v ≠ 0 ↔ G.Adj u v)}

/-- Real dimension of the right kernel. -/
noncomputable def MojallalQ61.matrixNullity {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker A.mulVecLin)

/-- The supremum of the nonempty, bounded set of nullities is its maximum. -/
noncomputable def MojallalQ61.maxSymNullity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  sSup (MojallalQ61.matrixNullity '' MojallalQ61.SymGraphMatrices G)

/-- Mojallal, Question 6.1. -/
def wishpool_target_prop : Prop :=
  ∀ L : ℝ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.Connected ∧
      L < MojallalQ61.fractionalZeroForcing G - (MojallalQ61.maxSymNullity G : ℝ)
