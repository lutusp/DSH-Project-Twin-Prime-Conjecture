-- Evidence file for REPORT.md §7 "err" claims. Compile with:
--   lake env lean .work/err_probes.lean   (capture stdout+stderr as err_probes output)
-- Each probe is labelled; expected outcomes are recorded in the report.
module
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

/- P1 (C6): `omega` with a bracketed hypothesis list. -/
example (h : (1 : ℕ) ≤ 2) : True := by omega [h]

/- P2 (C2): declaration-modifier order. Both orders compile? -/
noncomputable private def probe_c2a (x : ℝ) := x + 1
private noncomputable def probe_c2b (x : ℝ) := x + 1

/- P3 (C7): min/max atoms for omega vs linarith (ℕ). -/
example (x : ℕ) (h : min 2 x = 2) : 2 ≤ x := by omega
example (x : ℕ) (h : min 2 x = 2) : 2 ≤ x := by linarith

/- P4 (C8): cast of successor — defeq or not over ℝ? -/
example (m : ℕ) : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := rfl
example (m : ℕ) : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
  exact Nat.cast_add m 1

/- P5 (C4): `∏'` binder extends maximally right — `> 0` lands INSIDE the product body. -/
#check ∏' p : ℕ, (if p = p then (1 : ℝ) else (1 : ℝ)) > (0 : ℝ)

/- P6 (A14): `#print sorries` while a sorry exists in this file. -/
theorem probe_a14 : True := by sorry
#print sorries
