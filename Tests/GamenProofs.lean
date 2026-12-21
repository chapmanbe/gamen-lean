import Tests.ManyValued
import GamenProofs.Bridge
import GamenProofs.WellFormed
import GamenProofs.NNF

/-!
# Axiom audit and checks for `GamenProofs`

Every theorem in `GamenProofs/` is listed here under `#assert_kernel_only`
(defined in `Tests/ManyValued.lean`): the build fails unless the theorem
depends only on `propext`, `Quot.sound` and `Classical.choice`. That
rejects `sorryAx` and the axioms `native_decide` introduces.

When a theorem is added to `GamenProofs/`, add its name here.
-/

namespace GamenProofsTests

open Gamen GamenProofs

#assert_kernel_only
  -- Spec
  holds_iff_abbrev holds_implies
  -- Bridge
  allM_correct anyM_correct satisfies_correct satisfies_eq_true_iff isTrueIn_correct
  -- WellFormed
  forIn_ok_all foldl_insert_succ mkFrame_wellFormed mkModel_wellFormed
  -- NNF
  nnf_basic_and_holds isBasic_toNNF isBasic_pushNeg holds_toNNF holds_pushNeg satisfies_toNNF

-- `isBasic` is B&D Definition 1.2 plus `↔`, and nothing else.
#guard (Formula.box (.implies (.atom "p") (.diamond (.atom "q")))).isBasic
#guard (Formula.iff (.atom "p") (.atom "q")).isBasic
#guard !(Formula.futureBox (.atom "p")).isBasic
#guard !(Formula.knowledge "a" (.atom "p")).isBasic
#guard !(Formula.stit "a" (.atom "p")).isBasic
#guard !(Formula.and (.atom "p") (.next (.atom "q"))).isBasic

end GamenProofsTests
