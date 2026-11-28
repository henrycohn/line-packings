module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box04.Bounds

/-! # Gram checks for row 27923 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram0_left.bind (run row27923Orientation.signs 32 0x329892b682b3b9839683b28386b263b2b982635282b132b1b231b321213063203210b175b2839283b152605232b150b1b781b281b231b031b0212130321071b5b15232b1b2312130321021b5b17532b1b28771b521b5b175b7818271))).map Grid.toRows)
private def box27923_4_gram1_run0 : Option (Grid 12) := box27923_4_gram1_run0Rows.map Grid.ofRows
private theorem box27923_4_gram1_run0_eq : (box27923_4_gram0_left.bind (run row27923Orientation.signs 32 0x329892b682b3b9839683b28386b263b2b982635282b132b1b231b321213063203210b175b2839283b152605232b150b1b781b281b231b031b0212130321071b5b15232b1b2312130321021b5b17532b1b28771b521b5b175b7818271)) = box27923_4_gram1_run0 := by decide +kernel

private def box27923_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_4_gram1_run0.bind (run row27923Orientation.signs 14 0x329892b682b3b9839683b28386b263b2b982635282b132b1b231b321))).map Grid.toRows)
private def box27923_4_gram1_run32 : Option (Grid 12) := box27923_4_gram1_run32Rows.map Grid.ofRows
private theorem box27923_4_gram1_run32_eq : (box27923_4_gram1_run0.bind (run row27923Orientation.signs 14 0x329892b682b3b9839683b28386b263b2b982635282b132b1b231b321)) = box27923_4_gram1_run32 := by decide +kernel

private theorem box27923_4_gram1_run : box27923_4_gram0_left.bind (run row27923Orientation.signs 46 0x329892b682b3b9839683b28386b263b2b982635282b132b1b231b321213063203210b175b2839283b152605232b150b1b781b281b231b031b0212130321071b5b15232b1b2312130321021b5b17532b1b28771b521b5b175b7818271) = box27923_4_gram1_run32 :=
  run_from_eq row27923Orientation.signs 32 14 0x329892b682b3b9839683b28386b263b2b982635282b132b1b231b321213063203210b175b2839283b152605232b150b1b781b281b231b031b0212130321071b5b15232b1b2312130321021b5b17532b1b28771b521b5b175b7818271 box27923_4_gram1_run0_eq (box27923_4_gram1_run32_eq)

def box27923_4_gram1 : Tree 12 := .close 46 0x329892b682b3b9839683b28386b263b2b982635282b132b1b231b321213063203210b175b2839283b152605232b150b1b781b281b231b031b0212130321071b5b15232b1b2312130321021b5b17532b1b28771b521b5b175b7818271
theorem box27923_4_gram1_checked : box27923_4_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box27923_4_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
