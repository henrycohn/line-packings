module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30388 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30388_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30388Pattern row30388Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box30388_3_start : Option (Grid 12) := box30388_3_startRows.map Grid.ofRows
private theorem box30388_3_start_eq : (some (angleStart row30388Pattern row30388Cuts (207482242207841, 208221114021707))) = box30388_3_start := by decide +kernel

private def box30388_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_3_start.bind (run row30388Orientation.signs 32 0x327090a370a3a043a762408180434081a2102195a043804340819276a1949184318440a3a0939043804376b965b943a943a891a8b597ba96b2767695a793a0839273))).map Grid.toRows)
private def box30388_3_gram0_run0 : Option (Grid 12) := box30388_3_gram0_run0Rows.map Grid.ofRows
private theorem box30388_3_gram0_run0_eq : (box30388_3_start.bind (run row30388Orientation.signs 32 0x327090a370a3a043a762408180434081a2102195a043804340819276a1949184318440a3a0939043804376b965b943a943a891a8b597ba96b2767695a793a0839273)) = box30388_3_gram0_run0 := by decide +kernel

private def box30388_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_3_gram0_run0.bind (run row30388Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30388_3_gram0_run32 : Option (Grid 12) := box30388_3_gram0_run32Rows.map Grid.ofRows
private theorem box30388_3_gram0_run32_eq : (box30388_3_gram0_run0.bind (run row30388Orientation.signs 1 0x3270)) = box30388_3_gram0_run32 := by decide +kernel

private theorem box30388_3_gram0_run : box30388_3_start.bind (run row30388Orientation.signs 33 0x327090a370a3a043a762408180434081a2102195a043804340819276a1949184318440a3a0939043804376b965b943a943a891a8b597ba96b2767695a793a0839273) = box30388_3_gram0_run32 :=
  run_from_eq row30388Orientation.signs 32 1 0x327090a370a3a043a762408180434081a2102195a043804340819276a1949184318440a3a0939043804376b965b943a943a891a8b597ba96b2767695a793a0839273 box30388_3_gram0_run0_eq (box30388_3_gram0_run32_eq)

private def box30388_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_3_gram0_run32 0 0 2 10 (-158784293573206) false).map Grid.toRows)
private def box30388_3_gram0_left : Option (Grid 12) := box30388_3_gram0_leftRows.map Grid.ofRows
private theorem box30388_3_gram0_left_eq : splitChild? row30388Orientation.signs box30388_3_gram0_run32 0 0 2 10 (-158784293573206) false = box30388_3_gram0_left := by decide +kernel

private def box30388_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_3_gram0_run32 0 0 2 10 (-158784293573206) true).map Grid.toRows)
private def box30388_3_gram0_right : Option (Grid 12) := box30388_3_gram0_rightRows.map Grid.ofRows
private theorem box30388_3_gram0_right_eq : splitChild? row30388Orientation.signs box30388_3_gram0_run32 0 0 2 10 (-158784293573206) true = box30388_3_gram0_right := by decide +kernel

private def box30388_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_3_gram0_left.bind (run row30388Orientation.signs 2 0xa276a762))).map Grid.toRows)
private def box30388_3_gram1_run0 : Option (Grid 12) := box30388_3_gram1_run0Rows.map Grid.ofRows
private theorem box30388_3_gram1_run0_eq : (box30388_3_gram0_left.bind (run row30388Orientation.signs 2 0xa276a762)) = box30388_3_gram1_run0 := by decide +kernel

private theorem box30388_3_gram1_run : box30388_3_gram0_left.bind (run row30388Orientation.signs 2 0xa276a762) = box30388_3_gram1_run0 :=
  box30388_3_gram1_run0_eq

def box30388_3_gram1 : Tree 12 := .close 2 0xa276a762
private theorem box30388_3_gram1_checked : box30388_3_gram1.checkToFrom row30388Orientation.signs (fun _ => false) box30388_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box30388_3_gram1_run (by decide +kernel)

private def box30388_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_3_gram0_right.bind (run row30388Orientation.signs 32 0x42b7b2a672a67285ba84b8738743a243824374b2b372423132a042b732b7b2a6a2767285b3a487a3ba73a24382432143a762423132a0b3a442a3ba73a243423132a021a03240a276b3a442a3a7837483ba7332408796b3a442a3ba7386a1324061a7b3a442a371a3ba72a7626152423121a03270a210b29621a370a36592a762a2109210a27621a3))).map Grid.toRows)
private def box30388_3_gram2_run0 : Option (Grid 12) := box30388_3_gram2_run0Rows.map Grid.ofRows
private theorem box30388_3_gram2_run0_eq : (box30388_3_gram0_right.bind (run row30388Orientation.signs 32 0x42b7b2a672a67285ba84b8738743a243824374b2b372423132a042b732b7b2a6a2767285b3a487a3ba73a24382432143a762423132a0b3a442a3ba73a243423132a021a03240a276b3a442a3a7837483ba7332408796b3a442a3ba7386a1324061a7b3a442a371a3ba72a7626152423121a03270a210b29621a370a36592a762a2109210a27621a3)) = box30388_3_gram2_run0 := by decide +kernel

private def box30388_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_3_gram2_run0.bind (run row30388Orientation.signs 32 0x42b7b2a672a67285ba84b8738743a243824374b2b372423132a042b732b7b2a6a2767285b3a487a3ba73a24382432143a762423132a0b3a442a3ba73a243423132a021a03240a276))).map Grid.toRows)
private def box30388_3_gram2_run32 : Option (Grid 12) := box30388_3_gram2_run32Rows.map Grid.ofRows
private theorem box30388_3_gram2_run32_eq : (box30388_3_gram2_run0.bind (run row30388Orientation.signs 32 0x42b7b2a672a67285ba84b8738743a243824374b2b372423132a042b732b7b2a6a2767285b3a487a3ba73a24382432143a762423132a0b3a442a3ba73a243423132a021a03240a276)) = box30388_3_gram2_run32 := by decide +kernel

private def box30388_3_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_3_gram2_run32.bind (run row30388Orientation.signs 4 0x42b7b2a672a67285))).map Grid.toRows)
private def box30388_3_gram2_run64 : Option (Grid 12) := box30388_3_gram2_run64Rows.map Grid.ofRows
private theorem box30388_3_gram2_run64_eq : (box30388_3_gram2_run32.bind (run row30388Orientation.signs 4 0x42b7b2a672a67285)) = box30388_3_gram2_run64 := by decide +kernel

private theorem box30388_3_gram2_run : box30388_3_gram0_right.bind (run row30388Orientation.signs 68 0x42b7b2a672a67285ba84b8738743a243824374b2b372423132a042b732b7b2a6a2767285b3a487a3ba73a24382432143a762423132a0b3a442a3ba73a243423132a021a03240a276b3a442a3a7837483ba7332408796b3a442a3ba7386a1324061a7b3a442a371a3ba72a7626152423121a03270a210b29621a370a36592a762a2109210a27621a3) = box30388_3_gram2_run64 :=
  run_from_eq row30388Orientation.signs 32 36 0x42b7b2a672a67285ba84b8738743a243824374b2b372423132a042b732b7b2a6a2767285b3a487a3ba73a24382432143a762423132a0b3a442a3ba73a243423132a021a03240a276b3a442a3a7837483ba7332408796b3a442a3ba7386a1324061a7b3a442a371a3ba72a7626152423121a03270a210b29621a370a36592a762a2109210a27621a3 box30388_3_gram2_run0_eq (run_from_eq row30388Orientation.signs 32 4 0x42b7b2a672a67285ba84b8738743a243824374b2b372423132a042b732b7b2a6a2767285b3a487a3ba73a24382432143a762423132a0b3a442a3ba73a243423132a021a03240a276 box30388_3_gram2_run32_eq (box30388_3_gram2_run64_eq))

def box30388_3_gram2 : Tree 12 := .close 68 0x42b7b2a672a67285ba84b8738743a243824374b2b372423132a042b732b7b2a6a2767285b3a487a3ba73a24382432143a762423132a0b3a442a3ba73a243423132a021a03240a276b3a442a3a7837483ba7332408796b3a442a3ba7386a1324061a7b3a442a371a3ba72a7626152423121a03270a210b29621a370a36592a762a2109210a27621a3
private theorem box30388_3_gram2_checked : box30388_3_gram2.checkToFrom row30388Orientation.signs (fun _ => false) box30388_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box30388_3_gram2_run (by decide +kernel)

def box30388_3_gram0 : Tree 12 := .split 33 0x327090a370a3a043a762408180434081a2102195a043804340819276a1949184318440a3a0939043804376b965b943a943a891a8b597ba96b2767695a793a0839273 2 10 (-158784293573206) box30388_3_gram1 box30388_3_gram2
private theorem box30388_3_gram0_checked : box30388_3_gram0.checkToFrom row30388Orientation.signs (fun _ => false) box30388_3_start = true :=
  Tree.checkToFrom_split_eq box30388_3_gram0_run box30388_3_gram0_left_eq box30388_3_gram0_right_eq box30388_3_gram1_checked box30388_3_gram2_checked

def box30388_3 : CoherenceTree 12 := .box box30388_3_gram0

theorem box30388_3_checked : box30388_3.withAngles row30388Pattern row30388Orientation.signs row30388Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30388Pattern) (s := row30388Orientation.signs) (cuts := row30388Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box30388_3_gram0)
    box30388_3_start_eq box30388_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
