module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17160 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17160_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17160Pattern row17160Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box17160_10_start : Option (Grid 12) := box17160_10_startRows.map Grid.ofRows
private theorem box17160_10_start_eq : (some (angleStart row17160Pattern row17160Cuts (208959985835573, 209329421742506))) = box17160_10_start := by decide +kernel

private def box17160_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_10_start.bind (run row17160Orientation.signs 2 0x61848264))).map Grid.toRows)
private def box17160_10_gram0_run0 : Option (Grid 12) := box17160_10_gram0_run0Rows.map Grid.ofRows
private theorem box17160_10_gram0_run0_eq : (box17160_10_start.bind (run row17160Orientation.signs 2 0x61848264)) = box17160_10_gram0_run0 := by decide +kernel

private theorem box17160_10_gram0_run : box17160_10_start.bind (run row17160Orientation.signs 2 0x61848264) = box17160_10_gram0_run0 :=
  box17160_10_gram0_run0_eq

private def box17160_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_10_gram0_run0 0 0 4 7 (-133202044065257) false).map Grid.toRows)
private def box17160_10_gram0_left : Option (Grid 12) := box17160_10_gram0_leftRows.map Grid.ofRows
private theorem box17160_10_gram0_left_eq : splitChild? row17160Orientation.signs box17160_10_gram0_run0 0 0 4 7 (-133202044065257) false = box17160_10_gram0_left := by decide +kernel

private def box17160_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_10_gram0_run0 0 0 4 7 (-133202044065257) true).map Grid.toRows)
private def box17160_10_gram0_right : Option (Grid 12) := box17160_10_gram0_rightRows.map Grid.ofRows
private theorem box17160_10_gram0_right_eq : splitChild? row17160Orientation.signs box17160_10_gram0_run0 0 0 4 7 (-133202044065257) true = box17160_10_gram0_right := by decide +kernel

private theorem box17160_10_gram1_run : box17160_10_gram0_left.bind (run row17160Orientation.signs 0 0x0) = box17160_10_gram0_left :=
  run_from_zero row17160Orientation.signs 0 box17160_10_gram0_left

private def box17160_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_10_gram0_left 0 0 4 7 (-171265732903882) false).map Grid.toRows)
private def box17160_10_gram1_left : Option (Grid 12) := box17160_10_gram1_leftRows.map Grid.ofRows
private theorem box17160_10_gram1_left_eq : splitChild? row17160Orientation.signs box17160_10_gram0_left 0 0 4 7 (-171265732903882) false = box17160_10_gram1_left := by decide +kernel

private def box17160_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_10_gram0_left 0 0 4 7 (-171265732903882) true).map Grid.toRows)
private def box17160_10_gram1_right : Option (Grid 12) := box17160_10_gram1_rightRows.map Grid.ofRows
private theorem box17160_10_gram1_right_eq : splitChild? row17160Orientation.signs box17160_10_gram0_left 0 0 4 7 (-171265732903882) true = box17160_10_gram1_right := by decide +kernel

private def box17160_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_10_gram1_left.bind (run row17160Orientation.signs 2 0xa276a674))).map Grid.toRows)
private def box17160_10_gram2_run0 : Option (Grid 12) := box17160_10_gram2_run0Rows.map Grid.ofRows
private theorem box17160_10_gram2_run0_eq : (box17160_10_gram1_left.bind (run row17160Orientation.signs 2 0xa276a674)) = box17160_10_gram2_run0 := by decide +kernel

private theorem box17160_10_gram2_run : box17160_10_gram1_left.bind (run row17160Orientation.signs 2 0xa276a674) = box17160_10_gram2_run0 :=
  box17160_10_gram2_run0_eq

private def box17160_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_10_gram2_run0 0 0 4 7 (-190297577323194) false).map Grid.toRows)
private def box17160_10_gram2_left : Option (Grid 12) := box17160_10_gram2_leftRows.map Grid.ofRows
private theorem box17160_10_gram2_left_eq : splitChild? row17160Orientation.signs box17160_10_gram2_run0 0 0 4 7 (-190297577323194) false = box17160_10_gram2_left := by decide +kernel

private def box17160_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_10_gram2_run0 0 0 4 7 (-190297577323194) true).map Grid.toRows)
private def box17160_10_gram2_right : Option (Grid 12) := box17160_10_gram2_rightRows.map Grid.ofRows
private theorem box17160_10_gram2_right_eq : splitChild? row17160Orientation.signs box17160_10_gram2_run0 0 0 4 7 (-190297577323194) true = box17160_10_gram2_right := by decide +kernel

private def box17160_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_10_gram2_left.bind (run row17160Orientation.signs 32 0x86ba65b7b89797b6b975756265b797b6b975756265b7756265b77562654287a165b742b587a2756282a1214065b7b276a276b6a4a16471646542b84140212140a6b7b1a64276b7a461a4a6748764))).map Grid.toRows)
private def box17160_10_gram3_run0 : Option (Grid 12) := box17160_10_gram3_run0Rows.map Grid.ofRows
private theorem box17160_10_gram3_run0_eq : (box17160_10_gram2_left.bind (run row17160Orientation.signs 32 0x86ba65b7b89797b6b975756265b797b6b975756265b7756265b77562654287a165b742b587a2756282a1214065b7b276a276b6a4a16471646542b84140212140a6b7b1a64276b7a461a4a6748764)) = box17160_10_gram3_run0 := by decide +kernel

private def box17160_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_10_gram3_run0.bind (run row17160Orientation.signs 7 0x86ba65b7b89797b6b975756265b7))).map Grid.toRows)
private def box17160_10_gram3_run32 : Option (Grid 12) := box17160_10_gram3_run32Rows.map Grid.ofRows
private theorem box17160_10_gram3_run32_eq : (box17160_10_gram3_run0.bind (run row17160Orientation.signs 7 0x86ba65b7b89797b6b975756265b7)) = box17160_10_gram3_run32 := by decide +kernel

private theorem box17160_10_gram3_run : box17160_10_gram2_left.bind (run row17160Orientation.signs 39 0x86ba65b7b89797b6b975756265b797b6b975756265b7756265b77562654287a165b742b587a2756282a1214065b7b276a276b6a4a16471646542b84140212140a6b7b1a64276b7a461a4a6748764) = box17160_10_gram3_run32 :=
  run_from_eq row17160Orientation.signs 32 7 0x86ba65b7b89797b6b975756265b797b6b975756265b7756265b77562654287a165b742b587a2756282a1214065b7b276a276b6a4a16471646542b84140212140a6b7b1a64276b7a461a4a6748764 box17160_10_gram3_run0_eq (box17160_10_gram3_run32_eq)

private def box17160_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_10_gram3_run32 0 0 4 7 (-199813499532850) false).map Grid.toRows)
private def box17160_10_gram3_left : Option (Grid 12) := box17160_10_gram3_leftRows.map Grid.ofRows
private theorem box17160_10_gram3_left_eq : splitChild? row17160Orientation.signs box17160_10_gram3_run32 0 0 4 7 (-199813499532850) false = box17160_10_gram3_left := by decide +kernel

private def box17160_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_10_gram3_run32 0 0 4 7 (-199813499532850) true).map Grid.toRows)
private def box17160_10_gram3_right : Option (Grid 12) := box17160_10_gram3_rightRows.map Grid.ofRows
private theorem box17160_10_gram3_right_eq : splitChild? row17160Orientation.signs box17160_10_gram3_run32 0 0 4 7 (-199813499532850) true = box17160_10_gram3_right := by decide +kernel

private def box17160_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_10_gram3_left.bind (run row17160Orientation.signs 4 0x427642b5b2a4a274))).map Grid.toRows)
private def box17160_10_gram4_run0 : Option (Grid 12) := box17160_10_gram4_run0Rows.map Grid.ofRows
private theorem box17160_10_gram4_run0_eq : (box17160_10_gram3_left.bind (run row17160Orientation.signs 4 0x427642b5b2a4a274)) = box17160_10_gram4_run0 := by decide +kernel

private theorem box17160_10_gram4_run : box17160_10_gram3_left.bind (run row17160Orientation.signs 4 0x427642b5b2a4a274) = box17160_10_gram4_run0 :=
  box17160_10_gram4_run0_eq

def box17160_10_gram4 : Tree 12 := .close 4 0x427642b5b2a4a274
private theorem box17160_10_gram4_checked : box17160_10_gram4.checkToFrom row17160Orientation.signs (fun _ => false) box17160_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box17160_10_gram4_run (by decide +kernel)

private def box17160_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_10_gram3_right.bind (run row17160Orientation.signs 15 0x816484ba61a8b8a7b89797b681a6a186b975b7a4b6a461a4a67487647562))).map Grid.toRows)
private def box17160_10_gram5_run0 : Option (Grid 12) := box17160_10_gram5_run0Rows.map Grid.ofRows
private theorem box17160_10_gram5_run0_eq : (box17160_10_gram3_right.bind (run row17160Orientation.signs 15 0x816484ba61a8b8a7b89797b681a6a186b975b7a4b6a461a4a67487647562)) = box17160_10_gram5_run0 := by decide +kernel

private theorem box17160_10_gram5_run : box17160_10_gram3_right.bind (run row17160Orientation.signs 15 0x816484ba61a8b8a7b89797b681a6a186b975b7a4b6a461a4a67487647562) = box17160_10_gram5_run0 :=
  box17160_10_gram5_run0_eq

def box17160_10_gram5 : Tree 12 := .close 15 0x816484ba61a8b8a7b89797b681a6a186b975b7a4b6a461a4a67487647562
private theorem box17160_10_gram5_checked : box17160_10_gram5.checkToFrom row17160Orientation.signs (fun _ => false) box17160_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box17160_10_gram5_run (by decide +kernel)

def box17160_10_gram3 : Tree 12 := .split 39 0x86ba65b7b89797b6b975756265b797b6b975756265b7756265b77562654287a165b742b587a2756282a1214065b7b276a276b6a4a16471646542b84140212140a6b7b1a64276b7a461a4a6748764 4 7 (-199813499532850) box17160_10_gram4 box17160_10_gram5
private theorem box17160_10_gram3_checked : box17160_10_gram3.checkToFrom row17160Orientation.signs (fun _ => false) box17160_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box17160_10_gram3_run box17160_10_gram3_left_eq box17160_10_gram3_right_eq box17160_10_gram4_checked box17160_10_gram5_checked

private def box17160_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_10_gram2_right.bind (run row17160Orientation.signs 10 0x42b5b2a4a27442b5b2a4a27442b5b2a4a2744276))).map Grid.toRows)
private def box17160_10_gram6_run0 : Option (Grid 12) := box17160_10_gram6_run0Rows.map Grid.ofRows
private theorem box17160_10_gram6_run0_eq : (box17160_10_gram2_right.bind (run row17160Orientation.signs 10 0x42b5b2a4a27442b5b2a4a27442b5b2a4a2744276)) = box17160_10_gram6_run0 := by decide +kernel

private theorem box17160_10_gram6_run : box17160_10_gram2_right.bind (run row17160Orientation.signs 10 0x42b5b2a4a27442b5b2a4a27442b5b2a4a2744276) = box17160_10_gram6_run0 :=
  box17160_10_gram6_run0_eq

def box17160_10_gram6 : Tree 12 := .close 10 0x42b5b2a4a27442b5b2a4a27442b5b2a4a2744276
private theorem box17160_10_gram6_checked : box17160_10_gram6.checkToFrom row17160Orientation.signs (fun _ => false) box17160_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box17160_10_gram6_run (by decide +kernel)

def box17160_10_gram2 : Tree 12 := .split 2 0xa276a674 4 7 (-190297577323194) box17160_10_gram3 box17160_10_gram6
private theorem box17160_10_gram2_checked : box17160_10_gram2.checkToFrom row17160Orientation.signs (fun _ => false) box17160_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box17160_10_gram2_run box17160_10_gram2_left_eq box17160_10_gram2_right_eq box17160_10_gram3_checked box17160_10_gram6_checked

private def box17160_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_10_gram1_right.bind (run row17160Orientation.signs 32 0x427642b5b2a4a264a67274a6a27642b5b2a4a672a642a27642b5a672a642b276a276b6a4a672a642a276a672a642a276a672a642a276a672a642a2764276b7a4a674))).map Grid.toRows)
private def box17160_10_gram7_run0 : Option (Grid 12) := box17160_10_gram7_run0Rows.map Grid.ofRows
private theorem box17160_10_gram7_run0_eq : (box17160_10_gram1_right.bind (run row17160Orientation.signs 32 0x427642b5b2a4a264a67274a6a27642b5b2a4a672a642a27642b5a672a642b276a276b6a4a672a642a276a672a642a276a672a642a276a672a642a2764276b7a4a674)) = box17160_10_gram7_run0 := by decide +kernel

private def box17160_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_10_gram7_run0.bind (run row17160Orientation.signs 1 0x4276))).map Grid.toRows)
private def box17160_10_gram7_run32 : Option (Grid 12) := box17160_10_gram7_run32Rows.map Grid.ofRows
private theorem box17160_10_gram7_run32_eq : (box17160_10_gram7_run0.bind (run row17160Orientation.signs 1 0x4276)) = box17160_10_gram7_run32 := by decide +kernel

private theorem box17160_10_gram7_run : box17160_10_gram1_right.bind (run row17160Orientation.signs 33 0x427642b5b2a4a264a67274a6a27642b5b2a4a672a642a27642b5a672a642b276a276b6a4a672a642a276a672a642a276a672a642a276a672a642a2764276b7a4a674) = box17160_10_gram7_run32 :=
  run_from_eq row17160Orientation.signs 32 1 0x427642b5b2a4a264a67274a6a27642b5b2a4a672a642a27642b5a672a642b276a276b6a4a672a642a276a672a642a276a672a642a276a672a642a2764276b7a4a674 box17160_10_gram7_run0_eq (box17160_10_gram7_run32_eq)

def box17160_10_gram7 : Tree 12 := .close 33 0x427642b5b2a4a264a67274a6a27642b5b2a4a672a642a27642b5a672a642b276a276b6a4a672a642a276a672a642a276a672a642a276a672a642a2764276b7a4a674
private theorem box17160_10_gram7_checked : box17160_10_gram7.checkToFrom row17160Orientation.signs (fun _ => false) box17160_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box17160_10_gram7_run (by decide +kernel)

def box17160_10_gram1 : Tree 12 := .split 0 0x0 4 7 (-171265732903882) box17160_10_gram2 box17160_10_gram7
private theorem box17160_10_gram1_checked : box17160_10_gram1.checkToFrom row17160Orientation.signs (fun _ => false) box17160_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box17160_10_gram1_run box17160_10_gram1_left_eq box17160_10_gram1_right_eq box17160_10_gram2_checked box17160_10_gram7_checked

private def box17160_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_10_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674))).map Grid.toRows)
private def box17160_10_gram8_run0 : Option (Grid 12) := box17160_10_gram8_run0Rows.map Grid.ofRows
private theorem box17160_10_gram8_run0_eq : (box17160_10_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674)) = box17160_10_gram8_run0 := by decide +kernel

private theorem box17160_10_gram8_run : box17160_10_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674) = box17160_10_gram8_run0 :=
  box17160_10_gram8_run0_eq

def box17160_10_gram8 : Tree 12 := .close 2 0x62a7a674
private theorem box17160_10_gram8_checked : box17160_10_gram8.checkToFrom row17160Orientation.signs (fun _ => false) box17160_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box17160_10_gram8_run (by decide +kernel)

def box17160_10_gram0 : Tree 12 := .split 2 0x61848264 4 7 (-133202044065257) box17160_10_gram1 box17160_10_gram8
private theorem box17160_10_gram0_checked : box17160_10_gram0.checkToFrom row17160Orientation.signs (fun _ => false) box17160_10_start = true :=
  Tree.checkToFrom_split_eq box17160_10_gram0_run box17160_10_gram0_left_eq box17160_10_gram0_right_eq box17160_10_gram1_checked box17160_10_gram8_checked

def box17160_10 : CoherenceTree 12 := .box box17160_10_gram0

theorem box17160_10_checked : box17160_10.withAngles row17160Pattern row17160Orientation.signs row17160Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17160Pattern) (s := row17160Orientation.signs) (cuts := row17160Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box17160_10_gram0)
    box17160_10_start_eq box17160_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
