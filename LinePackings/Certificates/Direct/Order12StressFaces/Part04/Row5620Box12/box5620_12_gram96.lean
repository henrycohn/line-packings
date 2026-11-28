module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

/-! # Gram checks for row 5620 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram2_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296))).map Grid.toRows)
private def box5620_12_gram96_run0 : Option (Grid 12) := box5620_12_gram96_run0Rows.map Grid.ofRows
private theorem box5620_12_gram96_run0_eq : (box5620_12_gram2_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296)) = box5620_12_gram96_run0 := by decide +kernel

private theorem box5620_12_gram96_run : box5620_12_gram2_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296) = box5620_12_gram96_run0 :=
  box5620_12_gram96_run0_eq

private def box5620_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram96_run0 0 0 7 9 (-163089952817595) false).map Grid.toRows)
private def box5620_12_gram96_left : Option (Grid 12) := box5620_12_gram96_leftRows.map Grid.ofRows
private theorem box5620_12_gram96_left_eq : splitChild? row5620Orientation.signs box5620_12_gram96_run0 0 0 7 9 (-163089952817595) false = box5620_12_gram96_left := by decide +kernel

private def box5620_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram96_run0 0 0 7 9 (-163089952817595) true).map Grid.toRows)
private def box5620_12_gram96_right : Option (Grid 12) := box5620_12_gram96_rightRows.map Grid.ofRows
private theorem box5620_12_gram96_right_eq : splitChild? row5620Orientation.signs box5620_12_gram96_run0 0 0 7 9 (-163089952817595) true = box5620_12_gram96_right := by decide +kernel

private def box5620_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram96_left.bind (run row5620Orientation.signs 8 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293))).map Grid.toRows)
private def box5620_12_gram97_run0 : Option (Grid 12) := box5620_12_gram97_run0Rows.map Grid.ofRows
private theorem box5620_12_gram97_run0_eq : (box5620_12_gram96_left.bind (run row5620Orientation.signs 8 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293)) = box5620_12_gram97_run0 := by decide +kernel

private def box5620_12_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram97_run0.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329321918482938162))).map Grid.toRows)
private def box5620_12_gram97_run8 : Option (Grid 12) := box5620_12_gram97_run8Rows.map Grid.ofRows
private theorem box5620_12_gram97_run8_eq : (box5620_12_gram97_run0.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329321918482938162)) = box5620_12_gram97_run8 := by decide +kernel

private def box5620_12_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram97_run8.bind (run row5620Orientation.signs 4 0x9184816282939321))).map Grid.toRows)
private def box5620_12_gram97_run16 : Option (Grid 12) := box5620_12_gram97_run16Rows.map Grid.ofRows
private theorem box5620_12_gram97_run16_eq : (box5620_12_gram97_run8.bind (run row5620Orientation.signs 4 0x9184816282939321)) = box5620_12_gram97_run16 := by decide +kernel

private theorem box5620_12_gram97_run : box5620_12_gram96_left.bind (run row5620Orientation.signs 20 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293) = box5620_12_gram97_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293 box5620_12_gram97_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x918481628293932181949184816298329321918482938162 box5620_12_gram97_run8_eq (box5620_12_gram97_run16_eq))

private def box5620_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram97_run16 0 0 1 9 (58456140987166) false).map Grid.toRows)
private def box5620_12_gram97_left : Option (Grid 12) := box5620_12_gram97_leftRows.map Grid.ofRows
private theorem box5620_12_gram97_left_eq : splitChild? row5620Orientation.signs box5620_12_gram97_run16 0 0 1 9 (58456140987166) false = box5620_12_gram97_left := by decide +kernel

private def box5620_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram97_run16 0 0 1 9 (58456140987166) true).map Grid.toRows)
private def box5620_12_gram97_right : Option (Grid 12) := box5620_12_gram97_rightRows.map Grid.ofRows
private theorem box5620_12_gram97_right_eq : splitChild? row5620Orientation.signs box5620_12_gram97_run16 0 0 1 9 (58456140987166) true = box5620_12_gram97_right := by decide +kernel

private def box5620_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram97_left.bind (run row5620Orientation.signs 2 0x93629231))).map Grid.toRows)
private def box5620_12_gram98_run0 : Option (Grid 12) := box5620_12_gram98_run0Rows.map Grid.ofRows
private theorem box5620_12_gram98_run0_eq : (box5620_12_gram97_left.bind (run row5620Orientation.signs 2 0x93629231)) = box5620_12_gram98_run0 := by decide +kernel

private theorem box5620_12_gram98_run : box5620_12_gram97_left.bind (run row5620Orientation.signs 2 0x93629231) = box5620_12_gram98_run0 :=
  box5620_12_gram98_run0_eq

def box5620_12_gram98 : Tree 12 := .close 2 0x93629231
private theorem box5620_12_gram98_checked : box5620_12_gram98.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram97_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram98_run (by decide +kernel)

private def box5620_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram97_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321))).map Grid.toRows)
private def box5620_12_gram99_run0 : Option (Grid 12) := box5620_12_gram99_run0Rows.map Grid.ofRows
private theorem box5620_12_gram99_run0_eq : (box5620_12_gram97_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321)) = box5620_12_gram99_run0 := by decide +kernel

private theorem box5620_12_gram99_run : box5620_12_gram97_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321) = box5620_12_gram99_run0 :=
  box5620_12_gram99_run0_eq

def box5620_12_gram99 : Tree 12 := .close 6 0x218681949832829198419321
private theorem box5620_12_gram99_checked : box5620_12_gram99.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram97_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram99_run (by decide +kernel)

def box5620_12_gram97 : Tree 12 := .split 20 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293 1 9 (58456140987166) box5620_12_gram98 box5620_12_gram99
private theorem box5620_12_gram97_checked : box5620_12_gram97.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram96_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram97_run box5620_12_gram97_left_eq box5620_12_gram97_right_eq box5620_12_gram98_checked box5620_12_gram99_checked

private def box5620_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram96_right.bind (run row5620Orientation.signs 8 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293))).map Grid.toRows)
private def box5620_12_gram100_run0 : Option (Grid 12) := box5620_12_gram100_run0Rows.map Grid.ofRows
private theorem box5620_12_gram100_run0_eq : (box5620_12_gram96_right.bind (run row5620Orientation.signs 8 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293)) = box5620_12_gram100_run0 := by decide +kernel

private def box5620_12_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram100_run0.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329321918482938162))).map Grid.toRows)
private def box5620_12_gram100_run8 : Option (Grid 12) := box5620_12_gram100_run8Rows.map Grid.ofRows
private theorem box5620_12_gram100_run8_eq : (box5620_12_gram100_run0.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329321918482938162)) = box5620_12_gram100_run8 := by decide +kernel

private def box5620_12_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram100_run8.bind (run row5620Orientation.signs 4 0x9184816282939321))).map Grid.toRows)
private def box5620_12_gram100_run16 : Option (Grid 12) := box5620_12_gram100_run16Rows.map Grid.ofRows
private theorem box5620_12_gram100_run16_eq : (box5620_12_gram100_run8.bind (run row5620Orientation.signs 4 0x9184816282939321)) = box5620_12_gram100_run16 := by decide +kernel

private theorem box5620_12_gram100_run : box5620_12_gram96_right.bind (run row5620Orientation.signs 20 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293) = box5620_12_gram100_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293 box5620_12_gram100_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x918481628293932181949184816298329321918482938162 box5620_12_gram100_run8_eq (box5620_12_gram100_run16_eq))

private def box5620_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram100_run16 0 0 1 9 (58456140987166) false).map Grid.toRows)
private def box5620_12_gram100_left : Option (Grid 12) := box5620_12_gram100_leftRows.map Grid.ofRows
private theorem box5620_12_gram100_left_eq : splitChild? row5620Orientation.signs box5620_12_gram100_run16 0 0 1 9 (58456140987166) false = box5620_12_gram100_left := by decide +kernel

private def box5620_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram100_run16 0 0 1 9 (58456140987166) true).map Grid.toRows)
private def box5620_12_gram100_right : Option (Grid 12) := box5620_12_gram100_rightRows.map Grid.ofRows
private theorem box5620_12_gram100_right_eq : splitChild? row5620Orientation.signs box5620_12_gram100_run16 0 0 1 9 (58456140987166) true = box5620_12_gram100_right := by decide +kernel

private def box5620_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram100_left.bind (run row5620Orientation.signs 2 0x93629231))).map Grid.toRows)
private def box5620_12_gram101_run0 : Option (Grid 12) := box5620_12_gram101_run0Rows.map Grid.ofRows
private theorem box5620_12_gram101_run0_eq : (box5620_12_gram100_left.bind (run row5620Orientation.signs 2 0x93629231)) = box5620_12_gram101_run0 := by decide +kernel

private theorem box5620_12_gram101_run : box5620_12_gram100_left.bind (run row5620Orientation.signs 2 0x93629231) = box5620_12_gram101_run0 :=
  box5620_12_gram101_run0_eq

def box5620_12_gram101 : Tree 12 := .close 2 0x93629231
private theorem box5620_12_gram101_checked : box5620_12_gram101.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram100_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram101_run (by decide +kernel)

private def box5620_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram100_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321))).map Grid.toRows)
private def box5620_12_gram102_run0 : Option (Grid 12) := box5620_12_gram102_run0Rows.map Grid.ofRows
private theorem box5620_12_gram102_run0_eq : (box5620_12_gram100_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321)) = box5620_12_gram102_run0 := by decide +kernel

private theorem box5620_12_gram102_run : box5620_12_gram100_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321) = box5620_12_gram102_run0 :=
  box5620_12_gram102_run0_eq

def box5620_12_gram102 : Tree 12 := .close 6 0x218681949832829198419321
private theorem box5620_12_gram102_checked : box5620_12_gram102.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram100_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram102_run (by decide +kernel)

def box5620_12_gram100 : Tree 12 := .split 20 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293 1 9 (58456140987166) box5620_12_gram101 box5620_12_gram102
private theorem box5620_12_gram100_checked : box5620_12_gram100.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram96_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram100_run box5620_12_gram100_left_eq box5620_12_gram100_right_eq box5620_12_gram101_checked box5620_12_gram102_checked

def box5620_12_gram96 : Tree 12 := .split 7 0x3210213032102130321021303296 7 9 (-163089952817595) box5620_12_gram97 box5620_12_gram100
theorem box5620_12_gram96_checked : box5620_12_gram96.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram96_run box5620_12_gram96_left_eq box5620_12_gram96_right_eq box5620_12_gram97_checked box5620_12_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
