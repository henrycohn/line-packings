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
private def box5620_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram105_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296))).map Grid.toRows)
private def box5620_12_gram161_run0 : Option (Grid 12) := box5620_12_gram161_run0Rows.map Grid.ofRows
private theorem box5620_12_gram161_run0_eq : (box5620_12_gram105_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296)) = box5620_12_gram161_run0 := by decide +kernel

private theorem box5620_12_gram161_run : box5620_12_gram105_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296) = box5620_12_gram161_run0 :=
  box5620_12_gram161_run0_eq

private def box5620_12_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram161_run0 0 0 7 9 (-72088758595504) false).map Grid.toRows)
private def box5620_12_gram161_left : Option (Grid 12) := box5620_12_gram161_leftRows.map Grid.ofRows
private theorem box5620_12_gram161_left_eq : splitChild? row5620Orientation.signs box5620_12_gram161_run0 0 0 7 9 (-72088758595504) false = box5620_12_gram161_left := by decide +kernel

private def box5620_12_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram161_run0 0 0 7 9 (-72088758595504) true).map Grid.toRows)
private def box5620_12_gram161_right : Option (Grid 12) := box5620_12_gram161_rightRows.map Grid.ofRows
private theorem box5620_12_gram161_right_eq : splitChild? row5620Orientation.signs box5620_12_gram161_run0 0 0 7 9 (-72088758595504) true = box5620_12_gram161_right := by decide +kernel

private def box5620_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram161_left.bind (run row5620Orientation.signs 8 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293))).map Grid.toRows)
private def box5620_12_gram162_run0 : Option (Grid 12) := box5620_12_gram162_run0Rows.map Grid.ofRows
private theorem box5620_12_gram162_run0_eq : (box5620_12_gram161_left.bind (run row5620Orientation.signs 8 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293)) = box5620_12_gram162_run0 := by decide +kernel

private def box5620_12_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram162_run0.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329321918482938162))).map Grid.toRows)
private def box5620_12_gram162_run8 : Option (Grid 12) := box5620_12_gram162_run8Rows.map Grid.ofRows
private theorem box5620_12_gram162_run8_eq : (box5620_12_gram162_run0.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329321918482938162)) = box5620_12_gram162_run8 := by decide +kernel

private def box5620_12_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram162_run8.bind (run row5620Orientation.signs 4 0x9184816282939321))).map Grid.toRows)
private def box5620_12_gram162_run16 : Option (Grid 12) := box5620_12_gram162_run16Rows.map Grid.ofRows
private theorem box5620_12_gram162_run16_eq : (box5620_12_gram162_run8.bind (run row5620Orientation.signs 4 0x9184816282939321)) = box5620_12_gram162_run16 := by decide +kernel

private theorem box5620_12_gram162_run : box5620_12_gram161_left.bind (run row5620Orientation.signs 20 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293) = box5620_12_gram162_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293 box5620_12_gram162_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x918481628293932181949184816298329321918482938162 box5620_12_gram162_run8_eq (box5620_12_gram162_run16_eq))

private def box5620_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram162_run16 0 0 1 9 (58456140987166) false).map Grid.toRows)
private def box5620_12_gram162_left : Option (Grid 12) := box5620_12_gram162_leftRows.map Grid.ofRows
private theorem box5620_12_gram162_left_eq : splitChild? row5620Orientation.signs box5620_12_gram162_run16 0 0 1 9 (58456140987166) false = box5620_12_gram162_left := by decide +kernel

private def box5620_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram162_run16 0 0 1 9 (58456140987166) true).map Grid.toRows)
private def box5620_12_gram162_right : Option (Grid 12) := box5620_12_gram162_rightRows.map Grid.ofRows
private theorem box5620_12_gram162_right_eq : splitChild? row5620Orientation.signs box5620_12_gram162_run16 0 0 1 9 (58456140987166) true = box5620_12_gram162_right := by decide +kernel

private def box5620_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram162_left.bind (run row5620Orientation.signs 2 0x93629231))).map Grid.toRows)
private def box5620_12_gram163_run0 : Option (Grid 12) := box5620_12_gram163_run0Rows.map Grid.ofRows
private theorem box5620_12_gram163_run0_eq : (box5620_12_gram162_left.bind (run row5620Orientation.signs 2 0x93629231)) = box5620_12_gram163_run0 := by decide +kernel

private theorem box5620_12_gram163_run : box5620_12_gram162_left.bind (run row5620Orientation.signs 2 0x93629231) = box5620_12_gram163_run0 :=
  box5620_12_gram163_run0_eq

def box5620_12_gram163 : Tree 12 := .close 2 0x93629231
private theorem box5620_12_gram163_checked : box5620_12_gram163.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram162_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram163_run (by decide +kernel)

private def box5620_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram162_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321))).map Grid.toRows)
private def box5620_12_gram164_run0 : Option (Grid 12) := box5620_12_gram164_run0Rows.map Grid.ofRows
private theorem box5620_12_gram164_run0_eq : (box5620_12_gram162_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321)) = box5620_12_gram164_run0 := by decide +kernel

private theorem box5620_12_gram164_run : box5620_12_gram162_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321) = box5620_12_gram164_run0 :=
  box5620_12_gram164_run0_eq

def box5620_12_gram164 : Tree 12 := .close 6 0x218681949832829198419321
private theorem box5620_12_gram164_checked : box5620_12_gram164.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram162_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram164_run (by decide +kernel)

def box5620_12_gram162 : Tree 12 := .split 20 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293 1 9 (58456140987166) box5620_12_gram163 box5620_12_gram164
private theorem box5620_12_gram162_checked : box5620_12_gram162.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram161_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram162_run box5620_12_gram162_left_eq box5620_12_gram162_right_eq box5620_12_gram163_checked box5620_12_gram164_checked

private def box5620_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram161_right.bind (run row5620Orientation.signs 8 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293))).map Grid.toRows)
private def box5620_12_gram165_run0 : Option (Grid 12) := box5620_12_gram165_run0Rows.map Grid.ofRows
private theorem box5620_12_gram165_run0_eq : (box5620_12_gram161_right.bind (run row5620Orientation.signs 8 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293)) = box5620_12_gram165_run0 := by decide +kernel

private def box5620_12_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram165_run0.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329321918482938162))).map Grid.toRows)
private def box5620_12_gram165_run8 : Option (Grid 12) := box5620_12_gram165_run8Rows.map Grid.ofRows
private theorem box5620_12_gram165_run8_eq : (box5620_12_gram165_run0.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329321918482938162)) = box5620_12_gram165_run8 := by decide +kernel

private def box5620_12_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram165_run8.bind (run row5620Orientation.signs 4 0x9184816282939321))).map Grid.toRows)
private def box5620_12_gram165_run16 : Option (Grid 12) := box5620_12_gram165_run16Rows.map Grid.ofRows
private theorem box5620_12_gram165_run16_eq : (box5620_12_gram165_run8.bind (run row5620Orientation.signs 4 0x9184816282939321)) = box5620_12_gram165_run16 := by decide +kernel

private theorem box5620_12_gram165_run : box5620_12_gram161_right.bind (run row5620Orientation.signs 20 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293) = box5620_12_gram165_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293 box5620_12_gram165_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x918481628293932181949184816298329321918482938162 box5620_12_gram165_run8_eq (box5620_12_gram165_run16_eq))

private def box5620_12_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram165_run16 0 0 1 9 (58456140987166) false).map Grid.toRows)
private def box5620_12_gram165_left : Option (Grid 12) := box5620_12_gram165_leftRows.map Grid.ofRows
private theorem box5620_12_gram165_left_eq : splitChild? row5620Orientation.signs box5620_12_gram165_run16 0 0 1 9 (58456140987166) false = box5620_12_gram165_left := by decide +kernel

private def box5620_12_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram165_run16 0 0 1 9 (58456140987166) true).map Grid.toRows)
private def box5620_12_gram165_right : Option (Grid 12) := box5620_12_gram165_rightRows.map Grid.ofRows
private theorem box5620_12_gram165_right_eq : splitChild? row5620Orientation.signs box5620_12_gram165_run16 0 0 1 9 (58456140987166) true = box5620_12_gram165_right := by decide +kernel

private def box5620_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram165_left.bind (run row5620Orientation.signs 2 0x93629231))).map Grid.toRows)
private def box5620_12_gram166_run0 : Option (Grid 12) := box5620_12_gram166_run0Rows.map Grid.ofRows
private theorem box5620_12_gram166_run0_eq : (box5620_12_gram165_left.bind (run row5620Orientation.signs 2 0x93629231)) = box5620_12_gram166_run0 := by decide +kernel

private theorem box5620_12_gram166_run : box5620_12_gram165_left.bind (run row5620Orientation.signs 2 0x93629231) = box5620_12_gram166_run0 :=
  box5620_12_gram166_run0_eq

def box5620_12_gram166 : Tree 12 := .close 2 0x93629231
private theorem box5620_12_gram166_checked : box5620_12_gram166.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram165_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram166_run (by decide +kernel)

private def box5620_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram165_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321))).map Grid.toRows)
private def box5620_12_gram167_run0 : Option (Grid 12) := box5620_12_gram167_run0Rows.map Grid.ofRows
private theorem box5620_12_gram167_run0_eq : (box5620_12_gram165_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321)) = box5620_12_gram167_run0 := by decide +kernel

private theorem box5620_12_gram167_run : box5620_12_gram165_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321) = box5620_12_gram167_run0 :=
  box5620_12_gram167_run0_eq

def box5620_12_gram167 : Tree 12 := .close 6 0x218681949832829198419321
private theorem box5620_12_gram167_checked : box5620_12_gram167.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram165_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram167_run (by decide +kernel)

def box5620_12_gram165 : Tree 12 := .split 20 0x91848162829393218194918481629832932191848293816291329321918482938162983293218293 1 9 (58456140987166) box5620_12_gram166 box5620_12_gram167
private theorem box5620_12_gram165_checked : box5620_12_gram165.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram161_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram165_run box5620_12_gram165_left_eq box5620_12_gram165_right_eq box5620_12_gram166_checked box5620_12_gram167_checked

def box5620_12_gram161 : Tree 12 := .split 7 0x3210213032102130321021303296 7 9 (-72088758595504) box5620_12_gram162 box5620_12_gram165
theorem box5620_12_gram161_checked : box5620_12_gram161.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram105_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram161_run box5620_12_gram161_left_eq box5620_12_gram161_right_eq box5620_12_gram162_checked box5620_12_gram165_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
