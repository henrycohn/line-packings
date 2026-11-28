module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_8_gram47_run : box36653_8_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram1_right

private def box36653_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram1_right 0 0 5 8 (-97103733158908) false).map Grid.toRows)
private def box36653_8_gram47_left : Option (Grid 11) := box36653_8_gram47_leftRows.map Grid.ofRows
private theorem box36653_8_gram47_left_eq : splitChild? row36653Orientation.signs box36653_8_gram1_right 0 0 5 8 (-97103733158908) false = box36653_8_gram47_left := by decide +kernel

private def box36653_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram1_right 0 0 5 8 (-97103733158908) true).map Grid.toRows)
private def box36653_8_gram47_right : Option (Grid 11) := box36653_8_gram47_rightRows.map Grid.ofRows
private theorem box36653_8_gram47_right_eq : splitChild? row36653Orientation.signs box36653_8_gram1_right 0 0 5 8 (-97103733158908) true = box36653_8_gram47_right := by decide +kernel

private theorem box36653_8_gram48_run : box36653_8_gram47_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram47_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram47_left

private def box36653_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram47_left 0 0 0 5 (46612339976207) false).map Grid.toRows)
private def box36653_8_gram48_left : Option (Grid 11) := box36653_8_gram48_leftRows.map Grid.ofRows
private theorem box36653_8_gram48_left_eq : splitChild? row36653Orientation.signs box36653_8_gram47_left 0 0 0 5 (46612339976207) false = box36653_8_gram48_left := by decide +kernel

private def box36653_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram47_left 0 0 0 5 (46612339976207) true).map Grid.toRows)
private def box36653_8_gram48_right : Option (Grid 11) := box36653_8_gram48_rightRows.map Grid.ofRows
private theorem box36653_8_gram48_right_eq : splitChild? row36653Orientation.signs box36653_8_gram47_left 0 0 0 5 (46612339976207) true = box36653_8_gram48_right := by decide +kernel

private def box36653_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram48_left.bind (run row36653Orientation.signs 5 0x42515021215050212150))).map Grid.toRows)
private def box36653_8_gram49_run0 : Option (Grid 11) := box36653_8_gram49_run0Rows.map Grid.ofRows
private theorem box36653_8_gram49_run0_eq : (box36653_8_gram48_left.bind (run row36653Orientation.signs 5 0x42515021215050212150)) = box36653_8_gram49_run0 := by decide +kernel

private theorem box36653_8_gram49_run : box36653_8_gram48_left.bind (run row36653Orientation.signs 5 0x42515021215050212150) = box36653_8_gram49_run0 :=
  box36653_8_gram49_run0_eq

private def box36653_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram49_run0 0 0 0 8 (147595126341609) false).map Grid.toRows)
private def box36653_8_gram49_left : Option (Grid 11) := box36653_8_gram49_leftRows.map Grid.ofRows
private theorem box36653_8_gram49_left_eq : splitChild? row36653Orientation.signs box36653_8_gram49_run0 0 0 0 8 (147595126341609) false = box36653_8_gram49_left := by decide +kernel

private def box36653_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram49_run0 0 0 0 8 (147595126341609) true).map Grid.toRows)
private def box36653_8_gram49_right : Option (Grid 11) := box36653_8_gram49_rightRows.map Grid.ofRows
private theorem box36653_8_gram49_right_eq : splitChild? row36653Orientation.signs box36653_8_gram49_run0 0 0 0 8 (147595126341609) true = box36653_8_gram49_right := by decide +kernel

private def box36653_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram49_left.bind (run row36653Orientation.signs 2 0xa0838210))).map Grid.toRows)
private def box36653_8_gram50_run0 : Option (Grid 11) := box36653_8_gram50_run0Rows.map Grid.ofRows
private theorem box36653_8_gram50_run0_eq : (box36653_8_gram49_left.bind (run row36653Orientation.signs 2 0xa0838210)) = box36653_8_gram50_run0 := by decide +kernel

private theorem box36653_8_gram50_run : box36653_8_gram49_left.bind (run row36653Orientation.signs 2 0xa0838210) = box36653_8_gram50_run0 :=
  box36653_8_gram50_run0_eq

private def box36653_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram50_run0 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram50_left : Option (Grid 11) := box36653_8_gram50_leftRows.map Grid.ofRows
private theorem box36653_8_gram50_left_eq : splitChild? row36653Orientation.signs box36653_8_gram50_run0 0 0 5 8 (-147595126341609) false = box36653_8_gram50_left := by decide +kernel

private def box36653_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram50_run0 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram50_right : Option (Grid 11) := box36653_8_gram50_rightRows.map Grid.ofRows
private theorem box36653_8_gram50_right_eq : splitChild? row36653Orientation.signs box36653_8_gram50_run0 0 0 5 8 (-147595126341609) true = box36653_8_gram50_right := by decide +kernel

private def box36653_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram50_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150))).map Grid.toRows)
private def box36653_8_gram51_run0 : Option (Grid 11) := box36653_8_gram51_run0Rows.map Grid.ofRows
private theorem box36653_8_gram51_run0_eq : (box36653_8_gram50_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150)) = box36653_8_gram51_run0 := by decide +kernel

private def box36653_8_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram51_run0.bind (run row36653Orientation.signs 8 0x80a5a054a083a052a3424380421040a5a285))).map Grid.toRows)
private def box36653_8_gram51_run8 : Option (Grid 11) := box36653_8_gram51_run8Rows.map Grid.ofRows
private theorem box36653_8_gram51_run8_eq : (box36653_8_gram51_run0.bind (run row36653Orientation.signs 8 0x80a5a054a083a052a3424380421040a5a285)) = box36653_8_gram51_run8 := by decide +kernel

private def box36653_8_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram51_run8.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_8_gram51_run16 : Option (Grid 11) := box36653_8_gram51_run16Rows.map Grid.ofRows
private theorem box36653_8_gram51_run16_eq : (box36653_8_gram51_run8.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_8_gram51_run16 := by decide +kernel

private theorem box36653_8_gram51_run : box36653_8_gram50_left.bind (run row36653Orientation.signs 17 0x80a5a054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150) = box36653_8_gram51_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80a5a054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150 box36653_8_gram51_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x80a5a054a083a052a3424380421040a5a285 box36653_8_gram51_run8_eq (box36653_8_gram51_run16_eq))

def box36653_8_gram51 : Tree 11 := .close 17 0x80a5a054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150
private theorem box36653_8_gram51_checked : box36653_8_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram51_run (by decide +kernel)

private def box36653_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram50_right.bind (run row36653Orientation.signs 6 0x80535380531053a831808150))).map Grid.toRows)
private def box36653_8_gram52_run0 : Option (Grid 11) := box36653_8_gram52_run0Rows.map Grid.ofRows
private theorem box36653_8_gram52_run0_eq : (box36653_8_gram50_right.bind (run row36653Orientation.signs 6 0x80535380531053a831808150)) = box36653_8_gram52_run0 := by decide +kernel

private theorem box36653_8_gram52_run : box36653_8_gram50_right.bind (run row36653Orientation.signs 6 0x80535380531053a831808150) = box36653_8_gram52_run0 :=
  box36653_8_gram52_run0_eq

def box36653_8_gram52 : Tree 11 := .close 6 0x80535380531053a831808150
private theorem box36653_8_gram52_checked : box36653_8_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram52_run (by decide +kernel)

def box36653_8_gram50 : Tree 11 := .split 2 0xa0838210 5 8 (-147595126341609) box36653_8_gram51 box36653_8_gram52
private theorem box36653_8_gram50_checked : box36653_8_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram50_run box36653_8_gram50_left_eq box36653_8_gram50_right_eq box36653_8_gram51_checked box36653_8_gram52_checked

private def box36653_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram49_right.bind (run row36653Orientation.signs 8 0x42103210438031604083615253606520531082106083318081508130))).map Grid.toRows)
private def box36653_8_gram53_run0 : Option (Grid 11) := box36653_8_gram53_run0Rows.map Grid.ofRows
private theorem box36653_8_gram53_run0_eq : (box36653_8_gram49_right.bind (run row36653Orientation.signs 8 0x42103210438031604083615253606520531082106083318081508130)) = box36653_8_gram53_run0 := by decide +kernel

private def box36653_8_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram53_run0.bind (run row36653Orientation.signs 6 0x421032104380316040836152))).map Grid.toRows)
private def box36653_8_gram53_run8 : Option (Grid 11) := box36653_8_gram53_run8Rows.map Grid.ofRows
private theorem box36653_8_gram53_run8_eq : (box36653_8_gram53_run0.bind (run row36653Orientation.signs 6 0x421032104380316040836152)) = box36653_8_gram53_run8 := by decide +kernel

private theorem box36653_8_gram53_run : box36653_8_gram49_right.bind (run row36653Orientation.signs 14 0x42103210438031604083615253606520531082106083318081508130) = box36653_8_gram53_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x42103210438031604083615253606520531082106083318081508130 box36653_8_gram53_run0_eq (box36653_8_gram53_run8_eq)

private def box36653_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram53_run8 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram53_left : Option (Grid 11) := box36653_8_gram53_leftRows.map Grid.ofRows
private theorem box36653_8_gram53_left_eq : splitChild? row36653Orientation.signs box36653_8_gram53_run8 0 0 5 8 (-147595126341609) false = box36653_8_gram53_left := by decide +kernel

private def box36653_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram53_run8 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram53_right : Option (Grid 11) := box36653_8_gram53_rightRows.map Grid.ofRows
private theorem box36653_8_gram53_right_eq : splitChild? row36653Orientation.signs box36653_8_gram53_run8 0 0 5 8 (-147595126341609) true = box36653_8_gram53_right := by decide +kernel

private def box36653_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram53_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685a2854251405154a882a5))).map Grid.toRows)
private def box36653_8_gram54_run0 : Option (Grid 11) := box36653_8_gram54_run0Rows.map Grid.ofRows
private theorem box36653_8_gram54_run0_eq : (box36653_8_gram53_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685a2854251405154a882a5)) = box36653_8_gram54_run0 := by decide +kernel

private def box36653_8_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram54_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a342))).map Grid.toRows)
private def box36653_8_gram54_run8 : Option (Grid 11) := box36653_8_gram54_run8Rows.map Grid.ofRows
private theorem box36653_8_gram54_run8_eq : (box36653_8_gram54_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a342)) = box36653_8_gram54_run8 := by decide +kernel

private theorem box36653_8_gram54_run : box36653_8_gram53_left.bind (run row36653Orientation.signs 16 0x6350653053a860a8a054a083a052a34243804210a685a2854251405154a882a5) = box36653_8_gram54_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6350653053a860a8a054a083a052a34243804210a685a2854251405154a882a5 box36653_8_gram54_run0_eq (box36653_8_gram54_run8_eq)

def box36653_8_gram54 : Tree 11 := .close 16 0x6350653053a860a8a054a083a052a34243804210a685a2854251405154a882a5
private theorem box36653_8_gram54_checked : box36653_8_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram54_run (by decide +kernel)

private def box36653_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram53_right.bind (run row36653Orientation.signs 8 0x635053a86052a3428530653053a8a2858250))).map Grid.toRows)
private def box36653_8_gram55_run0 : Option (Grid 11) := box36653_8_gram55_run0Rows.map Grid.ofRows
private theorem box36653_8_gram55_run0_eq : (box36653_8_gram53_right.bind (run row36653Orientation.signs 8 0x635053a86052a3428530653053a8a2858250)) = box36653_8_gram55_run0 := by decide +kernel

private def box36653_8_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram55_run0.bind (run row36653Orientation.signs 1 0x6350))).map Grid.toRows)
private def box36653_8_gram55_run8 : Option (Grid 11) := box36653_8_gram55_run8Rows.map Grid.ofRows
private theorem box36653_8_gram55_run8_eq : (box36653_8_gram55_run0.bind (run row36653Orientation.signs 1 0x6350)) = box36653_8_gram55_run8 := by decide +kernel

private theorem box36653_8_gram55_run : box36653_8_gram53_right.bind (run row36653Orientation.signs 9 0x635053a86052a3428530653053a8a2858250) = box36653_8_gram55_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x635053a86052a3428530653053a8a2858250 box36653_8_gram55_run0_eq (box36653_8_gram55_run8_eq)

def box36653_8_gram55 : Tree 11 := .close 9 0x635053a86052a3428530653053a8a2858250
private theorem box36653_8_gram55_checked : box36653_8_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram55_run (by decide +kernel)

def box36653_8_gram53 : Tree 11 := .split 14 0x42103210438031604083615253606520531082106083318081508130 5 8 (-147595126341609) box36653_8_gram54 box36653_8_gram55
private theorem box36653_8_gram53_checked : box36653_8_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram49_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram53_run box36653_8_gram53_left_eq box36653_8_gram53_right_eq box36653_8_gram54_checked box36653_8_gram55_checked

def box36653_8_gram49 : Tree 11 := .split 5 0x42515021215050212150 0 8 (147595126341609) box36653_8_gram50 box36653_8_gram53
private theorem box36653_8_gram49_checked : box36653_8_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram49_run box36653_8_gram49_left_eq box36653_8_gram49_right_eq box36653_8_gram50_checked box36653_8_gram53_checked

private def box36653_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram48_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram56_run0 : Option (Grid 11) := box36653_8_gram56_run0Rows.map Grid.ofRows
private theorem box36653_8_gram56_run0_eq : (box36653_8_gram48_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram56_run0 := by decide +kernel

private theorem box36653_8_gram56_run : box36653_8_gram48_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram56_run0 :=
  box36653_8_gram56_run0_eq

private def box36653_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram56_run0 0 0 0 8 (147595126341609) false).map Grid.toRows)
private def box36653_8_gram56_left : Option (Grid 11) := box36653_8_gram56_leftRows.map Grid.ofRows
private theorem box36653_8_gram56_left_eq : splitChild? row36653Orientation.signs box36653_8_gram56_run0 0 0 0 8 (147595126341609) false = box36653_8_gram56_left := by decide +kernel

private def box36653_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram56_run0 0 0 0 8 (147595126341609) true).map Grid.toRows)
private def box36653_8_gram56_right : Option (Grid 11) := box36653_8_gram56_rightRows.map Grid.ofRows
private theorem box36653_8_gram56_right_eq : splitChild? row36653Orientation.signs box36653_8_gram56_run0 0 0 0 8 (147595126341609) true = box36653_8_gram56_right := by decide +kernel

private theorem box36653_8_gram57_run : box36653_8_gram56_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram56_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram56_left

private def box36653_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram56_left 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram57_left : Option (Grid 11) := box36653_8_gram57_leftRows.map Grid.ofRows
private theorem box36653_8_gram57_left_eq : splitChild? row36653Orientation.signs box36653_8_gram56_left 0 0 5 8 (-147595126341609) false = box36653_8_gram57_left := by decide +kernel

private def box36653_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram56_left 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram57_right : Option (Grid 11) := box36653_8_gram57_rightRows.map Grid.ofRows
private theorem box36653_8_gram57_right_eq : splitChild? row36653Orientation.signs box36653_8_gram56_left 0 0 5 8 (-147595126341609) true = box36653_8_gram57_right := by decide +kernel

private def box36653_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram57_left.bind (run row36653Orientation.signs 4 0xa15465a854a882a5))).map Grid.toRows)
private def box36653_8_gram58_run0 : Option (Grid 11) := box36653_8_gram58_run0Rows.map Grid.ofRows
private theorem box36653_8_gram58_run0_eq : (box36653_8_gram57_left.bind (run row36653Orientation.signs 4 0xa15465a854a882a5)) = box36653_8_gram58_run0 := by decide +kernel

private theorem box36653_8_gram58_run : box36653_8_gram57_left.bind (run row36653Orientation.signs 4 0xa15465a854a882a5) = box36653_8_gram58_run0 :=
  box36653_8_gram58_run0_eq

private def box36653_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram58_run0 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram58_left : Option (Grid 11) := box36653_8_gram58_leftRows.map Grid.ofRows
private theorem box36653_8_gram58_left_eq : splitChild? row36653Orientation.signs box36653_8_gram58_run0 0 0 0 5 (71858036567557) false = box36653_8_gram58_left := by decide +kernel

private def box36653_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram58_run0 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram58_right : Option (Grid 11) := box36653_8_gram58_rightRows.map Grid.ofRows
private theorem box36653_8_gram58_right_eq : splitChild? row36653Orientation.signs box36653_8_gram58_run0 0 0 0 5 (71858036567557) true = box36653_8_gram58_right := by decide +kernel

private def box36653_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram58_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150))).map Grid.toRows)
private def box36653_8_gram59_run0 : Option (Grid 11) := box36653_8_gram59_run0Rows.map Grid.ofRows
private theorem box36653_8_gram59_run0_eq : (box36653_8_gram58_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150)) = box36653_8_gram59_run0 := by decide +kernel

private theorem box36653_8_gram59_run : box36653_8_gram58_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150) = box36653_8_gram59_run0 :=
  box36653_8_gram59_run0_eq

private def box36653_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram59_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram59_left : Option (Grid 11) := box36653_8_gram59_leftRows.map Grid.ofRows
private theorem box36653_8_gram59_left_eq : splitChild? row36653Orientation.signs box36653_8_gram59_run0 0 0 0 8 (122349429750258) false = box36653_8_gram59_left := by decide +kernel

private def box36653_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram59_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram59_right : Option (Grid 11) := box36653_8_gram59_rightRows.map Grid.ofRows
private theorem box36653_8_gram59_right_eq : splitChild? row36653Orientation.signs box36653_8_gram59_run0 0 0 0 8 (122349429750258) true = box36653_8_gram59_right := by decide +kernel

private def box36653_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram59_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243804210321040a5a285a08331808210))).map Grid.toRows)
private def box36653_8_gram60_run0 : Option (Grid 11) := box36653_8_gram60_run0Rows.map Grid.ofRows
private theorem box36653_8_gram60_run0_eq : (box36653_8_gram59_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243804210321040a5a285a08331808210)) = box36653_8_gram60_run0 := by decide +kernel

private def box36653_8_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram60_run0.bind (run row36653Orientation.signs 4 0xa054a083a052a342))).map Grid.toRows)
private def box36653_8_gram60_run8 : Option (Grid 11) := box36653_8_gram60_run8Rows.map Grid.ofRows
private theorem box36653_8_gram60_run8_eq : (box36653_8_gram60_run0.bind (run row36653Orientation.signs 4 0xa054a083a052a342)) = box36653_8_gram60_run8 := by decide +kernel

private theorem box36653_8_gram60_run : box36653_8_gram59_left.bind (run row36653Orientation.signs 12 0xa054a083a052a34243804210321040a5a285a08331808210) = box36653_8_gram60_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa054a083a052a34243804210321040a5a285a08331808210 box36653_8_gram60_run0_eq (box36653_8_gram60_run8_eq)

def box36653_8_gram60 : Tree 11 := .close 12 0xa054a083a052a34243804210321040a5a285a08331808210
private theorem box36653_8_gram60_checked : box36653_8_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram60_run (by decide +kernel)

private def box36653_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram59_right.bind (run row36653Orientation.signs 3 0x3210a0833180))).map Grid.toRows)
private def box36653_8_gram61_run0 : Option (Grid 11) := box36653_8_gram61_run0Rows.map Grid.ofRows
private theorem box36653_8_gram61_run0_eq : (box36653_8_gram59_right.bind (run row36653Orientation.signs 3 0x3210a0833180)) = box36653_8_gram61_run0 := by decide +kernel

private theorem box36653_8_gram61_run : box36653_8_gram59_right.bind (run row36653Orientation.signs 3 0x3210a0833180) = box36653_8_gram61_run0 :=
  box36653_8_gram61_run0_eq

private def box36653_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram61_run0 0 0 5 8 (-172840822932960) false).map Grid.toRows)
private def box36653_8_gram61_left : Option (Grid 11) := box36653_8_gram61_leftRows.map Grid.ofRows
private theorem box36653_8_gram61_left_eq : splitChild? row36653Orientation.signs box36653_8_gram61_run0 0 0 5 8 (-172840822932960) false = box36653_8_gram61_left := by decide +kernel

private def box36653_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram61_run0 0 0 5 8 (-172840822932960) true).map Grid.toRows)
private def box36653_8_gram61_right : Option (Grid 11) := box36653_8_gram61_rightRows.map Grid.ofRows
private theorem box36653_8_gram61_right_eq : splitChild? row36653Orientation.signs box36653_8_gram61_run0 0 0 5 8 (-172840822932960) true = box36653_8_gram61_right := by decide +kernel

private def box36653_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram61_left.bind (run row36653Orientation.signs 8 0xa054a083a3424380421054a840a5a28540818150))).map Grid.toRows)
private def box36653_8_gram62_run0 : Option (Grid 11) := box36653_8_gram62_run0Rows.map Grid.ofRows
private theorem box36653_8_gram62_run0_eq : (box36653_8_gram61_left.bind (run row36653Orientation.signs 8 0xa054a083a3424380421054a840a5a28540818150)) = box36653_8_gram62_run0 := by decide +kernel

private def box36653_8_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram62_run0.bind (run row36653Orientation.signs 2 0xa054a083))).map Grid.toRows)
private def box36653_8_gram62_run8 : Option (Grid 11) := box36653_8_gram62_run8Rows.map Grid.ofRows
private theorem box36653_8_gram62_run8_eq : (box36653_8_gram62_run0.bind (run row36653Orientation.signs 2 0xa054a083)) = box36653_8_gram62_run8 := by decide +kernel

private theorem box36653_8_gram62_run : box36653_8_gram61_left.bind (run row36653Orientation.signs 10 0xa054a083a3424380421054a840a5a28540818150) = box36653_8_gram62_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa054a083a3424380421054a840a5a28540818150 box36653_8_gram62_run0_eq (box36653_8_gram62_run8_eq)

def box36653_8_gram62 : Tree 11 := .close 10 0xa054a083a3424380421054a840a5a28540818150
private theorem box36653_8_gram62_checked : box36653_8_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram61_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram62_run (by decide +kernel)

private def box36653_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram61_right.bind (run row36653Orientation.signs 8 0xa85050a8a085a083a362a052a685a2858250))).map Grid.toRows)
private def box36653_8_gram63_run0 : Option (Grid 11) := box36653_8_gram63_run0Rows.map Grid.ofRows
private theorem box36653_8_gram63_run0_eq : (box36653_8_gram61_right.bind (run row36653Orientation.signs 8 0xa85050a8a085a083a362a052a685a2858250)) = box36653_8_gram63_run0 := by decide +kernel

private def box36653_8_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram63_run0.bind (run row36653Orientation.signs 1 0xa850))).map Grid.toRows)
private def box36653_8_gram63_run8 : Option (Grid 11) := box36653_8_gram63_run8Rows.map Grid.ofRows
private theorem box36653_8_gram63_run8_eq : (box36653_8_gram63_run0.bind (run row36653Orientation.signs 1 0xa850)) = box36653_8_gram63_run8 := by decide +kernel

private theorem box36653_8_gram63_run : box36653_8_gram61_right.bind (run row36653Orientation.signs 9 0xa85050a8a085a083a362a052a685a2858250) = box36653_8_gram63_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa85050a8a085a083a362a052a685a2858250 box36653_8_gram63_run0_eq (box36653_8_gram63_run8_eq)

def box36653_8_gram63 : Tree 11 := .close 9 0xa85050a8a085a083a362a052a685a2858250
private theorem box36653_8_gram63_checked : box36653_8_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram63_run (by decide +kernel)

def box36653_8_gram61 : Tree 11 := .split 3 0x3210a0833180 5 8 (-172840822932960) box36653_8_gram62 box36653_8_gram63
private theorem box36653_8_gram61_checked : box36653_8_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram59_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram61_run box36653_8_gram61_left_eq box36653_8_gram61_right_eq box36653_8_gram62_checked box36653_8_gram63_checked

def box36653_8_gram59 : Tree 11 := .split 6 0xa052a2858210405181502150 0 8 (122349429750258) box36653_8_gram60 box36653_8_gram61
private theorem box36653_8_gram59_checked : box36653_8_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram58_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram59_run box36653_8_gram59_left_eq box36653_8_gram59_right_eq box36653_8_gram60_checked box36653_8_gram61_checked

private def box36653_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram58_right.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_8_gram64_run0 : Option (Grid 11) := box36653_8_gram64_run0Rows.map Grid.ofRows
private theorem box36653_8_gram64_run0_eq : (box36653_8_gram58_right.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_8_gram64_run0 := by decide +kernel

private theorem box36653_8_gram64_run : box36653_8_gram58_right.bind (run row36653Orientation.signs 2 0x81502150) = box36653_8_gram64_run0 :=
  box36653_8_gram64_run0_eq

private def box36653_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram64_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram64_left : Option (Grid 11) := box36653_8_gram64_leftRows.map Grid.ofRows
private theorem box36653_8_gram64_left_eq : splitChild? row36653Orientation.signs box36653_8_gram64_run0 0 0 0 8 (122349429750258) false = box36653_8_gram64_left := by decide +kernel

private def box36653_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram64_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram64_right : Option (Grid 11) := box36653_8_gram64_rightRows.map Grid.ofRows
private theorem box36653_8_gram64_right_eq : splitChild? row36653Orientation.signs box36653_8_gram64_run0 0 0 0 8 (122349429750258) true = box36653_8_gram64_right := by decide +kernel

private def box36653_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram64_left.bind (run row36653Orientation.signs 7 0xa054a0528210a285a08381508210))).map Grid.toRows)
private def box36653_8_gram65_run0 : Option (Grid 11) := box36653_8_gram65_run0Rows.map Grid.ofRows
private theorem box36653_8_gram65_run0_eq : (box36653_8_gram64_left.bind (run row36653Orientation.signs 7 0xa054a0528210a285a08381508210)) = box36653_8_gram65_run0 := by decide +kernel

private theorem box36653_8_gram65_run : box36653_8_gram64_left.bind (run row36653Orientation.signs 7 0xa054a0528210a285a08381508210) = box36653_8_gram65_run0 :=
  box36653_8_gram65_run0_eq

private def box36653_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram65_run0 0 0 5 8 (-172840822932960) false).map Grid.toRows)
private def box36653_8_gram65_left : Option (Grid 11) := box36653_8_gram65_leftRows.map Grid.ofRows
private theorem box36653_8_gram65_left_eq : splitChild? row36653Orientation.signs box36653_8_gram65_run0 0 0 5 8 (-172840822932960) false = box36653_8_gram65_left := by decide +kernel

private def box36653_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram65_run0 0 0 5 8 (-172840822932960) true).map Grid.toRows)
private def box36653_8_gram65_right : Option (Grid 11) := box36653_8_gram65_rightRows.map Grid.ofRows
private theorem box36653_8_gram65_right_eq : splitChild? row36653Orientation.signs box36653_8_gram65_run0 0 0 5 8 (-172840822932960) true = box36653_8_gram65_right := by decide +kernel

private def box36653_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram65_left.bind (run row36653Orientation.signs 8 0xa0636052a05165a063a0a360a150a630a120a685a154a054a0836052a321a12065a854a8a28531808150))).map Grid.toRows)
private def box36653_8_gram66_run0 : Option (Grid 11) := box36653_8_gram66_run0Rows.map Grid.ofRows
private theorem box36653_8_gram66_run0_eq : (box36653_8_gram65_left.bind (run row36653Orientation.signs 8 0xa0636052a05165a063a0a360a150a630a120a685a154a054a0836052a321a12065a854a8a28531808150)) = box36653_8_gram66_run0 := by decide +kernel

private def box36653_8_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram66_run0.bind (run row36653Orientation.signs 8 0xa0636052a05165a063a0a360a150a630a120a685a154a054a083))).map Grid.toRows)
private def box36653_8_gram66_run8 : Option (Grid 11) := box36653_8_gram66_run8Rows.map Grid.ofRows
private theorem box36653_8_gram66_run8_eq : (box36653_8_gram66_run0.bind (run row36653Orientation.signs 8 0xa0636052a05165a063a0a360a150a630a120a685a154a054a083)) = box36653_8_gram66_run8 := by decide +kernel

private def box36653_8_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram66_run8.bind (run row36653Orientation.signs 5 0xa0636052a05165a063a0))).map Grid.toRows)
private def box36653_8_gram66_run16 : Option (Grid 11) := box36653_8_gram66_run16Rows.map Grid.ofRows
private theorem box36653_8_gram66_run16_eq : (box36653_8_gram66_run8.bind (run row36653Orientation.signs 5 0xa0636052a05165a063a0)) = box36653_8_gram66_run16 := by decide +kernel

private theorem box36653_8_gram66_run : box36653_8_gram65_left.bind (run row36653Orientation.signs 21 0xa0636052a05165a063a0a360a150a630a120a685a154a054a0836052a321a12065a854a8a28531808150) = box36653_8_gram66_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa0636052a05165a063a0a360a150a630a120a685a154a054a0836052a321a12065a854a8a28531808150 box36653_8_gram66_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa0636052a05165a063a0a360a150a630a120a685a154a054a083 box36653_8_gram66_run8_eq (box36653_8_gram66_run16_eq))

def box36653_8_gram66 : Tree 11 := .close 21 0xa0636052a05165a063a0a360a150a630a120a685a154a054a0836052a321a12065a854a8a28531808150
private theorem box36653_8_gram66_checked : box36653_8_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram65_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram66_run (by decide +kernel)

private def box36653_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram65_right.bind (run row36653Orientation.signs 8 0x80a5a083a3213180a2502150a12050a8a285a085))).map Grid.toRows)
private def box36653_8_gram67_run0 : Option (Grid 11) := box36653_8_gram67_run0Rows.map Grid.ofRows
private theorem box36653_8_gram67_run0_eq : (box36653_8_gram65_right.bind (run row36653Orientation.signs 8 0x80a5a083a3213180a2502150a12050a8a285a085)) = box36653_8_gram67_run0 := by decide +kernel

private def box36653_8_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram67_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_8_gram67_run8 : Option (Grid 11) := box36653_8_gram67_run8Rows.map Grid.ofRows
private theorem box36653_8_gram67_run8_eq : (box36653_8_gram67_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_8_gram67_run8 := by decide +kernel

private theorem box36653_8_gram67_run : box36653_8_gram65_right.bind (run row36653Orientation.signs 10 0x80a5a083a3213180a2502150a12050a8a285a085) = box36653_8_gram67_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a3213180a2502150a12050a8a285a085 box36653_8_gram67_run0_eq (box36653_8_gram67_run8_eq)

def box36653_8_gram67 : Tree 11 := .close 10 0x80a5a083a3213180a2502150a12050a8a285a085
private theorem box36653_8_gram67_checked : box36653_8_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram67_run (by decide +kernel)

def box36653_8_gram65 : Tree 11 := .split 7 0xa054a0528210a285a08381508210 5 8 (-172840822932960) box36653_8_gram66 box36653_8_gram67
private theorem box36653_8_gram65_checked : box36653_8_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram65_run box36653_8_gram65_left_eq box36653_8_gram65_right_eq box36653_8_gram66_checked box36653_8_gram67_checked

private def box36653_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram64_right.bind (run row36653Orientation.signs 6 0xa054a0524286a285a0838210))).map Grid.toRows)
private def box36653_8_gram68_run0 : Option (Grid 11) := box36653_8_gram68_run0Rows.map Grid.ofRows
private theorem box36653_8_gram68_run0_eq : (box36653_8_gram64_right.bind (run row36653Orientation.signs 6 0xa054a0524286a285a0838210)) = box36653_8_gram68_run0 := by decide +kernel

private theorem box36653_8_gram68_run : box36653_8_gram64_right.bind (run row36653Orientation.signs 6 0xa054a0524286a285a0838210) = box36653_8_gram68_run0 :=
  box36653_8_gram68_run0_eq

private def box36653_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram68_run0 0 0 5 8 (-172840822932960) false).map Grid.toRows)
private def box36653_8_gram68_left : Option (Grid 11) := box36653_8_gram68_leftRows.map Grid.ofRows
private theorem box36653_8_gram68_left_eq : splitChild? row36653Orientation.signs box36653_8_gram68_run0 0 0 5 8 (-172840822932960) false = box36653_8_gram68_left := by decide +kernel

private def box36653_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram68_run0 0 0 5 8 (-172840822932960) true).map Grid.toRows)
private def box36653_8_gram68_right : Option (Grid 11) := box36653_8_gram68_rightRows.map Grid.ofRows
private theorem box36653_8_gram68_right_eq : splitChild? row36653Orientation.signs box36653_8_gram68_run0 0 0 5 8 (-172840822932960) true = box36653_8_gram68_right := by decide +kernel

private def box36653_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram68_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580))).map Grid.toRows)
private def box36653_8_gram69_run0 : Option (Grid 11) := box36653_8_gram69_run0Rows.map Grid.ofRows
private theorem box36653_8_gram69_run0_eq : (box36653_8_gram68_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580)) = box36653_8_gram69_run0 := by decide +kernel

private theorem box36653_8_gram69_run : box36653_8_gram68_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580) = box36653_8_gram69_run0 :=
  box36653_8_gram69_run0_eq

def box36653_8_gram69 : Tree 11 := .close 7 0xa054a083a36054a8a68560526580
private theorem box36653_8_gram69_checked : box36653_8_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram68_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram69_run (by decide +kernel)

private def box36653_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram68_right.bind (run row36653Orientation.signs 8 0xa054a083a380a360541040a5a083a3423260428664a260524380421064a8a685a2854085))).map Grid.toRows)
private def box36653_8_gram70_run0 : Option (Grid 11) := box36653_8_gram70_run0Rows.map Grid.ofRows
private theorem box36653_8_gram70_run0_eq : (box36653_8_gram68_right.bind (run row36653Orientation.signs 8 0xa054a083a380a360541040a5a083a3423260428664a260524380421064a8a685a2854085)) = box36653_8_gram70_run0 := by decide +kernel

private def box36653_8_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram70_run0.bind (run row36653Orientation.signs 8 0xa054a083a380a360541040a5a083a34232604286))).map Grid.toRows)
private def box36653_8_gram70_run8 : Option (Grid 11) := box36653_8_gram70_run8Rows.map Grid.ofRows
private theorem box36653_8_gram70_run8_eq : (box36653_8_gram70_run0.bind (run row36653Orientation.signs 8 0xa054a083a380a360541040a5a083a34232604286)) = box36653_8_gram70_run8 := by decide +kernel

private def box36653_8_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram70_run8.bind (run row36653Orientation.signs 2 0xa054a083))).map Grid.toRows)
private def box36653_8_gram70_run16 : Option (Grid 11) := box36653_8_gram70_run16Rows.map Grid.ofRows
private theorem box36653_8_gram70_run16_eq : (box36653_8_gram70_run8.bind (run row36653Orientation.signs 2 0xa054a083)) = box36653_8_gram70_run16 := by decide +kernel

private theorem box36653_8_gram70_run : box36653_8_gram68_right.bind (run row36653Orientation.signs 18 0xa054a083a380a360541040a5a083a3423260428664a260524380421064a8a685a2854085) = box36653_8_gram70_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa054a083a380a360541040a5a083a3423260428664a260524380421064a8a685a2854085 box36653_8_gram70_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa054a083a380a360541040a5a083a34232604286 box36653_8_gram70_run8_eq (box36653_8_gram70_run16_eq))

def box36653_8_gram70 : Tree 11 := .close 18 0xa054a083a380a360541040a5a083a3423260428664a260524380421064a8a685a2854085
private theorem box36653_8_gram70_checked : box36653_8_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram68_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram70_run (by decide +kernel)

def box36653_8_gram68 : Tree 11 := .split 6 0xa054a0524286a285a0838210 5 8 (-172840822932960) box36653_8_gram69 box36653_8_gram70
private theorem box36653_8_gram68_checked : box36653_8_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram64_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram68_run box36653_8_gram68_left_eq box36653_8_gram68_right_eq box36653_8_gram69_checked box36653_8_gram70_checked

def box36653_8_gram64 : Tree 11 := .split 2 0x81502150 0 8 (122349429750258) box36653_8_gram65 box36653_8_gram68
private theorem box36653_8_gram64_checked : box36653_8_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram58_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram64_run box36653_8_gram64_left_eq box36653_8_gram64_right_eq box36653_8_gram65_checked box36653_8_gram68_checked

def box36653_8_gram58 : Tree 11 := .split 4 0xa15465a854a882a5 0 5 (71858036567557) box36653_8_gram59 box36653_8_gram64
private theorem box36653_8_gram58_checked : box36653_8_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram57_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram58_run box36653_8_gram58_left_eq box36653_8_gram58_right_eq box36653_8_gram59_checked box36653_8_gram64_checked

private def box36653_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram57_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram71_run0 : Option (Grid 11) := box36653_8_gram71_run0Rows.map Grid.ofRows
private theorem box36653_8_gram71_run0_eq : (box36653_8_gram57_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram71_run0 := by decide +kernel

private theorem box36653_8_gram71_run : box36653_8_gram57_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_8_gram71_run0 :=
  box36653_8_gram71_run0_eq

private def box36653_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram71_run0 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram71_left : Option (Grid 11) := box36653_8_gram71_leftRows.map Grid.ofRows
private theorem box36653_8_gram71_left_eq : splitChild? row36653Orientation.signs box36653_8_gram71_run0 0 0 0 5 (71858036567557) false = box36653_8_gram71_left := by decide +kernel

private def box36653_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram71_run0 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram71_right : Option (Grid 11) := box36653_8_gram71_rightRows.map Grid.ofRows
private theorem box36653_8_gram71_right_eq : splitChild? row36653Orientation.signs box36653_8_gram71_run0 0 0 0 5 (71858036567557) true = box36653_8_gram71_right := by decide +kernel

private theorem box36653_8_gram72_run : box36653_8_gram71_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram71_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram71_left

private def box36653_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram71_left 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram72_left : Option (Grid 11) := box36653_8_gram72_leftRows.map Grid.ofRows
private theorem box36653_8_gram72_left_eq : splitChild? row36653Orientation.signs box36653_8_gram71_left 0 0 0 8 (122349429750258) false = box36653_8_gram72_left := by decide +kernel

private def box36653_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram71_left 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram72_right : Option (Grid 11) := box36653_8_gram72_rightRows.map Grid.ofRows
private theorem box36653_8_gram72_right_eq : splitChild? row36653Orientation.signs box36653_8_gram71_left 0 0 0 8 (122349429750258) true = box36653_8_gram72_right := by decide +kernel

private def box36653_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram72_left.bind (run row36653Orientation.signs 5 0x80535380531031808150))).map Grid.toRows)
private def box36653_8_gram73_run0 : Option (Grid 11) := box36653_8_gram73_run0Rows.map Grid.ofRows
private theorem box36653_8_gram73_run0_eq : (box36653_8_gram72_left.bind (run row36653Orientation.signs 5 0x80535380531031808150)) = box36653_8_gram73_run0 := by decide +kernel

private theorem box36653_8_gram73_run : box36653_8_gram72_left.bind (run row36653Orientation.signs 5 0x80535380531031808150) = box36653_8_gram73_run0 :=
  box36653_8_gram73_run0_eq

def box36653_8_gram73 : Tree 11 := .close 5 0x80535380531031808150
private theorem box36653_8_gram73_checked : box36653_8_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram72_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram73_run (by decide +kernel)

private def box36653_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram72_right.bind (run row36653Orientation.signs 7 0x8350853050835380531031808150))).map Grid.toRows)
private def box36653_8_gram74_run0 : Option (Grid 11) := box36653_8_gram74_run0Rows.map Grid.ofRows
private theorem box36653_8_gram74_run0_eq : (box36653_8_gram72_right.bind (run row36653Orientation.signs 7 0x8350853050835380531031808150)) = box36653_8_gram74_run0 := by decide +kernel

private theorem box36653_8_gram74_run : box36653_8_gram72_right.bind (run row36653Orientation.signs 7 0x8350853050835380531031808150) = box36653_8_gram74_run0 :=
  box36653_8_gram74_run0_eq

def box36653_8_gram74 : Tree 11 := .close 7 0x8350853050835380531031808150
private theorem box36653_8_gram74_checked : box36653_8_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram74_run (by decide +kernel)

def box36653_8_gram72 : Tree 11 := .split 0 0x0 0 8 (122349429750258) box36653_8_gram73 box36653_8_gram74
private theorem box36653_8_gram72_checked : box36653_8_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram71_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram72_run box36653_8_gram72_left_eq box36653_8_gram72_right_eq box36653_8_gram73_checked box36653_8_gram74_checked

private def box36653_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram71_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram75_run0 : Option (Grid 11) := box36653_8_gram75_run0Rows.map Grid.ofRows
private theorem box36653_8_gram75_run0_eq : (box36653_8_gram71_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram75_run0 := by decide +kernel

private theorem box36653_8_gram75_run : box36653_8_gram71_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram75_run0 :=
  box36653_8_gram75_run0_eq

private def box36653_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram75_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram75_left : Option (Grid 11) := box36653_8_gram75_leftRows.map Grid.ofRows
private theorem box36653_8_gram75_left_eq : splitChild? row36653Orientation.signs box36653_8_gram75_run0 0 0 0 8 (122349429750258) false = box36653_8_gram75_left := by decide +kernel

private def box36653_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram75_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram75_right : Option (Grid 11) := box36653_8_gram75_rightRows.map Grid.ofRows
private theorem box36653_8_gram75_right_eq : splitChild? row36653Orientation.signs box36653_8_gram75_run0 0 0 0 8 (122349429750258) true = box36653_8_gram75_right := by decide +kernel

private def box36653_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram75_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250))).map Grid.toRows)
private def box36653_8_gram76_run0 : Option (Grid 11) := box36653_8_gram76_run0Rows.map Grid.ofRows
private theorem box36653_8_gram76_run0_eq : (box36653_8_gram75_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250)) = box36653_8_gram76_run0 := by decide +kernel

private theorem box36653_8_gram76_run : box36653_8_gram75_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250) = box36653_8_gram76_run0 :=
  box36653_8_gram76_run0_eq

private def box36653_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram76_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram76_left : Option (Grid 11) := box36653_8_gram76_leftRows.map Grid.ofRows
private theorem box36653_8_gram76_left_eq : splitChild? row36653Orientation.signs box36653_8_gram76_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram76_left := by decide +kernel

private def box36653_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram76_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram76_right : Option (Grid 11) := box36653_8_gram76_rightRows.map Grid.ofRows
private theorem box36653_8_gram76_right_eq : splitChild? row36653Orientation.signs box36653_8_gram76_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram76_right := by decide +kernel

private def box36653_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram76_left.bind (run row36653Orientation.signs 3 0x50a880a5a085))).map Grid.toRows)
private def box36653_8_gram77_run0 : Option (Grid 11) := box36653_8_gram77_run0Rows.map Grid.ofRows
private theorem box36653_8_gram77_run0_eq : (box36653_8_gram76_left.bind (run row36653Orientation.signs 3 0x50a880a5a085)) = box36653_8_gram77_run0 := by decide +kernel

private theorem box36653_8_gram77_run : box36653_8_gram76_left.bind (run row36653Orientation.signs 3 0x50a880a5a085) = box36653_8_gram77_run0 :=
  box36653_8_gram77_run0_eq

def box36653_8_gram77 : Tree 11 := .close 3 0x50a880a5a085
private theorem box36653_8_gram77_checked : box36653_8_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram76_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram77_run (by decide +kernel)

private def box36653_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram76_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_8_gram78_run0 : Option (Grid 11) := box36653_8_gram78_run0Rows.map Grid.ofRows
private theorem box36653_8_gram78_run0_eq : (box36653_8_gram76_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_8_gram78_run0 := by decide +kernel

private theorem box36653_8_gram78_run : box36653_8_gram76_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_8_gram78_run0 :=
  box36653_8_gram78_run0_eq

def box36653_8_gram78 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_8_gram78_checked : box36653_8_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram76_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram78_run (by decide +kernel)

def box36653_8_gram76 : Tree 11 := .split 5 0xa052a2858210a0838250 5 8 (-122349429750259) box36653_8_gram77 box36653_8_gram78
private theorem box36653_8_gram76_checked : box36653_8_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram76_run box36653_8_gram76_left_eq box36653_8_gram76_right_eq box36653_8_gram77_checked box36653_8_gram78_checked

private def box36653_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram75_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150))).map Grid.toRows)
private def box36653_8_gram79_run0 : Option (Grid 11) := box36653_8_gram79_run0Rows.map Grid.ofRows
private theorem box36653_8_gram79_run0_eq : (box36653_8_gram75_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150)) = box36653_8_gram79_run0 := by decide +kernel

private theorem box36653_8_gram79_run : box36653_8_gram75_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150) = box36653_8_gram79_run0 :=
  box36653_8_gram79_run0_eq

private def box36653_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram79_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram79_left : Option (Grid 11) := box36653_8_gram79_leftRows.map Grid.ofRows
private theorem box36653_8_gram79_left_eq : splitChild? row36653Orientation.signs box36653_8_gram79_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram79_left := by decide +kernel

private def box36653_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram79_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram79_right : Option (Grid 11) := box36653_8_gram79_rightRows.map Grid.ofRows
private theorem box36653_8_gram79_right_eq : splitChild? row36653Orientation.signs box36653_8_gram79_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram79_right := by decide +kernel

private def box36653_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram79_left.bind (run row36653Orientation.signs 4 0xa085a05253a8a285))).map Grid.toRows)
private def box36653_8_gram80_run0 : Option (Grid 11) := box36653_8_gram80_run0Rows.map Grid.ofRows
private theorem box36653_8_gram80_run0_eq : (box36653_8_gram79_left.bind (run row36653Orientation.signs 4 0xa085a05253a8a285)) = box36653_8_gram80_run0 := by decide +kernel

private theorem box36653_8_gram80_run : box36653_8_gram79_left.bind (run row36653Orientation.signs 4 0xa085a05253a8a285) = box36653_8_gram80_run0 :=
  box36653_8_gram80_run0_eq

private def box36653_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram80_run0 0 0 0 5 (84480884863232) false).map Grid.toRows)
private def box36653_8_gram80_left : Option (Grid 11) := box36653_8_gram80_leftRows.map Grid.ofRows
private theorem box36653_8_gram80_left_eq : splitChild? row36653Orientation.signs box36653_8_gram80_run0 0 0 0 5 (84480884863232) false = box36653_8_gram80_left := by decide +kernel

private def box36653_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram80_run0 0 0 0 5 (84480884863232) true).map Grid.toRows)
private def box36653_8_gram80_right : Option (Grid 11) := box36653_8_gram80_rightRows.map Grid.ofRows
private theorem box36653_8_gram80_right_eq : splitChild? row36653Orientation.signs box36653_8_gram80_run0 0 0 0 5 (84480884863232) true = box36653_8_gram80_right := by decide +kernel

private def box36653_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram80_left.bind (run row36653Orientation.signs 6 0x30a5a385a085508353805310))).map Grid.toRows)
private def box36653_8_gram81_run0 : Option (Grid 11) := box36653_8_gram81_run0Rows.map Grid.ofRows
private theorem box36653_8_gram81_run0_eq : (box36653_8_gram80_left.bind (run row36653Orientation.signs 6 0x30a5a385a085508353805310)) = box36653_8_gram81_run0 := by decide +kernel

private theorem box36653_8_gram81_run : box36653_8_gram80_left.bind (run row36653Orientation.signs 6 0x30a5a385a085508353805310) = box36653_8_gram81_run0 :=
  box36653_8_gram81_run0_eq

def box36653_8_gram81 : Tree 11 := .close 6 0x30a5a385a085508353805310
private theorem box36653_8_gram81_checked : box36653_8_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram80_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram81_run (by decide +kernel)

private def box36653_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram80_right.bind (run row36653Orientation.signs 7 0x80a5a083a3213180a15081502150))).map Grid.toRows)
private def box36653_8_gram82_run0 : Option (Grid 11) := box36653_8_gram82_run0Rows.map Grid.ofRows
private theorem box36653_8_gram82_run0_eq : (box36653_8_gram80_right.bind (run row36653Orientation.signs 7 0x80a5a083a3213180a15081502150)) = box36653_8_gram82_run0 := by decide +kernel

private theorem box36653_8_gram82_run : box36653_8_gram80_right.bind (run row36653Orientation.signs 7 0x80a5a083a3213180a15081502150) = box36653_8_gram82_run0 :=
  box36653_8_gram82_run0_eq

def box36653_8_gram82 : Tree 11 := .close 7 0x80a5a083a3213180a15081502150
private theorem box36653_8_gram82_checked : box36653_8_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram80_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram82_run (by decide +kernel)

def box36653_8_gram80 : Tree 11 := .split 4 0xa085a05253a8a285 0 5 (84480884863232) box36653_8_gram81 box36653_8_gram82
private theorem box36653_8_gram80_checked : box36653_8_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram79_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram80_run box36653_8_gram80_left_eq box36653_8_gram80_right_eq box36653_8_gram81_checked box36653_8_gram82_checked

private def box36653_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram79_right.bind (run row36653Orientation.signs 6 0x50838053853053a850835380))).map Grid.toRows)
private def box36653_8_gram83_run0 : Option (Grid 11) := box36653_8_gram83_run0Rows.map Grid.ofRows
private theorem box36653_8_gram83_run0_eq : (box36653_8_gram79_right.bind (run row36653Orientation.signs 6 0x50838053853053a850835380)) = box36653_8_gram83_run0 := by decide +kernel

private theorem box36653_8_gram83_run : box36653_8_gram79_right.bind (run row36653Orientation.signs 6 0x50838053853053a850835380) = box36653_8_gram83_run0 :=
  box36653_8_gram83_run0_eq

def box36653_8_gram83 : Tree 11 := .close 6 0x50838053853053a850835380
private theorem box36653_8_gram83_checked : box36653_8_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram83_run (by decide +kernel)

def box36653_8_gram79 : Tree 11 := .split 5 0x53108210a08331808150 5 8 (-122349429750259) box36653_8_gram80 box36653_8_gram83
private theorem box36653_8_gram79_checked : box36653_8_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram75_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram79_run box36653_8_gram79_left_eq box36653_8_gram79_right_eq box36653_8_gram80_checked box36653_8_gram83_checked

def box36653_8_gram75 : Tree 11 := .split 1 0x2150 0 8 (122349429750258) box36653_8_gram76 box36653_8_gram79
private theorem box36653_8_gram75_checked : box36653_8_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram71_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram75_run box36653_8_gram75_left_eq box36653_8_gram75_right_eq box36653_8_gram76_checked box36653_8_gram79_checked

def box36653_8_gram71 : Tree 11 := .split 1 0x53a8 0 5 (71858036567557) box36653_8_gram72 box36653_8_gram75
private theorem box36653_8_gram71_checked : box36653_8_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram57_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram71_run box36653_8_gram71_left_eq box36653_8_gram71_right_eq box36653_8_gram72_checked box36653_8_gram75_checked

def box36653_8_gram57 : Tree 11 := .split 0 0x0 5 8 (-147595126341609) box36653_8_gram58 box36653_8_gram71
private theorem box36653_8_gram57_checked : box36653_8_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram57_run box36653_8_gram57_left_eq box36653_8_gram57_right_eq box36653_8_gram58_checked box36653_8_gram71_checked

private def box36653_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram56_right.bind (run row36653Orientation.signs 4 0x8210608340838130))).map Grid.toRows)
private def box36653_8_gram84_run0 : Option (Grid 11) := box36653_8_gram84_run0Rows.map Grid.ofRows
private theorem box36653_8_gram84_run0_eq : (box36653_8_gram56_right.bind (run row36653Orientation.signs 4 0x8210608340838130)) = box36653_8_gram84_run0 := by decide +kernel

private theorem box36653_8_gram84_run : box36653_8_gram56_right.bind (run row36653Orientation.signs 4 0x8210608340838130) = box36653_8_gram84_run0 :=
  box36653_8_gram84_run0_eq

private def box36653_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram84_run0 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram84_left : Option (Grid 11) := box36653_8_gram84_leftRows.map Grid.ofRows
private theorem box36653_8_gram84_left_eq : splitChild? row36653Orientation.signs box36653_8_gram84_run0 0 0 5 8 (-147595126341609) false = box36653_8_gram84_left := by decide +kernel

private def box36653_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram84_run0 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram84_right : Option (Grid 11) := box36653_8_gram84_rightRows.map Grid.ofRows
private theorem box36653_8_gram84_right_eq : splitChild? row36653Orientation.signs box36653_8_gram84_run0 0 0 5 8 (-147595126341609) true = box36653_8_gram84_right := by decide +kernel

private def box36653_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram84_left.bind (run row36653Orientation.signs 6 0xa052a285318054a882a581a5))).map Grid.toRows)
private def box36653_8_gram85_run0 : Option (Grid 11) := box36653_8_gram85_run0Rows.map Grid.ofRows
private theorem box36653_8_gram85_run0_eq : (box36653_8_gram84_left.bind (run row36653Orientation.signs 6 0xa052a285318054a882a581a5)) = box36653_8_gram85_run0 := by decide +kernel

private theorem box36653_8_gram85_run : box36653_8_gram84_left.bind (run row36653Orientation.signs 6 0xa052a285318054a882a581a5) = box36653_8_gram85_run0 :=
  box36653_8_gram85_run0_eq

private def box36653_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram85_run0 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram85_left : Option (Grid 11) := box36653_8_gram85_leftRows.map Grid.ofRows
private theorem box36653_8_gram85_left_eq : splitChild? row36653Orientation.signs box36653_8_gram85_run0 0 0 0 5 (71858036567557) false = box36653_8_gram85_left := by decide +kernel

private def box36653_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram85_run0 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram85_right : Option (Grid 11) := box36653_8_gram85_rightRows.map Grid.ofRows
private theorem box36653_8_gram85_right_eq : splitChild? row36653Orientation.signs box36653_8_gram85_run0 0 0 0 5 (71858036567557) true = box36653_8_gram85_right := by decide +kernel

private def box36653_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram85_left.bind (run row36653Orientation.signs 8 0x421032104085a0546152a052658021505310))).map Grid.toRows)
private def box36653_8_gram86_run0 : Option (Grid 11) := box36653_8_gram86_run0Rows.map Grid.ofRows
private theorem box36653_8_gram86_run0_eq : (box36653_8_gram85_left.bind (run row36653Orientation.signs 8 0x421032104085a0546152a052658021505310)) = box36653_8_gram86_run0 := by decide +kernel

private def box36653_8_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram86_run0.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_8_gram86_run8 : Option (Grid 11) := box36653_8_gram86_run8Rows.map Grid.ofRows
private theorem box36653_8_gram86_run8_eq : (box36653_8_gram86_run0.bind (run row36653Orientation.signs 1 0x4210)) = box36653_8_gram86_run8 := by decide +kernel

private theorem box36653_8_gram86_run : box36653_8_gram85_left.bind (run row36653Orientation.signs 9 0x421032104085a0546152a052658021505310) = box36653_8_gram86_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x421032104085a0546152a052658021505310 box36653_8_gram86_run0_eq (box36653_8_gram86_run8_eq)

private def box36653_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram86_run8 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram86_left : Option (Grid 11) := box36653_8_gram86_leftRows.map Grid.ofRows
private theorem box36653_8_gram86_left_eq : splitChild? row36653Orientation.signs box36653_8_gram86_run8 0 0 0 8 (172840822932959) false = box36653_8_gram86_left := by decide +kernel

private def box36653_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram86_run8 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram86_right : Option (Grid 11) := box36653_8_gram86_rightRows.map Grid.ofRows
private theorem box36653_8_gram86_right_eq : splitChild? row36653Orientation.signs box36653_8_gram86_run8 0 0 0 8 (172840822932959) true = box36653_8_gram86_right := by decide +kernel

private def box36653_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram86_left.bind (run row36653Orientation.signs 8 0xa45354a05360a4504350541053a840a5a083a34232104286a28564314380318081508210))).map Grid.toRows)
private def box36653_8_gram87_run0 : Option (Grid 11) := box36653_8_gram87_run0Rows.map Grid.ofRows
private theorem box36653_8_gram87_run0_eq : (box36653_8_gram86_left.bind (run row36653Orientation.signs 8 0xa45354a05360a4504350541053a840a5a083a34232104286a28564314380318081508210)) = box36653_8_gram87_run0 := by decide +kernel

private def box36653_8_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram87_run0.bind (run row36653Orientation.signs 8 0xa45354a05360a4504350541053a840a5a083a342))).map Grid.toRows)
private def box36653_8_gram87_run8 : Option (Grid 11) := box36653_8_gram87_run8Rows.map Grid.ofRows
private theorem box36653_8_gram87_run8_eq : (box36653_8_gram87_run0.bind (run row36653Orientation.signs 8 0xa45354a05360a4504350541053a840a5a083a342)) = box36653_8_gram87_run8 := by decide +kernel

private def box36653_8_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram87_run8.bind (run row36653Orientation.signs 2 0xa45354a0))).map Grid.toRows)
private def box36653_8_gram87_run16 : Option (Grid 11) := box36653_8_gram87_run16Rows.map Grid.ofRows
private theorem box36653_8_gram87_run16_eq : (box36653_8_gram87_run8.bind (run row36653Orientation.signs 2 0xa45354a0)) = box36653_8_gram87_run16 := by decide +kernel

private theorem box36653_8_gram87_run : box36653_8_gram86_left.bind (run row36653Orientation.signs 18 0xa45354a05360a4504350541053a840a5a083a34232104286a28564314380318081508210) = box36653_8_gram87_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa45354a05360a4504350541053a840a5a083a34232104286a28564314380318081508210 box36653_8_gram87_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa45354a05360a4504350541053a840a5a083a342 box36653_8_gram87_run8_eq (box36653_8_gram87_run16_eq))

def box36653_8_gram87 : Tree 11 := .close 18 0xa45354a05360a4504350541053a840a5a083a34232104286a28564314380318081508210
private theorem box36653_8_gram87_checked : box36653_8_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram86_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram87_run (by decide +kernel)

private def box36653_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram86_right.bind (run row36653Orientation.signs 8 0xa05454a3a06343815431a36053603160635053a860a8a6854085a0836152a3424381423165804380318081508130))).map Grid.toRows)
private def box36653_8_gram88_run0 : Option (Grid 11) := box36653_8_gram88_run0Rows.map Grid.ofRows
private theorem box36653_8_gram88_run0_eq : (box36653_8_gram86_right.bind (run row36653Orientation.signs 8 0xa05454a3a06343815431a36053603160635053a860a8a6854085a0836152a3424381423165804380318081508130)) = box36653_8_gram88_run0 := by decide +kernel

private def box36653_8_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram88_run0.bind (run row36653Orientation.signs 8 0xa05454a3a06343815431a36053603160635053a860a8a6854085a0836152))).map Grid.toRows)
private def box36653_8_gram88_run8 : Option (Grid 11) := box36653_8_gram88_run8Rows.map Grid.ofRows
private theorem box36653_8_gram88_run8_eq : (box36653_8_gram88_run0.bind (run row36653Orientation.signs 8 0xa05454a3a06343815431a36053603160635053a860a8a6854085a0836152)) = box36653_8_gram88_run8 := by decide +kernel

private def box36653_8_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram88_run8.bind (run row36653Orientation.signs 7 0xa05454a3a06343815431a3605360))).map Grid.toRows)
private def box36653_8_gram88_run16 : Option (Grid 11) := box36653_8_gram88_run16Rows.map Grid.ofRows
private theorem box36653_8_gram88_run16_eq : (box36653_8_gram88_run8.bind (run row36653Orientation.signs 7 0xa05454a3a06343815431a3605360)) = box36653_8_gram88_run16 := by decide +kernel

private theorem box36653_8_gram88_run : box36653_8_gram86_right.bind (run row36653Orientation.signs 23 0xa05454a3a06343815431a36053603160635053a860a8a6854085a0836152a3424381423165804380318081508130) = box36653_8_gram88_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa05454a3a06343815431a36053603160635053a860a8a6854085a0836152a3424381423165804380318081508130 box36653_8_gram88_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa05454a3a06343815431a36053603160635053a860a8a6854085a0836152 box36653_8_gram88_run8_eq (box36653_8_gram88_run16_eq))

def box36653_8_gram88 : Tree 11 := .close 23 0xa05454a3a06343815431a36053603160635053a860a8a6854085a0836152a3424381423165804380318081508130
private theorem box36653_8_gram88_checked : box36653_8_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram86_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram88_run (by decide +kernel)

def box36653_8_gram86 : Tree 11 := .split 9 0x421032104085a0546152a052658021505310 0 8 (172840822932959) box36653_8_gram87 box36653_8_gram88
private theorem box36653_8_gram86_checked : box36653_8_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram85_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram86_run box36653_8_gram86_left_eq box36653_8_gram86_right_eq box36653_8_gram87_checked box36653_8_gram88_checked

private def box36653_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram85_right.bind (run row36653Orientation.signs 8 0x4286a2856450821042104085a0546152605265802150))).map Grid.toRows)
private def box36653_8_gram89_run0 : Option (Grid 11) := box36653_8_gram89_run0Rows.map Grid.ofRows
private theorem box36653_8_gram89_run0_eq : (box36653_8_gram85_right.bind (run row36653Orientation.signs 8 0x4286a2856450821042104085a0546152605265802150)) = box36653_8_gram89_run0 := by decide +kernel

private def box36653_8_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram89_run0.bind (run row36653Orientation.signs 3 0x4286a2856450))).map Grid.toRows)
private def box36653_8_gram89_run8 : Option (Grid 11) := box36653_8_gram89_run8Rows.map Grid.ofRows
private theorem box36653_8_gram89_run8_eq : (box36653_8_gram89_run0.bind (run row36653Orientation.signs 3 0x4286a2856450)) = box36653_8_gram89_run8 := by decide +kernel

private theorem box36653_8_gram89_run : box36653_8_gram85_right.bind (run row36653Orientation.signs 11 0x4286a2856450821042104085a0546152605265802150) = box36653_8_gram89_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x4286a2856450821042104085a0546152605265802150 box36653_8_gram89_run0_eq (box36653_8_gram89_run8_eq)

private def box36653_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram89_run8 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram89_left : Option (Grid 11) := box36653_8_gram89_leftRows.map Grid.ofRows
private theorem box36653_8_gram89_left_eq : splitChild? row36653Orientation.signs box36653_8_gram89_run8 0 0 0 8 (172840822932959) false = box36653_8_gram89_left := by decide +kernel

private def box36653_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram89_run8 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram89_right : Option (Grid 11) := box36653_8_gram89_rightRows.map Grid.ofRows
private theorem box36653_8_gram89_right_eq : splitChild? row36653Orientation.signs box36653_8_gram89_run8 0 0 0 8 (172840822932959) true = box36653_8_gram89_right := by decide +kernel

private def box36653_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram89_left.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a685a083a3424380))).map Grid.toRows)
private def box36653_8_gram90_run0 : Option (Grid 11) := box36653_8_gram90_run0Rows.map Grid.ofRows
private theorem box36653_8_gram90_run0_eq : (box36653_8_gram89_left.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a685a083a3424380)) = box36653_8_gram90_run0 := by decide +kernel

private theorem box36653_8_gram90_run : box36653_8_gram89_left.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a685a083a3424380) = box36653_8_gram90_run0 :=
  box36653_8_gram90_run0_eq

def box36653_8_gram90 : Tree 11 := .close 8 0xa45040a5a083a360a685a083a3424380
private theorem box36653_8_gram90_checked : box36653_8_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram89_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram90_run (by decide +kernel)

private def box36653_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram89_right.bind (run row36653Orientation.signs 8 0xa453538143815431a36053603160435053a840856184a0836052a3424381643165804380318081508130))).map Grid.toRows)
private def box36653_8_gram91_run0 : Option (Grid 11) := box36653_8_gram91_run0Rows.map Grid.ofRows
private theorem box36653_8_gram91_run0_eq : (box36653_8_gram89_right.bind (run row36653Orientation.signs 8 0xa453538143815431a36053603160435053a840856184a0836052a3424381643165804380318081508130)) = box36653_8_gram91_run0 := by decide +kernel

private def box36653_8_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram91_run0.bind (run row36653Orientation.signs 8 0xa453538143815431a36053603160435053a840856184a0836052))).map Grid.toRows)
private def box36653_8_gram91_run8 : Option (Grid 11) := box36653_8_gram91_run8Rows.map Grid.ofRows
private theorem box36653_8_gram91_run8_eq : (box36653_8_gram91_run0.bind (run row36653Orientation.signs 8 0xa453538143815431a36053603160435053a840856184a0836052)) = box36653_8_gram91_run8 := by decide +kernel

private def box36653_8_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram91_run8.bind (run row36653Orientation.signs 5 0xa453538143815431a360))).map Grid.toRows)
private def box36653_8_gram91_run16 : Option (Grid 11) := box36653_8_gram91_run16Rows.map Grid.ofRows
private theorem box36653_8_gram91_run16_eq : (box36653_8_gram91_run8.bind (run row36653Orientation.signs 5 0xa453538143815431a360)) = box36653_8_gram91_run16 := by decide +kernel

private theorem box36653_8_gram91_run : box36653_8_gram89_right.bind (run row36653Orientation.signs 21 0xa453538143815431a36053603160435053a840856184a0836052a3424381643165804380318081508130) = box36653_8_gram91_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa453538143815431a36053603160435053a840856184a0836052a3424381643165804380318081508130 box36653_8_gram91_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa453538143815431a36053603160435053a840856184a0836052 box36653_8_gram91_run8_eq (box36653_8_gram91_run16_eq))

def box36653_8_gram91 : Tree 11 := .close 21 0xa453538143815431a36053603160435053a840856184a0836052a3424381643165804380318081508130
private theorem box36653_8_gram91_checked : box36653_8_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram89_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram91_run (by decide +kernel)

def box36653_8_gram89 : Tree 11 := .split 11 0x4286a2856450821042104085a0546152605265802150 0 8 (172840822932959) box36653_8_gram90 box36653_8_gram91
private theorem box36653_8_gram89_checked : box36653_8_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram85_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram89_run box36653_8_gram89_left_eq box36653_8_gram89_right_eq box36653_8_gram90_checked box36653_8_gram91_checked

def box36653_8_gram85 : Tree 11 := .split 6 0xa052a285318054a882a581a5 0 5 (71858036567557) box36653_8_gram86 box36653_8_gram89
private theorem box36653_8_gram85_checked : box36653_8_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram84_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram85_run box36653_8_gram85_left_eq box36653_8_gram85_right_eq box36653_8_gram86_checked box36653_8_gram89_checked

private theorem box36653_8_gram92_run : box36653_8_gram84_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram84_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram84_right

private def box36653_8_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram84_right 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram92_left : Option (Grid 11) := box36653_8_gram92_leftRows.map Grid.ofRows
private theorem box36653_8_gram92_left_eq : splitChild? row36653Orientation.signs box36653_8_gram84_right 0 0 0 5 (71858036567557) false = box36653_8_gram92_left := by decide +kernel

private def box36653_8_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram84_right 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram92_right : Option (Grid 11) := box36653_8_gram92_rightRows.map Grid.ofRows
private theorem box36653_8_gram92_right_eq : splitChild? row36653Orientation.signs box36653_8_gram84_right 0 0 0 5 (71858036567557) true = box36653_8_gram92_right := by decide +kernel

private def box36653_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram92_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram93_run0 : Option (Grid 11) := box36653_8_gram93_run0Rows.map Grid.ofRows
private theorem box36653_8_gram93_run0_eq : (box36653_8_gram92_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram93_run0 := by decide +kernel

private theorem box36653_8_gram93_run : box36653_8_gram92_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram93_run0 :=
  box36653_8_gram93_run0_eq

private def box36653_8_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram93_run0 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram93_left : Option (Grid 11) := box36653_8_gram93_leftRows.map Grid.ofRows
private theorem box36653_8_gram93_left_eq : splitChild? row36653Orientation.signs box36653_8_gram93_run0 0 0 0 8 (172840822932959) false = box36653_8_gram93_left := by decide +kernel

private def box36653_8_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram93_run0 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram93_right : Option (Grid 11) := box36653_8_gram93_rightRows.map Grid.ofRows
private theorem box36653_8_gram93_right_eq : splitChild? row36653Orientation.signs box36653_8_gram93_run0 0 0 0 8 (172840822932959) true = box36653_8_gram93_right := by decide +kernel

private def box36653_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram93_left.bind (run row36653Orientation.signs 8 0x8350853053a85083853053a8a342538043805360531042103210a2854083438031808210))).map Grid.toRows)
private def box36653_8_gram94_run0 : Option (Grid 11) := box36653_8_gram94_run0Rows.map Grid.ofRows
private theorem box36653_8_gram94_run0_eq : (box36653_8_gram93_left.bind (run row36653Orientation.signs 8 0x8350853053a85083853053a8a342538043805360531042103210a2854083438031808210)) = box36653_8_gram94_run0 := by decide +kernel

private def box36653_8_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram94_run0.bind (run row36653Orientation.signs 8 0x8350853053a85083853053a8a342538043805360))).map Grid.toRows)
private def box36653_8_gram94_run8 : Option (Grid 11) := box36653_8_gram94_run8Rows.map Grid.ofRows
private theorem box36653_8_gram94_run8_eq : (box36653_8_gram94_run0.bind (run row36653Orientation.signs 8 0x8350853053a85083853053a8a342538043805360)) = box36653_8_gram94_run8 := by decide +kernel

private def box36653_8_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram94_run8.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_8_gram94_run16 : Option (Grid 11) := box36653_8_gram94_run16Rows.map Grid.ofRows
private theorem box36653_8_gram94_run16_eq : (box36653_8_gram94_run8.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_8_gram94_run16 := by decide +kernel

private theorem box36653_8_gram94_run : box36653_8_gram93_left.bind (run row36653Orientation.signs 18 0x8350853053a85083853053a8a342538043805360531042103210a2854083438031808210) = box36653_8_gram94_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x8350853053a85083853053a8a342538043805360531042103210a2854083438031808210 box36653_8_gram94_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8350853053a85083853053a8a342538043805360 box36653_8_gram94_run8_eq (box36653_8_gram94_run16_eq))

def box36653_8_gram94 : Tree 11 := .close 18 0x8350853053a85083853053a8a342538043805360531042103210a2854083438031808210
private theorem box36653_8_gram94_checked : box36653_8_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram93_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram94_run (by decide +kernel)

private def box36653_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram93_right.bind (run row36653Orientation.signs 8 0x53a8a342438053606520531042103210a285608340834380318081508210))).map Grid.toRows)
private def box36653_8_gram95_run0 : Option (Grid 11) := box36653_8_gram95_run0Rows.map Grid.ofRows
private theorem box36653_8_gram95_run0_eq : (box36653_8_gram93_right.bind (run row36653Orientation.signs 8 0x53a8a342438053606520531042103210a285608340834380318081508210)) = box36653_8_gram95_run0 := by decide +kernel

private def box36653_8_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram95_run0.bind (run row36653Orientation.signs 7 0x53a8a34243805360652053104210))).map Grid.toRows)
private def box36653_8_gram95_run8 : Option (Grid 11) := box36653_8_gram95_run8Rows.map Grid.ofRows
private theorem box36653_8_gram95_run8_eq : (box36653_8_gram95_run0.bind (run row36653Orientation.signs 7 0x53a8a34243805360652053104210)) = box36653_8_gram95_run8 := by decide +kernel

private theorem box36653_8_gram95_run : box36653_8_gram93_right.bind (run row36653Orientation.signs 15 0x53a8a342438053606520531042103210a285608340834380318081508210) = box36653_8_gram95_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53a8a342438053606520531042103210a285608340834380318081508210 box36653_8_gram95_run0_eq (box36653_8_gram95_run8_eq)

def box36653_8_gram95 : Tree 11 := .close 15 0x53a8a342438053606520531042103210a285608340834380318081508210
private theorem box36653_8_gram95_checked : box36653_8_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram93_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram95_run (by decide +kernel)

def box36653_8_gram93 : Tree 11 := .split 1 0x2150 0 8 (172840822932959) box36653_8_gram94 box36653_8_gram95
private theorem box36653_8_gram93_checked : box36653_8_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram92_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram93_run box36653_8_gram93_left_eq box36653_8_gram93_right_eq box36653_8_gram94_checked box36653_8_gram95_checked

private def box36653_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram92_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram96_run0 : Option (Grid 11) := box36653_8_gram96_run0Rows.map Grid.ofRows
private theorem box36653_8_gram96_run0_eq : (box36653_8_gram92_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram96_run0 := by decide +kernel

private theorem box36653_8_gram96_run : box36653_8_gram92_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram96_run0 :=
  box36653_8_gram96_run0_eq

private def box36653_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram96_run0 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram96_left : Option (Grid 11) := box36653_8_gram96_leftRows.map Grid.ofRows
private theorem box36653_8_gram96_left_eq : splitChild? row36653Orientation.signs box36653_8_gram96_run0 0 0 0 8 (172840822932959) false = box36653_8_gram96_left := by decide +kernel

private def box36653_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram96_run0 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram96_right : Option (Grid 11) := box36653_8_gram96_rightRows.map Grid.ofRows
private theorem box36653_8_gram96_right_eq : splitChild? row36653Orientation.signs box36653_8_gram96_run0 0 0 0 8 (172840822932959) true = box36653_8_gram96_right := by decide +kernel

private def box36653_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram96_left.bind (run row36653Orientation.signs 8 0xa38443804210408353605310438031808210))).map Grid.toRows)
private def box36653_8_gram97_run0 : Option (Grid 11) := box36653_8_gram97_run0Rows.map Grid.ofRows
private theorem box36653_8_gram97_run0_eq : (box36653_8_gram96_left.bind (run row36653Orientation.signs 8 0xa38443804210408353605310438031808210)) = box36653_8_gram97_run0 := by decide +kernel

private def box36653_8_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram97_run0.bind (run row36653Orientation.signs 1 0xa384))).map Grid.toRows)
private def box36653_8_gram97_run8 : Option (Grid 11) := box36653_8_gram97_run8Rows.map Grid.ofRows
private theorem box36653_8_gram97_run8_eq : (box36653_8_gram97_run0.bind (run row36653Orientation.signs 1 0xa384)) = box36653_8_gram97_run8 := by decide +kernel

private theorem box36653_8_gram97_run : box36653_8_gram96_left.bind (run row36653Orientation.signs 9 0xa38443804210408353605310438031808210) = box36653_8_gram97_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa38443804210408353605310438031808210 box36653_8_gram97_run0_eq (box36653_8_gram97_run8_eq)

private def box36653_8_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram97_run8 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram97_left : Option (Grid 11) := box36653_8_gram97_leftRows.map Grid.ofRows
private theorem box36653_8_gram97_left_eq : splitChild? row36653Orientation.signs box36653_8_gram97_run8 0 0 5 8 (-122349429750259) false = box36653_8_gram97_left := by decide +kernel

private def box36653_8_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram97_run8 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram97_right : Option (Grid 11) := box36653_8_gram97_rightRows.map Grid.ofRows
private theorem box36653_8_gram97_right_eq : splitChild? row36653Orientation.signs box36653_8_gram97_run8 0 0 5 8 (-122349429750259) true = box36653_8_gram97_right := by decide +kernel

private def box36653_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram97_left.bind (run row36653Orientation.signs 2 0x3260a285))).map Grid.toRows)
private def box36653_8_gram98_run0 : Option (Grid 11) := box36653_8_gram98_run0Rows.map Grid.ofRows
private theorem box36653_8_gram98_run0_eq : (box36653_8_gram97_left.bind (run row36653Orientation.signs 2 0x3260a285)) = box36653_8_gram98_run0 := by decide +kernel

private theorem box36653_8_gram98_run : box36653_8_gram97_left.bind (run row36653Orientation.signs 2 0x3260a285) = box36653_8_gram98_run0 :=
  box36653_8_gram98_run0_eq

private def box36653_8_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram98_run0 0 0 0 5 (84480884863232) false).map Grid.toRows)
private def box36653_8_gram98_left : Option (Grid 11) := box36653_8_gram98_leftRows.map Grid.ofRows
private theorem box36653_8_gram98_left_eq : splitChild? row36653Orientation.signs box36653_8_gram98_run0 0 0 0 5 (84480884863232) false = box36653_8_gram98_left := by decide +kernel

private def box36653_8_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram98_run0 0 0 0 5 (84480884863232) true).map Grid.toRows)
private def box36653_8_gram98_right : Option (Grid 11) := box36653_8_gram98_rightRows.map Grid.ofRows
private theorem box36653_8_gram98_right_eq : splitChild? row36653Orientation.signs box36653_8_gram98_run0 0 0 0 5 (84480884863232) true = box36653_8_gram98_right := by decide +kernel

private def box36653_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram98_left.bind (run row36653Orientation.signs 8 0x8350853053a8a342423153803180536081502150))).map Grid.toRows)
private def box36653_8_gram99_run0 : Option (Grid 11) := box36653_8_gram99_run0Rows.map Grid.ofRows
private theorem box36653_8_gram99_run0_eq : (box36653_8_gram98_left.bind (run row36653Orientation.signs 8 0x8350853053a8a342423153803180536081502150)) = box36653_8_gram99_run0 := by decide +kernel

private def box36653_8_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram99_run0.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_8_gram99_run8 : Option (Grid 11) := box36653_8_gram99_run8Rows.map Grid.ofRows
private theorem box36653_8_gram99_run8_eq : (box36653_8_gram99_run0.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_8_gram99_run8 := by decide +kernel

private theorem box36653_8_gram99_run : box36653_8_gram98_left.bind (run row36653Orientation.signs 10 0x8350853053a8a342423153803180536081502150) = box36653_8_gram99_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8350853053a8a342423153803180536081502150 box36653_8_gram99_run0_eq (box36653_8_gram99_run8_eq)

def box36653_8_gram99 : Tree 11 := .close 10 0x8350853053a8a342423153803180536081502150
private theorem box36653_8_gram99_checked : box36653_8_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram98_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram99_run (by decide +kernel)

private def box36653_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram98_right.bind (run row36653Orientation.signs 8 0x53a8a3545431a321315053a8a3215360a152605265803180815021505410))).map Grid.toRows)
private def box36653_8_gram100_run0 : Option (Grid 11) := box36653_8_gram100_run0Rows.map Grid.ofRows
private theorem box36653_8_gram100_run0_eq : (box36653_8_gram98_right.bind (run row36653Orientation.signs 8 0x53a8a3545431a321315053a8a3215360a152605265803180815021505410)) = box36653_8_gram100_run0 := by decide +kernel

private def box36653_8_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram100_run0.bind (run row36653Orientation.signs 7 0x53a8a3545431a321315053a8a321))).map Grid.toRows)
private def box36653_8_gram100_run8 : Option (Grid 11) := box36653_8_gram100_run8Rows.map Grid.ofRows
private theorem box36653_8_gram100_run8_eq : (box36653_8_gram100_run0.bind (run row36653Orientation.signs 7 0x53a8a3545431a321315053a8a321)) = box36653_8_gram100_run8 := by decide +kernel

private theorem box36653_8_gram100_run : box36653_8_gram98_right.bind (run row36653Orientation.signs 15 0x53a8a3545431a321315053a8a3215360a152605265803180815021505410) = box36653_8_gram100_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53a8a3545431a321315053a8a3215360a152605265803180815021505410 box36653_8_gram100_run0_eq (box36653_8_gram100_run8_eq)

def box36653_8_gram100 : Tree 11 := .close 15 0x53a8a3545431a321315053a8a3215360a152605265803180815021505410
private theorem box36653_8_gram100_checked : box36653_8_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram98_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram100_run (by decide +kernel)

def box36653_8_gram98 : Tree 11 := .split 2 0x3260a285 0 5 (84480884863232) box36653_8_gram99 box36653_8_gram100
private theorem box36653_8_gram98_checked : box36653_8_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram97_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram98_run box36653_8_gram98_left_eq box36653_8_gram98_right_eq box36653_8_gram99_checked box36653_8_gram100_checked

private def box36653_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram97_right.bind (run row36653Orientation.signs 8 0x853053a8a3424286821081502150508353a8a2855380))).map Grid.toRows)
private def box36653_8_gram101_run0 : Option (Grid 11) := box36653_8_gram101_run0Rows.map Grid.ofRows
private theorem box36653_8_gram101_run0_eq : (box36653_8_gram97_right.bind (run row36653Orientation.signs 8 0x853053a8a3424286821081502150508353a8a2855380)) = box36653_8_gram101_run0 := by decide +kernel

private def box36653_8_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram101_run0.bind (run row36653Orientation.signs 3 0x853053a8a342))).map Grid.toRows)
private def box36653_8_gram101_run8 : Option (Grid 11) := box36653_8_gram101_run8Rows.map Grid.ofRows
private theorem box36653_8_gram101_run8_eq : (box36653_8_gram101_run0.bind (run row36653Orientation.signs 3 0x853053a8a342)) = box36653_8_gram101_run8 := by decide +kernel

private theorem box36653_8_gram101_run : box36653_8_gram97_right.bind (run row36653Orientation.signs 11 0x853053a8a3424286821081502150508353a8a2855380) = box36653_8_gram101_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a3424286821081502150508353a8a2855380 box36653_8_gram101_run0_eq (box36653_8_gram101_run8_eq)

def box36653_8_gram101 : Tree 11 := .close 11 0x853053a8a3424286821081502150508353a8a2855380
private theorem box36653_8_gram101_checked : box36653_8_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram97_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram101_run (by decide +kernel)

def box36653_8_gram97 : Tree 11 := .split 9 0xa38443804210408353605310438031808210 5 8 (-122349429750259) box36653_8_gram98 box36653_8_gram101
private theorem box36653_8_gram97_checked : box36653_8_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram96_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram97_run box36653_8_gram97_left_eq box36653_8_gram97_right_eq box36653_8_gram98_checked box36653_8_gram101_checked

private def box36653_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram96_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354543153a8a34243805410531042104286a285408343803180815081308210))).map Grid.toRows)
private def box36653_8_gram102_run0 : Option (Grid 11) := box36653_8_gram102_run0Rows.map Grid.ofRows
private theorem box36653_8_gram102_run0_eq : (box36653_8_gram96_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354543153a8a34243805410531042104286a285408343803180815081308210)) = box36653_8_gram102_run0 := by decide +kernel

private def box36653_8_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram102_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354543153a8a3424380541053104210))).map Grid.toRows)
private def box36653_8_gram102_run8 : Option (Grid 11) := box36653_8_gram102_run8Rows.map Grid.ofRows
private theorem box36653_8_gram102_run8_eq : (box36653_8_gram102_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354543153a8a3424380541053104210)) = box36653_8_gram102_run8 := by decide +kernel

private def box36653_8_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram102_run8.bind (run row36653Orientation.signs 3 0x532053a832a8))).map Grid.toRows)
private def box36653_8_gram102_run16 : Option (Grid 11) := box36653_8_gram102_run16Rows.map Grid.ofRows
private theorem box36653_8_gram102_run16_eq : (box36653_8_gram102_run8.bind (run row36653Orientation.signs 3 0x532053a832a8)) = box36653_8_gram102_run16 := by decide +kernel

private theorem box36653_8_gram102_run : box36653_8_gram96_right.bind (run row36653Orientation.signs 19 0x532053a832a8a354543153a8a34243805410531042104286a285408343803180815081308210) = box36653_8_gram102_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x532053a832a8a354543153a8a34243805410531042104286a285408343803180815081308210 box36653_8_gram102_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x532053a832a8a354543153a8a3424380541053104210 box36653_8_gram102_run8_eq (box36653_8_gram102_run16_eq))

def box36653_8_gram102 : Tree 11 := .close 19 0x532053a832a8a354543153a8a34243805410531042104286a285408343803180815081308210
private theorem box36653_8_gram102_checked : box36653_8_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram96_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram102_run (by decide +kernel)

def box36653_8_gram96 : Tree 11 := .split 1 0x2150 0 8 (172840822932959) box36653_8_gram97 box36653_8_gram102
private theorem box36653_8_gram96_checked : box36653_8_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram92_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram96_run box36653_8_gram96_left_eq box36653_8_gram96_right_eq box36653_8_gram97_checked box36653_8_gram102_checked

def box36653_8_gram92 : Tree 11 := .split 0 0x0 0 5 (71858036567557) box36653_8_gram93 box36653_8_gram96
private theorem box36653_8_gram92_checked : box36653_8_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram84_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram92_run box36653_8_gram92_left_eq box36653_8_gram92_right_eq box36653_8_gram93_checked box36653_8_gram96_checked

def box36653_8_gram84 : Tree 11 := .split 4 0x8210608340838130 5 8 (-147595126341609) box36653_8_gram85 box36653_8_gram92
private theorem box36653_8_gram84_checked : box36653_8_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram84_run box36653_8_gram84_left_eq box36653_8_gram84_right_eq box36653_8_gram85_checked box36653_8_gram92_checked

def box36653_8_gram56 : Tree 11 := .split 1 0x2150 0 8 (147595126341609) box36653_8_gram57 box36653_8_gram84
private theorem box36653_8_gram56_checked : box36653_8_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram56_run box36653_8_gram56_left_eq box36653_8_gram56_right_eq box36653_8_gram57_checked box36653_8_gram84_checked

def box36653_8_gram48 : Tree 11 := .split 0 0x0 0 5 (46612339976207) box36653_8_gram49 box36653_8_gram56
private theorem box36653_8_gram48_checked : box36653_8_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram48_run box36653_8_gram48_left_eq box36653_8_gram48_right_eq box36653_8_gram49_checked box36653_8_gram56_checked

private theorem box36653_8_gram103_run : box36653_8_gram47_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram47_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram47_right

private def box36653_8_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram47_right 0 0 0 5 (46612339976207) false).map Grid.toRows)
private def box36653_8_gram103_left : Option (Grid 11) := box36653_8_gram103_leftRows.map Grid.ofRows
private theorem box36653_8_gram103_left_eq : splitChild? row36653Orientation.signs box36653_8_gram47_right 0 0 0 5 (46612339976207) false = box36653_8_gram103_left := by decide +kernel

private def box36653_8_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram47_right 0 0 0 5 (46612339976207) true).map Grid.toRows)
private def box36653_8_gram103_right : Option (Grid 11) := box36653_8_gram103_rightRows.map Grid.ofRows
private theorem box36653_8_gram103_right_eq : splitChild? row36653Orientation.signs box36653_8_gram47_right 0 0 0 5 (46612339976207) true = box36653_8_gram103_right := by decide +kernel

private def box36653_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram103_left.bind (run row36653Orientation.signs 6 0x502121505320405150212150))).map Grid.toRows)
private def box36653_8_gram104_run0 : Option (Grid 11) := box36653_8_gram104_run0Rows.map Grid.ofRows
private theorem box36653_8_gram104_run0_eq : (box36653_8_gram103_left.bind (run row36653Orientation.signs 6 0x502121505320405150212150)) = box36653_8_gram104_run0 := by decide +kernel

private theorem box36653_8_gram104_run : box36653_8_gram103_left.bind (run row36653Orientation.signs 6 0x502121505320405150212150) = box36653_8_gram104_run0 :=
  box36653_8_gram104_run0_eq

private def box36653_8_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram104_run0 0 0 0 8 (147595126341609) false).map Grid.toRows)
private def box36653_8_gram104_left : Option (Grid 11) := box36653_8_gram104_leftRows.map Grid.ofRows
private theorem box36653_8_gram104_left_eq : splitChild? row36653Orientation.signs box36653_8_gram104_run0 0 0 0 8 (147595126341609) false = box36653_8_gram104_left := by decide +kernel

private def box36653_8_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram104_run0 0 0 0 8 (147595126341609) true).map Grid.toRows)
private def box36653_8_gram104_right : Option (Grid 11) := box36653_8_gram104_rightRows.map Grid.ofRows
private theorem box36653_8_gram104_right_eq : splitChild? row36653Orientation.signs box36653_8_gram104_run0 0 0 0 8 (147595126341609) true = box36653_8_gram104_right := by decide +kernel

private theorem box36653_8_gram105_run : box36653_8_gram104_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram104_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram104_left

private def box36653_8_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram104_left 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram105_left : Option (Grid 11) := box36653_8_gram105_leftRows.map Grid.ofRows
private theorem box36653_8_gram105_left_eq : splitChild? row36653Orientation.signs box36653_8_gram104_left 0 0 5 8 (-46612339976207) false = box36653_8_gram105_left := by decide +kernel

private def box36653_8_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram104_left 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram105_right : Option (Grid 11) := box36653_8_gram105_rightRows.map Grid.ofRows
private theorem box36653_8_gram105_right_eq : splitChild? row36653Orientation.signs box36653_8_gram104_left 0 0 5 8 (-46612339976207) true = box36653_8_gram105_right := by decide +kernel

private def box36653_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram105_left.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_8_gram106_run0 : Option (Grid 11) := box36653_8_gram106_run0Rows.map Grid.ofRows
private theorem box36653_8_gram106_run0_eq : (box36653_8_gram105_left.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_8_gram106_run0 := by decide +kernel

private theorem box36653_8_gram106_run : box36653_8_gram105_left.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_8_gram106_run0 :=
  box36653_8_gram106_run0_eq

def box36653_8_gram106 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_8_gram106_checked : box36653_8_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram105_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram106_run (by decide +kernel)

private def box36653_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram105_right.bind (run row36653Orientation.signs 8 0x4083405154804350853053a8408540515480))).map Grid.toRows)
private def box36653_8_gram107_run0 : Option (Grid 11) := box36653_8_gram107_run0Rows.map Grid.ofRows
private theorem box36653_8_gram107_run0_eq : (box36653_8_gram105_right.bind (run row36653Orientation.signs 8 0x4083405154804350853053a8408540515480)) = box36653_8_gram107_run0 := by decide +kernel

private def box36653_8_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram107_run0.bind (run row36653Orientation.signs 1 0x4083))).map Grid.toRows)
private def box36653_8_gram107_run8 : Option (Grid 11) := box36653_8_gram107_run8Rows.map Grid.ofRows
private theorem box36653_8_gram107_run8_eq : (box36653_8_gram107_run0.bind (run row36653Orientation.signs 1 0x4083)) = box36653_8_gram107_run8 := by decide +kernel

private theorem box36653_8_gram107_run : box36653_8_gram105_right.bind (run row36653Orientation.signs 9 0x4083405154804350853053a8408540515480) = box36653_8_gram107_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x4083405154804350853053a8408540515480 box36653_8_gram107_run0_eq (box36653_8_gram107_run8_eq)

def box36653_8_gram107 : Tree 11 := .close 9 0x4083405154804350853053a8408540515480
private theorem box36653_8_gram107_checked : box36653_8_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram105_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram107_run (by decide +kernel)

def box36653_8_gram105 : Tree 11 := .split 0 0x0 5 8 (-46612339976207) box36653_8_gram106 box36653_8_gram107
private theorem box36653_8_gram105_checked : box36653_8_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram104_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram105_run box36653_8_gram105_left_eq box36653_8_gram105_right_eq box36653_8_gram106_checked box36653_8_gram107_checked

private theorem box36653_8_gram108_run : box36653_8_gram104_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram104_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram104_right

private def box36653_8_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram104_right 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram108_left : Option (Grid 11) := box36653_8_gram108_leftRows.map Grid.ofRows
private theorem box36653_8_gram108_left_eq : splitChild? row36653Orientation.signs box36653_8_gram104_right 0 0 5 8 (-46612339976207) false = box36653_8_gram108_left := by decide +kernel

private def box36653_8_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram104_right 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram108_right : Option (Grid 11) := box36653_8_gram108_rightRows.map Grid.ofRows
private theorem box36653_8_gram108_right_eq : splitChild? row36653Orientation.signs box36653_8_gram104_right 0 0 5 8 (-46612339976207) true = box36653_8_gram108_right := by decide +kernel

private def box36653_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram108_left.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_8_gram109_run0 : Option (Grid 11) := box36653_8_gram109_run0Rows.map Grid.ofRows
private theorem box36653_8_gram109_run0_eq : (box36653_8_gram108_left.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_8_gram109_run0 := by decide +kernel

private theorem box36653_8_gram109_run : box36653_8_gram108_left.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_8_gram109_run0 :=
  box36653_8_gram109_run0_eq

def box36653_8_gram109 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_8_gram109_checked : box36653_8_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram108_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram109_run (by decide +kernel)

private def box36653_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram108_right.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_8_gram110_run0 : Option (Grid 11) := box36653_8_gram110_run0Rows.map Grid.ofRows
private theorem box36653_8_gram110_run0_eq : (box36653_8_gram108_right.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_8_gram110_run0 := by decide +kernel

private theorem box36653_8_gram110_run : box36653_8_gram108_right.bind (run row36653Orientation.signs 2 0x853053a8) = box36653_8_gram110_run0 :=
  box36653_8_gram110_run0_eq

def box36653_8_gram110 : Tree 11 := .close 2 0x853053a8
private theorem box36653_8_gram110_checked : box36653_8_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram108_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram110_run (by decide +kernel)

def box36653_8_gram108 : Tree 11 := .split 0 0x0 5 8 (-46612339976207) box36653_8_gram109 box36653_8_gram110
private theorem box36653_8_gram108_checked : box36653_8_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram104_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram108_run box36653_8_gram108_left_eq box36653_8_gram108_right_eq box36653_8_gram109_checked box36653_8_gram110_checked

def box36653_8_gram104 : Tree 11 := .split 6 0x502121505320405150212150 0 8 (147595126341609) box36653_8_gram105 box36653_8_gram108
private theorem box36653_8_gram104_checked : box36653_8_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram103_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram104_run box36653_8_gram104_left_eq box36653_8_gram104_right_eq box36653_8_gram105_checked box36653_8_gram108_checked

private def box36653_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram103_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram111_run0 : Option (Grid 11) := box36653_8_gram111_run0Rows.map Grid.ofRows
private theorem box36653_8_gram111_run0_eq : (box36653_8_gram103_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram111_run0 := by decide +kernel

private theorem box36653_8_gram111_run : box36653_8_gram103_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram111_run0 :=
  box36653_8_gram111_run0_eq

private def box36653_8_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram111_run0 0 0 0 8 (147595126341609) false).map Grid.toRows)
private def box36653_8_gram111_left : Option (Grid 11) := box36653_8_gram111_leftRows.map Grid.ofRows
private theorem box36653_8_gram111_left_eq : splitChild? row36653Orientation.signs box36653_8_gram111_run0 0 0 0 8 (147595126341609) false = box36653_8_gram111_left := by decide +kernel

private def box36653_8_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram111_run0 0 0 0 8 (147595126341609) true).map Grid.toRows)
private def box36653_8_gram111_right : Option (Grid 11) := box36653_8_gram111_rightRows.map Grid.ofRows
private theorem box36653_8_gram111_right_eq : splitChild? row36653Orientation.signs box36653_8_gram111_run0 0 0 0 8 (147595126341609) true = box36653_8_gram111_right := by decide +kernel

private theorem box36653_8_gram112_run : box36653_8_gram111_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram111_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram111_left

private def box36653_8_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram111_left 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram112_left : Option (Grid 11) := box36653_8_gram112_leftRows.map Grid.ofRows
private theorem box36653_8_gram112_left_eq : splitChild? row36653Orientation.signs box36653_8_gram111_left 0 0 5 8 (-46612339976207) false = box36653_8_gram112_left := by decide +kernel

private def box36653_8_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram111_left 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram112_right : Option (Grid 11) := box36653_8_gram112_rightRows.map Grid.ofRows
private theorem box36653_8_gram112_right_eq : splitChild? row36653Orientation.signs box36653_8_gram111_left 0 0 5 8 (-46612339976207) true = box36653_8_gram112_right := by decide +kernel

private def box36653_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram112_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram113_run0 : Option (Grid 11) := box36653_8_gram113_run0Rows.map Grid.ofRows
private theorem box36653_8_gram113_run0_eq : (box36653_8_gram112_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram113_run0 := by decide +kernel

private theorem box36653_8_gram113_run : box36653_8_gram112_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_8_gram113_run0 :=
  box36653_8_gram113_run0_eq

private def box36653_8_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram113_run0 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram113_left : Option (Grid 11) := box36653_8_gram113_leftRows.map Grid.ofRows
private theorem box36653_8_gram113_left_eq : splitChild? row36653Orientation.signs box36653_8_gram113_run0 0 0 0 5 (71858036567557) false = box36653_8_gram113_left := by decide +kernel

private def box36653_8_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram113_run0 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram113_right : Option (Grid 11) := box36653_8_gram113_rightRows.map Grid.ofRows
private theorem box36653_8_gram113_right_eq : splitChild? row36653Orientation.signs box36653_8_gram113_run0 0 0 0 5 (71858036567557) true = box36653_8_gram113_right := by decide +kernel

private def box36653_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram113_left.bind (run row36653Orientation.signs 8 0x80535380532050835310321053a85083853053a85083853053203120321053a85083853053203120321031202150))).map Grid.toRows)
private def box36653_8_gram114_run0 : Option (Grid 11) := box36653_8_gram114_run0Rows.map Grid.ofRows
private theorem box36653_8_gram114_run0_eq : (box36653_8_gram113_left.bind (run row36653Orientation.signs 8 0x80535380532050835310321053a85083853053a85083853053203120321053a85083853053203120321031202150)) = box36653_8_gram114_run0 := by decide +kernel

private def box36653_8_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram114_run0.bind (run row36653Orientation.signs 8 0x80535380532050835310321053a85083853053a850838530532031203210))).map Grid.toRows)
private def box36653_8_gram114_run8 : Option (Grid 11) := box36653_8_gram114_run8Rows.map Grid.ofRows
private theorem box36653_8_gram114_run8_eq : (box36653_8_gram114_run0.bind (run row36653Orientation.signs 8 0x80535380532050835310321053a85083853053a850838530532031203210)) = box36653_8_gram114_run8 := by decide +kernel

private def box36653_8_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram114_run8.bind (run row36653Orientation.signs 7 0x80535380532050835310321053a8))).map Grid.toRows)
private def box36653_8_gram114_run16 : Option (Grid 11) := box36653_8_gram114_run16Rows.map Grid.ofRows
private theorem box36653_8_gram114_run16_eq : (box36653_8_gram114_run8.bind (run row36653Orientation.signs 7 0x80535380532050835310321053a8)) = box36653_8_gram114_run16 := by decide +kernel

private theorem box36653_8_gram114_run : box36653_8_gram113_left.bind (run row36653Orientation.signs 23 0x80535380532050835310321053a85083853053a85083853053203120321053a85083853053203120321031202150) = box36653_8_gram114_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x80535380532050835310321053a85083853053a85083853053203120321053a85083853053203120321031202150 box36653_8_gram114_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x80535380532050835310321053a85083853053a850838530532031203210 box36653_8_gram114_run8_eq (box36653_8_gram114_run16_eq))

def box36653_8_gram114 : Tree 11 := .close 23 0x80535380532050835310321053a85083853053a85083853053203120321053a85083853053203120321031202150
private theorem box36653_8_gram114_checked : box36653_8_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram113_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram114_run (by decide +kernel)

private theorem box36653_8_gram115_run : box36653_8_gram113_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram113_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram113_right

private def box36653_8_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram113_right 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram115_left : Option (Grid 11) := box36653_8_gram115_leftRows.map Grid.ofRows
private theorem box36653_8_gram115_left_eq : splitChild? row36653Orientation.signs box36653_8_gram113_right 0 0 0 8 (122349429750258) false = box36653_8_gram115_left := by decide +kernel

private def box36653_8_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram113_right 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram115_right : Option (Grid 11) := box36653_8_gram115_rightRows.map Grid.ofRows
private theorem box36653_8_gram115_right_eq : splitChild? row36653Orientation.signs box36653_8_gram113_right 0 0 0 8 (122349429750258) true = box36653_8_gram115_right := by decide +kernel

private def box36653_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram115_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031808150))).map Grid.toRows)
private def box36653_8_gram116_run0 : Option (Grid 11) := box36653_8_gram116_run0Rows.map Grid.ofRows
private theorem box36653_8_gram116_run0_eq : (box36653_8_gram115_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031808150)) = box36653_8_gram116_run0 := by decide +kernel

private theorem box36653_8_gram116_run : box36653_8_gram115_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031808150) = box36653_8_gram116_run0 :=
  box36653_8_gram116_run0_eq

def box36653_8_gram116 : Tree 11 := .close 7 0x853053a8a3855380531031808150
private theorem box36653_8_gram116_checked : box36653_8_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram115_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram116_run (by decide +kernel)

private def box36653_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram115_right.bind (run row36653Orientation.signs 6 0x853053a8a385538053103180))).map Grid.toRows)
private def box36653_8_gram117_run0 : Option (Grid 11) := box36653_8_gram117_run0Rows.map Grid.ofRows
private theorem box36653_8_gram117_run0_eq : (box36653_8_gram115_right.bind (run row36653Orientation.signs 6 0x853053a8a385538053103180)) = box36653_8_gram117_run0 := by decide +kernel

private theorem box36653_8_gram117_run : box36653_8_gram115_right.bind (run row36653Orientation.signs 6 0x853053a8a385538053103180) = box36653_8_gram117_run0 :=
  box36653_8_gram117_run0_eq

def box36653_8_gram117 : Tree 11 := .close 6 0x853053a8a385538053103180
private theorem box36653_8_gram117_checked : box36653_8_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram115_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram117_run (by decide +kernel)

def box36653_8_gram115 : Tree 11 := .split 0 0x0 0 8 (122349429750258) box36653_8_gram116 box36653_8_gram117
private theorem box36653_8_gram115_checked : box36653_8_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram113_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram115_run box36653_8_gram115_left_eq box36653_8_gram115_right_eq box36653_8_gram116_checked box36653_8_gram117_checked

def box36653_8_gram113 : Tree 11 := .split 1 0x53a8 0 5 (71858036567557) box36653_8_gram114 box36653_8_gram115
private theorem box36653_8_gram113_checked : box36653_8_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram112_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram113_run box36653_8_gram113_left_eq box36653_8_gram113_right_eq box36653_8_gram114_checked box36653_8_gram115_checked

private def box36653_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram112_right.bind (run row36653Orientation.signs 7 0x54804051548053a8a28540515480))).map Grid.toRows)
private def box36653_8_gram118_run0 : Option (Grid 11) := box36653_8_gram118_run0Rows.map Grid.ofRows
private theorem box36653_8_gram118_run0_eq : (box36653_8_gram112_right.bind (run row36653Orientation.signs 7 0x54804051548053a8a28540515480)) = box36653_8_gram118_run0 := by decide +kernel

private theorem box36653_8_gram118_run : box36653_8_gram112_right.bind (run row36653Orientation.signs 7 0x54804051548053a8a28540515480) = box36653_8_gram118_run0 :=
  box36653_8_gram118_run0_eq

private def box36653_8_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram118_run0 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram118_left : Option (Grid 11) := box36653_8_gram118_leftRows.map Grid.ofRows
private theorem box36653_8_gram118_left_eq : splitChild? row36653Orientation.signs box36653_8_gram118_run0 0 0 0 5 (71858036567557) false = box36653_8_gram118_left := by decide +kernel

private def box36653_8_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram118_run0 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram118_right : Option (Grid 11) := box36653_8_gram118_rightRows.map Grid.ofRows
private theorem box36653_8_gram118_right_eq : splitChild? row36653Orientation.signs box36653_8_gram118_run0 0 0 0 5 (71858036567557) true = box36653_8_gram118_right := by decide +kernel

private def box36653_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram118_left.bind (run row36653Orientation.signs 8 0xa540a4305410431040a550a4a054a08354a13120a38540858053a152a05240515480538021505320))).map Grid.toRows)
private def box36653_8_gram119_run0 : Option (Grid 11) := box36653_8_gram119_run0Rows.map Grid.ofRows
private theorem box36653_8_gram119_run0_eq : (box36653_8_gram118_left.bind (run row36653Orientation.signs 8 0xa540a4305410431040a550a4a054a08354a13120a38540858053a152a05240515480538021505320)) = box36653_8_gram119_run0 := by decide +kernel

private def box36653_8_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram119_run0.bind (run row36653Orientation.signs 8 0xa540a4305410431040a550a4a054a08354a13120a3854085))).map Grid.toRows)
private def box36653_8_gram119_run8 : Option (Grid 11) := box36653_8_gram119_run8Rows.map Grid.ofRows
private theorem box36653_8_gram119_run8_eq : (box36653_8_gram119_run0.bind (run row36653Orientation.signs 8 0xa540a4305410431040a550a4a054a08354a13120a3854085)) = box36653_8_gram119_run8 := by decide +kernel

private def box36653_8_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram119_run8.bind (run row36653Orientation.signs 4 0xa540a43054104310))).map Grid.toRows)
private def box36653_8_gram119_run16 : Option (Grid 11) := box36653_8_gram119_run16Rows.map Grid.ofRows
private theorem box36653_8_gram119_run16_eq : (box36653_8_gram119_run8.bind (run row36653Orientation.signs 4 0xa540a43054104310)) = box36653_8_gram119_run16 := by decide +kernel

private theorem box36653_8_gram119_run : box36653_8_gram118_left.bind (run row36653Orientation.signs 20 0xa540a4305410431040a550a4a054a08354a13120a38540858053a152a05240515480538021505320) = box36653_8_gram119_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0xa540a4305410431040a550a4a054a08354a13120a38540858053a152a05240515480538021505320 box36653_8_gram119_run0_eq (run_from_eq row36653Orientation.signs 8 4 0xa540a4305410431040a550a4a054a08354a13120a3854085 box36653_8_gram119_run8_eq (box36653_8_gram119_run16_eq))

def box36653_8_gram119 : Tree 11 := .close 20 0xa540a4305410431040a550a4a054a08354a13120a38540858053a152a05240515480538021505320
private theorem box36653_8_gram119_checked : box36653_8_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram118_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram119_run (by decide +kernel)

private def box36653_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram118_right.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340a154a054a08354a1405154a0a340a185a054a08354a14051548043808150a385a1528152a05240515380825021505320))).map Grid.toRows)
private def box36653_8_gram120_run0 : Option (Grid 11) := box36653_8_gram120_run0Rows.map Grid.ofRows
private theorem box36653_8_gram120_run0_eq : (box36653_8_gram118_right.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340a154a054a08354a1405154a0a340a185a054a08354a14051548043808150a385a1528152a05240515380825021505320)) = box36653_8_gram120_run0 := by decide +kernel

private def box36653_8_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram120_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340a154a054a08354a1405154a0a340a185a054a08354a14051548043808150a385))).map Grid.toRows)
private def box36653_8_gram120_run8 : Option (Grid 11) := box36653_8_gram120_run8Rows.map Grid.ofRows
private theorem box36653_8_gram120_run8_eq : (box36653_8_gram120_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340a154a054a08354a1405154a0a340a185a054a08354a14051548043808150a385)) = box36653_8_gram120_run8 := by decide +kernel

private def box36653_8_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram120_run8.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340a154a054a08354a1405154a0a340a185))).map Grid.toRows)
private def box36653_8_gram120_run16 : Option (Grid 11) := box36653_8_gram120_run16Rows.map Grid.ofRows
private theorem box36653_8_gram120_run16_eq : (box36653_8_gram120_run8.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340a154a054a08354a1405154a0a340a185)) = box36653_8_gram120_run16 := by decide +kernel

private def box36653_8_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram120_run16.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340))).map Grid.toRows)
private def box36653_8_gram120_run24 : Option (Grid 11) := box36653_8_gram120_run24Rows.map Grid.ofRows
private theorem box36653_8_gram120_run24_eq : (box36653_8_gram120_run16.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340)) = box36653_8_gram120_run24 := by decide +kernel

private theorem box36653_8_gram120_run : box36653_8_gram118_right.bind (run row36653Orientation.signs 32 0xa054a08354a1a45154a0a450a150a340a154a054a08354a1405154a0a340a185a054a08354a14051548043808150a385a1528152a05240515380825021505320) = box36653_8_gram120_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0xa054a08354a1a45154a0a450a150a340a154a054a08354a1405154a0a340a185a054a08354a14051548043808150a385a1528152a05240515380825021505320 box36653_8_gram120_run0_eq (run_from_eq row36653Orientation.signs 8 16 0xa054a08354a1a45154a0a450a150a340a154a054a08354a1405154a0a340a185a054a08354a14051548043808150a385 box36653_8_gram120_run8_eq (run_from_eq row36653Orientation.signs 8 8 0xa054a08354a1a45154a0a450a150a340a154a054a08354a1405154a0a340a185 box36653_8_gram120_run16_eq (box36653_8_gram120_run24_eq)))

def box36653_8_gram120 : Tree 11 := .close 32 0xa054a08354a1a45154a0a450a150a340a154a054a08354a1405154a0a340a185a054a08354a14051548043808150a385a1528152a05240515380825021505320
private theorem box36653_8_gram120_checked : box36653_8_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram118_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram120_run (by decide +kernel)

def box36653_8_gram118 : Tree 11 := .split 7 0x54804051548053a8a28540515480 0 5 (71858036567557) box36653_8_gram119 box36653_8_gram120
private theorem box36653_8_gram118_checked : box36653_8_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram112_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram118_run box36653_8_gram118_left_eq box36653_8_gram118_right_eq box36653_8_gram119_checked box36653_8_gram120_checked

def box36653_8_gram112 : Tree 11 := .split 0 0x0 5 8 (-46612339976207) box36653_8_gram113 box36653_8_gram118
private theorem box36653_8_gram112_checked : box36653_8_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram111_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram112_run box36653_8_gram112_left_eq box36653_8_gram112_right_eq box36653_8_gram113_checked box36653_8_gram118_checked

private def box36653_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram111_right.bind (run row36653Orientation.signs 3 0x408343804083))).map Grid.toRows)
private def box36653_8_gram121_run0 : Option (Grid 11) := box36653_8_gram121_run0Rows.map Grid.ofRows
private theorem box36653_8_gram121_run0_eq : (box36653_8_gram111_right.bind (run row36653Orientation.signs 3 0x408343804083)) = box36653_8_gram121_run0 := by decide +kernel

private theorem box36653_8_gram121_run : box36653_8_gram111_right.bind (run row36653Orientation.signs 3 0x408343804083) = box36653_8_gram121_run0 :=
  box36653_8_gram121_run0_eq

private def box36653_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram121_run0 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram121_left : Option (Grid 11) := box36653_8_gram121_leftRows.map Grid.ofRows
private theorem box36653_8_gram121_left_eq : splitChild? row36653Orientation.signs box36653_8_gram121_run0 0 0 5 8 (-46612339976207) false = box36653_8_gram121_left := by decide +kernel

private def box36653_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram121_run0 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram121_right : Option (Grid 11) := box36653_8_gram121_rightRows.map Grid.ofRows
private theorem box36653_8_gram121_right_eq : splitChild? row36653Orientation.signs box36653_8_gram121_run0 0 0 5 8 (-46612339976207) true = box36653_8_gram121_right := by decide +kernel

private def box36653_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram121_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram122_run0 : Option (Grid 11) := box36653_8_gram122_run0Rows.map Grid.ofRows
private theorem box36653_8_gram122_run0_eq : (box36653_8_gram121_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram122_run0 := by decide +kernel

private theorem box36653_8_gram122_run : box36653_8_gram121_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_8_gram122_run0 :=
  box36653_8_gram122_run0_eq

private def box36653_8_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram122_run0 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram122_left : Option (Grid 11) := box36653_8_gram122_leftRows.map Grid.ofRows
private theorem box36653_8_gram122_left_eq : splitChild? row36653Orientation.signs box36653_8_gram122_run0 0 0 0 5 (71858036567557) false = box36653_8_gram122_left := by decide +kernel

private def box36653_8_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram122_run0 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram122_right : Option (Grid 11) := box36653_8_gram122_rightRows.map Grid.ofRows
private theorem box36653_8_gram122_right_eq : splitChild? row36653Orientation.signs box36653_8_gram122_run0 0 0 0 5 (71858036567557) true = box36653_8_gram122_right := by decide +kernel

private def box36653_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram122_left.bind (run row36653Orientation.signs 4 0x5320321031202150))).map Grid.toRows)
private def box36653_8_gram123_run0 : Option (Grid 11) := box36653_8_gram123_run0Rows.map Grid.ofRows
private theorem box36653_8_gram123_run0_eq : (box36653_8_gram122_left.bind (run row36653Orientation.signs 4 0x5320321031202150)) = box36653_8_gram123_run0 := by decide +kernel

private theorem box36653_8_gram123_run : box36653_8_gram122_left.bind (run row36653Orientation.signs 4 0x5320321031202150) = box36653_8_gram123_run0 :=
  box36653_8_gram123_run0_eq

private def box36653_8_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram123_run0 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram123_left : Option (Grid 11) := box36653_8_gram123_leftRows.map Grid.ofRows
private theorem box36653_8_gram123_left_eq : splitChild? row36653Orientation.signs box36653_8_gram123_run0 0 0 0 8 (172840822932959) false = box36653_8_gram123_left := by decide +kernel

private def box36653_8_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram123_run0 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram123_right : Option (Grid 11) := box36653_8_gram123_rightRows.map Grid.ofRows
private theorem box36653_8_gram123_right_eq : splitChild? row36653Orientation.signs box36653_8_gram123_run0 0 0 0 8 (172840822932959) true = box36653_8_gram123_right := by decide +kernel

private def box36653_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram123_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_8_gram124_run0 : Option (Grid 11) := box36653_8_gram124_run0Rows.map Grid.ofRows
private theorem box36653_8_gram124_run0_eq : (box36653_8_gram123_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_8_gram124_run0 := by decide +kernel

private theorem box36653_8_gram124_run : box36653_8_gram123_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_8_gram124_run0 :=
  box36653_8_gram124_run0_eq

def box36653_8_gram124 : Tree 11 := .close 2 0x80535380
private theorem box36653_8_gram124_checked : box36653_8_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram123_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram124_run (by decide +kernel)

private def box36653_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram123_right.bind (run row36653Orientation.signs 5 0x853053a8a38550835380))).map Grid.toRows)
private def box36653_8_gram125_run0 : Option (Grid 11) := box36653_8_gram125_run0Rows.map Grid.ofRows
private theorem box36653_8_gram125_run0_eq : (box36653_8_gram123_right.bind (run row36653Orientation.signs 5 0x853053a8a38550835380)) = box36653_8_gram125_run0 := by decide +kernel

private theorem box36653_8_gram125_run : box36653_8_gram123_right.bind (run row36653Orientation.signs 5 0x853053a8a38550835380) = box36653_8_gram125_run0 :=
  box36653_8_gram125_run0_eq

def box36653_8_gram125 : Tree 11 := .close 5 0x853053a8a38550835380
private theorem box36653_8_gram125_checked : box36653_8_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram123_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram125_run (by decide +kernel)

def box36653_8_gram123 : Tree 11 := .split 4 0x5320321031202150 0 8 (172840822932959) box36653_8_gram124 box36653_8_gram125
private theorem box36653_8_gram123_checked : box36653_8_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram122_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram123_run box36653_8_gram123_left_eq box36653_8_gram123_right_eq box36653_8_gram124_checked box36653_8_gram125_checked

private def box36653_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram122_right.bind (run row36653Orientation.signs 3 0x815282102150))).map Grid.toRows)
private def box36653_8_gram126_run0 : Option (Grid 11) := box36653_8_gram126_run0Rows.map Grid.ofRows
private theorem box36653_8_gram126_run0_eq : (box36653_8_gram122_right.bind (run row36653Orientation.signs 3 0x815282102150)) = box36653_8_gram126_run0 := by decide +kernel

private theorem box36653_8_gram126_run : box36653_8_gram122_right.bind (run row36653Orientation.signs 3 0x815282102150) = box36653_8_gram126_run0 :=
  box36653_8_gram126_run0_eq

private def box36653_8_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram126_run0 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram126_left : Option (Grid 11) := box36653_8_gram126_leftRows.map Grid.ofRows
private theorem box36653_8_gram126_left_eq : splitChild? row36653Orientation.signs box36653_8_gram126_run0 0 0 0 8 (172840822932959) false = box36653_8_gram126_left := by decide +kernel

private def box36653_8_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram126_run0 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram126_right : Option (Grid 11) := box36653_8_gram126_rightRows.map Grid.ofRows
private theorem box36653_8_gram126_right_eq : splitChild? row36653Orientation.signs box36653_8_gram126_run0 0 0 0 8 (172840822932959) true = box36653_8_gram126_right := by decide +kernel

private def box36653_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram126_left.bind (run row36653Orientation.signs 8 0x53a8a3855380853053a8a3855380853053a8a3845083538043805310408343803180))).map Grid.toRows)
private def box36653_8_gram127_run0 : Option (Grid 11) := box36653_8_gram127_run0Rows.map Grid.ofRows
private theorem box36653_8_gram127_run0_eq : (box36653_8_gram126_left.bind (run row36653Orientation.signs 8 0x53a8a3855380853053a8a3855380853053a8a3845083538043805310408343803180)) = box36653_8_gram127_run0 := by decide +kernel

private def box36653_8_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram127_run0.bind (run row36653Orientation.signs 8 0x53a8a3855380853053a8a3855380853053a8))).map Grid.toRows)
private def box36653_8_gram127_run8 : Option (Grid 11) := box36653_8_gram127_run8Rows.map Grid.ofRows
private theorem box36653_8_gram127_run8_eq : (box36653_8_gram127_run0.bind (run row36653Orientation.signs 8 0x53a8a3855380853053a8a3855380853053a8)) = box36653_8_gram127_run8 := by decide +kernel

private def box36653_8_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram127_run8.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram127_run16 : Option (Grid 11) := box36653_8_gram127_run16Rows.map Grid.ofRows
private theorem box36653_8_gram127_run16_eq : (box36653_8_gram127_run8.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram127_run16 := by decide +kernel

private theorem box36653_8_gram127_run : box36653_8_gram126_left.bind (run row36653Orientation.signs 17 0x53a8a3855380853053a8a3855380853053a8a3845083538043805310408343803180) = box36653_8_gram127_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x53a8a3855380853053a8a3855380853053a8a3845083538043805310408343803180 box36653_8_gram127_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x53a8a3855380853053a8a3855380853053a8 box36653_8_gram127_run8_eq (box36653_8_gram127_run16_eq))

def box36653_8_gram127 : Tree 11 := .close 17 0x53a8a3855380853053a8a3855380853053a8a3845083538043805310408343803180
private theorem box36653_8_gram127_checked : box36653_8_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram126_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram127_run (by decide +kernel)

private def box36653_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram126_right.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454315380438031508530312053a832854083a3424380536032605310821042104286a2856083408365824380318081308210))).map Grid.toRows)
private def box36653_8_gram128_run0 : Option (Grid 11) := box36653_8_gram128_run0Rows.map Grid.ofRows
private theorem box36653_8_gram128_run0_eq : (box36653_8_gram126_right.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454315380438031508530312053a832854083a3424380536032605310821042104286a2856083408365824380318081308210)) = box36653_8_gram128_run0 := by decide +kernel

private def box36653_8_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram128_run0.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454315380438031508530312053a832854083a3424380536032605310821042104286))).map Grid.toRows)
private def box36653_8_gram128_run8 : Option (Grid 11) := box36653_8_gram128_run8Rows.map Grid.ofRows
private theorem box36653_8_gram128_run8_eq : (box36653_8_gram128_run0.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454315380438031508530312053a832854083a3424380536032605310821042104286)) = box36653_8_gram128_run8 := by decide +kernel

private def box36653_8_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram128_run8.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454315380438031508530312053a832854083))).map Grid.toRows)
private def box36653_8_gram128_run16 : Option (Grid 11) := box36653_8_gram128_run16Rows.map Grid.ofRows
private theorem box36653_8_gram128_run16_eq : (box36653_8_gram128_run8.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454315380438031508530312053a832854083)) = box36653_8_gram128_run16 := by decide +kernel

private def box36653_8_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram128_run16.bind (run row36653Orientation.signs 5 0x83a5a38553a4a3545431))).map Grid.toRows)
private def box36653_8_gram128_run24 : Option (Grid 11) := box36653_8_gram128_run24Rows.map Grid.ofRows
private theorem box36653_8_gram128_run24_eq : (box36653_8_gram128_run16.bind (run row36653Orientation.signs 5 0x83a5a38553a4a3545431)) = box36653_8_gram128_run24 := by decide +kernel

private theorem box36653_8_gram128_run : box36653_8_gram126_right.bind (run row36653Orientation.signs 29 0x83a5a38553a4a35454315380438031508530312053a832854083a3424380536032605310821042104286a2856083408365824380318081308210) = box36653_8_gram128_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x83a5a38553a4a35454315380438031508530312053a832854083a3424380536032605310821042104286a2856083408365824380318081308210 box36653_8_gram128_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x83a5a38553a4a35454315380438031508530312053a832854083a3424380536032605310821042104286 box36653_8_gram128_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x83a5a38553a4a35454315380438031508530312053a832854083 box36653_8_gram128_run16_eq (box36653_8_gram128_run24_eq)))

def box36653_8_gram128 : Tree 11 := .close 29 0x83a5a38553a4a35454315380438031508530312053a832854083a3424380536032605310821042104286a2856083408365824380318081308210
private theorem box36653_8_gram128_checked : box36653_8_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram126_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram128_run (by decide +kernel)

def box36653_8_gram126 : Tree 11 := .split 3 0x815282102150 0 8 (172840822932959) box36653_8_gram127 box36653_8_gram128
private theorem box36653_8_gram126_checked : box36653_8_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram122_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram126_run box36653_8_gram126_left_eq box36653_8_gram126_right_eq box36653_8_gram127_checked box36653_8_gram128_checked

def box36653_8_gram122 : Tree 11 := .split 1 0x53a8 0 5 (71858036567557) box36653_8_gram123 box36653_8_gram126
private theorem box36653_8_gram122_checked : box36653_8_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram121_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram122_run box36653_8_gram122_left_eq box36653_8_gram122_right_eq box36653_8_gram123_checked box36653_8_gram126_checked

private def box36653_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram121_right.bind (run row36653Orientation.signs 5 0x318053a8a28581528250))).map Grid.toRows)
private def box36653_8_gram129_run0 : Option (Grid 11) := box36653_8_gram129_run0Rows.map Grid.ofRows
private theorem box36653_8_gram129_run0_eq : (box36653_8_gram121_right.bind (run row36653Orientation.signs 5 0x318053a8a28581528250)) = box36653_8_gram129_run0 := by decide +kernel

private theorem box36653_8_gram129_run : box36653_8_gram121_right.bind (run row36653Orientation.signs 5 0x318053a8a28581528250) = box36653_8_gram129_run0 :=
  box36653_8_gram129_run0_eq

private def box36653_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram129_run0 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram129_left : Option (Grid 11) := box36653_8_gram129_leftRows.map Grid.ofRows
private theorem box36653_8_gram129_left_eq : splitChild? row36653Orientation.signs box36653_8_gram129_run0 0 0 0 5 (71858036567557) false = box36653_8_gram129_left := by decide +kernel

private def box36653_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram129_run0 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram129_right : Option (Grid 11) := box36653_8_gram129_rightRows.map Grid.ofRows
private theorem box36653_8_gram129_right_eq : splitChild? row36653Orientation.signs box36653_8_gram129_run0 0 0 0 5 (71858036567557) true = box36653_8_gram129_right := by decide +kernel

private def box36653_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram129_left.bind (run row36653Orientation.signs 4 0x8530508353805310))).map Grid.toRows)
private def box36653_8_gram130_run0 : Option (Grid 11) := box36653_8_gram130_run0Rows.map Grid.ofRows
private theorem box36653_8_gram130_run0_eq : (box36653_8_gram129_left.bind (run row36653Orientation.signs 4 0x8530508353805310)) = box36653_8_gram130_run0 := by decide +kernel

private theorem box36653_8_gram130_run : box36653_8_gram129_left.bind (run row36653Orientation.signs 4 0x8530508353805310) = box36653_8_gram130_run0 :=
  box36653_8_gram130_run0_eq

def box36653_8_gram130 : Tree 11 := .close 4 0x8530508353805310
private theorem box36653_8_gram130_checked : box36653_8_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram129_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram130_run (by decide +kernel)

private def box36653_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram129_right.bind (run row36653Orientation.signs 8 0x54a1a1858150a3858152a0525380825021505310))).map Grid.toRows)
private def box36653_8_gram131_run0 : Option (Grid 11) := box36653_8_gram131_run0Rows.map Grid.ofRows
private theorem box36653_8_gram131_run0_eq : (box36653_8_gram129_right.bind (run row36653Orientation.signs 8 0x54a1a1858150a3858152a0525380825021505310)) = box36653_8_gram131_run0 := by decide +kernel

private def box36653_8_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram131_run0.bind (run row36653Orientation.signs 2 0x54a1a185))).map Grid.toRows)
private def box36653_8_gram131_run8 : Option (Grid 11) := box36653_8_gram131_run8Rows.map Grid.ofRows
private theorem box36653_8_gram131_run8_eq : (box36653_8_gram131_run0.bind (run row36653Orientation.signs 2 0x54a1a185)) = box36653_8_gram131_run8 := by decide +kernel

private theorem box36653_8_gram131_run : box36653_8_gram129_right.bind (run row36653Orientation.signs 10 0x54a1a1858150a3858152a0525380825021505310) = box36653_8_gram131_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x54a1a1858150a3858152a0525380825021505310 box36653_8_gram131_run0_eq (box36653_8_gram131_run8_eq)

private def box36653_8_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram131_run8 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram131_left : Option (Grid 11) := box36653_8_gram131_leftRows.map Grid.ofRows
private theorem box36653_8_gram131_left_eq : splitChild? row36653Orientation.signs box36653_8_gram131_run8 0 0 0 8 (172840822932959) false = box36653_8_gram131_left := by decide +kernel

private def box36653_8_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram131_run8 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram131_right : Option (Grid 11) := box36653_8_gram131_rightRows.map Grid.ofRows
private theorem box36653_8_gram131_right_eq : splitChild? row36653Orientation.signs box36653_8_gram131_run8 0 0 0 8 (172840822932959) true = box36653_8_gram131_right := by decide +kernel

private def box36653_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram131_left.bind (run row36653Orientation.signs 8 0x50a44083a043405154a043805410a054a0834083405154804380))).map Grid.toRows)
private def box36653_8_gram132_run0 : Option (Grid 11) := box36653_8_gram132_run0Rows.map Grid.ofRows
private theorem box36653_8_gram132_run0_eq : (box36653_8_gram131_left.bind (run row36653Orientation.signs 8 0x50a44083a043405154a043805410a054a0834083405154804380)) = box36653_8_gram132_run0 := by decide +kernel

private def box36653_8_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram132_run0.bind (run row36653Orientation.signs 5 0x50a44083a043405154a0))).map Grid.toRows)
private def box36653_8_gram132_run8 : Option (Grid 11) := box36653_8_gram132_run8Rows.map Grid.ofRows
private theorem box36653_8_gram132_run8_eq : (box36653_8_gram132_run0.bind (run row36653Orientation.signs 5 0x50a44083a043405154a0)) = box36653_8_gram132_run8 := by decide +kernel

private theorem box36653_8_gram132_run : box36653_8_gram131_left.bind (run row36653Orientation.signs 13 0x50a44083a043405154a043805410a054a0834083405154804380) = box36653_8_gram132_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x50a44083a043405154a043805410a054a0834083405154804380 box36653_8_gram132_run0_eq (box36653_8_gram132_run8_eq)

def box36653_8_gram132 : Tree 11 := .close 13 0x50a44083a043405154a043805410a054a0834083405154804380
private theorem box36653_8_gram132_checked : box36653_8_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram131_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram132_run (by decide +kernel)

private def box36653_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram131_right.bind (run row36653Orientation.signs 8 0x20a550a4a254a054a243a04354824382a34240515480541042104085a0834083426343826432643143806450613061205410421032104286318460834083658240814380318081508210))).map Grid.toRows)
private def box36653_8_gram133_run0 : Option (Grid 11) := box36653_8_gram133_run0Rows.map Grid.ofRows
private theorem box36653_8_gram133_run0_eq : (box36653_8_gram131_right.bind (run row36653Orientation.signs 8 0x20a550a4a254a054a243a04354824382a34240515480541042104085a0834083426343826432643143806450613061205410421032104286318460834083658240814380318081508210)) = box36653_8_gram133_run0 := by decide +kernel

private def box36653_8_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram133_run0.bind (run row36653Orientation.signs 8 0x20a550a4a254a054a243a04354824382a34240515480541042104085a08340834263438264326431438064506130612054104210321042863184))).map Grid.toRows)
private def box36653_8_gram133_run8 : Option (Grid 11) := box36653_8_gram133_run8Rows.map Grid.ofRows
private theorem box36653_8_gram133_run8_eq : (box36653_8_gram133_run0.bind (run row36653Orientation.signs 8 0x20a550a4a254a054a243a04354824382a34240515480541042104085a08340834263438264326431438064506130612054104210321042863184)) = box36653_8_gram133_run8 := by decide +kernel

private def box36653_8_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram133_run8.bind (run row36653Orientation.signs 8 0x20a550a4a254a054a243a04354824382a34240515480541042104085a083408342634382643264314380))).map Grid.toRows)
private def box36653_8_gram133_run16 : Option (Grid 11) := box36653_8_gram133_run16Rows.map Grid.ofRows
private theorem box36653_8_gram133_run16_eq : (box36653_8_gram133_run8.bind (run row36653Orientation.signs 8 0x20a550a4a254a054a243a04354824382a34240515480541042104085a083408342634382643264314380)) = box36653_8_gram133_run16 := by decide +kernel

private def box36653_8_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram133_run16.bind (run row36653Orientation.signs 8 0x20a550a4a254a054a243a04354824382a3424051548054104210))).map Grid.toRows)
private def box36653_8_gram133_run24 : Option (Grid 11) := box36653_8_gram133_run24Rows.map Grid.ofRows
private theorem box36653_8_gram133_run24_eq : (box36653_8_gram133_run16.bind (run row36653Orientation.signs 8 0x20a550a4a254a054a243a04354824382a3424051548054104210)) = box36653_8_gram133_run24 := by decide +kernel

private def box36653_8_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram133_run24.bind (run row36653Orientation.signs 5 0x20a550a4a254a054a243))).map Grid.toRows)
private def box36653_8_gram133_run32 : Option (Grid 11) := box36653_8_gram133_run32Rows.map Grid.ofRows
private theorem box36653_8_gram133_run32_eq : (box36653_8_gram133_run24.bind (run row36653Orientation.signs 5 0x20a550a4a254a054a243)) = box36653_8_gram133_run32 := by decide +kernel

private theorem box36653_8_gram133_run : box36653_8_gram131_right.bind (run row36653Orientation.signs 37 0x20a550a4a254a054a243a04354824382a34240515480541042104085a0834083426343826432643143806450613061205410421032104286318460834083658240814380318081508210) = box36653_8_gram133_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x20a550a4a254a054a243a04354824382a34240515480541042104085a0834083426343826432643143806450613061205410421032104286318460834083658240814380318081508210 box36653_8_gram133_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x20a550a4a254a054a243a04354824382a34240515480541042104085a08340834263438264326431438064506130612054104210321042863184 box36653_8_gram133_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x20a550a4a254a054a243a04354824382a34240515480541042104085a083408342634382643264314380 box36653_8_gram133_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x20a550a4a254a054a243a04354824382a3424051548054104210 box36653_8_gram133_run24_eq (box36653_8_gram133_run32_eq))))

def box36653_8_gram133 : Tree 11 := .close 37 0x20a550a4a254a054a243a04354824382a34240515480541042104085a0834083426343826432643143806450613061205410421032104286318460834083658240814380318081508210
private theorem box36653_8_gram133_checked : box36653_8_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram131_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram133_run (by decide +kernel)

def box36653_8_gram131 : Tree 11 := .split 10 0x54a1a1858150a3858152a0525380825021505310 0 8 (172840822932959) box36653_8_gram132 box36653_8_gram133
private theorem box36653_8_gram131_checked : box36653_8_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram129_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram131_run box36653_8_gram131_left_eq box36653_8_gram131_right_eq box36653_8_gram132_checked box36653_8_gram133_checked

def box36653_8_gram129 : Tree 11 := .split 5 0x318053a8a28581528250 0 5 (71858036567557) box36653_8_gram130 box36653_8_gram131
private theorem box36653_8_gram129_checked : box36653_8_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram121_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram129_run box36653_8_gram129_left_eq box36653_8_gram129_right_eq box36653_8_gram130_checked box36653_8_gram131_checked

def box36653_8_gram121 : Tree 11 := .split 3 0x408343804083 5 8 (-46612339976207) box36653_8_gram122 box36653_8_gram129
private theorem box36653_8_gram121_checked : box36653_8_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram111_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram121_run box36653_8_gram121_left_eq box36653_8_gram121_right_eq box36653_8_gram122_checked box36653_8_gram129_checked

def box36653_8_gram111 : Tree 11 := .split 1 0x2150 0 8 (147595126341609) box36653_8_gram112 box36653_8_gram121
private theorem box36653_8_gram111_checked : box36653_8_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram103_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram111_run box36653_8_gram111_left_eq box36653_8_gram111_right_eq box36653_8_gram112_checked box36653_8_gram121_checked

def box36653_8_gram103 : Tree 11 := .split 0 0x0 0 5 (46612339976207) box36653_8_gram104 box36653_8_gram111
private theorem box36653_8_gram103_checked : box36653_8_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram103_run box36653_8_gram103_left_eq box36653_8_gram103_right_eq box36653_8_gram104_checked box36653_8_gram111_checked

def box36653_8_gram47 : Tree 11 := .split 0 0x0 5 8 (-97103733158908) box36653_8_gram48 box36653_8_gram103
theorem box36653_8_gram47_checked : box36653_8_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram47_run box36653_8_gram47_left_eq box36653_8_gram47_right_eq box36653_8_gram48_checked box36653_8_gram103_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
