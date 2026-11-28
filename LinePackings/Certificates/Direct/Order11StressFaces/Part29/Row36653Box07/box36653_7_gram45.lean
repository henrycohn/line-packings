module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_7_gram45_run : box36653_7_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram1_right

private def box36653_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram1_right 0 0 5 8 (-96285739566505) false).map Grid.toRows)
private def box36653_7_gram45_left : Option (Grid 11) := box36653_7_gram45_leftRows.map Grid.ofRows
private theorem box36653_7_gram45_left_eq : splitChild? row36653Orientation.signs box36653_7_gram1_right 0 0 5 8 (-96285739566505) false = box36653_7_gram45_left := by decide +kernel

private def box36653_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram1_right 0 0 5 8 (-96285739566505) true).map Grid.toRows)
private def box36653_7_gram45_right : Option (Grid 11) := box36653_7_gram45_rightRows.map Grid.ofRows
private theorem box36653_7_gram45_right_eq : splitChild? row36653Orientation.signs box36653_7_gram1_right 0 0 5 8 (-96285739566505) true = box36653_7_gram45_right := by decide +kernel

private theorem box36653_7_gram46_run : box36653_7_gram45_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram45_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram45_left

private def box36653_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram45_left 0 0 0 8 (146971197012409) false).map Grid.toRows)
private def box36653_7_gram46_left : Option (Grid 11) := box36653_7_gram46_leftRows.map Grid.ofRows
private theorem box36653_7_gram46_left_eq : splitChild? row36653Orientation.signs box36653_7_gram45_left 0 0 0 8 (146971197012409) false = box36653_7_gram46_left := by decide +kernel

private def box36653_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram45_left 0 0 0 8 (146971197012409) true).map Grid.toRows)
private def box36653_7_gram46_right : Option (Grid 11) := box36653_7_gram46_rightRows.map Grid.ofRows
private theorem box36653_7_gram46_right_eq : splitChild? row36653Orientation.signs box36653_7_gram45_left 0 0 0 8 (146971197012409) true = box36653_7_gram46_right := by decide +kernel

private def box36653_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram46_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_7_gram47_run0 : Option (Grid 11) := box36653_7_gram47_run0Rows.map Grid.ofRows
private theorem box36653_7_gram47_run0_eq : (box36653_7_gram46_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_7_gram47_run0 := by decide +kernel

private theorem box36653_7_gram47_run : box36653_7_gram46_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_7_gram47_run0 :=
  box36653_7_gram47_run0_eq

private def box36653_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram47_run0 0 0 0 5 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram47_left : Option (Grid 11) := box36653_7_gram47_leftRows.map Grid.ofRows
private theorem box36653_7_gram47_left_eq : splitChild? row36653Orientation.signs box36653_7_gram47_run0 0 0 0 5 (45600282120599) false = box36653_7_gram47_left := by decide +kernel

private def box36653_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram47_run0 0 0 0 5 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram47_right : Option (Grid 11) := box36653_7_gram47_rightRows.map Grid.ofRows
private theorem box36653_7_gram47_right_eq : splitChild? row36653Orientation.signs box36653_7_gram47_run0 0 0 0 5 (45600282120599) true = box36653_7_gram47_right := by decide +kernel

private def box36653_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram47_left.bind (run row36653Orientation.signs 5 0x50212150821050212150))).map Grid.toRows)
private def box36653_7_gram48_run0 : Option (Grid 11) := box36653_7_gram48_run0Rows.map Grid.ofRows
private theorem box36653_7_gram48_run0_eq : (box36653_7_gram47_left.bind (run row36653Orientation.signs 5 0x50212150821050212150)) = box36653_7_gram48_run0 := by decide +kernel

private theorem box36653_7_gram48_run : box36653_7_gram47_left.bind (run row36653Orientation.signs 5 0x50212150821050212150) = box36653_7_gram48_run0 :=
  box36653_7_gram48_run0_eq

private def box36653_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram48_run0 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram48_left : Option (Grid 11) := box36653_7_gram48_leftRows.map Grid.ofRows
private theorem box36653_7_gram48_left_eq : splitChild? row36653Orientation.signs box36653_7_gram48_run0 0 0 5 8 (-146971197012410) false = box36653_7_gram48_left := by decide +kernel

private def box36653_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram48_run0 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram48_right : Option (Grid 11) := box36653_7_gram48_rightRows.map Grid.ofRows
private theorem box36653_7_gram48_right_eq : splitChild? row36653Orientation.signs box36653_7_gram48_run0 0 0 5 8 (-146971197012410) true = box36653_7_gram48_right := by decide +kernel

private def box36653_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram48_left.bind (run row36653Orientation.signs 8 0x50a4a083a052a3424380421040a5a285a0524051321054a882a5a28531808150))).map Grid.toRows)
private def box36653_7_gram49_run0 : Option (Grid 11) := box36653_7_gram49_run0Rows.map Grid.ofRows
private theorem box36653_7_gram49_run0_eq : (box36653_7_gram48_left.bind (run row36653Orientation.signs 8 0x50a4a083a052a3424380421040a5a285a0524051321054a882a5a28531808150)) = box36653_7_gram49_run0 := by decide +kernel

private def box36653_7_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram49_run0.bind (run row36653Orientation.signs 8 0x50a4a083a052a3424380421040a5a285))).map Grid.toRows)
private def box36653_7_gram49_run8 : Option (Grid 11) := box36653_7_gram49_run8Rows.map Grid.ofRows
private theorem box36653_7_gram49_run8_eq : (box36653_7_gram49_run0.bind (run row36653Orientation.signs 8 0x50a4a083a052a3424380421040a5a285)) = box36653_7_gram49_run8 := by decide +kernel

private theorem box36653_7_gram49_run : box36653_7_gram48_left.bind (run row36653Orientation.signs 16 0x50a4a083a052a3424380421040a5a285a0524051321054a882a5a28531808150) = box36653_7_gram49_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x50a4a083a052a3424380421040a5a285a0524051321054a882a5a28531808150 box36653_7_gram49_run0_eq (box36653_7_gram49_run8_eq)

def box36653_7_gram49 : Tree 11 := .close 16 0x50a4a083a052a3424380421040a5a285a0524051321054a882a5a28531808150
private theorem box36653_7_gram49_checked : box36653_7_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram49_run (by decide +kernel)

private def box36653_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram48_right.bind (run row36653Orientation.signs 6 0x80535380531053a831808150))).map Grid.toRows)
private def box36653_7_gram50_run0 : Option (Grid 11) := box36653_7_gram50_run0Rows.map Grid.ofRows
private theorem box36653_7_gram50_run0_eq : (box36653_7_gram48_right.bind (run row36653Orientation.signs 6 0x80535380531053a831808150)) = box36653_7_gram50_run0 := by decide +kernel

private theorem box36653_7_gram50_run : box36653_7_gram48_right.bind (run row36653Orientation.signs 6 0x80535380531053a831808150) = box36653_7_gram50_run0 :=
  box36653_7_gram50_run0_eq

def box36653_7_gram50 : Tree 11 := .close 6 0x80535380531053a831808150
private theorem box36653_7_gram50_checked : box36653_7_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram50_run (by decide +kernel)

def box36653_7_gram48 : Tree 11 := .split 5 0x50212150821050212150 5 8 (-146971197012410) box36653_7_gram49 box36653_7_gram50
private theorem box36653_7_gram48_checked : box36653_7_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram48_run box36653_7_gram48_left_eq box36653_7_gram48_right_eq box36653_7_gram49_checked box36653_7_gram50_checked

private theorem box36653_7_gram51_run : box36653_7_gram47_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram47_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram47_right

private def box36653_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram47_right 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram51_left : Option (Grid 11) := box36653_7_gram51_leftRows.map Grid.ofRows
private theorem box36653_7_gram51_left_eq : splitChild? row36653Orientation.signs box36653_7_gram47_right 0 0 5 8 (-146971197012410) false = box36653_7_gram51_left := by decide +kernel

private def box36653_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram47_right 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram51_right : Option (Grid 11) := box36653_7_gram51_rightRows.map Grid.ofRows
private theorem box36653_7_gram51_right_eq : splitChild? row36653Orientation.signs box36653_7_gram47_right 0 0 5 8 (-146971197012410) true = box36653_7_gram51_right := by decide +kernel

private def box36653_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram51_left.bind (run row36653Orientation.signs 5 0xa154605265a854a882a5))).map Grid.toRows)
private def box36653_7_gram52_run0 : Option (Grid 11) := box36653_7_gram52_run0Rows.map Grid.ofRows
private theorem box36653_7_gram52_run0_eq : (box36653_7_gram51_left.bind (run row36653Orientation.signs 5 0xa154605265a854a882a5)) = box36653_7_gram52_run0 := by decide +kernel

private theorem box36653_7_gram52_run : box36653_7_gram51_left.bind (run row36653Orientation.signs 5 0xa154605265a854a882a5) = box36653_7_gram52_run0 :=
  box36653_7_gram52_run0_eq

private def box36653_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram52_run0 0 0 0 5 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram52_left : Option (Grid 11) := box36653_7_gram52_leftRows.map Grid.ofRows
private theorem box36653_7_gram52_left_eq : splitChild? row36653Orientation.signs box36653_7_gram52_run0 0 0 0 5 (70943010843551) false = box36653_7_gram52_left := by decide +kernel

private def box36653_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram52_run0 0 0 0 5 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram52_right : Option (Grid 11) := box36653_7_gram52_rightRows.map Grid.ofRows
private theorem box36653_7_gram52_right_eq : splitChild? row36653Orientation.signs box36653_7_gram52_run0 0 0 0 5 (70943010843551) true = box36653_7_gram52_right := by decide +kernel

private def box36653_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram52_left.bind (run row36653Orientation.signs 8 0xa052a2855360531082104051318081502150))).map Grid.toRows)
private def box36653_7_gram53_run0 : Option (Grid 11) := box36653_7_gram53_run0Rows.map Grid.ofRows
private theorem box36653_7_gram53_run0_eq : (box36653_7_gram52_left.bind (run row36653Orientation.signs 8 0xa052a2855360531082104051318081502150)) = box36653_7_gram53_run0 := by decide +kernel

private def box36653_7_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram53_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_7_gram53_run8 : Option (Grid 11) := box36653_7_gram53_run8Rows.map Grid.ofRows
private theorem box36653_7_gram53_run8_eq : (box36653_7_gram53_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_7_gram53_run8 := by decide +kernel

private theorem box36653_7_gram53_run : box36653_7_gram52_left.bind (run row36653Orientation.signs 9 0xa052a2855360531082104051318081502150) = box36653_7_gram53_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052a2855360531082104051318081502150 box36653_7_gram53_run0_eq (box36653_7_gram53_run8_eq)

private def box36653_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram53_run8 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram53_left : Option (Grid 11) := box36653_7_gram53_leftRows.map Grid.ofRows
private theorem box36653_7_gram53_left_eq : splitChild? row36653Orientation.signs box36653_7_gram53_run8 0 0 0 8 (121628468289456) false = box36653_7_gram53_left := by decide +kernel

private def box36653_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram53_run8 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram53_right : Option (Grid 11) := box36653_7_gram53_rightRows.map Grid.ofRows
private theorem box36653_7_gram53_right_eq : splitChild? row36653Orientation.signs box36653_7_gram53_run8 0 0 0 8 (121628468289456) true = box36653_7_gram53_right := by decide +kernel

private def box36653_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram53_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243804210321040a5a285a0838210))).map Grid.toRows)
private def box36653_7_gram54_run0 : Option (Grid 11) := box36653_7_gram54_run0Rows.map Grid.ofRows
private theorem box36653_7_gram54_run0_eq : (box36653_7_gram53_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243804210321040a5a285a0838210)) = box36653_7_gram54_run0 := by decide +kernel

private def box36653_7_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram54_run0.bind (run row36653Orientation.signs 3 0xa054a083a052))).map Grid.toRows)
private def box36653_7_gram54_run8 : Option (Grid 11) := box36653_7_gram54_run8Rows.map Grid.ofRows
private theorem box36653_7_gram54_run8_eq : (box36653_7_gram54_run0.bind (run row36653Orientation.signs 3 0xa054a083a052)) = box36653_7_gram54_run8 := by decide +kernel

private theorem box36653_7_gram54_run : box36653_7_gram53_left.bind (run row36653Orientation.signs 11 0xa054a083a052a34243804210321040a5a285a0838210) = box36653_7_gram54_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa054a083a052a34243804210321040a5a285a0838210 box36653_7_gram54_run0_eq (box36653_7_gram54_run8_eq)

def box36653_7_gram54 : Tree 11 := .close 11 0xa054a083a052a34243804210321040a5a285a0838210
private theorem box36653_7_gram54_checked : box36653_7_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram54_run (by decide +kernel)

private def box36653_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram53_right.bind (run row36653Orientation.signs 5 0xa054a052a28582108150))).map Grid.toRows)
private def box36653_7_gram55_run0 : Option (Grid 11) := box36653_7_gram55_run0Rows.map Grid.ofRows
private theorem box36653_7_gram55_run0_eq : (box36653_7_gram53_right.bind (run row36653Orientation.signs 5 0xa054a052a28582108150)) = box36653_7_gram55_run0 := by decide +kernel

private theorem box36653_7_gram55_run : box36653_7_gram53_right.bind (run row36653Orientation.signs 5 0xa054a052a28582108150) = box36653_7_gram55_run0 :=
  box36653_7_gram55_run0_eq

private def box36653_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram55_run0 0 0 5 8 (-172313925735363) false).map Grid.toRows)
private def box36653_7_gram55_left : Option (Grid 11) := box36653_7_gram55_leftRows.map Grid.ofRows
private theorem box36653_7_gram55_left_eq : splitChild? row36653Orientation.signs box36653_7_gram55_run0 0 0 5 8 (-172313925735363) false = box36653_7_gram55_left := by decide +kernel

private def box36653_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram55_run0 0 0 5 8 (-172313925735363) true).map Grid.toRows)
private def box36653_7_gram55_right : Option (Grid 11) := box36653_7_gram55_rightRows.map Grid.ofRows
private theorem box36653_7_gram55_right_eq : splitChild? row36653Orientation.signs box36653_7_gram55_run0 0 0 5 8 (-172313925735363) true = box36653_7_gram55_right := by decide +kernel

private def box36653_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram55_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a5a285408131808150))).map Grid.toRows)
private def box36653_7_gram56_run0 : Option (Grid 11) := box36653_7_gram56_run0Rows.map Grid.ofRows
private theorem box36653_7_gram56_run0_eq : (box36653_7_gram55_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a5a285408131808150)) = box36653_7_gram56_run0 := by decide +kernel

private def box36653_7_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram56_run0.bind (run row36653Orientation.signs 2 0xa083a342))).map Grid.toRows)
private def box36653_7_gram56_run8 : Option (Grid 11) := box36653_7_gram56_run8Rows.map Grid.ofRows
private theorem box36653_7_gram56_run8_eq : (box36653_7_gram56_run0.bind (run row36653Orientation.signs 2 0xa083a342)) = box36653_7_gram56_run8 := by decide +kernel

private theorem box36653_7_gram56_run : box36653_7_gram55_left.bind (run row36653Orientation.signs 10 0xa083a34243804210321040a5a285408131808150) = box36653_7_gram56_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a34243804210321040a5a285408131808150 box36653_7_gram56_run0_eq (box36653_7_gram56_run8_eq)

def box36653_7_gram56 : Tree 11 := .close 10 0xa083a34243804210321040a5a285408131808150
private theorem box36653_7_gram56_checked : box36653_7_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram56_run (by decide +kernel)

private def box36653_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram55_right.bind (run row36653Orientation.signs 5 0xa083a35050a8a0855380))).map Grid.toRows)
private def box36653_7_gram57_run0 : Option (Grid 11) := box36653_7_gram57_run0Rows.map Grid.ofRows
private theorem box36653_7_gram57_run0_eq : (box36653_7_gram55_right.bind (run row36653Orientation.signs 5 0xa083a35050a8a0855380)) = box36653_7_gram57_run0 := by decide +kernel

private theorem box36653_7_gram57_run : box36653_7_gram55_right.bind (run row36653Orientation.signs 5 0xa083a35050a8a0855380) = box36653_7_gram57_run0 :=
  box36653_7_gram57_run0_eq

def box36653_7_gram57 : Tree 11 := .close 5 0xa083a35050a8a0855380
private theorem box36653_7_gram57_checked : box36653_7_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram57_run (by decide +kernel)

def box36653_7_gram55 : Tree 11 := .split 5 0xa054a052a28582108150 5 8 (-172313925735363) box36653_7_gram56 box36653_7_gram57
private theorem box36653_7_gram55_checked : box36653_7_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram53_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram55_run box36653_7_gram55_left_eq box36653_7_gram55_right_eq box36653_7_gram56_checked box36653_7_gram57_checked

def box36653_7_gram53 : Tree 11 := .split 9 0xa052a2855360531082104051318081502150 0 8 (121628468289456) box36653_7_gram54 box36653_7_gram55
private theorem box36653_7_gram53_checked : box36653_7_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram53_run box36653_7_gram53_left_eq box36653_7_gram53_right_eq box36653_7_gram54_checked box36653_7_gram55_checked

private def box36653_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram52_right.bind (run row36653Orientation.signs 7 0x5360326053106052318081502150))).map Grid.toRows)
private def box36653_7_gram58_run0 : Option (Grid 11) := box36653_7_gram58_run0Rows.map Grid.ofRows
private theorem box36653_7_gram58_run0_eq : (box36653_7_gram52_right.bind (run row36653Orientation.signs 7 0x5360326053106052318081502150)) = box36653_7_gram58_run0 := by decide +kernel

private theorem box36653_7_gram58_run : box36653_7_gram52_right.bind (run row36653Orientation.signs 7 0x5360326053106052318081502150) = box36653_7_gram58_run0 :=
  box36653_7_gram58_run0_eq

private def box36653_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram58_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram58_left : Option (Grid 11) := box36653_7_gram58_leftRows.map Grid.ofRows
private theorem box36653_7_gram58_left_eq : splitChild? row36653Orientation.signs box36653_7_gram58_run0 0 0 0 8 (121628468289456) false = box36653_7_gram58_left := by decide +kernel

private def box36653_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram58_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram58_right : Option (Grid 11) := box36653_7_gram58_rightRows.map Grid.ofRows
private theorem box36653_7_gram58_right_eq : splitChild? row36653Orientation.signs box36653_7_gram58_run0 0 0 0 8 (121628468289456) true = box36653_7_gram58_right := by decide +kernel

private def box36653_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram58_left.bind (run row36653Orientation.signs 7 0xa054a0528210a285a08381508210))).map Grid.toRows)
private def box36653_7_gram59_run0 : Option (Grid 11) := box36653_7_gram59_run0Rows.map Grid.ofRows
private theorem box36653_7_gram59_run0_eq : (box36653_7_gram58_left.bind (run row36653Orientation.signs 7 0xa054a0528210a285a08381508210)) = box36653_7_gram59_run0 := by decide +kernel

private theorem box36653_7_gram59_run : box36653_7_gram58_left.bind (run row36653Orientation.signs 7 0xa054a0528210a285a08381508210) = box36653_7_gram59_run0 :=
  box36653_7_gram59_run0_eq

private def box36653_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram59_run0 0 0 5 8 (-172313925735363) false).map Grid.toRows)
private def box36653_7_gram59_left : Option (Grid 11) := box36653_7_gram59_leftRows.map Grid.ofRows
private theorem box36653_7_gram59_left_eq : splitChild? row36653Orientation.signs box36653_7_gram59_run0 0 0 5 8 (-172313925735363) false = box36653_7_gram59_left := by decide +kernel

private def box36653_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram59_run0 0 0 5 8 (-172313925735363) true).map Grid.toRows)
private def box36653_7_gram59_right : Option (Grid 11) := box36653_7_gram59_rightRows.map Grid.ofRows
private theorem box36653_7_gram59_right_eq : splitChild? row36653Orientation.signs box36653_7_gram59_run0 0 0 5 8 (-172313925735363) true = box36653_7_gram59_right := by decide +kernel

private def box36653_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram59_left.bind (run row36653Orientation.signs 8 0xa650a630a685a054a0836052a321a12065a854a8a28531808150))).map Grid.toRows)
private def box36653_7_gram60_run0 : Option (Grid 11) := box36653_7_gram60_run0Rows.map Grid.ofRows
private theorem box36653_7_gram60_run0_eq : (box36653_7_gram59_left.bind (run row36653Orientation.signs 8 0xa650a630a685a054a0836052a321a12065a854a8a28531808150)) = box36653_7_gram60_run0 := by decide +kernel

private def box36653_7_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram60_run0.bind (run row36653Orientation.signs 5 0xa650a630a685a054a083))).map Grid.toRows)
private def box36653_7_gram60_run8 : Option (Grid 11) := box36653_7_gram60_run8Rows.map Grid.ofRows
private theorem box36653_7_gram60_run8_eq : (box36653_7_gram60_run0.bind (run row36653Orientation.signs 5 0xa650a630a685a054a083)) = box36653_7_gram60_run8 := by decide +kernel

private theorem box36653_7_gram60_run : box36653_7_gram59_left.bind (run row36653Orientation.signs 13 0xa650a630a685a054a0836052a321a12065a854a8a28531808150) = box36653_7_gram60_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa650a630a685a054a0836052a321a12065a854a8a28531808150 box36653_7_gram60_run0_eq (box36653_7_gram60_run8_eq)

def box36653_7_gram60 : Tree 11 := .close 13 0xa650a630a685a054a0836052a321a12065a854a8a28531808150
private theorem box36653_7_gram60_checked : box36653_7_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram59_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram60_run (by decide +kernel)

private def box36653_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram59_right.bind (run row36653Orientation.signs 8 0xa853a380a360a35053a850a8a685a0855380))).map Grid.toRows)
private def box36653_7_gram61_run0 : Option (Grid 11) := box36653_7_gram61_run0Rows.map Grid.ofRows
private theorem box36653_7_gram61_run0_eq : (box36653_7_gram59_right.bind (run row36653Orientation.signs 8 0xa853a380a360a35053a850a8a685a0855380)) = box36653_7_gram61_run0 := by decide +kernel

private def box36653_7_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram61_run0.bind (run row36653Orientation.signs 1 0xa853))).map Grid.toRows)
private def box36653_7_gram61_run8 : Option (Grid 11) := box36653_7_gram61_run8Rows.map Grid.ofRows
private theorem box36653_7_gram61_run8_eq : (box36653_7_gram61_run0.bind (run row36653Orientation.signs 1 0xa853)) = box36653_7_gram61_run8 := by decide +kernel

private theorem box36653_7_gram61_run : box36653_7_gram59_right.bind (run row36653Orientation.signs 9 0xa853a380a360a35053a850a8a685a0855380) = box36653_7_gram61_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa853a380a360a35053a850a8a685a0855380 box36653_7_gram61_run0_eq (box36653_7_gram61_run8_eq)

def box36653_7_gram61 : Tree 11 := .close 9 0xa853a380a360a35053a850a8a685a0855380
private theorem box36653_7_gram61_checked : box36653_7_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram61_run (by decide +kernel)

def box36653_7_gram59 : Tree 11 := .split 7 0xa054a0528210a285a08381508210 5 8 (-172313925735363) box36653_7_gram60 box36653_7_gram61
private theorem box36653_7_gram59_checked : box36653_7_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram58_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram59_run box36653_7_gram59_left_eq box36653_7_gram59_right_eq box36653_7_gram60_checked box36653_7_gram61_checked

private def box36653_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram58_right.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_7_gram62_run0 : Option (Grid 11) := box36653_7_gram62_run0Rows.map Grid.ofRows
private theorem box36653_7_gram62_run0_eq : (box36653_7_gram58_right.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_7_gram62_run0 := by decide +kernel

private theorem box36653_7_gram62_run : box36653_7_gram58_right.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_7_gram62_run0 :=
  box36653_7_gram62_run0_eq

private def box36653_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram62_run0 0 0 5 8 (-172313925735363) false).map Grid.toRows)
private def box36653_7_gram62_left : Option (Grid 11) := box36653_7_gram62_leftRows.map Grid.ofRows
private theorem box36653_7_gram62_left_eq : splitChild? row36653Orientation.signs box36653_7_gram62_run0 0 0 5 8 (-172313925735363) false = box36653_7_gram62_left := by decide +kernel

private def box36653_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram62_run0 0 0 5 8 (-172313925735363) true).map Grid.toRows)
private def box36653_7_gram62_right : Option (Grid 11) := box36653_7_gram62_rightRows.map Grid.ofRows
private theorem box36653_7_gram62_right_eq : splitChild? row36653Orientation.signs box36653_7_gram62_run0 0 0 5 8 (-172313925735363) true = box36653_7_gram62_right := by decide +kernel

private def box36653_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram62_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580))).map Grid.toRows)
private def box36653_7_gram63_run0 : Option (Grid 11) := box36653_7_gram63_run0Rows.map Grid.ofRows
private theorem box36653_7_gram63_run0_eq : (box36653_7_gram62_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580)) = box36653_7_gram63_run0 := by decide +kernel

private theorem box36653_7_gram63_run : box36653_7_gram62_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580) = box36653_7_gram63_run0 :=
  box36653_7_gram63_run0_eq

def box36653_7_gram63 : Tree 11 := .close 7 0xa054a083a36054a8a68560526580
private theorem box36653_7_gram63_checked : box36653_7_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram63_run (by decide +kernel)

private def box36653_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram62_right.bind (run row36653Orientation.signs 8 0xa054a083a360541040a5a083a34242864380421064a8a685a2854085))).map Grid.toRows)
private def box36653_7_gram64_run0 : Option (Grid 11) := box36653_7_gram64_run0Rows.map Grid.ofRows
private theorem box36653_7_gram64_run0_eq : (box36653_7_gram62_right.bind (run row36653Orientation.signs 8 0xa054a083a360541040a5a083a34242864380421064a8a685a2854085)) = box36653_7_gram64_run0 := by decide +kernel

private def box36653_7_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram64_run0.bind (run row36653Orientation.signs 6 0xa054a083a360541040a5a083))).map Grid.toRows)
private def box36653_7_gram64_run8 : Option (Grid 11) := box36653_7_gram64_run8Rows.map Grid.ofRows
private theorem box36653_7_gram64_run8_eq : (box36653_7_gram64_run0.bind (run row36653Orientation.signs 6 0xa054a083a360541040a5a083)) = box36653_7_gram64_run8 := by decide +kernel

private theorem box36653_7_gram64_run : box36653_7_gram62_right.bind (run row36653Orientation.signs 14 0xa054a083a360541040a5a083a34242864380421064a8a685a2854085) = box36653_7_gram64_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa054a083a360541040a5a083a34242864380421064a8a685a2854085 box36653_7_gram64_run0_eq (box36653_7_gram64_run8_eq)

def box36653_7_gram64 : Tree 11 := .close 14 0xa054a083a360541040a5a083a34242864380421064a8a685a2854085
private theorem box36653_7_gram64_checked : box36653_7_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram64_run (by decide +kernel)

def box36653_7_gram62 : Tree 11 := .split 3 0xa052a2858210 5 8 (-172313925735363) box36653_7_gram63 box36653_7_gram64
private theorem box36653_7_gram62_checked : box36653_7_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram62_run box36653_7_gram62_left_eq box36653_7_gram62_right_eq box36653_7_gram63_checked box36653_7_gram64_checked

def box36653_7_gram58 : Tree 11 := .split 7 0x5360326053106052318081502150 0 8 (121628468289456) box36653_7_gram59 box36653_7_gram62
private theorem box36653_7_gram58_checked : box36653_7_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram52_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram58_run box36653_7_gram58_left_eq box36653_7_gram58_right_eq box36653_7_gram59_checked box36653_7_gram62_checked

def box36653_7_gram52 : Tree 11 := .split 5 0xa154605265a854a882a5 0 5 (70943010843551) box36653_7_gram53 box36653_7_gram58
private theorem box36653_7_gram52_checked : box36653_7_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram51_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram52_run box36653_7_gram52_left_eq box36653_7_gram52_right_eq box36653_7_gram53_checked box36653_7_gram58_checked

private def box36653_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram51_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_7_gram65_run0 : Option (Grid 11) := box36653_7_gram65_run0Rows.map Grid.ofRows
private theorem box36653_7_gram65_run0_eq : (box36653_7_gram51_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_7_gram65_run0 := by decide +kernel

private theorem box36653_7_gram65_run : box36653_7_gram51_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_7_gram65_run0 :=
  box36653_7_gram65_run0_eq

private def box36653_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram65_run0 0 0 0 5 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram65_left : Option (Grid 11) := box36653_7_gram65_leftRows.map Grid.ofRows
private theorem box36653_7_gram65_left_eq : splitChild? row36653Orientation.signs box36653_7_gram65_run0 0 0 0 5 (70943010843551) false = box36653_7_gram65_left := by decide +kernel

private def box36653_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram65_run0 0 0 0 5 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram65_right : Option (Grid 11) := box36653_7_gram65_rightRows.map Grid.ofRows
private theorem box36653_7_gram65_right_eq : splitChild? row36653Orientation.signs box36653_7_gram65_run0 0 0 0 5 (70943010843551) true = box36653_7_gram65_right := by decide +kernel

private theorem box36653_7_gram66_run : box36653_7_gram65_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram65_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram65_left

private def box36653_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram65_left 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram66_left : Option (Grid 11) := box36653_7_gram66_leftRows.map Grid.ofRows
private theorem box36653_7_gram66_left_eq : splitChild? row36653Orientation.signs box36653_7_gram65_left 0 0 0 8 (121628468289456) false = box36653_7_gram66_left := by decide +kernel

private def box36653_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram65_left 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram66_right : Option (Grid 11) := box36653_7_gram66_rightRows.map Grid.ofRows
private theorem box36653_7_gram66_right_eq : splitChild? row36653Orientation.signs box36653_7_gram65_left 0 0 0 8 (121628468289456) true = box36653_7_gram66_right := by decide +kernel

private def box36653_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram66_left.bind (run row36653Orientation.signs 5 0x80535380531031808150))).map Grid.toRows)
private def box36653_7_gram67_run0 : Option (Grid 11) := box36653_7_gram67_run0Rows.map Grid.ofRows
private theorem box36653_7_gram67_run0_eq : (box36653_7_gram66_left.bind (run row36653Orientation.signs 5 0x80535380531031808150)) = box36653_7_gram67_run0 := by decide +kernel

private theorem box36653_7_gram67_run : box36653_7_gram66_left.bind (run row36653Orientation.signs 5 0x80535380531031808150) = box36653_7_gram67_run0 :=
  box36653_7_gram67_run0_eq

def box36653_7_gram67 : Tree 11 := .close 5 0x80535380531031808150
private theorem box36653_7_gram67_checked : box36653_7_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram66_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram67_run (by decide +kernel)

private def box36653_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram66_right.bind (run row36653Orientation.signs 7 0x8350853050835380531031808150))).map Grid.toRows)
private def box36653_7_gram68_run0 : Option (Grid 11) := box36653_7_gram68_run0Rows.map Grid.ofRows
private theorem box36653_7_gram68_run0_eq : (box36653_7_gram66_right.bind (run row36653Orientation.signs 7 0x8350853050835380531031808150)) = box36653_7_gram68_run0 := by decide +kernel

private theorem box36653_7_gram68_run : box36653_7_gram66_right.bind (run row36653Orientation.signs 7 0x8350853050835380531031808150) = box36653_7_gram68_run0 :=
  box36653_7_gram68_run0_eq

def box36653_7_gram68 : Tree 11 := .close 7 0x8350853050835380531031808150
private theorem box36653_7_gram68_checked : box36653_7_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram66_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram68_run (by decide +kernel)

def box36653_7_gram66 : Tree 11 := .split 0 0x0 0 8 (121628468289456) box36653_7_gram67 box36653_7_gram68
private theorem box36653_7_gram66_checked : box36653_7_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram65_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram66_run box36653_7_gram66_left_eq box36653_7_gram66_right_eq box36653_7_gram67_checked box36653_7_gram68_checked

private def box36653_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram65_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram69_run0 : Option (Grid 11) := box36653_7_gram69_run0Rows.map Grid.ofRows
private theorem box36653_7_gram69_run0_eq : (box36653_7_gram65_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram69_run0 := by decide +kernel

private theorem box36653_7_gram69_run : box36653_7_gram65_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram69_run0 :=
  box36653_7_gram69_run0_eq

private def box36653_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram69_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram69_left : Option (Grid 11) := box36653_7_gram69_leftRows.map Grid.ofRows
private theorem box36653_7_gram69_left_eq : splitChild? row36653Orientation.signs box36653_7_gram69_run0 0 0 0 8 (121628468289456) false = box36653_7_gram69_left := by decide +kernel

private def box36653_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram69_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram69_right : Option (Grid 11) := box36653_7_gram69_rightRows.map Grid.ofRows
private theorem box36653_7_gram69_right_eq : splitChild? row36653Orientation.signs box36653_7_gram69_run0 0 0 0 8 (121628468289456) true = box36653_7_gram69_right := by decide +kernel

private def box36653_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram69_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250))).map Grid.toRows)
private def box36653_7_gram70_run0 : Option (Grid 11) := box36653_7_gram70_run0Rows.map Grid.ofRows
private theorem box36653_7_gram70_run0_eq : (box36653_7_gram69_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250)) = box36653_7_gram70_run0 := by decide +kernel

private theorem box36653_7_gram70_run : box36653_7_gram69_left.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250) = box36653_7_gram70_run0 :=
  box36653_7_gram70_run0_eq

private def box36653_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram70_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram70_left : Option (Grid 11) := box36653_7_gram70_leftRows.map Grid.ofRows
private theorem box36653_7_gram70_left_eq : splitChild? row36653Orientation.signs box36653_7_gram70_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram70_left := by decide +kernel

private def box36653_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram70_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram70_right : Option (Grid 11) := box36653_7_gram70_rightRows.map Grid.ofRows
private theorem box36653_7_gram70_right_eq : splitChild? row36653Orientation.signs box36653_7_gram70_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram70_right := by decide +kernel

private def box36653_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram70_left.bind (run row36653Orientation.signs 3 0x50a880a5a085))).map Grid.toRows)
private def box36653_7_gram71_run0 : Option (Grid 11) := box36653_7_gram71_run0Rows.map Grid.ofRows
private theorem box36653_7_gram71_run0_eq : (box36653_7_gram70_left.bind (run row36653Orientation.signs 3 0x50a880a5a085)) = box36653_7_gram71_run0 := by decide +kernel

private theorem box36653_7_gram71_run : box36653_7_gram70_left.bind (run row36653Orientation.signs 3 0x50a880a5a085) = box36653_7_gram71_run0 :=
  box36653_7_gram71_run0_eq

def box36653_7_gram71 : Tree 11 := .close 3 0x50a880a5a085
private theorem box36653_7_gram71_checked : box36653_7_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram70_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram71_run (by decide +kernel)

private def box36653_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram70_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_7_gram72_run0 : Option (Grid 11) := box36653_7_gram72_run0Rows.map Grid.ofRows
private theorem box36653_7_gram72_run0_eq : (box36653_7_gram70_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_7_gram72_run0 := by decide +kernel

private theorem box36653_7_gram72_run : box36653_7_gram70_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_7_gram72_run0 :=
  box36653_7_gram72_run0_eq

def box36653_7_gram72 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_7_gram72_checked : box36653_7_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram70_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram72_run (by decide +kernel)

def box36653_7_gram70 : Tree 11 := .split 5 0xa052a2858210a0838250 5 8 (-121628468289458) box36653_7_gram71 box36653_7_gram72
private theorem box36653_7_gram70_checked : box36653_7_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram69_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram70_run box36653_7_gram70_left_eq box36653_7_gram70_right_eq box36653_7_gram71_checked box36653_7_gram72_checked

private def box36653_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram69_right.bind (run row36653Orientation.signs 4 0x5310821031808150))).map Grid.toRows)
private def box36653_7_gram73_run0 : Option (Grid 11) := box36653_7_gram73_run0Rows.map Grid.ofRows
private theorem box36653_7_gram73_run0_eq : (box36653_7_gram69_right.bind (run row36653Orientation.signs 4 0x5310821031808150)) = box36653_7_gram73_run0 := by decide +kernel

private theorem box36653_7_gram73_run : box36653_7_gram69_right.bind (run row36653Orientation.signs 4 0x5310821031808150) = box36653_7_gram73_run0 :=
  box36653_7_gram73_run0_eq

private def box36653_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram73_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram73_left : Option (Grid 11) := box36653_7_gram73_leftRows.map Grid.ofRows
private theorem box36653_7_gram73_left_eq : splitChild? row36653Orientation.signs box36653_7_gram73_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram73_left := by decide +kernel

private def box36653_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram73_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram73_right : Option (Grid 11) := box36653_7_gram73_rightRows.map Grid.ofRows
private theorem box36653_7_gram73_right_eq : splitChild? row36653Orientation.signs box36653_7_gram73_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram73_right := by decide +kernel

private def box36653_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram73_left.bind (run row36653Orientation.signs 7 0xa120a285a085a0528210a2858150))).map Grid.toRows)
private def box36653_7_gram74_run0 : Option (Grid 11) := box36653_7_gram74_run0Rows.map Grid.ofRows
private theorem box36653_7_gram74_run0_eq : (box36653_7_gram73_left.bind (run row36653Orientation.signs 7 0xa120a285a085a0528210a2858150)) = box36653_7_gram74_run0 := by decide +kernel

private theorem box36653_7_gram74_run : box36653_7_gram73_left.bind (run row36653Orientation.signs 7 0xa120a285a085a0528210a2858150) = box36653_7_gram74_run0 :=
  box36653_7_gram74_run0_eq

private def box36653_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram74_run0 0 0 0 5 (83614375205027) false).map Grid.toRows)
private def box36653_7_gram74_left : Option (Grid 11) := box36653_7_gram74_leftRows.map Grid.ofRows
private theorem box36653_7_gram74_left_eq : splitChild? row36653Orientation.signs box36653_7_gram74_run0 0 0 0 5 (83614375205027) false = box36653_7_gram74_left := by decide +kernel

private def box36653_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram74_run0 0 0 0 5 (83614375205027) true).map Grid.toRows)
private def box36653_7_gram74_right : Option (Grid 11) := box36653_7_gram74_rightRows.map Grid.ofRows
private theorem box36653_7_gram74_right_eq : splitChild? row36653Orientation.signs box36653_7_gram74_run0 0 0 0 5 (83614375205027) true = box36653_7_gram74_right := by decide +kernel

private def box36653_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram74_left.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150))).map Grid.toRows)
private def box36653_7_gram75_run0 : Option (Grid 11) := box36653_7_gram75_run0Rows.map Grid.ofRows
private theorem box36653_7_gram75_run0_eq : (box36653_7_gram74_left.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150)) = box36653_7_gram75_run0 := by decide +kernel

private theorem box36653_7_gram75_run : box36653_7_gram74_left.bind (run row36653Orientation.signs 7 0xa085a083a321a180318081502150) = box36653_7_gram75_run0 :=
  box36653_7_gram75_run0_eq

def box36653_7_gram75 : Tree 11 := .close 7 0xa085a083a321a180318081502150
private theorem box36653_7_gram75_checked : box36653_7_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram74_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram75_run (by decide +kernel)

private def box36653_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram74_right.bind (run row36653Orientation.signs 6 0xa083a3213180a15081502150))).map Grid.toRows)
private def box36653_7_gram76_run0 : Option (Grid 11) := box36653_7_gram76_run0Rows.map Grid.ofRows
private theorem box36653_7_gram76_run0_eq : (box36653_7_gram74_right.bind (run row36653Orientation.signs 6 0xa083a3213180a15081502150)) = box36653_7_gram76_run0 := by decide +kernel

private theorem box36653_7_gram76_run : box36653_7_gram74_right.bind (run row36653Orientation.signs 6 0xa083a3213180a15081502150) = box36653_7_gram76_run0 :=
  box36653_7_gram76_run0_eq

def box36653_7_gram76 : Tree 11 := .close 6 0xa083a3213180a15081502150
private theorem box36653_7_gram76_checked : box36653_7_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram74_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram76_run (by decide +kernel)

def box36653_7_gram74 : Tree 11 := .split 7 0xa120a285a085a0528210a2858150 0 5 (83614375205027) box36653_7_gram75 box36653_7_gram76
private theorem box36653_7_gram74_checked : box36653_7_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram73_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram74_run box36653_7_gram74_left_eq box36653_7_gram74_right_eq box36653_7_gram75_checked box36653_7_gram76_checked

private def box36653_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram73_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_7_gram77_run0 : Option (Grid 11) := box36653_7_gram77_run0Rows.map Grid.ofRows
private theorem box36653_7_gram77_run0_eq : (box36653_7_gram73_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_7_gram77_run0 := by decide +kernel

private theorem box36653_7_gram77_run : box36653_7_gram73_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_7_gram77_run0 :=
  box36653_7_gram77_run0_eq

def box36653_7_gram77 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_7_gram77_checked : box36653_7_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram73_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram77_run (by decide +kernel)

def box36653_7_gram73 : Tree 11 := .split 4 0x5310821031808150 5 8 (-121628468289458) box36653_7_gram74 box36653_7_gram77
private theorem box36653_7_gram73_checked : box36653_7_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram69_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram73_run box36653_7_gram73_left_eq box36653_7_gram73_right_eq box36653_7_gram74_checked box36653_7_gram77_checked

def box36653_7_gram69 : Tree 11 := .split 1 0x2150 0 8 (121628468289456) box36653_7_gram70 box36653_7_gram73
private theorem box36653_7_gram69_checked : box36653_7_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram65_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram69_run box36653_7_gram69_left_eq box36653_7_gram69_right_eq box36653_7_gram70_checked box36653_7_gram73_checked

def box36653_7_gram65 : Tree 11 := .split 1 0x53a8 0 5 (70943010843551) box36653_7_gram66 box36653_7_gram69
private theorem box36653_7_gram65_checked : box36653_7_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram51_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram65_run box36653_7_gram65_left_eq box36653_7_gram65_right_eq box36653_7_gram66_checked box36653_7_gram69_checked

def box36653_7_gram51 : Tree 11 := .split 0 0x0 5 8 (-146971197012410) box36653_7_gram52 box36653_7_gram65
private theorem box36653_7_gram51_checked : box36653_7_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram51_run box36653_7_gram51_left_eq box36653_7_gram51_right_eq box36653_7_gram52_checked box36653_7_gram65_checked

def box36653_7_gram47 : Tree 11 := .split 1 0xa083 0 5 (45600282120599) box36653_7_gram48 box36653_7_gram51
private theorem box36653_7_gram47_checked : box36653_7_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram47_run box36653_7_gram47_left_eq box36653_7_gram47_right_eq box36653_7_gram48_checked box36653_7_gram51_checked

private def box36653_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram46_right.bind (run row36653Orientation.signs 7 0x4380421040834380608340838130))).map Grid.toRows)
private def box36653_7_gram78_run0 : Option (Grid 11) := box36653_7_gram78_run0Rows.map Grid.ofRows
private theorem box36653_7_gram78_run0_eq : (box36653_7_gram46_right.bind (run row36653Orientation.signs 7 0x4380421040834380608340838130)) = box36653_7_gram78_run0 := by decide +kernel

private theorem box36653_7_gram78_run : box36653_7_gram46_right.bind (run row36653Orientation.signs 7 0x4380421040834380608340838130) = box36653_7_gram78_run0 :=
  box36653_7_gram78_run0_eq

private def box36653_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram78_run0 0 0 0 5 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram78_left : Option (Grid 11) := box36653_7_gram78_leftRows.map Grid.ofRows
private theorem box36653_7_gram78_left_eq : splitChild? row36653Orientation.signs box36653_7_gram78_run0 0 0 0 5 (45600282120599) false = box36653_7_gram78_left := by decide +kernel

private def box36653_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram78_run0 0 0 0 5 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram78_right : Option (Grid 11) := box36653_7_gram78_rightRows.map Grid.ofRows
private theorem box36653_7_gram78_right_eq : splitChild? row36653Orientation.signs box36653_7_gram78_run0 0 0 0 5 (45600282120599) true = box36653_7_gram78_right := by decide +kernel

private def box36653_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram78_left.bind (run row36653Orientation.signs 8 0x215042515021536031602150531082106152502131602150652061525021318021506520))).map Grid.toRows)
private def box36653_7_gram79_run0 : Option (Grid 11) := box36653_7_gram79_run0Rows.map Grid.ofRows
private theorem box36653_7_gram79_run0_eq : (box36653_7_gram78_left.bind (run row36653Orientation.signs 8 0x215042515021536031602150531082106152502131602150652061525021318021506520)) = box36653_7_gram79_run0 := by decide +kernel

private def box36653_7_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram79_run0.bind (run row36653Orientation.signs 8 0x2150425150215360316021505310821061525021))).map Grid.toRows)
private def box36653_7_gram79_run8 : Option (Grid 11) := box36653_7_gram79_run8Rows.map Grid.ofRows
private theorem box36653_7_gram79_run8_eq : (box36653_7_gram79_run0.bind (run row36653Orientation.signs 8 0x2150425150215360316021505310821061525021)) = box36653_7_gram79_run8 := by decide +kernel

private def box36653_7_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram79_run8.bind (run row36653Orientation.signs 2 0x21504251))).map Grid.toRows)
private def box36653_7_gram79_run16 : Option (Grid 11) := box36653_7_gram79_run16Rows.map Grid.ofRows
private theorem box36653_7_gram79_run16_eq : (box36653_7_gram79_run8.bind (run row36653Orientation.signs 2 0x21504251)) = box36653_7_gram79_run16 := by decide +kernel

private theorem box36653_7_gram79_run : box36653_7_gram78_left.bind (run row36653Orientation.signs 18 0x215042515021536031602150531082106152502131602150652061525021318021506520) = box36653_7_gram79_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x215042515021536031602150531082106152502131602150652061525021318021506520 box36653_7_gram79_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x2150425150215360316021505310821061525021 box36653_7_gram79_run8_eq (box36653_7_gram79_run16_eq))

private def box36653_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram79_run16 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram79_left : Option (Grid 11) := box36653_7_gram79_leftRows.map Grid.ofRows
private theorem box36653_7_gram79_left_eq : splitChild? row36653Orientation.signs box36653_7_gram79_run16 0 0 5 8 (-146971197012410) false = box36653_7_gram79_left := by decide +kernel

private def box36653_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram79_run16 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram79_right : Option (Grid 11) := box36653_7_gram79_rightRows.map Grid.ofRows
private theorem box36653_7_gram79_right_eq : splitChild? row36653Orientation.signs box36653_7_gram79_run16 0 0 5 8 (-146971197012410) true = box36653_7_gram79_right := by decide +kernel

private def box36653_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram79_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a342438042103210a685a2854251405154a882a5))).map Grid.toRows)
private def box36653_7_gram80_run0 : Option (Grid 11) := box36653_7_gram80_run0Rows.map Grid.ofRows
private theorem box36653_7_gram80_run0_eq : (box36653_7_gram79_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a342438042103210a685a2854251405154a882a5)) = box36653_7_gram80_run0 := by decide +kernel

private def box36653_7_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram80_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a3424380))).map Grid.toRows)
private def box36653_7_gram80_run8 : Option (Grid 11) := box36653_7_gram80_run8Rows.map Grid.ofRows
private theorem box36653_7_gram80_run8_eq : (box36653_7_gram80_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a3424380)) = box36653_7_gram80_run8 := by decide +kernel

private def box36653_7_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram80_run8.bind (run row36653Orientation.signs 1 0x6350))).map Grid.toRows)
private def box36653_7_gram80_run16 : Option (Grid 11) := box36653_7_gram80_run16Rows.map Grid.ofRows
private theorem box36653_7_gram80_run16_eq : (box36653_7_gram80_run8.bind (run row36653Orientation.signs 1 0x6350)) = box36653_7_gram80_run16 := by decide +kernel

private theorem box36653_7_gram80_run : box36653_7_gram79_left.bind (run row36653Orientation.signs 17 0x6350653053a860a8a054a083a052a342438042103210a685a2854251405154a882a5) = box36653_7_gram80_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6350653053a860a8a054a083a052a342438042103210a685a2854251405154a882a5 box36653_7_gram80_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6350653053a860a8a054a083a052a3424380 box36653_7_gram80_run8_eq (box36653_7_gram80_run16_eq))

def box36653_7_gram80 : Tree 11 := .close 17 0x6350653053a860a8a054a083a052a342438042103210a685a2854251405154a882a5
private theorem box36653_7_gram80_checked : box36653_7_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram79_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram80_run (by decide +kernel)

private def box36653_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram79_right.bind (run row36653Orientation.signs 8 0x853053a8a342853053a8a28582503210))).map Grid.toRows)
private def box36653_7_gram81_run0 : Option (Grid 11) := box36653_7_gram81_run0Rows.map Grid.ofRows
private theorem box36653_7_gram81_run0_eq : (box36653_7_gram79_right.bind (run row36653Orientation.signs 8 0x853053a8a342853053a8a28582503210)) = box36653_7_gram81_run0 := by decide +kernel

private theorem box36653_7_gram81_run : box36653_7_gram79_right.bind (run row36653Orientation.signs 8 0x853053a8a342853053a8a28582503210) = box36653_7_gram81_run0 :=
  box36653_7_gram81_run0_eq

def box36653_7_gram81 : Tree 11 := .close 8 0x853053a8a342853053a8a28582503210
private theorem box36653_7_gram81_checked : box36653_7_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram81_run (by decide +kernel)

def box36653_7_gram79 : Tree 11 := .split 18 0x215042515021536031602150531082106152502131602150652061525021318021506520 5 8 (-146971197012410) box36653_7_gram80 box36653_7_gram81
private theorem box36653_7_gram79_checked : box36653_7_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram79_run box36653_7_gram79_left_eq box36653_7_gram79_right_eq box36653_7_gram80_checked box36653_7_gram81_checked

private theorem box36653_7_gram82_run : box36653_7_gram78_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram78_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram78_right

private def box36653_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram78_right 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram82_left : Option (Grid 11) := box36653_7_gram82_leftRows.map Grid.ofRows
private theorem box36653_7_gram82_left_eq : splitChild? row36653Orientation.signs box36653_7_gram78_right 0 0 5 8 (-146971197012410) false = box36653_7_gram82_left := by decide +kernel

private def box36653_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram78_right 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram82_right : Option (Grid 11) := box36653_7_gram82_rightRows.map Grid.ofRows
private theorem box36653_7_gram82_right_eq : splitChild? row36653Orientation.signs box36653_7_gram78_right 0 0 5 8 (-146971197012410) true = box36653_7_gram82_right := by decide +kernel

private def box36653_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram82_left.bind (run row36653Orientation.signs 3 0x54a882a54085))).map Grid.toRows)
private def box36653_7_gram83_run0 : Option (Grid 11) := box36653_7_gram83_run0Rows.map Grid.ofRows
private theorem box36653_7_gram83_run0_eq : (box36653_7_gram82_left.bind (run row36653Orientation.signs 3 0x54a882a54085)) = box36653_7_gram83_run0 := by decide +kernel

private theorem box36653_7_gram83_run : box36653_7_gram82_left.bind (run row36653Orientation.signs 3 0x54a882a54085) = box36653_7_gram83_run0 :=
  box36653_7_gram83_run0_eq

private def box36653_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram83_run0 0 0 0 8 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram83_left : Option (Grid 11) := box36653_7_gram83_leftRows.map Grid.ofRows
private theorem box36653_7_gram83_left_eq : splitChild? row36653Orientation.signs box36653_7_gram83_run0 0 0 0 8 (172313925735362) false = box36653_7_gram83_left := by decide +kernel

private def box36653_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram83_run0 0 0 0 8 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram83_right : Option (Grid 11) := box36653_7_gram83_rightRows.map Grid.ofRows
private theorem box36653_7_gram83_right_eq : splitChild? row36653Orientation.signs box36653_7_gram83_run0 0 0 0 8 (172313925735362) true = box36653_7_gram83_right := by decide +kernel

private def box36653_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram83_left.bind (run row36653Orientation.signs 5 0xa0525310a28531808210))).map Grid.toRows)
private def box36653_7_gram84_run0 : Option (Grid 11) := box36653_7_gram84_run0Rows.map Grid.ofRows
private theorem box36653_7_gram84_run0_eq : (box36653_7_gram83_left.bind (run row36653Orientation.signs 5 0xa0525310a28531808210)) = box36653_7_gram84_run0 := by decide +kernel

private theorem box36653_7_gram84_run : box36653_7_gram83_left.bind (run row36653Orientation.signs 5 0xa0525310a28531808210) = box36653_7_gram84_run0 :=
  box36653_7_gram84_run0_eq

private def box36653_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram84_run0 0 0 0 5 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram84_left : Option (Grid 11) := box36653_7_gram84_leftRows.map Grid.ofRows
private theorem box36653_7_gram84_left_eq : splitChild? row36653Orientation.signs box36653_7_gram84_run0 0 0 0 5 (70943010843551) false = box36653_7_gram84_left := by decide +kernel

private def box36653_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram84_run0 0 0 0 5 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram84_right : Option (Grid 11) := box36653_7_gram84_rightRows.map Grid.ofRows
private theorem box36653_7_gram84_right_eq : splitChild? row36653Orientation.signs box36653_7_gram84_run0 0 0 0 5 (70943010843551) true = box36653_7_gram84_right := by decide +kernel

private def box36653_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram84_left.bind (run row36653Orientation.signs 8 0x635053a86052a3426530421053a840a5a083a34243804210321040816580318081502150))).map Grid.toRows)
private def box36653_7_gram85_run0 : Option (Grid 11) := box36653_7_gram85_run0Rows.map Grid.ofRows
private theorem box36653_7_gram85_run0_eq : (box36653_7_gram84_left.bind (run row36653Orientation.signs 8 0x635053a86052a3426530421053a840a5a083a34243804210321040816580318081502150)) = box36653_7_gram85_run0 := by decide +kernel

private def box36653_7_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram85_run0.bind (run row36653Orientation.signs 8 0x635053a86052a3426530421053a840a5a083a342))).map Grid.toRows)
private def box36653_7_gram85_run8 : Option (Grid 11) := box36653_7_gram85_run8Rows.map Grid.ofRows
private theorem box36653_7_gram85_run8_eq : (box36653_7_gram85_run0.bind (run row36653Orientation.signs 8 0x635053a86052a3426530421053a840a5a083a342)) = box36653_7_gram85_run8 := by decide +kernel

private def box36653_7_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram85_run8.bind (run row36653Orientation.signs 2 0x635053a8))).map Grid.toRows)
private def box36653_7_gram85_run16 : Option (Grid 11) := box36653_7_gram85_run16Rows.map Grid.ofRows
private theorem box36653_7_gram85_run16_eq : (box36653_7_gram85_run8.bind (run row36653Orientation.signs 2 0x635053a8)) = box36653_7_gram85_run16 := by decide +kernel

private theorem box36653_7_gram85_run : box36653_7_gram84_left.bind (run row36653Orientation.signs 18 0x635053a86052a3426530421053a840a5a083a34243804210321040816580318081502150) = box36653_7_gram85_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x635053a86052a3426530421053a840a5a083a34243804210321040816580318081502150 box36653_7_gram85_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x635053a86052a3426530421053a840a5a083a342 box36653_7_gram85_run8_eq (box36653_7_gram85_run16_eq))

def box36653_7_gram85 : Tree 11 := .close 18 0x635053a86052a3426530421053a840a5a083a34243804210321040816580318081502150
private theorem box36653_7_gram85_checked : box36653_7_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram84_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram85_run (by decide +kernel)

private def box36653_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram84_right.bind (run row36653Orientation.signs 8 0xa453a4504350541053a840a5a083a3424286a2856431438053603260821042104085a054615260526580318081502150))).map Grid.toRows)
private def box36653_7_gram86_run0 : Option (Grid 11) := box36653_7_gram86_run0Rows.map Grid.ofRows
private theorem box36653_7_gram86_run0_eq : (box36653_7_gram84_right.bind (run row36653Orientation.signs 8 0xa453a4504350541053a840a5a083a3424286a2856431438053603260821042104085a054615260526580318081502150)) = box36653_7_gram86_run0 := by decide +kernel

private def box36653_7_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram86_run0.bind (run row36653Orientation.signs 8 0xa453a4504350541053a840a5a083a3424286a285643143805360326082104210))).map Grid.toRows)
private def box36653_7_gram86_run8 : Option (Grid 11) := box36653_7_gram86_run8Rows.map Grid.ofRows
private theorem box36653_7_gram86_run8_eq : (box36653_7_gram86_run0.bind (run row36653Orientation.signs 8 0xa453a4504350541053a840a5a083a3424286a285643143805360326082104210)) = box36653_7_gram86_run8 := by decide +kernel

private def box36653_7_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram86_run8.bind (run row36653Orientation.signs 8 0xa453a4504350541053a840a5a083a342))).map Grid.toRows)
private def box36653_7_gram86_run16 : Option (Grid 11) := box36653_7_gram86_run16Rows.map Grid.ofRows
private theorem box36653_7_gram86_run16_eq : (box36653_7_gram86_run8.bind (run row36653Orientation.signs 8 0xa453a4504350541053a840a5a083a342)) = box36653_7_gram86_run16 := by decide +kernel

private theorem box36653_7_gram86_run : box36653_7_gram84_right.bind (run row36653Orientation.signs 24 0xa453a4504350541053a840a5a083a3424286a2856431438053603260821042104085a054615260526580318081502150) = box36653_7_gram86_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa453a4504350541053a840a5a083a3424286a2856431438053603260821042104085a054615260526580318081502150 box36653_7_gram86_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa453a4504350541053a840a5a083a3424286a285643143805360326082104210 box36653_7_gram86_run8_eq (box36653_7_gram86_run16_eq))

def box36653_7_gram86 : Tree 11 := .close 24 0xa453a4504350541053a840a5a083a3424286a2856431438053603260821042104085a054615260526580318081502150
private theorem box36653_7_gram86_checked : box36653_7_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram84_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram86_run (by decide +kernel)

def box36653_7_gram84 : Tree 11 := .split 5 0xa0525310a28531808210 0 5 (70943010843551) box36653_7_gram85 box36653_7_gram86
private theorem box36653_7_gram84_checked : box36653_7_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram83_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram84_run box36653_7_gram84_left_eq box36653_7_gram84_right_eq box36653_7_gram85_checked box36653_7_gram86_checked

private def box36653_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram83_right.bind (run row36653Orientation.signs 8 0x531031a5318553a4a354a154a163615354315360316053a860a86184a083a342643143803260531042104286a086a685a2854085648361526052658043803180815081308210))).map Grid.toRows)
private def box36653_7_gram87_run0 : Option (Grid 11) := box36653_7_gram87_run0Rows.map Grid.ofRows
private theorem box36653_7_gram87_run0_eq : (box36653_7_gram83_right.bind (run row36653Orientation.signs 8 0x531031a5318553a4a354a154a163615354315360316053a860a86184a083a342643143803260531042104286a086a685a2854085648361526052658043803180815081308210)) = box36653_7_gram87_run0 := by decide +kernel

private def box36653_7_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram87_run0.bind (run row36653Orientation.signs 8 0x531031a5318553a4a354a154a163615354315360316053a860a86184a083a342643143803260531042104286a086a685a28540856483))).map Grid.toRows)
private def box36653_7_gram87_run8 : Option (Grid 11) := box36653_7_gram87_run8Rows.map Grid.ofRows
private theorem box36653_7_gram87_run8_eq : (box36653_7_gram87_run0.bind (run row36653Orientation.signs 8 0x531031a5318553a4a354a154a163615354315360316053a860a86184a083a342643143803260531042104286a086a685a28540856483)) = box36653_7_gram87_run8 := by decide +kernel

private def box36653_7_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram87_run8.bind (run row36653Orientation.signs 8 0x531031a5318553a4a354a154a163615354315360316053a860a86184a083a342643143803260))).map Grid.toRows)
private def box36653_7_gram87_run16 : Option (Grid 11) := box36653_7_gram87_run16Rows.map Grid.ofRows
private theorem box36653_7_gram87_run16_eq : (box36653_7_gram87_run8.bind (run row36653Orientation.signs 8 0x531031a5318553a4a354a154a163615354315360316053a860a86184a083a342643143803260)) = box36653_7_gram87_run16 := by decide +kernel

private def box36653_7_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram87_run16.bind (run row36653Orientation.signs 8 0x531031a5318553a4a354a154a1636153543153603160))).map Grid.toRows)
private def box36653_7_gram87_run24 : Option (Grid 11) := box36653_7_gram87_run24Rows.map Grid.ofRows
private theorem box36653_7_gram87_run24_eq : (box36653_7_gram87_run16.bind (run row36653Orientation.signs 8 0x531031a5318553a4a354a154a1636153543153603160)) = box36653_7_gram87_run24 := by decide +kernel

private def box36653_7_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram87_run24.bind (run row36653Orientation.signs 3 0x531031a53185))).map Grid.toRows)
private def box36653_7_gram87_run32 : Option (Grid 11) := box36653_7_gram87_run32Rows.map Grid.ofRows
private theorem box36653_7_gram87_run32_eq : (box36653_7_gram87_run24.bind (run row36653Orientation.signs 3 0x531031a53185)) = box36653_7_gram87_run32 := by decide +kernel

private theorem box36653_7_gram87_run : box36653_7_gram83_right.bind (run row36653Orientation.signs 35 0x531031a5318553a4a354a154a163615354315360316053a860a86184a083a342643143803260531042104286a086a685a2854085648361526052658043803180815081308210) = box36653_7_gram87_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x531031a5318553a4a354a154a163615354315360316053a860a86184a083a342643143803260531042104286a086a685a2854085648361526052658043803180815081308210 box36653_7_gram87_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x531031a5318553a4a354a154a163615354315360316053a860a86184a083a342643143803260531042104286a086a685a28540856483 box36653_7_gram87_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x531031a5318553a4a354a154a163615354315360316053a860a86184a083a342643143803260 box36653_7_gram87_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x531031a5318553a4a354a154a1636153543153603160 box36653_7_gram87_run24_eq (box36653_7_gram87_run32_eq))))

def box36653_7_gram87 : Tree 11 := .close 35 0x531031a5318553a4a354a154a163615354315360316053a860a86184a083a342643143803260531042104286a086a685a2854085648361526052658043803180815081308210
private theorem box36653_7_gram87_checked : box36653_7_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram83_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram87_run (by decide +kernel)

def box36653_7_gram83 : Tree 11 := .split 3 0x54a882a54085 0 8 (172313925735362) box36653_7_gram84 box36653_7_gram87
private theorem box36653_7_gram83_checked : box36653_7_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram82_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram83_run box36653_7_gram83_left_eq box36653_7_gram83_right_eq box36653_7_gram84_checked box36653_7_gram87_checked

private theorem box36653_7_gram88_run : box36653_7_gram82_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram82_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram82_right

private def box36653_7_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram82_right 0 0 0 8 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram88_left : Option (Grid 11) := box36653_7_gram88_leftRows.map Grid.ofRows
private theorem box36653_7_gram88_left_eq : splitChild? row36653Orientation.signs box36653_7_gram82_right 0 0 0 8 (172313925735362) false = box36653_7_gram88_left := by decide +kernel

private def box36653_7_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram82_right 0 0 0 8 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram88_right : Option (Grid 11) := box36653_7_gram88_rightRows.map Grid.ofRows
private theorem box36653_7_gram88_right_eq : splitChild? row36653Orientation.signs box36653_7_gram82_right 0 0 0 8 (172313925735362) true = box36653_7_gram88_right := by decide +kernel

private def box36653_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram88_left.bind (run row36653Orientation.signs 8 0xa384438040835310a285438031808210))).map Grid.toRows)
private def box36653_7_gram89_run0 : Option (Grid 11) := box36653_7_gram89_run0Rows.map Grid.ofRows
private theorem box36653_7_gram89_run0_eq : (box36653_7_gram88_left.bind (run row36653Orientation.signs 8 0xa384438040835310a285438031808210)) = box36653_7_gram89_run0 := by decide +kernel

private theorem box36653_7_gram89_run : box36653_7_gram88_left.bind (run row36653Orientation.signs 8 0xa384438040835310a285438031808210) = box36653_7_gram89_run0 :=
  box36653_7_gram89_run0_eq

private def box36653_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram89_run0 0 0 0 5 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram89_left : Option (Grid 11) := box36653_7_gram89_leftRows.map Grid.ofRows
private theorem box36653_7_gram89_left_eq : splitChild? row36653Orientation.signs box36653_7_gram89_run0 0 0 0 5 (70943010843551) false = box36653_7_gram89_left := by decide +kernel

private def box36653_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram89_run0 0 0 0 5 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram89_right : Option (Grid 11) := box36653_7_gram89_rightRows.map Grid.ofRows
private theorem box36653_7_gram89_right_eq : splitChild? row36653Orientation.signs box36653_7_gram89_run0 0 0 0 5 (70943010843551) true = box36653_7_gram89_right := by decide +kernel

private def box36653_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram89_left.bind (run row36653Orientation.signs 8 0x8350853053a8a34253804210321031805360815021505310))).map Grid.toRows)
private def box36653_7_gram90_run0 : Option (Grid 11) := box36653_7_gram90_run0Rows.map Grid.ofRows
private theorem box36653_7_gram90_run0_eq : (box36653_7_gram89_left.bind (run row36653Orientation.signs 8 0x8350853053a8a34253804210321031805360815021505310)) = box36653_7_gram90_run0 := by decide +kernel

private def box36653_7_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram90_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a342))).map Grid.toRows)
private def box36653_7_gram90_run8 : Option (Grid 11) := box36653_7_gram90_run8Rows.map Grid.ofRows
private theorem box36653_7_gram90_run8_eq : (box36653_7_gram90_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a342)) = box36653_7_gram90_run8 := by decide +kernel

private theorem box36653_7_gram90_run : box36653_7_gram89_left.bind (run row36653Orientation.signs 12 0x8350853053a8a34253804210321031805360815021505310) = box36653_7_gram90_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x8350853053a8a34253804210321031805360815021505310 box36653_7_gram90_run0_eq (box36653_7_gram90_run8_eq)

def box36653_7_gram90 : Tree 11 := .close 12 0x8350853053a8a34253804210321031805360815021505310
private theorem box36653_7_gram90_checked : box36653_7_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram89_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram90_run (by decide +kernel)

private def box36653_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram89_right.bind (run row36653Orientation.signs 3 0x821053602150))).map Grid.toRows)
private def box36653_7_gram91_run0 : Option (Grid 11) := box36653_7_gram91_run0Rows.map Grid.ofRows
private theorem box36653_7_gram91_run0_eq : (box36653_7_gram89_right.bind (run row36653Orientation.signs 3 0x821053602150)) = box36653_7_gram91_run0 := by decide +kernel

private theorem box36653_7_gram91_run : box36653_7_gram89_right.bind (run row36653Orientation.signs 3 0x821053602150) = box36653_7_gram91_run0 :=
  box36653_7_gram91_run0_eq

private def box36653_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram91_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram91_left : Option (Grid 11) := box36653_7_gram91_leftRows.map Grid.ofRows
private theorem box36653_7_gram91_left_eq : splitChild? row36653Orientation.signs box36653_7_gram91_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram91_left := by decide +kernel

private def box36653_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram91_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram91_right : Option (Grid 11) := box36653_7_gram91_rightRows.map Grid.ofRows
private theorem box36653_7_gram91_right_eq : splitChild? row36653Orientation.signs box36653_7_gram91_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram91_right := by decide +kernel

private def box36653_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram91_left.bind (run row36653Orientation.signs 3 0x3260a2856582))).map Grid.toRows)
private def box36653_7_gram92_run0 : Option (Grid 11) := box36653_7_gram92_run0Rows.map Grid.ofRows
private theorem box36653_7_gram92_run0_eq : (box36653_7_gram91_left.bind (run row36653Orientation.signs 3 0x3260a2856582)) = box36653_7_gram92_run0 := by decide +kernel

private theorem box36653_7_gram92_run : box36653_7_gram91_left.bind (run row36653Orientation.signs 3 0x3260a2856582) = box36653_7_gram92_run0 :=
  box36653_7_gram92_run0_eq

private def box36653_7_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram92_run0 0 0 0 5 (83614375205027) false).map Grid.toRows)
private def box36653_7_gram92_left : Option (Grid 11) := box36653_7_gram92_leftRows.map Grid.ofRows
private theorem box36653_7_gram92_left_eq : splitChild? row36653Orientation.signs box36653_7_gram92_run0 0 0 0 5 (83614375205027) false = box36653_7_gram92_left := by decide +kernel

private def box36653_7_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram92_run0 0 0 0 5 (83614375205027) true).map Grid.toRows)
private def box36653_7_gram92_right : Option (Grid 11) := box36653_7_gram92_rightRows.map Grid.ofRows
private theorem box36653_7_gram92_right_eq : splitChild? row36653Orientation.signs box36653_7_gram92_run0 0 0 0 5 (83614375205027) true = box36653_7_gram92_right := by decide +kernel

private def box36653_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram92_left.bind (run row36653Orientation.signs 8 0x835053a8a342423153803180536081502150))).map Grid.toRows)
private def box36653_7_gram93_run0 : Option (Grid 11) := box36653_7_gram93_run0Rows.map Grid.ofRows
private theorem box36653_7_gram93_run0_eq : (box36653_7_gram92_left.bind (run row36653Orientation.signs 8 0x835053a8a342423153803180536081502150)) = box36653_7_gram93_run0 := by decide +kernel

private def box36653_7_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram93_run0.bind (run row36653Orientation.signs 1 0x8350))).map Grid.toRows)
private def box36653_7_gram93_run8 : Option (Grid 11) := box36653_7_gram93_run8Rows.map Grid.ofRows
private theorem box36653_7_gram93_run8_eq : (box36653_7_gram93_run0.bind (run row36653Orientation.signs 1 0x8350)) = box36653_7_gram93_run8 := by decide +kernel

private theorem box36653_7_gram93_run : box36653_7_gram92_left.bind (run row36653Orientation.signs 9 0x835053a8a342423153803180536081502150) = box36653_7_gram93_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x835053a8a342423153803180536081502150 box36653_7_gram93_run0_eq (box36653_7_gram93_run8_eq)

def box36653_7_gram93 : Tree 11 := .close 9 0x835053a8a342423153803180536081502150
private theorem box36653_7_gram93_checked : box36653_7_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram92_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram93_run (by decide +kernel)

private def box36653_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram92_right.bind (run row36653Orientation.signs 8 0x53a8a3545431a3213150541053a8a3215360a1526052318081502150))).map Grid.toRows)
private def box36653_7_gram94_run0 : Option (Grid 11) := box36653_7_gram94_run0Rows.map Grid.ofRows
private theorem box36653_7_gram94_run0_eq : (box36653_7_gram92_right.bind (run row36653Orientation.signs 8 0x53a8a3545431a3213150541053a8a3215360a1526052318081502150)) = box36653_7_gram94_run0 := by decide +kernel

private def box36653_7_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram94_run0.bind (run row36653Orientation.signs 6 0x53a8a3545431a32131505410))).map Grid.toRows)
private def box36653_7_gram94_run8 : Option (Grid 11) := box36653_7_gram94_run8Rows.map Grid.ofRows
private theorem box36653_7_gram94_run8_eq : (box36653_7_gram94_run0.bind (run row36653Orientation.signs 6 0x53a8a3545431a32131505410)) = box36653_7_gram94_run8 := by decide +kernel

private theorem box36653_7_gram94_run : box36653_7_gram92_right.bind (run row36653Orientation.signs 14 0x53a8a3545431a3213150541053a8a3215360a1526052318081502150) = box36653_7_gram94_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53a8a3545431a3213150541053a8a3215360a1526052318081502150 box36653_7_gram94_run0_eq (box36653_7_gram94_run8_eq)

def box36653_7_gram94 : Tree 11 := .close 14 0x53a8a3545431a3213150541053a8a3215360a1526052318081502150
private theorem box36653_7_gram94_checked : box36653_7_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram92_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram94_run (by decide +kernel)

def box36653_7_gram92 : Tree 11 := .split 3 0x3260a2856582 0 5 (83614375205027) box36653_7_gram93 box36653_7_gram94
private theorem box36653_7_gram92_checked : box36653_7_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram91_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram92_run box36653_7_gram92_left_eq box36653_7_gram92_right_eq box36653_7_gram93_checked box36653_7_gram94_checked

private def box36653_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram91_right.bind (run row36653Orientation.signs 8 0x835053a8a3213150215031203285508353a8a2855380))).map Grid.toRows)
private def box36653_7_gram95_run0 : Option (Grid 11) := box36653_7_gram95_run0Rows.map Grid.ofRows
private theorem box36653_7_gram95_run0_eq : (box36653_7_gram91_right.bind (run row36653Orientation.signs 8 0x835053a8a3213150215031203285508353a8a2855380)) = box36653_7_gram95_run0 := by decide +kernel

private def box36653_7_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram95_run0.bind (run row36653Orientation.signs 3 0x835053a8a321))).map Grid.toRows)
private def box36653_7_gram95_run8 : Option (Grid 11) := box36653_7_gram95_run8Rows.map Grid.ofRows
private theorem box36653_7_gram95_run8_eq : (box36653_7_gram95_run0.bind (run row36653Orientation.signs 3 0x835053a8a321)) = box36653_7_gram95_run8 := by decide +kernel

private theorem box36653_7_gram95_run : box36653_7_gram91_right.bind (run row36653Orientation.signs 11 0x835053a8a3213150215031203285508353a8a2855380) = box36653_7_gram95_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x835053a8a3213150215031203285508353a8a2855380 box36653_7_gram95_run0_eq (box36653_7_gram95_run8_eq)

def box36653_7_gram95 : Tree 11 := .close 11 0x835053a8a3213150215031203285508353a8a2855380
private theorem box36653_7_gram95_checked : box36653_7_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram91_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram95_run (by decide +kernel)

def box36653_7_gram91 : Tree 11 := .split 3 0x821053602150 5 8 (-121628468289458) box36653_7_gram92 box36653_7_gram95
private theorem box36653_7_gram91_checked : box36653_7_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram89_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram91_run box36653_7_gram91_left_eq box36653_7_gram91_right_eq box36653_7_gram92_checked box36653_7_gram95_checked

def box36653_7_gram89 : Tree 11 := .split 8 0xa384438040835310a285438031808210 0 5 (70943010843551) box36653_7_gram90 box36653_7_gram91
private theorem box36653_7_gram89_checked : box36653_7_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram88_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram89_run box36653_7_gram89_left_eq box36653_7_gram89_right_eq box36653_7_gram90_checked box36653_7_gram91_checked

private def box36653_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram88_right.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635061506530605353a86052a34243806530421053a84286a285a3844083615243805360326053108210608340836580438031808130))).map Grid.toRows)
private def box36653_7_gram96_run0 : Option (Grid 11) := box36653_7_gram96_run0Rows.map Grid.ofRows
private theorem box36653_7_gram96_run0_eq : (box36653_7_gram88_right.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635061506530605353a86052a34243806530421053a84286a285a3844083615243805360326053108210608340836580438031808130)) = box36653_7_gram96_run0 := by decide +kernel

private def box36653_7_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram96_run0.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635061506530605353a86052a34243806530421053a84286a285a38440836152438053603260))).map Grid.toRows)
private def box36653_7_gram96_run8 : Option (Grid 11) := box36653_7_gram96_run8Rows.map Grid.ofRows
private theorem box36653_7_gram96_run8_eq : (box36653_7_gram96_run0.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635061506530605353a86052a34243806530421053a84286a285a38440836152438053603260)) = box36653_7_gram96_run8 := by decide +kernel

private def box36653_7_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram96_run8.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635061506530605353a86052a34243806530421053a8))).map Grid.toRows)
private def box36653_7_gram96_run16 : Option (Grid 11) := box36653_7_gram96_run16Rows.map Grid.ofRows
private theorem box36653_7_gram96_run16_eq : (box36653_7_gram96_run8.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635061506530605353a86052a34243806530421053a8)) = box36653_7_gram96_run16 := by decide +kernel

private def box36653_7_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram96_run16.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635061506530))).map Grid.toRows)
private def box36653_7_gram96_run24 : Option (Grid 11) := box36653_7_gram96_run24Rows.map Grid.ofRows
private theorem box36653_7_gram96_run24_eq : (box36653_7_gram96_run16.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635061506530)) = box36653_7_gram96_run24 := by decide +kernel

private def box36653_7_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram96_run24.bind (run row36653Orientation.signs 1 0x83a5))).map Grid.toRows)
private def box36653_7_gram96_run32 : Option (Grid 11) := box36653_7_gram96_run32Rows.map Grid.ofRows
private theorem box36653_7_gram96_run32_eq : (box36653_7_gram96_run24.bind (run row36653Orientation.signs 1 0x83a5)) = box36653_7_gram96_run32 := by decide +kernel

private theorem box36653_7_gram96_run : box36653_7_gram88_right.bind (run row36653Orientation.signs 33 0x83a553a4a354543153603160635061506530605353a86052a34243806530421053a84286a285a3844083615243805360326053108210608340836580438031808130) = box36653_7_gram96_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x83a553a4a354543153603160635061506530605353a86052a34243806530421053a84286a285a3844083615243805360326053108210608340836580438031808130 box36653_7_gram96_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x83a553a4a354543153603160635061506530605353a86052a34243806530421053a84286a285a38440836152438053603260 box36653_7_gram96_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x83a553a4a354543153603160635061506530605353a86052a34243806530421053a8 box36653_7_gram96_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x83a553a4a354543153603160635061506530 box36653_7_gram96_run24_eq (box36653_7_gram96_run32_eq))))

def box36653_7_gram96 : Tree 11 := .close 33 0x83a553a4a354543153603160635061506530605353a86052a34243806530421053a84286a285a3844083615243805360326053108210608340836580438031808130
private theorem box36653_7_gram96_checked : box36653_7_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram88_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram96_run (by decide +kernel)

def box36653_7_gram88 : Tree 11 := .split 0 0x0 0 8 (172313925735362) box36653_7_gram89 box36653_7_gram96
private theorem box36653_7_gram88_checked : box36653_7_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram82_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram88_run box36653_7_gram88_left_eq box36653_7_gram88_right_eq box36653_7_gram89_checked box36653_7_gram96_checked

def box36653_7_gram82 : Tree 11 := .split 0 0x0 5 8 (-146971197012410) box36653_7_gram83 box36653_7_gram88
private theorem box36653_7_gram82_checked : box36653_7_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram78_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram82_run box36653_7_gram82_left_eq box36653_7_gram82_right_eq box36653_7_gram83_checked box36653_7_gram88_checked

def box36653_7_gram78 : Tree 11 := .split 7 0x4380421040834380608340838130 0 5 (45600282120599) box36653_7_gram79 box36653_7_gram82
private theorem box36653_7_gram78_checked : box36653_7_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram78_run box36653_7_gram78_left_eq box36653_7_gram78_right_eq box36653_7_gram79_checked box36653_7_gram82_checked

def box36653_7_gram46 : Tree 11 := .split 0 0x0 0 8 (146971197012409) box36653_7_gram47 box36653_7_gram78
private theorem box36653_7_gram46_checked : box36653_7_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram46_run box36653_7_gram46_left_eq box36653_7_gram46_right_eq box36653_7_gram47_checked box36653_7_gram78_checked

private theorem box36653_7_gram97_run : box36653_7_gram45_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram45_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram45_right

private def box36653_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram45_right 0 0 0 8 (146971197012409) false).map Grid.toRows)
private def box36653_7_gram97_left : Option (Grid 11) := box36653_7_gram97_leftRows.map Grid.ofRows
private theorem box36653_7_gram97_left_eq : splitChild? row36653Orientation.signs box36653_7_gram45_right 0 0 0 8 (146971197012409) false = box36653_7_gram97_left := by decide +kernel

private def box36653_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram45_right 0 0 0 8 (146971197012409) true).map Grid.toRows)
private def box36653_7_gram97_right : Option (Grid 11) := box36653_7_gram97_rightRows.map Grid.ofRows
private theorem box36653_7_gram97_right_eq : splitChild? row36653Orientation.signs box36653_7_gram45_right 0 0 0 8 (146971197012409) true = box36653_7_gram97_right := by decide +kernel

private theorem box36653_7_gram98_run : box36653_7_gram97_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram97_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram97_left

private def box36653_7_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram97_left 0 0 5 8 (-45600282120600) false).map Grid.toRows)
private def box36653_7_gram98_left : Option (Grid 11) := box36653_7_gram98_leftRows.map Grid.ofRows
private theorem box36653_7_gram98_left_eq : splitChild? row36653Orientation.signs box36653_7_gram97_left 0 0 5 8 (-45600282120600) false = box36653_7_gram98_left := by decide +kernel

private def box36653_7_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram97_left 0 0 5 8 (-45600282120600) true).map Grid.toRows)
private def box36653_7_gram98_right : Option (Grid 11) := box36653_7_gram98_rightRows.map Grid.ofRows
private theorem box36653_7_gram98_right_eq : splitChild? row36653Orientation.signs box36653_7_gram97_left 0 0 5 8 (-45600282120600) true = box36653_7_gram98_right := by decide +kernel

private def box36653_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram98_left.bind (run row36653Orientation.signs 2 0x508353a8))).map Grid.toRows)
private def box36653_7_gram99_run0 : Option (Grid 11) := box36653_7_gram99_run0Rows.map Grid.ofRows
private theorem box36653_7_gram99_run0_eq : (box36653_7_gram98_left.bind (run row36653Orientation.signs 2 0x508353a8)) = box36653_7_gram99_run0 := by decide +kernel

private theorem box36653_7_gram99_run : box36653_7_gram98_left.bind (run row36653Orientation.signs 2 0x508353a8) = box36653_7_gram99_run0 :=
  box36653_7_gram99_run0_eq

private def box36653_7_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram99_run0 0 0 0 5 (61658791641682) false).map Grid.toRows)
private def box36653_7_gram99_left : Option (Grid 11) := box36653_7_gram99_leftRows.map Grid.ofRows
private theorem box36653_7_gram99_left_eq : splitChild? row36653Orientation.signs box36653_7_gram99_run0 0 0 0 5 (61658791641682) false = box36653_7_gram99_left := by decide +kernel

private def box36653_7_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram99_run0 0 0 0 5 (61658791641682) true).map Grid.toRows)
private def box36653_7_gram99_right : Option (Grid 11) := box36653_7_gram99_rightRows.map Grid.ofRows
private theorem box36653_7_gram99_right_eq : splitChild? row36653Orientation.signs box36653_7_gram99_run0 0 0 0 5 (61658791641682) true = box36653_7_gram99_right := by decide +kernel

private def box36653_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram99_left.bind (run row36653Orientation.signs 6 0x538085305083805385305320))).map Grid.toRows)
private def box36653_7_gram100_run0 : Option (Grid 11) := box36653_7_gram100_run0Rows.map Grid.ofRows
private theorem box36653_7_gram100_run0_eq : (box36653_7_gram99_left.bind (run row36653Orientation.signs 6 0x538085305083805385305320)) = box36653_7_gram100_run0 := by decide +kernel

private theorem box36653_7_gram100_run : box36653_7_gram99_left.bind (run row36653Orientation.signs 6 0x538085305083805385305320) = box36653_7_gram100_run0 :=
  box36653_7_gram100_run0_eq

def box36653_7_gram100 : Tree 11 := .close 6 0x538085305083805385305320
private theorem box36653_7_gram100_checked : box36653_7_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram99_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram100_run (by decide +kernel)

private theorem box36653_7_gram101_run : box36653_7_gram99_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram99_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram99_right

private def box36653_7_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram99_right 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram101_left : Option (Grid 11) := box36653_7_gram101_leftRows.map Grid.ofRows
private theorem box36653_7_gram101_left_eq : splitChild? row36653Orientation.signs box36653_7_gram99_right 0 0 0 8 (121628468289456) false = box36653_7_gram101_left := by decide +kernel

private def box36653_7_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram99_right 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram101_right : Option (Grid 11) := box36653_7_gram101_rightRows.map Grid.ofRows
private theorem box36653_7_gram101_right_eq : splitChild? row36653Orientation.signs box36653_7_gram99_right 0 0 0 8 (121628468289456) true = box36653_7_gram101_right := by decide +kernel

private def box36653_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram101_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031808150))).map Grid.toRows)
private def box36653_7_gram102_run0 : Option (Grid 11) := box36653_7_gram102_run0Rows.map Grid.ofRows
private theorem box36653_7_gram102_run0_eq : (box36653_7_gram101_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031808150)) = box36653_7_gram102_run0 := by decide +kernel

private theorem box36653_7_gram102_run : box36653_7_gram101_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031808150) = box36653_7_gram102_run0 :=
  box36653_7_gram102_run0_eq

def box36653_7_gram102 : Tree 11 := .close 7 0x853053a8a3855380531031808150
private theorem box36653_7_gram102_checked : box36653_7_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram101_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram102_run (by decide +kernel)

private def box36653_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram101_right.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_7_gram103_run0 : Option (Grid 11) := box36653_7_gram103_run0Rows.map Grid.ofRows
private theorem box36653_7_gram103_run0_eq : (box36653_7_gram101_right.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_7_gram103_run0 := by decide +kernel

private theorem box36653_7_gram103_run : box36653_7_gram101_right.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_7_gram103_run0 :=
  box36653_7_gram103_run0_eq

def box36653_7_gram103 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_7_gram103_checked : box36653_7_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram101_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram103_run (by decide +kernel)

def box36653_7_gram101 : Tree 11 := .split 0 0x0 0 8 (121628468289456) box36653_7_gram102 box36653_7_gram103
private theorem box36653_7_gram101_checked : box36653_7_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram99_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram101_run box36653_7_gram101_left_eq box36653_7_gram101_right_eq box36653_7_gram102_checked box36653_7_gram103_checked

def box36653_7_gram99 : Tree 11 := .split 2 0x508353a8 0 5 (61658791641682) box36653_7_gram100 box36653_7_gram101
private theorem box36653_7_gram99_checked : box36653_7_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram98_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram99_run box36653_7_gram99_left_eq box36653_7_gram99_right_eq box36653_7_gram100_checked box36653_7_gram101_checked

private def box36653_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram98_right.bind (run row36653Orientation.signs 6 0x548040515480508353a8a285))).map Grid.toRows)
private def box36653_7_gram104_run0 : Option (Grid 11) := box36653_7_gram104_run0Rows.map Grid.ofRows
private theorem box36653_7_gram104_run0_eq : (box36653_7_gram98_right.bind (run row36653Orientation.signs 6 0x548040515480508353a8a285)) = box36653_7_gram104_run0 := by decide +kernel

private theorem box36653_7_gram104_run : box36653_7_gram98_right.bind (run row36653Orientation.signs 6 0x548040515480508353a8a285) = box36653_7_gram104_run0 :=
  box36653_7_gram104_run0_eq

private def box36653_7_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram104_run0 0 0 0 5 (69530082061735) false).map Grid.toRows)
private def box36653_7_gram104_left : Option (Grid 11) := box36653_7_gram104_leftRows.map Grid.ofRows
private theorem box36653_7_gram104_left_eq : splitChild? row36653Orientation.signs box36653_7_gram104_run0 0 0 0 5 (69530082061735) false = box36653_7_gram104_left := by decide +kernel

private def box36653_7_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram104_run0 0 0 0 5 (69530082061735) true).map Grid.toRows)
private def box36653_7_gram104_right : Option (Grid 11) := box36653_7_gram104_rightRows.map Grid.ofRows
private theorem box36653_7_gram104_right_eq : splitChild? row36653Orientation.signs box36653_7_gram104_run0 0 0 0 5 (69530082061735) true = box36653_7_gram104_right := by decide +kernel

private def box36653_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram104_left.bind (run row36653Orientation.signs 8 0x541040a54085a0838053a05254a14051a385a15454805380))).map Grid.toRows)
private def box36653_7_gram105_run0 : Option (Grid 11) := box36653_7_gram105_run0Rows.map Grid.ofRows
private theorem box36653_7_gram105_run0_eq : (box36653_7_gram104_left.bind (run row36653Orientation.signs 8 0x541040a54085a0838053a05254a14051a385a15454805380)) = box36653_7_gram105_run0 := by decide +kernel

private def box36653_7_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram105_run0.bind (run row36653Orientation.signs 4 0x541040a54085a083))).map Grid.toRows)
private def box36653_7_gram105_run8 : Option (Grid 11) := box36653_7_gram105_run8Rows.map Grid.ofRows
private theorem box36653_7_gram105_run8_eq : (box36653_7_gram105_run0.bind (run row36653Orientation.signs 4 0x541040a54085a083)) = box36653_7_gram105_run8 := by decide +kernel

private theorem box36653_7_gram105_run : box36653_7_gram104_left.bind (run row36653Orientation.signs 12 0x541040a54085a0838053a05254a14051a385a15454805380) = box36653_7_gram105_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x541040a54085a0838053a05254a14051a385a15454805380 box36653_7_gram105_run0_eq (box36653_7_gram105_run8_eq)

def box36653_7_gram105 : Tree 11 := .close 12 0x541040a54085a0838053a05254a14051a385a15454805380
private theorem box36653_7_gram105_checked : box36653_7_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram104_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram105_run (by decide +kernel)

private def box36653_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram104_right.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a340a08354a1405154a0a340a185a054a083a05254a143808150a385a15281524051538082502150))).map Grid.toRows)
private def box36653_7_gram106_run0 : Option (Grid 11) := box36653_7_gram106_run0Rows.map Grid.ofRows
private theorem box36653_7_gram106_run0_eq : (box36653_7_gram104_right.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a340a08354a1405154a0a340a185a054a083a05254a143808150a385a15281524051538082502150)) = box36653_7_gram106_run0 := by decide +kernel

private def box36653_7_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram106_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a340a08354a1405154a0a340a185a054a083a05254a14380))).map Grid.toRows)
private def box36653_7_gram106_run8 : Option (Grid 11) := box36653_7_gram106_run8Rows.map Grid.ofRows
private theorem box36653_7_gram106_run8_eq : (box36653_7_gram106_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a340a08354a1405154a0a340a185a054a083a05254a14380)) = box36653_7_gram106_run8 := by decide +kernel

private def box36653_7_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram106_run8.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a340a08354a14051))).map Grid.toRows)
private def box36653_7_gram106_run16 : Option (Grid 11) := box36653_7_gram106_run16Rows.map Grid.ofRows
private theorem box36653_7_gram106_run16_eq : (box36653_7_gram106_run8.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a340a08354a14051)) = box36653_7_gram106_run16 := by decide +kernel

private def box36653_7_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram106_run16.bind (run row36653Orientation.signs 2 0xa054a083))).map Grid.toRows)
private def box36653_7_gram106_run24 : Option (Grid 11) := box36653_7_gram106_run24Rows.map Grid.ofRows
private theorem box36653_7_gram106_run24_eq : (box36653_7_gram106_run16.bind (run row36653Orientation.signs 2 0xa054a083)) = box36653_7_gram106_run24 := by decide +kernel

private theorem box36653_7_gram106_run : box36653_7_gram104_right.bind (run row36653Orientation.signs 26 0xa054a08354a1a45154a0a450a340a08354a1405154a0a340a185a054a083a05254a143808150a385a15281524051538082502150) = box36653_7_gram106_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0xa054a08354a1a45154a0a450a340a08354a1405154a0a340a185a054a083a05254a143808150a385a15281524051538082502150 box36653_7_gram106_run0_eq (run_from_eq row36653Orientation.signs 8 10 0xa054a08354a1a45154a0a450a340a08354a1405154a0a340a185a054a083a05254a14380 box36653_7_gram106_run8_eq (run_from_eq row36653Orientation.signs 8 2 0xa054a08354a1a45154a0a450a340a08354a14051 box36653_7_gram106_run16_eq (box36653_7_gram106_run24_eq)))

def box36653_7_gram106 : Tree 11 := .close 26 0xa054a08354a1a45154a0a450a340a08354a1405154a0a340a185a054a083a05254a143808150a385a15281524051538082502150
private theorem box36653_7_gram106_checked : box36653_7_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram104_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram106_run (by decide +kernel)

def box36653_7_gram104 : Tree 11 := .split 6 0x548040515480508353a8a285 0 5 (69530082061735) box36653_7_gram105 box36653_7_gram106
private theorem box36653_7_gram104_checked : box36653_7_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram98_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram104_run box36653_7_gram104_left_eq box36653_7_gram104_right_eq box36653_7_gram105_checked box36653_7_gram106_checked

def box36653_7_gram98 : Tree 11 := .split 0 0x0 5 8 (-45600282120600) box36653_7_gram99 box36653_7_gram104
private theorem box36653_7_gram98_checked : box36653_7_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram97_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram98_run box36653_7_gram98_left_eq box36653_7_gram98_right_eq box36653_7_gram99_checked box36653_7_gram104_checked

private def box36653_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram97_right.bind (run row36653Orientation.signs 4 0x3260608340838130))).map Grid.toRows)
private def box36653_7_gram107_run0 : Option (Grid 11) := box36653_7_gram107_run0Rows.map Grid.ofRows
private theorem box36653_7_gram107_run0_eq : (box36653_7_gram97_right.bind (run row36653Orientation.signs 4 0x3260608340838130)) = box36653_7_gram107_run0 := by decide +kernel

private theorem box36653_7_gram107_run : box36653_7_gram97_right.bind (run row36653Orientation.signs 4 0x3260608340838130) = box36653_7_gram107_run0 :=
  box36653_7_gram107_run0_eq

private def box36653_7_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram107_run0 0 0 5 8 (-45600282120600) false).map Grid.toRows)
private def box36653_7_gram107_left : Option (Grid 11) := box36653_7_gram107_leftRows.map Grid.ofRows
private theorem box36653_7_gram107_left_eq : splitChild? row36653Orientation.signs box36653_7_gram107_run0 0 0 5 8 (-45600282120600) false = box36653_7_gram107_left := by decide +kernel

private def box36653_7_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram107_run0 0 0 5 8 (-45600282120600) true).map Grid.toRows)
private def box36653_7_gram107_right : Option (Grid 11) := box36653_7_gram107_rightRows.map Grid.ofRows
private theorem box36653_7_gram107_right_eq : splitChild? row36653Orientation.signs box36653_7_gram107_run0 0 0 5 8 (-45600282120600) true = box36653_7_gram107_right := by decide +kernel

private def box36653_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram107_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_7_gram108_run0 : Option (Grid 11) := box36653_7_gram108_run0Rows.map Grid.ofRows
private theorem box36653_7_gram108_run0_eq : (box36653_7_gram107_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_7_gram108_run0 := by decide +kernel

private theorem box36653_7_gram108_run : box36653_7_gram107_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_7_gram108_run0 :=
  box36653_7_gram108_run0_eq

private def box36653_7_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram108_run0 0 0 0 5 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram108_left : Option (Grid 11) := box36653_7_gram108_leftRows.map Grid.ofRows
private theorem box36653_7_gram108_left_eq : splitChild? row36653Orientation.signs box36653_7_gram108_run0 0 0 0 5 (45600282120599) false = box36653_7_gram108_left := by decide +kernel

private def box36653_7_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram108_run0 0 0 0 5 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram108_right : Option (Grid 11) := box36653_7_gram108_rightRows.map Grid.ofRows
private theorem box36653_7_gram108_right_eq : splitChild? row36653Orientation.signs box36653_7_gram108_run0 0 0 0 5 (45600282120599) true = box36653_7_gram108_right := by decide +kernel

private def box36653_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram108_left.bind (run row36653Orientation.signs 8 0x605360525380653053a880535021215085305320))).map Grid.toRows)
private def box36653_7_gram109_run0 : Option (Grid 11) := box36653_7_gram109_run0Rows.map Grid.ofRows
private theorem box36653_7_gram109_run0_eq : (box36653_7_gram108_left.bind (run row36653Orientation.signs 8 0x605360525380653053a880535021215085305320)) = box36653_7_gram109_run0 := by decide +kernel

private def box36653_7_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram109_run0.bind (run row36653Orientation.signs 2 0x60536052))).map Grid.toRows)
private def box36653_7_gram109_run8 : Option (Grid 11) := box36653_7_gram109_run8Rows.map Grid.ofRows
private theorem box36653_7_gram109_run8_eq : (box36653_7_gram109_run0.bind (run row36653Orientation.signs 2 0x60536052)) = box36653_7_gram109_run8 := by decide +kernel

private theorem box36653_7_gram109_run : box36653_7_gram108_left.bind (run row36653Orientation.signs 10 0x605360525380653053a880535021215085305320) = box36653_7_gram109_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x605360525380653053a880535021215085305320 box36653_7_gram109_run0_eq (box36653_7_gram109_run8_eq)

def box36653_7_gram109 : Tree 11 := .close 10 0x605360525380653053a880535021215085305320
private theorem box36653_7_gram109_checked : box36653_7_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram108_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram109_run (by decide +kernel)

private theorem box36653_7_gram110_run : box36653_7_gram108_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram108_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram108_right

private def box36653_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram108_right 0 0 0 8 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram110_left : Option (Grid 11) := box36653_7_gram110_leftRows.map Grid.ofRows
private theorem box36653_7_gram110_left_eq : splitChild? row36653Orientation.signs box36653_7_gram108_right 0 0 0 8 (172313925735362) false = box36653_7_gram110_left := by decide +kernel

private def box36653_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram108_right 0 0 0 8 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram110_right : Option (Grid 11) := box36653_7_gram110_rightRows.map Grid.ofRows
private theorem box36653_7_gram110_right_eq : splitChild? row36653Orientation.signs box36653_7_gram108_right 0 0 0 8 (172313925735362) true = box36653_7_gram110_right := by decide +kernel

private def box36653_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram110_left.bind (run row36653Orientation.signs 8 0x853053a8a385538085305083538053103180))).map Grid.toRows)
private def box36653_7_gram111_run0 : Option (Grid 11) := box36653_7_gram111_run0Rows.map Grid.ofRows
private theorem box36653_7_gram111_run0_eq : (box36653_7_gram110_left.bind (run row36653Orientation.signs 8 0x853053a8a385538085305083538053103180)) = box36653_7_gram111_run0 := by decide +kernel

private def box36653_7_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram111_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_7_gram111_run8 : Option (Grid 11) := box36653_7_gram111_run8Rows.map Grid.ofRows
private theorem box36653_7_gram111_run8_eq : (box36653_7_gram111_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_7_gram111_run8 := by decide +kernel

private theorem box36653_7_gram111_run : box36653_7_gram110_left.bind (run row36653Orientation.signs 9 0x853053a8a385538085305083538053103180) = box36653_7_gram111_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a385538085305083538053103180 box36653_7_gram111_run0_eq (box36653_7_gram111_run8_eq)

def box36653_7_gram111 : Tree 11 := .close 9 0x853053a8a385538085305083538053103180
private theorem box36653_7_gram111_checked : box36653_7_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram110_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram111_run (by decide +kernel)

private def box36653_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram110_right.bind (run row36653Orientation.signs 8 0x43a54385a3545431536063503150312053a83285a3845083605243808530653053a8a3844083438053606520531082106083408343803180))).map Grid.toRows)
private def box36653_7_gram112_run0 : Option (Grid 11) := box36653_7_gram112_run0Rows.map Grid.ofRows
private theorem box36653_7_gram112_run0_eq : (box36653_7_gram110_right.bind (run row36653Orientation.signs 8 0x43a54385a3545431536063503150312053a83285a3845083605243808530653053a8a3844083438053606520531082106083408343803180)) = box36653_7_gram112_run0 := by decide +kernel

private def box36653_7_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram112_run0.bind (run row36653Orientation.signs 8 0x43a54385a3545431536063503150312053a83285a3845083605243808530653053a8a38440834380))).map Grid.toRows)
private def box36653_7_gram112_run8 : Option (Grid 11) := box36653_7_gram112_run8Rows.map Grid.ofRows
private theorem box36653_7_gram112_run8_eq : (box36653_7_gram112_run0.bind (run row36653Orientation.signs 8 0x43a54385a3545431536063503150312053a83285a3845083605243808530653053a8a38440834380)) = box36653_7_gram112_run8 := by decide +kernel

private def box36653_7_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram112_run8.bind (run row36653Orientation.signs 8 0x43a54385a3545431536063503150312053a83285a3845083))).map Grid.toRows)
private def box36653_7_gram112_run16 : Option (Grid 11) := box36653_7_gram112_run16Rows.map Grid.ofRows
private theorem box36653_7_gram112_run16_eq : (box36653_7_gram112_run8.bind (run row36653Orientation.signs 8 0x43a54385a3545431536063503150312053a83285a3845083)) = box36653_7_gram112_run16 := by decide +kernel

private def box36653_7_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram112_run16.bind (run row36653Orientation.signs 4 0x43a54385a3545431))).map Grid.toRows)
private def box36653_7_gram112_run24 : Option (Grid 11) := box36653_7_gram112_run24Rows.map Grid.ofRows
private theorem box36653_7_gram112_run24_eq : (box36653_7_gram112_run16.bind (run row36653Orientation.signs 4 0x43a54385a3545431)) = box36653_7_gram112_run24 := by decide +kernel

private theorem box36653_7_gram112_run : box36653_7_gram110_right.bind (run row36653Orientation.signs 28 0x43a54385a3545431536063503150312053a83285a3845083605243808530653053a8a3844083438053606520531082106083408343803180) = box36653_7_gram112_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x43a54385a3545431536063503150312053a83285a3845083605243808530653053a8a3844083438053606520531082106083408343803180 box36653_7_gram112_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x43a54385a3545431536063503150312053a83285a3845083605243808530653053a8a38440834380 box36653_7_gram112_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x43a54385a3545431536063503150312053a83285a3845083 box36653_7_gram112_run16_eq (box36653_7_gram112_run24_eq)))

def box36653_7_gram112 : Tree 11 := .close 28 0x43a54385a3545431536063503150312053a83285a3845083605243808530653053a8a3844083438053606520531082106083408343803180
private theorem box36653_7_gram112_checked : box36653_7_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram110_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram112_run (by decide +kernel)

def box36653_7_gram110 : Tree 11 := .split 0 0x0 0 8 (172313925735362) box36653_7_gram111 box36653_7_gram112
private theorem box36653_7_gram110_checked : box36653_7_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram108_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram110_run box36653_7_gram110_left_eq box36653_7_gram110_right_eq box36653_7_gram111_checked box36653_7_gram112_checked

def box36653_7_gram108 : Tree 11 := .split 1 0x53a8 0 5 (45600282120599) box36653_7_gram109 box36653_7_gram110
private theorem box36653_7_gram108_checked : box36653_7_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram107_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram108_run box36653_7_gram108_left_eq box36653_7_gram108_right_eq box36653_7_gram109_checked box36653_7_gram110_checked

private def box36653_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram107_right.bind (run row36653Orientation.signs 6 0x318050838152821053a8a285))).map Grid.toRows)
private def box36653_7_gram113_run0 : Option (Grid 11) := box36653_7_gram113_run0Rows.map Grid.ofRows
private theorem box36653_7_gram113_run0_eq : (box36653_7_gram107_right.bind (run row36653Orientation.signs 6 0x318050838152821053a8a285)) = box36653_7_gram113_run0 := by decide +kernel

private theorem box36653_7_gram113_run : box36653_7_gram107_right.bind (run row36653Orientation.signs 6 0x318050838152821053a8a285) = box36653_7_gram113_run0 :=
  box36653_7_gram113_run0_eq

private def box36653_7_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram113_run0 0 0 0 5 (58478270244163) false).map Grid.toRows)
private def box36653_7_gram113_left : Option (Grid 11) := box36653_7_gram113_leftRows.map Grid.ofRows
private theorem box36653_7_gram113_left_eq : splitChild? row36653Orientation.signs box36653_7_gram113_run0 0 0 0 5 (58478270244163) false = box36653_7_gram113_left := by decide +kernel

private def box36653_7_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram113_run0 0 0 0 5 (58478270244163) true).map Grid.toRows)
private def box36653_7_gram113_right : Option (Grid 11) := box36653_7_gram113_rightRows.map Grid.ofRows
private theorem box36653_7_gram113_right_eq : splitChild? row36653Orientation.signs box36653_7_gram113_run0 0 0 0 5 (58478270244163) true = box36653_7_gram113_right := by decide +kernel

private def box36653_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram113_left.bind (run row36653Orientation.signs 3 0x805353805310))).map Grid.toRows)
private def box36653_7_gram114_run0 : Option (Grid 11) := box36653_7_gram114_run0Rows.map Grid.ofRows
private theorem box36653_7_gram114_run0_eq : (box36653_7_gram113_left.bind (run row36653Orientation.signs 3 0x805353805310)) = box36653_7_gram114_run0 := by decide +kernel

private theorem box36653_7_gram114_run : box36653_7_gram113_left.bind (run row36653Orientation.signs 3 0x805353805310) = box36653_7_gram114_run0 :=
  box36653_7_gram114_run0_eq

def box36653_7_gram114 : Tree 11 := .close 3 0x805353805310
private theorem box36653_7_gram114_checked : box36653_7_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram113_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram114_run (by decide +kernel)

private def box36653_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram113_right.bind (run row36653Orientation.signs 6 0xa38553805310318081528250))).map Grid.toRows)
private def box36653_7_gram115_run0 : Option (Grid 11) := box36653_7_gram115_run0Rows.map Grid.ofRows
private theorem box36653_7_gram115_run0_eq : (box36653_7_gram113_right.bind (run row36653Orientation.signs 6 0xa38553805310318081528250)) = box36653_7_gram115_run0 := by decide +kernel

private theorem box36653_7_gram115_run : box36653_7_gram113_right.bind (run row36653Orientation.signs 6 0xa38553805310318081528250) = box36653_7_gram115_run0 :=
  box36653_7_gram115_run0_eq

private def box36653_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram115_run0 0 0 0 8 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram115_left : Option (Grid 11) := box36653_7_gram115_leftRows.map Grid.ofRows
private theorem box36653_7_gram115_left_eq : splitChild? row36653Orientation.signs box36653_7_gram115_run0 0 0 0 8 (172313925735362) false = box36653_7_gram115_left := by decide +kernel

private def box36653_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram115_run0 0 0 0 8 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram115_right : Option (Grid 11) := box36653_7_gram115_rightRows.map Grid.ofRows
private theorem box36653_7_gram115_right_eq : splitChild? row36653Orientation.signs box36653_7_gram115_run0 0 0 0 8 (172313925735362) true = box36653_7_gram115_right := by decide +kernel

private def box36653_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram115_left.bind (run row36653Orientation.signs 8 0x40a54083a043a0524051548043805410a0835083408340515480))).map Grid.toRows)
private def box36653_7_gram116_run0 : Option (Grid 11) := box36653_7_gram116_run0Rows.map Grid.ofRows
private theorem box36653_7_gram116_run0_eq : (box36653_7_gram115_left.bind (run row36653Orientation.signs 8 0x40a54083a043a0524051548043805410a0835083408340515480)) = box36653_7_gram116_run0 := by decide +kernel

private def box36653_7_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram116_run0.bind (run row36653Orientation.signs 5 0x40a54083a043a0524051))).map Grid.toRows)
private def box36653_7_gram116_run8 : Option (Grid 11) := box36653_7_gram116_run8Rows.map Grid.ofRows
private theorem box36653_7_gram116_run8_eq : (box36653_7_gram116_run0.bind (run row36653Orientation.signs 5 0x40a54083a043a0524051)) = box36653_7_gram116_run8 := by decide +kernel

private theorem box36653_7_gram116_run : box36653_7_gram115_left.bind (run row36653Orientation.signs 13 0x40a54083a043a0524051548043805410a0835083408340515480) = box36653_7_gram116_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x40a54083a043a0524051548043805410a0835083408340515480 box36653_7_gram116_run0_eq (box36653_7_gram116_run8_eq)

def box36653_7_gram116 : Tree 11 := .close 13 0x40a54083a043a0524051548043805410a0835083408340515480
private theorem box36653_7_gram116_checked : box36653_7_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram115_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram116_run (by decide +kernel)

private def box36653_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram115_right.bind (run row36653Orientation.signs 8 0x54304385408553a4a35454805410a38543854085541040854083438054104083405154805380438040834380))).map Grid.toRows)
private def box36653_7_gram117_run0 : Option (Grid 11) := box36653_7_gram117_run0Rows.map Grid.ofRows
private theorem box36653_7_gram117_run0_eq : (box36653_7_gram115_right.bind (run row36653Orientation.signs 8 0x54304385408553a4a35454805410a38543854085541040854083438054104083405154805380438040834380)) = box36653_7_gram117_run0 := by decide +kernel

private def box36653_7_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram117_run0.bind (run row36653Orientation.signs 8 0x54304385408553a4a35454805410a385438540855410408540834380))).map Grid.toRows)
private def box36653_7_gram117_run8 : Option (Grid 11) := box36653_7_gram117_run8Rows.map Grid.ofRows
private theorem box36653_7_gram117_run8_eq : (box36653_7_gram117_run0.bind (run row36653Orientation.signs 8 0x54304385408553a4a35454805410a385438540855410408540834380)) = box36653_7_gram117_run8 := by decide +kernel

private def box36653_7_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram117_run8.bind (run row36653Orientation.signs 6 0x54304385408553a4a3545480))).map Grid.toRows)
private def box36653_7_gram117_run16 : Option (Grid 11) := box36653_7_gram117_run16Rows.map Grid.ofRows
private theorem box36653_7_gram117_run16_eq : (box36653_7_gram117_run8.bind (run row36653Orientation.signs 6 0x54304385408553a4a3545480)) = box36653_7_gram117_run16 := by decide +kernel

private theorem box36653_7_gram117_run : box36653_7_gram115_right.bind (run row36653Orientation.signs 22 0x54304385408553a4a35454805410a38543854085541040854083438054104083405154805380438040834380) = box36653_7_gram117_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x54304385408553a4a35454805410a38543854085541040854083438054104083405154805380438040834380 box36653_7_gram117_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x54304385408553a4a35454805410a385438540855410408540834380 box36653_7_gram117_run8_eq (box36653_7_gram117_run16_eq))

def box36653_7_gram117 : Tree 11 := .close 22 0x54304385408553a4a35454805410a38543854085541040854083438054104083405154805380438040834380
private theorem box36653_7_gram117_checked : box36653_7_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram115_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram117_run (by decide +kernel)

def box36653_7_gram115 : Tree 11 := .split 6 0xa38553805310318081528250 0 8 (172313925735362) box36653_7_gram116 box36653_7_gram117
private theorem box36653_7_gram115_checked : box36653_7_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram113_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram115_run box36653_7_gram115_left_eq box36653_7_gram115_right_eq box36653_7_gram116_checked box36653_7_gram117_checked

def box36653_7_gram113 : Tree 11 := .split 6 0x318050838152821053a8a285 0 5 (58478270244163) box36653_7_gram114 box36653_7_gram115
private theorem box36653_7_gram113_checked : box36653_7_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram107_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram113_run box36653_7_gram113_left_eq box36653_7_gram113_right_eq box36653_7_gram114_checked box36653_7_gram115_checked

def box36653_7_gram107 : Tree 11 := .split 4 0x3260608340838130 5 8 (-45600282120600) box36653_7_gram108 box36653_7_gram113
private theorem box36653_7_gram107_checked : box36653_7_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram97_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram107_run box36653_7_gram107_left_eq box36653_7_gram107_right_eq box36653_7_gram108_checked box36653_7_gram113_checked

def box36653_7_gram97 : Tree 11 := .split 0 0x0 0 8 (146971197012409) box36653_7_gram98 box36653_7_gram107
private theorem box36653_7_gram97_checked : box36653_7_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram97_run box36653_7_gram97_left_eq box36653_7_gram97_right_eq box36653_7_gram98_checked box36653_7_gram107_checked

def box36653_7_gram45 : Tree 11 := .split 0 0x0 5 8 (-96285739566505) box36653_7_gram46 box36653_7_gram97
theorem box36653_7_gram45_checked : box36653_7_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram45_run box36653_7_gram45_left_eq box36653_7_gram45_right_eq box36653_7_gram46_checked box36653_7_gram97_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
