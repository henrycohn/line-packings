module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_6_gram43_run : box36653_6_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram1_right

private def box36653_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram1_right 0 0 5 8 (-95469058943212) false).map Grid.toRows)
private def box36653_6_gram43_left : Option (Grid 11) := box36653_6_gram43_leftRows.map Grid.ofRows
private theorem box36653_6_gram43_left_eq : splitChild? row36653Orientation.signs box36653_6_gram1_right 0 0 5 8 (-95469058943212) false = box36653_6_gram43_left := by decide +kernel

private def box36653_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram1_right 0 0 5 8 (-95469058943212) true).map Grid.toRows)
private def box36653_6_gram43_right : Option (Grid 11) := box36653_6_gram43_rightRows.map Grid.ofRows
private theorem box36653_6_gram43_right_eq : splitChild? row36653Orientation.signs box36653_6_gram1_right 0 0 5 8 (-95469058943212) true = box36653_6_gram43_right := by decide +kernel

private theorem box36653_6_gram44_run : box36653_6_gram43_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram43_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram43_left

private def box36653_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram43_left 0 0 0 8 (146347924167765) false).map Grid.toRows)
private def box36653_6_gram44_left : Option (Grid 11) := box36653_6_gram44_leftRows.map Grid.ofRows
private theorem box36653_6_gram44_left_eq : splitChild? row36653Orientation.signs box36653_6_gram43_left 0 0 0 8 (146347924167765) false = box36653_6_gram44_left := by decide +kernel

private def box36653_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram43_left 0 0 0 8 (146347924167765) true).map Grid.toRows)
private def box36653_6_gram44_right : Option (Grid 11) := box36653_6_gram44_rightRows.map Grid.ofRows
private theorem box36653_6_gram44_right_eq : splitChild? row36653Orientation.signs box36653_6_gram43_left 0 0 0 8 (146347924167765) true = box36653_6_gram44_right := by decide +kernel

private def box36653_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram44_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram45_run0 : Option (Grid 11) := box36653_6_gram45_run0Rows.map Grid.ofRows
private theorem box36653_6_gram45_run0_eq : (box36653_6_gram44_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram45_run0 := by decide +kernel

private theorem box36653_6_gram45_run : box36653_6_gram44_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_6_gram45_run0 :=
  box36653_6_gram45_run0_eq

private def box36653_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram45_run0 0 0 0 5 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram45_left : Option (Grid 11) := box36653_6_gram45_leftRows.map Grid.ofRows
private theorem box36653_6_gram45_left_eq : splitChild? row36653Orientation.signs box36653_6_gram45_run0 0 0 0 5 (44590193718657) false = box36653_6_gram45_left := by decide +kernel

private def box36653_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram45_run0 0 0 0 5 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram45_right : Option (Grid 11) := box36653_6_gram45_rightRows.map Grid.ofRows
private theorem box36653_6_gram45_right_eq : splitChild? row36653Orientation.signs box36653_6_gram45_run0 0 0 0 5 (44590193718657) true = box36653_6_gram45_right := by decide +kernel

private def box36653_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram45_left.bind (run row36653Orientation.signs 8 0x5310318081505021215082105021215050212150))).map Grid.toRows)
private def box36653_6_gram46_run0 : Option (Grid 11) := box36653_6_gram46_run0Rows.map Grid.ofRows
private theorem box36653_6_gram46_run0_eq : (box36653_6_gram45_left.bind (run row36653Orientation.signs 8 0x5310318081505021215082105021215050212150)) = box36653_6_gram46_run0 := by decide +kernel

private def box36653_6_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram46_run0.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_6_gram46_run8 : Option (Grid 11) := box36653_6_gram46_run8Rows.map Grid.ofRows
private theorem box36653_6_gram46_run8_eq : (box36653_6_gram46_run0.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_6_gram46_run8 := by decide +kernel

private theorem box36653_6_gram46_run : box36653_6_gram45_left.bind (run row36653Orientation.signs 10 0x5310318081505021215082105021215050212150) = box36653_6_gram46_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5310318081505021215082105021215050212150 box36653_6_gram46_run0_eq (box36653_6_gram46_run8_eq)

private def box36653_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram46_run8 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram46_left : Option (Grid 11) := box36653_6_gram46_leftRows.map Grid.ofRows
private theorem box36653_6_gram46_left_eq : splitChild? row36653Orientation.signs box36653_6_gram46_run8 0 0 5 8 (-146347924167766) false = box36653_6_gram46_left := by decide +kernel

private def box36653_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram46_run8 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram46_right : Option (Grid 11) := box36653_6_gram46_rightRows.map Grid.ofRows
private theorem box36653_6_gram46_right_eq : splitChild? row36653Orientation.signs box36653_6_gram46_run8 0 0 5 8 (-146347924167766) true = box36653_6_gram46_right := by decide +kernel

private def box36653_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram46_left.bind (run row36653Orientation.signs 8 0xa054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150))).map Grid.toRows)
private def box36653_6_gram47_run0 : Option (Grid 11) := box36653_6_gram47_run0Rows.map Grid.ofRows
private theorem box36653_6_gram47_run0_eq : (box36653_6_gram46_left.bind (run row36653Orientation.signs 8 0xa054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150)) = box36653_6_gram47_run0 := by decide +kernel

private def box36653_6_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram47_run0.bind (run row36653Orientation.signs 8 0xa054a083a052a3424380421040a5a285))).map Grid.toRows)
private def box36653_6_gram47_run8 : Option (Grid 11) := box36653_6_gram47_run8Rows.map Grid.ofRows
private theorem box36653_6_gram47_run8_eq : (box36653_6_gram47_run0.bind (run row36653Orientation.signs 8 0xa054a083a052a3424380421040a5a285)) = box36653_6_gram47_run8 := by decide +kernel

private theorem box36653_6_gram47_run : box36653_6_gram46_left.bind (run row36653Orientation.signs 16 0xa054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150) = box36653_6_gram47_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150 box36653_6_gram47_run0_eq (box36653_6_gram47_run8_eq)

def box36653_6_gram47 : Tree 11 := .close 16 0xa054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150
private theorem box36653_6_gram47_checked : box36653_6_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram47_run (by decide +kernel)

private def box36653_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram46_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_6_gram48_run0 : Option (Grid 11) := box36653_6_gram48_run0Rows.map Grid.ofRows
private theorem box36653_6_gram48_run0_eq : (box36653_6_gram46_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_6_gram48_run0 := by decide +kernel

private theorem box36653_6_gram48_run : box36653_6_gram46_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_6_gram48_run0 :=
  box36653_6_gram48_run0_eq

def box36653_6_gram48 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_6_gram48_checked : box36653_6_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram48_run (by decide +kernel)

def box36653_6_gram46 : Tree 11 := .split 10 0x5310318081505021215082105021215050212150 5 8 (-146347924167766) box36653_6_gram47 box36653_6_gram48
private theorem box36653_6_gram46_checked : box36653_6_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram46_run box36653_6_gram46_left_eq box36653_6_gram46_right_eq box36653_6_gram47_checked box36653_6_gram48_checked

private theorem box36653_6_gram49_run : box36653_6_gram45_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram45_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram45_right

private def box36653_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram45_right 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram49_left : Option (Grid 11) := box36653_6_gram49_leftRows.map Grid.ofRows
private theorem box36653_6_gram49_left_eq : splitChild? row36653Orientation.signs box36653_6_gram45_right 0 0 5 8 (-146347924167766) false = box36653_6_gram49_left := by decide +kernel

private def box36653_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram45_right 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram49_right : Option (Grid 11) := box36653_6_gram49_rightRows.map Grid.ofRows
private theorem box36653_6_gram49_right_eq : splitChild? row36653Orientation.signs box36653_6_gram45_right 0 0 5 8 (-146347924167766) true = box36653_6_gram49_right := by decide +kernel

private def box36653_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram49_left.bind (run row36653Orientation.signs 5 0xa154605265a854a882a5))).map Grid.toRows)
private def box36653_6_gram50_run0 : Option (Grid 11) := box36653_6_gram50_run0Rows.map Grid.ofRows
private theorem box36653_6_gram50_run0_eq : (box36653_6_gram49_left.bind (run row36653Orientation.signs 5 0xa154605265a854a882a5)) = box36653_6_gram50_run0 := by decide +kernel

private theorem box36653_6_gram50_run : box36653_6_gram49_left.bind (run row36653Orientation.signs 5 0xa154605265a854a882a5) = box36653_6_gram50_run0 :=
  box36653_6_gram50_run0_eq

private def box36653_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram50_run0 0 0 0 5 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram50_left : Option (Grid 11) := box36653_6_gram50_leftRows.map Grid.ofRows
private theorem box36653_6_gram50_left_eq : splitChild? row36653Orientation.signs box36653_6_gram50_run0 0 0 0 5 (70029626330934) false = box36653_6_gram50_left := by decide +kernel

private def box36653_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram50_run0 0 0 0 5 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram50_right : Option (Grid 11) := box36653_6_gram50_rightRows.map Grid.ofRows
private theorem box36653_6_gram50_right_eq : splitChild? row36653Orientation.signs box36653_6_gram50_run0 0 0 0 5 (70029626330934) true = box36653_6_gram50_right := by decide +kernel

private def box36653_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram50_left.bind (run row36653Orientation.signs 8 0xa052a285536053104051318081502150))).map Grid.toRows)
private def box36653_6_gram51_run0 : Option (Grid 11) := box36653_6_gram51_run0Rows.map Grid.ofRows
private theorem box36653_6_gram51_run0_eq : (box36653_6_gram50_left.bind (run row36653Orientation.signs 8 0xa052a285536053104051318081502150)) = box36653_6_gram51_run0 := by decide +kernel

private theorem box36653_6_gram51_run : box36653_6_gram50_left.bind (run row36653Orientation.signs 8 0xa052a285536053104051318081502150) = box36653_6_gram51_run0 :=
  box36653_6_gram51_run0_eq

private def box36653_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram51_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram51_left : Option (Grid 11) := box36653_6_gram51_leftRows.map Grid.ofRows
private theorem box36653_6_gram51_left_eq : splitChild? row36653Orientation.signs box36653_6_gram51_run0 0 0 0 8 (120908491555488) false = box36653_6_gram51_left := by decide +kernel

private def box36653_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram51_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram51_right : Option (Grid 11) := box36653_6_gram51_rightRows.map Grid.ofRows
private theorem box36653_6_gram51_right_eq : splitChild? row36653Orientation.signs box36653_6_gram51_run0 0 0 0 8 (120908491555488) true = box36653_6_gram51_right := by decide +kernel

private def box36653_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram51_left.bind (run row36653Orientation.signs 8 0xa054a083a052a342438054104210321040a5a285a0838210))).map Grid.toRows)
private def box36653_6_gram52_run0 : Option (Grid 11) := box36653_6_gram52_run0Rows.map Grid.ofRows
private theorem box36653_6_gram52_run0_eq : (box36653_6_gram51_left.bind (run row36653Orientation.signs 8 0xa054a083a052a342438054104210321040a5a285a0838210)) = box36653_6_gram52_run0 := by decide +kernel

private def box36653_6_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram52_run0.bind (run row36653Orientation.signs 4 0xa054a083a052a342))).map Grid.toRows)
private def box36653_6_gram52_run8 : Option (Grid 11) := box36653_6_gram52_run8Rows.map Grid.ofRows
private theorem box36653_6_gram52_run8_eq : (box36653_6_gram52_run0.bind (run row36653Orientation.signs 4 0xa054a083a052a342)) = box36653_6_gram52_run8 := by decide +kernel

private theorem box36653_6_gram52_run : box36653_6_gram51_left.bind (run row36653Orientation.signs 12 0xa054a083a052a342438054104210321040a5a285a0838210) = box36653_6_gram52_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa054a083a052a342438054104210321040a5a285a0838210 box36653_6_gram52_run0_eq (box36653_6_gram52_run8_eq)

def box36653_6_gram52 : Tree 11 := .close 12 0xa054a083a052a342438054104210321040a5a285a0838210
private theorem box36653_6_gram52_checked : box36653_6_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram52_run (by decide +kernel)

private def box36653_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram51_right.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210))).map Grid.toRows)
private def box36653_6_gram53_run0 : Option (Grid 11) := box36653_6_gram53_run0Rows.map Grid.ofRows
private theorem box36653_6_gram53_run0_eq : (box36653_6_gram51_right.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210)) = box36653_6_gram53_run0 := by decide +kernel

private theorem box36653_6_gram53_run : box36653_6_gram51_right.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210) = box36653_6_gram53_run0 :=
  box36653_6_gram53_run0_eq

private def box36653_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram53_run0 0 0 5 8 (-171787356780043) false).map Grid.toRows)
private def box36653_6_gram53_left : Option (Grid 11) := box36653_6_gram53_leftRows.map Grid.ofRows
private theorem box36653_6_gram53_left_eq : splitChild? row36653Orientation.signs box36653_6_gram53_run0 0 0 5 8 (-171787356780043) false = box36653_6_gram53_left := by decide +kernel

private def box36653_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram53_run0 0 0 5 8 (-171787356780043) true).map Grid.toRows)
private def box36653_6_gram53_right : Option (Grid 11) := box36653_6_gram53_rightRows.map Grid.ofRows
private theorem box36653_6_gram53_right_eq : splitChild? row36653Orientation.signs box36653_6_gram53_run0 0 0 5 8 (-171787356780043) true = box36653_6_gram53_right := by decide +kernel

private def box36653_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram53_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a5a28540818150))).map Grid.toRows)
private def box36653_6_gram54_run0 : Option (Grid 11) := box36653_6_gram54_run0Rows.map Grid.ofRows
private theorem box36653_6_gram54_run0_eq : (box36653_6_gram53_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a5a28540818150)) = box36653_6_gram54_run0 := by decide +kernel

private def box36653_6_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram54_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram54_run8 : Option (Grid 11) := box36653_6_gram54_run8Rows.map Grid.ofRows
private theorem box36653_6_gram54_run8_eq : (box36653_6_gram54_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram54_run8 := by decide +kernel

private theorem box36653_6_gram54_run : box36653_6_gram53_left.bind (run row36653Orientation.signs 9 0xa083a34243804210321040a5a28540818150) = box36653_6_gram54_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a34243804210321040a5a28540818150 box36653_6_gram54_run0_eq (box36653_6_gram54_run8_eq)

def box36653_6_gram54 : Tree 11 := .close 9 0xa083a34243804210321040a5a28540818150
private theorem box36653_6_gram54_checked : box36653_6_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram53_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram54_run (by decide +kernel)

private def box36653_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram53_right.bind (run row36653Orientation.signs 7 0x835053a850a8a386a685a0855380))).map Grid.toRows)
private def box36653_6_gram55_run0 : Option (Grid 11) := box36653_6_gram55_run0Rows.map Grid.ofRows
private theorem box36653_6_gram55_run0_eq : (box36653_6_gram53_right.bind (run row36653Orientation.signs 7 0x835053a850a8a386a685a0855380)) = box36653_6_gram55_run0 := by decide +kernel

private theorem box36653_6_gram55_run : box36653_6_gram53_right.bind (run row36653Orientation.signs 7 0x835053a850a8a386a685a0855380) = box36653_6_gram55_run0 :=
  box36653_6_gram55_run0_eq

def box36653_6_gram55 : Tree 11 := .close 7 0x835053a850a8a386a685a0855380
private theorem box36653_6_gram55_checked : box36653_6_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram55_run (by decide +kernel)

def box36653_6_gram53 : Tree 11 := .split 5 0xa054a052a285a0838210 5 8 (-171787356780043) box36653_6_gram54 box36653_6_gram55
private theorem box36653_6_gram53_checked : box36653_6_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram51_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram53_run box36653_6_gram53_left_eq box36653_6_gram53_right_eq box36653_6_gram54_checked box36653_6_gram55_checked

def box36653_6_gram51 : Tree 11 := .split 8 0xa052a285536053104051318081502150 0 8 (120908491555488) box36653_6_gram52 box36653_6_gram53
private theorem box36653_6_gram51_checked : box36653_6_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram51_run box36653_6_gram51_left_eq box36653_6_gram51_right_eq box36653_6_gram52_checked box36653_6_gram53_checked

private def box36653_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram50_right.bind (run row36653Orientation.signs 3 0x326081502150))).map Grid.toRows)
private def box36653_6_gram56_run0 : Option (Grid 11) := box36653_6_gram56_run0Rows.map Grid.ofRows
private theorem box36653_6_gram56_run0_eq : (box36653_6_gram50_right.bind (run row36653Orientation.signs 3 0x326081502150)) = box36653_6_gram56_run0 := by decide +kernel

private theorem box36653_6_gram56_run : box36653_6_gram50_right.bind (run row36653Orientation.signs 3 0x326081502150) = box36653_6_gram56_run0 :=
  box36653_6_gram56_run0_eq

private def box36653_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram56_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram56_left : Option (Grid 11) := box36653_6_gram56_leftRows.map Grid.ofRows
private theorem box36653_6_gram56_left_eq : splitChild? row36653Orientation.signs box36653_6_gram56_run0 0 0 0 8 (120908491555488) false = box36653_6_gram56_left := by decide +kernel

private def box36653_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram56_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram56_right : Option (Grid 11) := box36653_6_gram56_rightRows.map Grid.ofRows
private theorem box36653_6_gram56_right_eq : splitChild? row36653Orientation.signs box36653_6_gram56_run0 0 0 0 8 (120908491555488) true = box36653_6_gram56_right := by decide +kernel

private def box36653_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram56_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210))).map Grid.toRows)
private def box36653_6_gram57_run0 : Option (Grid 11) := box36653_6_gram57_run0Rows.map Grid.ofRows
private theorem box36653_6_gram57_run0_eq : (box36653_6_gram56_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210)) = box36653_6_gram57_run0 := by decide +kernel

private theorem box36653_6_gram57_run : box36653_6_gram56_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210) = box36653_6_gram57_run0 :=
  box36653_6_gram57_run0_eq

private def box36653_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram57_run0 0 0 5 8 (-171787356780043) false).map Grid.toRows)
private def box36653_6_gram57_left : Option (Grid 11) := box36653_6_gram57_leftRows.map Grid.ofRows
private theorem box36653_6_gram57_left_eq : splitChild? row36653Orientation.signs box36653_6_gram57_run0 0 0 5 8 (-171787356780043) false = box36653_6_gram57_left := by decide +kernel

private def box36653_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram57_run0 0 0 5 8 (-171787356780043) true).map Grid.toRows)
private def box36653_6_gram57_right : Option (Grid 11) := box36653_6_gram57_rightRows.map Grid.ofRows
private theorem box36653_6_gram57_right_eq : splitChild? row36653Orientation.signs box36653_6_gram57_run0 0 0 5 8 (-171787356780043) true = box36653_6_gram57_right := by decide +kernel

private def box36653_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram57_left.bind (run row36653Orientation.signs 8 0xa650a630a685a054a0836052a321a12065a854a8a28531808150))).map Grid.toRows)
private def box36653_6_gram58_run0 : Option (Grid 11) := box36653_6_gram58_run0Rows.map Grid.ofRows
private theorem box36653_6_gram58_run0_eq : (box36653_6_gram57_left.bind (run row36653Orientation.signs 8 0xa650a630a685a054a0836052a321a12065a854a8a28531808150)) = box36653_6_gram58_run0 := by decide +kernel

private def box36653_6_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram58_run0.bind (run row36653Orientation.signs 5 0xa650a630a685a054a083))).map Grid.toRows)
private def box36653_6_gram58_run8 : Option (Grid 11) := box36653_6_gram58_run8Rows.map Grid.ofRows
private theorem box36653_6_gram58_run8_eq : (box36653_6_gram58_run0.bind (run row36653Orientation.signs 5 0xa650a630a685a054a083)) = box36653_6_gram58_run8 := by decide +kernel

private theorem box36653_6_gram58_run : box36653_6_gram57_left.bind (run row36653Orientation.signs 13 0xa650a630a685a054a0836052a321a12065a854a8a28531808150) = box36653_6_gram58_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa650a630a685a054a0836052a321a12065a854a8a28531808150 box36653_6_gram58_run0_eq (box36653_6_gram58_run8_eq)

def box36653_6_gram58 : Tree 11 := .close 13 0xa650a630a685a054a0836052a321a12065a854a8a28531808150
private theorem box36653_6_gram58_checked : box36653_6_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram57_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram58_run (by decide +kernel)

private def box36653_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram57_right.bind (run row36653Orientation.signs 3 0xa85050a8a085))).map Grid.toRows)
private def box36653_6_gram59_run0 : Option (Grid 11) := box36653_6_gram59_run0Rows.map Grid.ofRows
private theorem box36653_6_gram59_run0_eq : (box36653_6_gram57_right.bind (run row36653Orientation.signs 3 0xa85050a8a085)) = box36653_6_gram59_run0 := by decide +kernel

private theorem box36653_6_gram59_run : box36653_6_gram57_right.bind (run row36653Orientation.signs 3 0xa85050a8a085) = box36653_6_gram59_run0 :=
  box36653_6_gram59_run0_eq

def box36653_6_gram59 : Tree 11 := .close 3 0xa85050a8a085
private theorem box36653_6_gram59_checked : box36653_6_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram57_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram59_run (by decide +kernel)

def box36653_6_gram57 : Tree 11 := .split 4 0xa052a285a0838210 5 8 (-171787356780043) box36653_6_gram58 box36653_6_gram59
private theorem box36653_6_gram57_checked : box36653_6_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram56_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram57_run box36653_6_gram57_left_eq box36653_6_gram57_right_eq box36653_6_gram58_checked box36653_6_gram59_checked

private def box36653_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram56_right.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_6_gram60_run0 : Option (Grid 11) := box36653_6_gram60_run0Rows.map Grid.ofRows
private theorem box36653_6_gram60_run0_eq : (box36653_6_gram56_right.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_6_gram60_run0 := by decide +kernel

private theorem box36653_6_gram60_run : box36653_6_gram56_right.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_6_gram60_run0 :=
  box36653_6_gram60_run0_eq

private def box36653_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram60_run0 0 0 5 8 (-171787356780043) false).map Grid.toRows)
private def box36653_6_gram60_left : Option (Grid 11) := box36653_6_gram60_leftRows.map Grid.ofRows
private theorem box36653_6_gram60_left_eq : splitChild? row36653Orientation.signs box36653_6_gram60_run0 0 0 5 8 (-171787356780043) false = box36653_6_gram60_left := by decide +kernel

private def box36653_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram60_run0 0 0 5 8 (-171787356780043) true).map Grid.toRows)
private def box36653_6_gram60_right : Option (Grid 11) := box36653_6_gram60_rightRows.map Grid.ofRows
private theorem box36653_6_gram60_right_eq : splitChild? row36653Orientation.signs box36653_6_gram60_run0 0 0 5 8 (-171787356780043) true = box36653_6_gram60_right := by decide +kernel

private def box36653_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram60_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580))).map Grid.toRows)
private def box36653_6_gram61_run0 : Option (Grid 11) := box36653_6_gram61_run0Rows.map Grid.ofRows
private theorem box36653_6_gram61_run0_eq : (box36653_6_gram60_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580)) = box36653_6_gram61_run0 := by decide +kernel

private theorem box36653_6_gram61_run : box36653_6_gram60_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580) = box36653_6_gram61_run0 :=
  box36653_6_gram61_run0_eq

def box36653_6_gram61 : Tree 11 := .close 8 0xa054a083a36054a8a386a68560526580
private theorem box36653_6_gram61_checked : box36653_6_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram61_run (by decide +kernel)

private def box36653_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram60_right.bind (run row36653Orientation.signs 8 0xa054a083a360541040a5a083a342428660524380421064a8a685a2854085))).map Grid.toRows)
private def box36653_6_gram62_run0 : Option (Grid 11) := box36653_6_gram62_run0Rows.map Grid.ofRows
private theorem box36653_6_gram62_run0_eq : (box36653_6_gram60_right.bind (run row36653Orientation.signs 8 0xa054a083a360541040a5a083a342428660524380421064a8a685a2854085)) = box36653_6_gram62_run0 := by decide +kernel

private def box36653_6_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram62_run0.bind (run row36653Orientation.signs 7 0xa054a083a360541040a5a083a342))).map Grid.toRows)
private def box36653_6_gram62_run8 : Option (Grid 11) := box36653_6_gram62_run8Rows.map Grid.ofRows
private theorem box36653_6_gram62_run8_eq : (box36653_6_gram62_run0.bind (run row36653Orientation.signs 7 0xa054a083a360541040a5a083a342)) = box36653_6_gram62_run8 := by decide +kernel

private theorem box36653_6_gram62_run : box36653_6_gram60_right.bind (run row36653Orientation.signs 15 0xa054a083a360541040a5a083a342428660524380421064a8a685a2854085) = box36653_6_gram62_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa054a083a360541040a5a083a342428660524380421064a8a685a2854085 box36653_6_gram62_run0_eq (box36653_6_gram62_run8_eq)

def box36653_6_gram62 : Tree 11 := .close 15 0xa054a083a360541040a5a083a342428660524380421064a8a685a2854085
private theorem box36653_6_gram62_checked : box36653_6_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram62_run (by decide +kernel)

def box36653_6_gram60 : Tree 11 := .split 3 0xa052a2858210 5 8 (-171787356780043) box36653_6_gram61 box36653_6_gram62
private theorem box36653_6_gram60_checked : box36653_6_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram56_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram60_run box36653_6_gram60_left_eq box36653_6_gram60_right_eq box36653_6_gram61_checked box36653_6_gram62_checked

def box36653_6_gram56 : Tree 11 := .split 3 0x326081502150 0 8 (120908491555488) box36653_6_gram57 box36653_6_gram60
private theorem box36653_6_gram56_checked : box36653_6_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram50_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram56_run box36653_6_gram56_left_eq box36653_6_gram56_right_eq box36653_6_gram57_checked box36653_6_gram60_checked

def box36653_6_gram50 : Tree 11 := .split 5 0xa154605265a854a882a5 0 5 (70029626330934) box36653_6_gram51 box36653_6_gram56
private theorem box36653_6_gram50_checked : box36653_6_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram49_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram50_run box36653_6_gram50_left_eq box36653_6_gram50_right_eq box36653_6_gram51_checked box36653_6_gram56_checked

private def box36653_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram49_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_6_gram63_run0 : Option (Grid 11) := box36653_6_gram63_run0Rows.map Grid.ofRows
private theorem box36653_6_gram63_run0_eq : (box36653_6_gram49_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_6_gram63_run0 := by decide +kernel

private theorem box36653_6_gram63_run : box36653_6_gram49_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_6_gram63_run0 :=
  box36653_6_gram63_run0_eq

private def box36653_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram63_run0 0 0 0 5 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram63_left : Option (Grid 11) := box36653_6_gram63_leftRows.map Grid.ofRows
private theorem box36653_6_gram63_left_eq : splitChild? row36653Orientation.signs box36653_6_gram63_run0 0 0 0 5 (70029626330934) false = box36653_6_gram63_left := by decide +kernel

private def box36653_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram63_run0 0 0 0 5 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram63_right : Option (Grid 11) := box36653_6_gram63_rightRows.map Grid.ofRows
private theorem box36653_6_gram63_right_eq : splitChild? row36653Orientation.signs box36653_6_gram63_run0 0 0 0 5 (70029626330934) true = box36653_6_gram63_right := by decide +kernel

private theorem box36653_6_gram64_run : box36653_6_gram63_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram63_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram63_left

private def box36653_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram63_left 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram64_left : Option (Grid 11) := box36653_6_gram64_leftRows.map Grid.ofRows
private theorem box36653_6_gram64_left_eq : splitChild? row36653Orientation.signs box36653_6_gram63_left 0 0 0 8 (120908491555488) false = box36653_6_gram64_left := by decide +kernel

private def box36653_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram63_left 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram64_right : Option (Grid 11) := box36653_6_gram64_rightRows.map Grid.ofRows
private theorem box36653_6_gram64_right_eq : splitChild? row36653Orientation.signs box36653_6_gram63_left 0 0 0 8 (120908491555488) true = box36653_6_gram64_right := by decide +kernel

private def box36653_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram64_left.bind (run row36653Orientation.signs 5 0x80535380531031808150))).map Grid.toRows)
private def box36653_6_gram65_run0 : Option (Grid 11) := box36653_6_gram65_run0Rows.map Grid.ofRows
private theorem box36653_6_gram65_run0_eq : (box36653_6_gram64_left.bind (run row36653Orientation.signs 5 0x80535380531031808150)) = box36653_6_gram65_run0 := by decide +kernel

private theorem box36653_6_gram65_run : box36653_6_gram64_left.bind (run row36653Orientation.signs 5 0x80535380531031808150) = box36653_6_gram65_run0 :=
  box36653_6_gram65_run0_eq

def box36653_6_gram65 : Tree 11 := .close 5 0x80535380531031808150
private theorem box36653_6_gram65_checked : box36653_6_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram65_run (by decide +kernel)

private def box36653_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram64_right.bind (run row36653Orientation.signs 5 0x50835380531031808150))).map Grid.toRows)
private def box36653_6_gram66_run0 : Option (Grid 11) := box36653_6_gram66_run0Rows.map Grid.ofRows
private theorem box36653_6_gram66_run0_eq : (box36653_6_gram64_right.bind (run row36653Orientation.signs 5 0x50835380531031808150)) = box36653_6_gram66_run0 := by decide +kernel

private theorem box36653_6_gram66_run : box36653_6_gram64_right.bind (run row36653Orientation.signs 5 0x50835380531031808150) = box36653_6_gram66_run0 :=
  box36653_6_gram66_run0_eq

def box36653_6_gram66 : Tree 11 := .close 5 0x50835380531031808150
private theorem box36653_6_gram66_checked : box36653_6_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram66_run (by decide +kernel)

def box36653_6_gram64 : Tree 11 := .split 0 0x0 0 8 (120908491555488) box36653_6_gram65 box36653_6_gram66
private theorem box36653_6_gram64_checked : box36653_6_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram63_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram64_run box36653_6_gram64_left_eq box36653_6_gram64_right_eq box36653_6_gram65_checked box36653_6_gram66_checked

private def box36653_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram63_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram67_run0 : Option (Grid 11) := box36653_6_gram67_run0Rows.map Grid.ofRows
private theorem box36653_6_gram67_run0_eq : (box36653_6_gram63_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram67_run0 := by decide +kernel

private theorem box36653_6_gram67_run : box36653_6_gram63_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram67_run0 :=
  box36653_6_gram67_run0_eq

private def box36653_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram67_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram67_left : Option (Grid 11) := box36653_6_gram67_leftRows.map Grid.ofRows
private theorem box36653_6_gram67_left_eq : splitChild? row36653Orientation.signs box36653_6_gram67_run0 0 0 0 8 (120908491555488) false = box36653_6_gram67_left := by decide +kernel

private def box36653_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram67_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram67_right : Option (Grid 11) := box36653_6_gram67_rightRows.map Grid.ofRows
private theorem box36653_6_gram67_right_eq : splitChild? row36653Orientation.signs box36653_6_gram67_run0 0 0 0 8 (120908491555488) true = box36653_6_gram67_right := by decide +kernel

private def box36653_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram67_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083))).map Grid.toRows)
private def box36653_6_gram68_run0 : Option (Grid 11) := box36653_6_gram68_run0Rows.map Grid.ofRows
private theorem box36653_6_gram68_run0_eq : (box36653_6_gram67_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083)) = box36653_6_gram68_run0 := by decide +kernel

private theorem box36653_6_gram68_run : box36653_6_gram67_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083) = box36653_6_gram68_run0 :=
  box36653_6_gram68_run0_eq

private def box36653_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram68_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram68_left : Option (Grid 11) := box36653_6_gram68_leftRows.map Grid.ofRows
private theorem box36653_6_gram68_left_eq : splitChild? row36653Orientation.signs box36653_6_gram68_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram68_left := by decide +kernel

private def box36653_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram68_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram68_right : Option (Grid 11) := box36653_6_gram68_rightRows.map Grid.ofRows
private theorem box36653_6_gram68_right_eq : splitChild? row36653Orientation.signs box36653_6_gram68_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram68_right := by decide +kernel

private def box36653_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram68_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_6_gram69_run0 : Option (Grid 11) := box36653_6_gram69_run0Rows.map Grid.ofRows
private theorem box36653_6_gram69_run0_eq : (box36653_6_gram68_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_6_gram69_run0 := by decide +kernel

private theorem box36653_6_gram69_run : box36653_6_gram68_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_6_gram69_run0 :=
  box36653_6_gram69_run0_eq

def box36653_6_gram69 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_6_gram69_checked : box36653_6_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram68_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram69_run (by decide +kernel)

private def box36653_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram68_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_6_gram70_run0 : Option (Grid 11) := box36653_6_gram70_run0Rows.map Grid.ofRows
private theorem box36653_6_gram70_run0_eq : (box36653_6_gram68_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_6_gram70_run0 := by decide +kernel

private theorem box36653_6_gram70_run : box36653_6_gram68_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_6_gram70_run0 :=
  box36653_6_gram70_run0_eq

def box36653_6_gram70 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_6_gram70_checked : box36653_6_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram70_run (by decide +kernel)

def box36653_6_gram68 : Tree 11 := .split 4 0xa052a2858210a083 5 8 (-120908491555489) box36653_6_gram69 box36653_6_gram70
private theorem box36653_6_gram68_checked : box36653_6_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram68_run box36653_6_gram68_left_eq box36653_6_gram68_right_eq box36653_6_gram69_checked box36653_6_gram70_checked

private def box36653_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram67_right.bind (run row36653Orientation.signs 8 0xa05253108210a285a083318082508150))).map Grid.toRows)
private def box36653_6_gram71_run0 : Option (Grid 11) := box36653_6_gram71_run0Rows.map Grid.ofRows
private theorem box36653_6_gram71_run0_eq : (box36653_6_gram67_right.bind (run row36653Orientation.signs 8 0xa05253108210a285a083318082508150)) = box36653_6_gram71_run0 := by decide +kernel

private theorem box36653_6_gram71_run : box36653_6_gram67_right.bind (run row36653Orientation.signs 8 0xa05253108210a285a083318082508150) = box36653_6_gram71_run0 :=
  box36653_6_gram71_run0_eq

private def box36653_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram71_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram71_left : Option (Grid 11) := box36653_6_gram71_leftRows.map Grid.ofRows
private theorem box36653_6_gram71_left_eq : splitChild? row36653Orientation.signs box36653_6_gram71_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram71_left := by decide +kernel

private def box36653_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram71_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram71_right : Option (Grid 11) := box36653_6_gram71_rightRows.map Grid.ofRows
private theorem box36653_6_gram71_right_eq : splitChild? row36653Orientation.signs box36653_6_gram71_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram71_right := by decide +kernel

private def box36653_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram71_left.bind (run row36653Orientation.signs 8 0xa083a350a0855083538053606582a0525310821060a8a685a285658231808150))).map Grid.toRows)
private def box36653_6_gram72_run0 : Option (Grid 11) := box36653_6_gram72_run0Rows.map Grid.ofRows
private theorem box36653_6_gram72_run0_eq : (box36653_6_gram71_left.bind (run row36653Orientation.signs 8 0xa083a350a0855083538053606582a0525310821060a8a685a285658231808150)) = box36653_6_gram72_run0 := by decide +kernel

private def box36653_6_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram72_run0.bind (run row36653Orientation.signs 8 0xa083a350a0855083538053606582a052))).map Grid.toRows)
private def box36653_6_gram72_run8 : Option (Grid 11) := box36653_6_gram72_run8Rows.map Grid.ofRows
private theorem box36653_6_gram72_run8_eq : (box36653_6_gram72_run0.bind (run row36653Orientation.signs 8 0xa083a350a0855083538053606582a052)) = box36653_6_gram72_run8 := by decide +kernel

private theorem box36653_6_gram72_run : box36653_6_gram71_left.bind (run row36653Orientation.signs 16 0xa083a350a0855083538053606582a0525310821060a8a685a285658231808150) = box36653_6_gram72_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa083a350a0855083538053606582a0525310821060a8a685a285658231808150 box36653_6_gram72_run0_eq (box36653_6_gram72_run8_eq)

def box36653_6_gram72 : Tree 11 := .close 16 0xa083a350a0855083538053606582a0525310821060a8a685a285658231808150
private theorem box36653_6_gram72_checked : box36653_6_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram71_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram72_run (by decide +kernel)

private def box36653_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram71_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_6_gram73_run0 : Option (Grid 11) := box36653_6_gram73_run0Rows.map Grid.ofRows
private theorem box36653_6_gram73_run0_eq : (box36653_6_gram71_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_6_gram73_run0 := by decide +kernel

private theorem box36653_6_gram73_run : box36653_6_gram71_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_6_gram73_run0 :=
  box36653_6_gram73_run0_eq

def box36653_6_gram73 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_6_gram73_checked : box36653_6_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram71_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram73_run (by decide +kernel)

def box36653_6_gram71 : Tree 11 := .split 8 0xa05253108210a285a083318082508150 5 8 (-120908491555489) box36653_6_gram72 box36653_6_gram73
private theorem box36653_6_gram71_checked : box36653_6_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram67_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram71_run box36653_6_gram71_left_eq box36653_6_gram71_right_eq box36653_6_gram72_checked box36653_6_gram73_checked

def box36653_6_gram67 : Tree 11 := .split 1 0x2150 0 8 (120908491555488) box36653_6_gram68 box36653_6_gram71
private theorem box36653_6_gram67_checked : box36653_6_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram63_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram67_run box36653_6_gram67_left_eq box36653_6_gram67_right_eq box36653_6_gram68_checked box36653_6_gram71_checked

def box36653_6_gram63 : Tree 11 := .split 1 0x53a8 0 5 (70029626330934) box36653_6_gram64 box36653_6_gram67
private theorem box36653_6_gram63_checked : box36653_6_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram49_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram63_run box36653_6_gram63_left_eq box36653_6_gram63_right_eq box36653_6_gram64_checked box36653_6_gram67_checked

def box36653_6_gram49 : Tree 11 := .split 0 0x0 5 8 (-146347924167766) box36653_6_gram50 box36653_6_gram63
private theorem box36653_6_gram49_checked : box36653_6_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram49_run box36653_6_gram49_left_eq box36653_6_gram49_right_eq box36653_6_gram50_checked box36653_6_gram63_checked

def box36653_6_gram45 : Tree 11 := .split 1 0xa083 0 5 (44590193718657) box36653_6_gram46 box36653_6_gram49
private theorem box36653_6_gram45_checked : box36653_6_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram45_run box36653_6_gram45_left_eq box36653_6_gram45_right_eq box36653_6_gram46_checked box36653_6_gram49_checked

private def box36653_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram44_right.bind (run row36653Orientation.signs 6 0x438082104210608340838130))).map Grid.toRows)
private def box36653_6_gram74_run0 : Option (Grid 11) := box36653_6_gram74_run0Rows.map Grid.ofRows
private theorem box36653_6_gram74_run0_eq : (box36653_6_gram44_right.bind (run row36653Orientation.signs 6 0x438082104210608340838130)) = box36653_6_gram74_run0 := by decide +kernel

private theorem box36653_6_gram74_run : box36653_6_gram44_right.bind (run row36653Orientation.signs 6 0x438082104210608340838130) = box36653_6_gram74_run0 :=
  box36653_6_gram74_run0_eq

private def box36653_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram74_run0 0 0 0 5 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram74_left : Option (Grid 11) := box36653_6_gram74_leftRows.map Grid.ofRows
private theorem box36653_6_gram74_left_eq : splitChild? row36653Orientation.signs box36653_6_gram74_run0 0 0 0 5 (44590193718657) false = box36653_6_gram74_left := by decide +kernel

private def box36653_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram74_run0 0 0 0 5 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram74_right : Option (Grid 11) := box36653_6_gram74_rightRows.map Grid.ofRows
private theorem box36653_6_gram74_right_eq : splitChild? row36653Orientation.signs box36653_6_gram74_run0 0 0 0 5 (44590193718657) true = box36653_6_gram74_right := by decide +kernel

private def box36653_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram74_left.bind (run row36653Orientation.signs 8 0x21504251502153602150531082103210316061525021318021506520))).map Grid.toRows)
private def box36653_6_gram75_run0 : Option (Grid 11) := box36653_6_gram75_run0Rows.map Grid.ofRows
private theorem box36653_6_gram75_run0_eq : (box36653_6_gram74_left.bind (run row36653Orientation.signs 8 0x21504251502153602150531082103210316061525021318021506520)) = box36653_6_gram75_run0 := by decide +kernel

private def box36653_6_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram75_run0.bind (run row36653Orientation.signs 6 0x215042515021536021505310))).map Grid.toRows)
private def box36653_6_gram75_run8 : Option (Grid 11) := box36653_6_gram75_run8Rows.map Grid.ofRows
private theorem box36653_6_gram75_run8_eq : (box36653_6_gram75_run0.bind (run row36653Orientation.signs 6 0x215042515021536021505310)) = box36653_6_gram75_run8 := by decide +kernel

private theorem box36653_6_gram75_run : box36653_6_gram74_left.bind (run row36653Orientation.signs 14 0x21504251502153602150531082103210316061525021318021506520) = box36653_6_gram75_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x21504251502153602150531082103210316061525021318021506520 box36653_6_gram75_run0_eq (box36653_6_gram75_run8_eq)

private def box36653_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram75_run8 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram75_left : Option (Grid 11) := box36653_6_gram75_leftRows.map Grid.ofRows
private theorem box36653_6_gram75_left_eq : splitChild? row36653Orientation.signs box36653_6_gram75_run8 0 0 5 8 (-146347924167766) false = box36653_6_gram75_left := by decide +kernel

private def box36653_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram75_run8 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram75_right : Option (Grid 11) := box36653_6_gram75_rightRows.map Grid.ofRows
private theorem box36653_6_gram75_right_eq : splitChild? row36653Orientation.signs box36653_6_gram75_run8 0 0 5 8 (-146347924167766) true = box36653_6_gram75_right := by decide +kernel

private def box36653_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram75_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321054a882a531808150))).map Grid.toRows)
private def box36653_6_gram76_run0 : Option (Grid 11) := box36653_6_gram76_run0Rows.map Grid.ofRows
private theorem box36653_6_gram76_run0_eq : (box36653_6_gram75_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321054a882a531808150)) = box36653_6_gram76_run0 := by decide +kernel

private def box36653_6_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram76_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685))).map Grid.toRows)
private def box36653_6_gram76_run8 : Option (Grid 11) := box36653_6_gram76_run8Rows.map Grid.ofRows
private theorem box36653_6_gram76_run8_eq : (box36653_6_gram76_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685)) = box36653_6_gram76_run8 := by decide +kernel

private def box36653_6_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram76_run8.bind (run row36653Orientation.signs 3 0x6350653053a8))).map Grid.toRows)
private def box36653_6_gram76_run16 : Option (Grid 11) := box36653_6_gram76_run16Rows.map Grid.ofRows
private theorem box36653_6_gram76_run16_eq : (box36653_6_gram76_run8.bind (run row36653Orientation.signs 3 0x6350653053a8)) = box36653_6_gram76_run16 := by decide +kernel

private theorem box36653_6_gram76_run : box36653_6_gram75_left.bind (run row36653Orientation.signs 19 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321054a882a531808150) = box36653_6_gram76_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321054a882a531808150 box36653_6_gram76_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x6350653053a860a8a054a083a052a34243804210a685 box36653_6_gram76_run8_eq (box36653_6_gram76_run16_eq))

def box36653_6_gram76 : Tree 11 := .close 19 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321054a882a531808150
private theorem box36653_6_gram76_checked : box36653_6_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram75_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram76_run (by decide +kernel)

private def box36653_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram75_right.bind (run row36653Orientation.signs 8 0x653053a860536052a3428530653053a8a2858250))).map Grid.toRows)
private def box36653_6_gram77_run0 : Option (Grid 11) := box36653_6_gram77_run0Rows.map Grid.ofRows
private theorem box36653_6_gram77_run0_eq : (box36653_6_gram75_right.bind (run row36653Orientation.signs 8 0x653053a860536052a3428530653053a8a2858250)) = box36653_6_gram77_run0 := by decide +kernel

private def box36653_6_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram77_run0.bind (run row36653Orientation.signs 2 0x653053a8))).map Grid.toRows)
private def box36653_6_gram77_run8 : Option (Grid 11) := box36653_6_gram77_run8Rows.map Grid.ofRows
private theorem box36653_6_gram77_run8_eq : (box36653_6_gram77_run0.bind (run row36653Orientation.signs 2 0x653053a8)) = box36653_6_gram77_run8 := by decide +kernel

private theorem box36653_6_gram77_run : box36653_6_gram75_right.bind (run row36653Orientation.signs 10 0x653053a860536052a3428530653053a8a2858250) = box36653_6_gram77_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x653053a860536052a3428530653053a8a2858250 box36653_6_gram77_run0_eq (box36653_6_gram77_run8_eq)

def box36653_6_gram77 : Tree 11 := .close 10 0x653053a860536052a3428530653053a8a2858250
private theorem box36653_6_gram77_checked : box36653_6_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram75_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram77_run (by decide +kernel)

def box36653_6_gram75 : Tree 11 := .split 14 0x21504251502153602150531082103210316061525021318021506520 5 8 (-146347924167766) box36653_6_gram76 box36653_6_gram77
private theorem box36653_6_gram75_checked : box36653_6_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram74_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram75_run box36653_6_gram75_left_eq box36653_6_gram75_right_eq box36653_6_gram76_checked box36653_6_gram77_checked

private theorem box36653_6_gram78_run : box36653_6_gram74_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram74_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram74_right

private def box36653_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram74_right 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram78_left : Option (Grid 11) := box36653_6_gram78_leftRows.map Grid.ofRows
private theorem box36653_6_gram78_left_eq : splitChild? row36653Orientation.signs box36653_6_gram74_right 0 0 5 8 (-146347924167766) false = box36653_6_gram78_left := by decide +kernel

private def box36653_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram74_right 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram78_right : Option (Grid 11) := box36653_6_gram78_rightRows.map Grid.ofRows
private theorem box36653_6_gram78_right_eq : splitChild? row36653Orientation.signs box36653_6_gram74_right 0 0 5 8 (-146347924167766) true = box36653_6_gram78_right := by decide +kernel

private def box36653_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram78_left.bind (run row36653Orientation.signs 7 0xa052a285318065a854a882a581a5))).map Grid.toRows)
private def box36653_6_gram79_run0 : Option (Grid 11) := box36653_6_gram79_run0Rows.map Grid.ofRows
private theorem box36653_6_gram79_run0_eq : (box36653_6_gram78_left.bind (run row36653Orientation.signs 7 0xa052a285318065a854a882a581a5)) = box36653_6_gram79_run0 := by decide +kernel

private theorem box36653_6_gram79_run : box36653_6_gram78_left.bind (run row36653Orientation.signs 7 0xa052a285318065a854a882a581a5) = box36653_6_gram79_run0 :=
  box36653_6_gram79_run0_eq

private def box36653_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram79_run0 0 0 0 5 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram79_left : Option (Grid 11) := box36653_6_gram79_leftRows.map Grid.ofRows
private theorem box36653_6_gram79_left_eq : splitChild? row36653Orientation.signs box36653_6_gram79_run0 0 0 0 5 (70029626330934) false = box36653_6_gram79_left := by decide +kernel

private def box36653_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram79_run0 0 0 0 5 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram79_right : Option (Grid 11) := box36653_6_gram79_rightRows.map Grid.ofRows
private theorem box36653_6_gram79_right_eq : splitChild? row36653Orientation.signs box36653_6_gram79_run0 0 0 0 5 (70029626330934) true = box36653_6_gram79_right := by decide +kernel

private def box36653_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram79_left.bind (run row36653Orientation.signs 8 0xa2858210421032104085a0546152a05231805360815021505310))).map Grid.toRows)
private def box36653_6_gram80_run0 : Option (Grid 11) := box36653_6_gram80_run0Rows.map Grid.ofRows
private theorem box36653_6_gram80_run0_eq : (box36653_6_gram79_left.bind (run row36653Orientation.signs 8 0xa2858210421032104085a0546152a05231805360815021505310)) = box36653_6_gram80_run0 := by decide +kernel

private def box36653_6_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram80_run0.bind (run row36653Orientation.signs 5 0xa2858210421032104085))).map Grid.toRows)
private def box36653_6_gram80_run8 : Option (Grid 11) := box36653_6_gram80_run8Rows.map Grid.ofRows
private theorem box36653_6_gram80_run8_eq : (box36653_6_gram80_run0.bind (run row36653Orientation.signs 5 0xa2858210421032104085)) = box36653_6_gram80_run8 := by decide +kernel

private theorem box36653_6_gram80_run : box36653_6_gram79_left.bind (run row36653Orientation.signs 13 0xa2858210421032104085a0546152a05231805360815021505310) = box36653_6_gram80_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa2858210421032104085a0546152a05231805360815021505310 box36653_6_gram80_run0_eq (box36653_6_gram80_run8_eq)

private def box36653_6_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram80_run8 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram80_left : Option (Grid 11) := box36653_6_gram80_leftRows.map Grid.ofRows
private theorem box36653_6_gram80_left_eq : splitChild? row36653Orientation.signs box36653_6_gram80_run8 0 0 0 8 (171787356780042) false = box36653_6_gram80_left := by decide +kernel

private def box36653_6_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram80_run8 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram80_right : Option (Grid 11) := box36653_6_gram80_rightRows.map Grid.ofRows
private theorem box36653_6_gram80_right_eq : splitChild? row36653Orientation.signs box36653_6_gram80_run8 0 0 0 8 (171787356780042) true = box36653_6_gram80_right := by decide +kernel

private def box36653_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram80_left.bind (run row36653Orientation.signs 8 0xa45354a0a4504350541053a840a5a083a342438032104286a285408164314380318081508210))).map Grid.toRows)
private def box36653_6_gram81_run0 : Option (Grid 11) := box36653_6_gram81_run0Rows.map Grid.ofRows
private theorem box36653_6_gram81_run0_eq : (box36653_6_gram80_left.bind (run row36653Orientation.signs 8 0xa45354a0a4504350541053a840a5a083a342438032104286a285408164314380318081508210)) = box36653_6_gram81_run0 := by decide +kernel

private def box36653_6_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram81_run0.bind (run row36653Orientation.signs 8 0xa45354a0a4504350541053a840a5a083a34243803210))).map Grid.toRows)
private def box36653_6_gram81_run8 : Option (Grid 11) := box36653_6_gram81_run8Rows.map Grid.ofRows
private theorem box36653_6_gram81_run8_eq : (box36653_6_gram81_run0.bind (run row36653Orientation.signs 8 0xa45354a0a4504350541053a840a5a083a34243803210)) = box36653_6_gram81_run8 := by decide +kernel

private def box36653_6_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram81_run8.bind (run row36653Orientation.signs 3 0xa45354a0a450))).map Grid.toRows)
private def box36653_6_gram81_run16 : Option (Grid 11) := box36653_6_gram81_run16Rows.map Grid.ofRows
private theorem box36653_6_gram81_run16_eq : (box36653_6_gram81_run8.bind (run row36653Orientation.signs 3 0xa45354a0a450)) = box36653_6_gram81_run16 := by decide +kernel

private theorem box36653_6_gram81_run : box36653_6_gram80_left.bind (run row36653Orientation.signs 19 0xa45354a0a4504350541053a840a5a083a342438032104286a285408164314380318081508210) = box36653_6_gram81_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa45354a0a4504350541053a840a5a083a342438032104286a285408164314380318081508210 box36653_6_gram81_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa45354a0a4504350541053a840a5a083a34243803210 box36653_6_gram81_run8_eq (box36653_6_gram81_run16_eq))

def box36653_6_gram81 : Tree 11 := .close 19 0xa45354a0a4504350541053a840a5a083a342438032104286a285408164314380318081508210
private theorem box36653_6_gram81_checked : box36653_6_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram80_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram81_run (by decide +kernel)

private def box36653_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram80_right.bind (run row36653Orientation.signs 8 0x53a454a3a342543143805360316063504210321053a860a8a685a28540856184a083a342438164314231658043803180815081308210))).map Grid.toRows)
private def box36653_6_gram82_run0 : Option (Grid 11) := box36653_6_gram82_run0Rows.map Grid.ofRows
private theorem box36653_6_gram82_run0_eq : (box36653_6_gram80_right.bind (run row36653Orientation.signs 8 0x53a454a3a342543143805360316063504210321053a860a8a685a28540856184a083a342438164314231658043803180815081308210)) = box36653_6_gram82_run0 := by decide +kernel

private def box36653_6_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram82_run0.bind (run row36653Orientation.signs 8 0x53a454a3a342543143805360316063504210321053a860a8a685a28540856184a083a3424381))).map Grid.toRows)
private def box36653_6_gram82_run8 : Option (Grid 11) := box36653_6_gram82_run8Rows.map Grid.ofRows
private theorem box36653_6_gram82_run8_eq : (box36653_6_gram82_run0.bind (run row36653Orientation.signs 8 0x53a454a3a342543143805360316063504210321053a860a8a685a28540856184a083a3424381)) = box36653_6_gram82_run8 := by decide +kernel

private def box36653_6_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram82_run8.bind (run row36653Orientation.signs 8 0x53a454a3a342543143805360316063504210321053a8))).map Grid.toRows)
private def box36653_6_gram82_run16 : Option (Grid 11) := box36653_6_gram82_run16Rows.map Grid.ofRows
private theorem box36653_6_gram82_run16_eq : (box36653_6_gram82_run8.bind (run row36653Orientation.signs 8 0x53a454a3a342543143805360316063504210321053a8)) = box36653_6_gram82_run16 := by decide +kernel

private def box36653_6_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram82_run16.bind (run row36653Orientation.signs 3 0x53a454a3a342))).map Grid.toRows)
private def box36653_6_gram82_run24 : Option (Grid 11) := box36653_6_gram82_run24Rows.map Grid.ofRows
private theorem box36653_6_gram82_run24_eq : (box36653_6_gram82_run16.bind (run row36653Orientation.signs 3 0x53a454a3a342)) = box36653_6_gram82_run24 := by decide +kernel

private theorem box36653_6_gram82_run : box36653_6_gram80_right.bind (run row36653Orientation.signs 27 0x53a454a3a342543143805360316063504210321053a860a8a685a28540856184a083a342438164314231658043803180815081308210) = box36653_6_gram82_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x53a454a3a342543143805360316063504210321053a860a8a685a28540856184a083a342438164314231658043803180815081308210 box36653_6_gram82_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x53a454a3a342543143805360316063504210321053a860a8a685a28540856184a083a3424381 box36653_6_gram82_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x53a454a3a342543143805360316063504210321053a8 box36653_6_gram82_run16_eq (box36653_6_gram82_run24_eq)))

def box36653_6_gram82 : Tree 11 := .close 27 0x53a454a3a342543143805360316063504210321053a860a8a685a28540856184a083a342438164314231658043803180815081308210
private theorem box36653_6_gram82_checked : box36653_6_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram80_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram82_run (by decide +kernel)

def box36653_6_gram80 : Tree 11 := .split 13 0xa2858210421032104085a0546152a05231805360815021505310 0 8 (171787356780042) box36653_6_gram81 box36653_6_gram82
private theorem box36653_6_gram80_checked : box36653_6_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram79_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram80_run box36653_6_gram80_left_eq box36653_6_gram80_right_eq box36653_6_gram81_checked box36653_6_gram82_checked

private def box36653_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram79_right.bind (run row36653Orientation.signs 8 0x4286a28561843260821042104085a054615260522150))).map Grid.toRows)
private def box36653_6_gram83_run0 : Option (Grid 11) := box36653_6_gram83_run0Rows.map Grid.ofRows
private theorem box36653_6_gram83_run0_eq : (box36653_6_gram79_right.bind (run row36653Orientation.signs 8 0x4286a28561843260821042104085a054615260522150)) = box36653_6_gram83_run0 := by decide +kernel

private def box36653_6_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram83_run0.bind (run row36653Orientation.signs 3 0x4286a2856184))).map Grid.toRows)
private def box36653_6_gram83_run8 : Option (Grid 11) := box36653_6_gram83_run8Rows.map Grid.ofRows
private theorem box36653_6_gram83_run8_eq : (box36653_6_gram83_run0.bind (run row36653Orientation.signs 3 0x4286a2856184)) = box36653_6_gram83_run8 := by decide +kernel

private theorem box36653_6_gram83_run : box36653_6_gram79_right.bind (run row36653Orientation.signs 11 0x4286a28561843260821042104085a054615260522150) = box36653_6_gram83_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x4286a28561843260821042104085a054615260522150 box36653_6_gram83_run0_eq (box36653_6_gram83_run8_eq)

private def box36653_6_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram83_run8 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram83_left : Option (Grid 11) := box36653_6_gram83_leftRows.map Grid.ofRows
private theorem box36653_6_gram83_left_eq : splitChild? row36653Orientation.signs box36653_6_gram83_run8 0 0 0 8 (171787356780042) false = box36653_6_gram83_left := by decide +kernel

private def box36653_6_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram83_run8 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram83_right : Option (Grid 11) := box36653_6_gram83_rightRows.map Grid.ofRows
private theorem box36653_6_gram83_right_eq : splitChild? row36653Orientation.signs box36653_6_gram83_run8 0 0 0 8 (171787356780042) true = box36653_6_gram83_right := by decide +kernel

private def box36653_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram83_left.bind (run row36653Orientation.signs 8 0xa45354a053604350541053a840a5a083a342326042866052643165804380318081508210))).map Grid.toRows)
private def box36653_6_gram84_run0 : Option (Grid 11) := box36653_6_gram84_run0Rows.map Grid.ofRows
private theorem box36653_6_gram84_run0_eq : (box36653_6_gram83_left.bind (run row36653Orientation.signs 8 0xa45354a053604350541053a840a5a083a342326042866052643165804380318081508210)) = box36653_6_gram84_run0 := by decide +kernel

private def box36653_6_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram84_run0.bind (run row36653Orientation.signs 8 0xa45354a053604350541053a840a5a083a3423260))).map Grid.toRows)
private def box36653_6_gram84_run8 : Option (Grid 11) := box36653_6_gram84_run8Rows.map Grid.ofRows
private theorem box36653_6_gram84_run8_eq : (box36653_6_gram84_run0.bind (run row36653Orientation.signs 8 0xa45354a053604350541053a840a5a083a3423260)) = box36653_6_gram84_run8 := by decide +kernel

private def box36653_6_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram84_run8.bind (run row36653Orientation.signs 2 0xa45354a0))).map Grid.toRows)
private def box36653_6_gram84_run16 : Option (Grid 11) := box36653_6_gram84_run16Rows.map Grid.ofRows
private theorem box36653_6_gram84_run16_eq : (box36653_6_gram84_run8.bind (run row36653Orientation.signs 2 0xa45354a0)) = box36653_6_gram84_run16 := by decide +kernel

private theorem box36653_6_gram84_run : box36653_6_gram83_left.bind (run row36653Orientation.signs 18 0xa45354a053604350541053a840a5a083a342326042866052643165804380318081508210) = box36653_6_gram84_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa45354a053604350541053a840a5a083a342326042866052643165804380318081508210 box36653_6_gram84_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa45354a053604350541053a840a5a083a3423260 box36653_6_gram84_run8_eq (box36653_6_gram84_run16_eq))

def box36653_6_gram84 : Tree 11 := .close 18 0xa45354a053604350541053a840a5a083a342326042866052643165804380318081508210
private theorem box36653_6_gram84_checked : box36653_6_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram83_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram84_run (by decide +kernel)

private def box36653_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram83_right.bind (run row36653Orientation.signs 8 0xa05454a3a063a4535381438154314380a3605360316053a8a68540856184a08361526052a34243816431658043806180318081508130))).map Grid.toRows)
private def box36653_6_gram85_run0 : Option (Grid 11) := box36653_6_gram85_run0Rows.map Grid.ofRows
private theorem box36653_6_gram85_run0_eq : (box36653_6_gram83_right.bind (run row36653Orientation.signs 8 0xa05454a3a063a4535381438154314380a3605360316053a8a68540856184a08361526052a34243816431658043806180318081508130)) = box36653_6_gram85_run0 := by decide +kernel

private def box36653_6_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram85_run0.bind (run row36653Orientation.signs 8 0xa05454a3a063a4535381438154314380a3605360316053a8a68540856184a08361526052a342))).map Grid.toRows)
private def box36653_6_gram85_run8 : Option (Grid 11) := box36653_6_gram85_run8Rows.map Grid.ofRows
private theorem box36653_6_gram85_run8_eq : (box36653_6_gram85_run0.bind (run row36653Orientation.signs 8 0xa05454a3a063a4535381438154314380a3605360316053a8a68540856184a08361526052a342)) = box36653_6_gram85_run8 := by decide +kernel

private def box36653_6_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram85_run8.bind (run row36653Orientation.signs 8 0xa05454a3a063a4535381438154314380a36053603160))).map Grid.toRows)
private def box36653_6_gram85_run16 : Option (Grid 11) := box36653_6_gram85_run16Rows.map Grid.ofRows
private theorem box36653_6_gram85_run16_eq : (box36653_6_gram85_run8.bind (run row36653Orientation.signs 8 0xa05454a3a063a4535381438154314380a36053603160)) = box36653_6_gram85_run16 := by decide +kernel

private def box36653_6_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram85_run16.bind (run row36653Orientation.signs 3 0xa05454a3a063))).map Grid.toRows)
private def box36653_6_gram85_run24 : Option (Grid 11) := box36653_6_gram85_run24Rows.map Grid.ofRows
private theorem box36653_6_gram85_run24_eq : (box36653_6_gram85_run16.bind (run row36653Orientation.signs 3 0xa05454a3a063)) = box36653_6_gram85_run24 := by decide +kernel

private theorem box36653_6_gram85_run : box36653_6_gram83_right.bind (run row36653Orientation.signs 27 0xa05454a3a063a4535381438154314380a3605360316053a8a68540856184a08361526052a34243816431658043806180318081508130) = box36653_6_gram85_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa05454a3a063a4535381438154314380a3605360316053a8a68540856184a08361526052a34243816431658043806180318081508130 box36653_6_gram85_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa05454a3a063a4535381438154314380a3605360316053a8a68540856184a08361526052a342 box36653_6_gram85_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa05454a3a063a4535381438154314380a36053603160 box36653_6_gram85_run16_eq (box36653_6_gram85_run24_eq)))

def box36653_6_gram85 : Tree 11 := .close 27 0xa05454a3a063a4535381438154314380a3605360316053a8a68540856184a08361526052a34243816431658043806180318081508130
private theorem box36653_6_gram85_checked : box36653_6_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram83_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram85_run (by decide +kernel)

def box36653_6_gram83 : Tree 11 := .split 11 0x4286a28561843260821042104085a054615260522150 0 8 (171787356780042) box36653_6_gram84 box36653_6_gram85
private theorem box36653_6_gram83_checked : box36653_6_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram79_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram83_run box36653_6_gram83_left_eq box36653_6_gram83_right_eq box36653_6_gram84_checked box36653_6_gram85_checked

def box36653_6_gram79 : Tree 11 := .split 7 0xa052a285318065a854a882a581a5 0 5 (70029626330934) box36653_6_gram80 box36653_6_gram83
private theorem box36653_6_gram79_checked : box36653_6_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram79_run box36653_6_gram79_left_eq box36653_6_gram79_right_eq box36653_6_gram80_checked box36653_6_gram83_checked

private theorem box36653_6_gram86_run : box36653_6_gram78_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram78_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram78_right

private def box36653_6_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram78_right 0 0 0 5 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram86_left : Option (Grid 11) := box36653_6_gram86_leftRows.map Grid.ofRows
private theorem box36653_6_gram86_left_eq : splitChild? row36653Orientation.signs box36653_6_gram78_right 0 0 0 5 (70029626330934) false = box36653_6_gram86_left := by decide +kernel

private def box36653_6_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram78_right 0 0 0 5 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram86_right : Option (Grid 11) := box36653_6_gram86_rightRows.map Grid.ofRows
private theorem box36653_6_gram86_right_eq : splitChild? row36653Orientation.signs box36653_6_gram78_right 0 0 0 5 (70029626330934) true = box36653_6_gram86_right := by decide +kernel

private def box36653_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram86_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram87_run0 : Option (Grid 11) := box36653_6_gram87_run0Rows.map Grid.ofRows
private theorem box36653_6_gram87_run0_eq : (box36653_6_gram86_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram87_run0 := by decide +kernel

private theorem box36653_6_gram87_run : box36653_6_gram86_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram87_run0 :=
  box36653_6_gram87_run0_eq

private def box36653_6_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram87_run0 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram87_left : Option (Grid 11) := box36653_6_gram87_leftRows.map Grid.ofRows
private theorem box36653_6_gram87_left_eq : splitChild? row36653Orientation.signs box36653_6_gram87_run0 0 0 0 8 (171787356780042) false = box36653_6_gram87_left := by decide +kernel

private def box36653_6_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram87_run0 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram87_right : Option (Grid 11) := box36653_6_gram87_rightRows.map Grid.ofRows
private theorem box36653_6_gram87_right_eq : splitChild? row36653Orientation.signs box36653_6_gram87_run0 0 0 0 8 (171787356780042) true = box36653_6_gram87_right := by decide +kernel

private def box36653_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram87_left.bind (run row36653Orientation.signs 8 0x8350853053a85083a34253804380536053104210321053a8a28540833180))).map Grid.toRows)
private def box36653_6_gram88_run0 : Option (Grid 11) := box36653_6_gram88_run0Rows.map Grid.ofRows
private theorem box36653_6_gram88_run0_eq : (box36653_6_gram87_left.bind (run row36653Orientation.signs 8 0x8350853053a85083a34253804380536053104210321053a8a28540833180)) = box36653_6_gram88_run0 := by decide +kernel

private def box36653_6_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram88_run0.bind (run row36653Orientation.signs 7 0x8350853053a85083a34253804380))).map Grid.toRows)
private def box36653_6_gram88_run8 : Option (Grid 11) := box36653_6_gram88_run8Rows.map Grid.ofRows
private theorem box36653_6_gram88_run8_eq : (box36653_6_gram88_run0.bind (run row36653Orientation.signs 7 0x8350853053a85083a34253804380)) = box36653_6_gram88_run8 := by decide +kernel

private theorem box36653_6_gram88_run : box36653_6_gram87_left.bind (run row36653Orientation.signs 15 0x8350853053a85083a34253804380536053104210321053a8a28540833180) = box36653_6_gram88_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x8350853053a85083a34253804380536053104210321053a8a28540833180 box36653_6_gram88_run0_eq (box36653_6_gram88_run8_eq)

def box36653_6_gram88 : Tree 11 := .close 15 0x8350853053a85083a34253804380536053104210321053a8a28540833180
private theorem box36653_6_gram88_checked : box36653_6_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram87_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram88_run (by decide +kernel)

private def box36653_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram87_right.bind (run row36653Orientation.signs 8 0x53a8a34243805360531042103210a28560834083318081308210))).map Grid.toRows)
private def box36653_6_gram89_run0 : Option (Grid 11) := box36653_6_gram89_run0Rows.map Grid.ofRows
private theorem box36653_6_gram89_run0_eq : (box36653_6_gram87_right.bind (run row36653Orientation.signs 8 0x53a8a34243805360531042103210a28560834083318081308210)) = box36653_6_gram89_run0 := by decide +kernel

private def box36653_6_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram89_run0.bind (run row36653Orientation.signs 5 0x53a8a342438053605310))).map Grid.toRows)
private def box36653_6_gram89_run8 : Option (Grid 11) := box36653_6_gram89_run8Rows.map Grid.ofRows
private theorem box36653_6_gram89_run8_eq : (box36653_6_gram89_run0.bind (run row36653Orientation.signs 5 0x53a8a342438053605310)) = box36653_6_gram89_run8 := by decide +kernel

private theorem box36653_6_gram89_run : box36653_6_gram87_right.bind (run row36653Orientation.signs 13 0x53a8a34243805360531042103210a28560834083318081308210) = box36653_6_gram89_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53a8a34243805360531042103210a28560834083318081308210 box36653_6_gram89_run0_eq (box36653_6_gram89_run8_eq)

def box36653_6_gram89 : Tree 11 := .close 13 0x53a8a34243805360531042103210a28560834083318081308210
private theorem box36653_6_gram89_checked : box36653_6_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram87_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram89_run (by decide +kernel)

def box36653_6_gram87 : Tree 11 := .split 1 0x2150 0 8 (171787356780042) box36653_6_gram88 box36653_6_gram89
private theorem box36653_6_gram87_checked : box36653_6_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram86_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram87_run box36653_6_gram87_left_eq box36653_6_gram87_right_eq box36653_6_gram88_checked box36653_6_gram89_checked

private def box36653_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram86_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram90_run0 : Option (Grid 11) := box36653_6_gram90_run0Rows.map Grid.ofRows
private theorem box36653_6_gram90_run0_eq : (box36653_6_gram86_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram90_run0 := by decide +kernel

private theorem box36653_6_gram90_run : box36653_6_gram86_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram90_run0 :=
  box36653_6_gram90_run0_eq

private def box36653_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram90_run0 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram90_left : Option (Grid 11) := box36653_6_gram90_leftRows.map Grid.ofRows
private theorem box36653_6_gram90_left_eq : splitChild? row36653Orientation.signs box36653_6_gram90_run0 0 0 0 8 (171787356780042) false = box36653_6_gram90_left := by decide +kernel

private def box36653_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram90_run0 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram90_right : Option (Grid 11) := box36653_6_gram90_rightRows.map Grid.ofRows
private theorem box36653_6_gram90_right_eq : splitChild? row36653Orientation.signs box36653_6_gram90_run0 0 0 0 8 (171787356780042) true = box36653_6_gram90_right := by decide +kernel

private def box36653_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram90_left.bind (run row36653Orientation.signs 8 0xa3844380408353104380318081508210))).map Grid.toRows)
private def box36653_6_gram91_run0 : Option (Grid 11) := box36653_6_gram91_run0Rows.map Grid.ofRows
private theorem box36653_6_gram91_run0_eq : (box36653_6_gram90_left.bind (run row36653Orientation.signs 8 0xa3844380408353104380318081508210)) = box36653_6_gram91_run0 := by decide +kernel

private theorem box36653_6_gram91_run : box36653_6_gram90_left.bind (run row36653Orientation.signs 8 0xa3844380408353104380318081508210) = box36653_6_gram91_run0 :=
  box36653_6_gram91_run0_eq

private def box36653_6_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram91_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram91_left : Option (Grid 11) := box36653_6_gram91_leftRows.map Grid.ofRows
private theorem box36653_6_gram91_left_eq : splitChild? row36653Orientation.signs box36653_6_gram91_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram91_left := by decide +kernel

private def box36653_6_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram91_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram91_right : Option (Grid 11) := box36653_6_gram91_rightRows.map Grid.ofRows
private theorem box36653_6_gram91_right_eq : splitChild? row36653Orientation.signs box36653_6_gram91_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram91_right := by decide +kernel

private def box36653_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram91_left.bind (run row36653Orientation.signs 8 0x53603260605253a8a285658231808150))).map Grid.toRows)
private def box36653_6_gram92_run0 : Option (Grid 11) := box36653_6_gram92_run0Rows.map Grid.ofRows
private theorem box36653_6_gram92_run0_eq : (box36653_6_gram91_left.bind (run row36653Orientation.signs 8 0x53603260605253a8a285658231808150)) = box36653_6_gram92_run0 := by decide +kernel

private theorem box36653_6_gram92_run : box36653_6_gram91_left.bind (run row36653Orientation.signs 8 0x53603260605253a8a285658231808150) = box36653_6_gram92_run0 :=
  box36653_6_gram92_run0_eq

private def box36653_6_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram92_run0 0 0 0 5 (82749342637072) false).map Grid.toRows)
private def box36653_6_gram92_left : Option (Grid 11) := box36653_6_gram92_leftRows.map Grid.ofRows
private theorem box36653_6_gram92_left_eq : splitChild? row36653Orientation.signs box36653_6_gram92_run0 0 0 0 5 (82749342637072) false = box36653_6_gram92_left := by decide +kernel

private def box36653_6_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram92_run0 0 0 0 5 (82749342637072) true).map Grid.toRows)
private def box36653_6_gram92_right : Option (Grid 11) := box36653_6_gram92_rightRows.map Grid.ofRows
private theorem box36653_6_gram92_right_eq : splitChild? row36653Orientation.signs box36653_6_gram92_run0 0 0 0 5 (82749342637072) true = box36653_6_gram92_right := by decide +kernel

private def box36653_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram92_left.bind (run row36653Orientation.signs 7 0x853053a8a3424231538031502150))).map Grid.toRows)
private def box36653_6_gram93_run0 : Option (Grid 11) := box36653_6_gram93_run0Rows.map Grid.ofRows
private theorem box36653_6_gram93_run0_eq : (box36653_6_gram92_left.bind (run row36653Orientation.signs 7 0x853053a8a3424231538031502150)) = box36653_6_gram93_run0 := by decide +kernel

private theorem box36653_6_gram93_run : box36653_6_gram92_left.bind (run row36653Orientation.signs 7 0x853053a8a3424231538031502150) = box36653_6_gram93_run0 :=
  box36653_6_gram93_run0_eq

def box36653_6_gram93 : Tree 11 := .close 7 0x853053a8a3424231538031502150
private theorem box36653_6_gram93_checked : box36653_6_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram92_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram93_run (by decide +kernel)

private def box36653_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram92_right.bind (run row36653Orientation.signs 8 0x30a880a550a4a054a083a351543143803150a12053a8a083a321536032603150a15260524051318081502150))).map Grid.toRows)
private def box36653_6_gram94_run0 : Option (Grid 11) := box36653_6_gram94_run0Rows.map Grid.ofRows
private theorem box36653_6_gram94_run0_eq : (box36653_6_gram92_right.bind (run row36653Orientation.signs 8 0x30a880a550a4a054a083a351543143803150a12053a8a083a321536032603150a15260524051318081502150)) = box36653_6_gram94_run0 := by decide +kernel

private def box36653_6_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram94_run0.bind (run row36653Orientation.signs 8 0x30a880a550a4a054a083a351543143803150a12053a8a083a3215360))).map Grid.toRows)
private def box36653_6_gram94_run8 : Option (Grid 11) := box36653_6_gram94_run8Rows.map Grid.ofRows
private theorem box36653_6_gram94_run8_eq : (box36653_6_gram94_run0.bind (run row36653Orientation.signs 8 0x30a880a550a4a054a083a351543143803150a12053a8a083a3215360)) = box36653_6_gram94_run8 := by decide +kernel

private def box36653_6_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram94_run8.bind (run row36653Orientation.signs 6 0x30a880a550a4a054a083a351))).map Grid.toRows)
private def box36653_6_gram94_run16 : Option (Grid 11) := box36653_6_gram94_run16Rows.map Grid.ofRows
private theorem box36653_6_gram94_run16_eq : (box36653_6_gram94_run8.bind (run row36653Orientation.signs 6 0x30a880a550a4a054a083a351)) = box36653_6_gram94_run16 := by decide +kernel

private theorem box36653_6_gram94_run : box36653_6_gram92_right.bind (run row36653Orientation.signs 22 0x30a880a550a4a054a083a351543143803150a12053a8a083a321536032603150a15260524051318081502150) = box36653_6_gram94_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x30a880a550a4a054a083a351543143803150a12053a8a083a321536032603150a15260524051318081502150 box36653_6_gram94_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x30a880a550a4a054a083a351543143803150a12053a8a083a3215360 box36653_6_gram94_run8_eq (box36653_6_gram94_run16_eq))

def box36653_6_gram94 : Tree 11 := .close 22 0x30a880a550a4a054a083a351543143803150a12053a8a083a321536032603150a15260524051318081502150
private theorem box36653_6_gram94_checked : box36653_6_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram92_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram94_run (by decide +kernel)

def box36653_6_gram92 : Tree 11 := .split 8 0x53603260605253a8a285658231808150 0 5 (82749342637072) box36653_6_gram93 box36653_6_gram94
private theorem box36653_6_gram92_checked : box36653_6_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram91_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram92_run box36653_6_gram92_left_eq box36653_6_gram92_right_eq box36653_6_gram93_checked box36653_6_gram94_checked

private def box36653_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram91_right.bind (run row36653Orientation.signs 4 0x8350508353a85380))).map Grid.toRows)
private def box36653_6_gram95_run0 : Option (Grid 11) := box36653_6_gram95_run0Rows.map Grid.ofRows
private theorem box36653_6_gram95_run0_eq : (box36653_6_gram91_right.bind (run row36653Orientation.signs 4 0x8350508353a85380)) = box36653_6_gram95_run0 := by decide +kernel

private theorem box36653_6_gram95_run : box36653_6_gram91_right.bind (run row36653Orientation.signs 4 0x8350508353a85380) = box36653_6_gram95_run0 :=
  box36653_6_gram95_run0_eq

def box36653_6_gram95 : Tree 11 := .close 4 0x8350508353a85380
private theorem box36653_6_gram95_checked : box36653_6_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram91_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram95_run (by decide +kernel)

def box36653_6_gram91 : Tree 11 := .split 8 0xa3844380408353104380318081508210 5 8 (-120908491555489) box36653_6_gram92 box36653_6_gram95
private theorem box36653_6_gram91_checked : box36653_6_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram90_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram91_run box36653_6_gram91_left_eq box36653_6_gram91_right_eq box36653_6_gram92_checked box36653_6_gram95_checked

private def box36653_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram90_right.bind (run row36653Orientation.signs 8 0x53a8a35454315360635053a8a3424380536032605410531042104286a2856083408365804380318081308210))).map Grid.toRows)
private def box36653_6_gram96_run0 : Option (Grid 11) := box36653_6_gram96_run0Rows.map Grid.ofRows
private theorem box36653_6_gram96_run0_eq : (box36653_6_gram90_right.bind (run row36653Orientation.signs 8 0x53a8a35454315360635053a8a3424380536032605410531042104286a2856083408365804380318081308210)) = box36653_6_gram96_run0 := by decide +kernel

private def box36653_6_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram96_run0.bind (run row36653Orientation.signs 8 0x53a8a35454315360635053a8a3424380536032605410531042104286))).map Grid.toRows)
private def box36653_6_gram96_run8 : Option (Grid 11) := box36653_6_gram96_run8Rows.map Grid.ofRows
private theorem box36653_6_gram96_run8_eq : (box36653_6_gram96_run0.bind (run row36653Orientation.signs 8 0x53a8a35454315360635053a8a3424380536032605410531042104286)) = box36653_6_gram96_run8 := by decide +kernel

private def box36653_6_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram96_run8.bind (run row36653Orientation.signs 6 0x53a8a35454315360635053a8))).map Grid.toRows)
private def box36653_6_gram96_run16 : Option (Grid 11) := box36653_6_gram96_run16Rows.map Grid.ofRows
private theorem box36653_6_gram96_run16_eq : (box36653_6_gram96_run8.bind (run row36653Orientation.signs 6 0x53a8a35454315360635053a8)) = box36653_6_gram96_run16 := by decide +kernel

private theorem box36653_6_gram96_run : box36653_6_gram90_right.bind (run row36653Orientation.signs 22 0x53a8a35454315360635053a8a3424380536032605410531042104286a2856083408365804380318081308210) = box36653_6_gram96_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x53a8a35454315360635053a8a3424380536032605410531042104286a2856083408365804380318081308210 box36653_6_gram96_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x53a8a35454315360635053a8a3424380536032605410531042104286 box36653_6_gram96_run8_eq (box36653_6_gram96_run16_eq))

def box36653_6_gram96 : Tree 11 := .close 22 0x53a8a35454315360635053a8a3424380536032605410531042104286a2856083408365804380318081308210
private theorem box36653_6_gram96_checked : box36653_6_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram90_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram96_run (by decide +kernel)

def box36653_6_gram90 : Tree 11 := .split 1 0x2150 0 8 (171787356780042) box36653_6_gram91 box36653_6_gram96
private theorem box36653_6_gram90_checked : box36653_6_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram86_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram90_run box36653_6_gram90_left_eq box36653_6_gram90_right_eq box36653_6_gram91_checked box36653_6_gram96_checked

def box36653_6_gram86 : Tree 11 := .split 0 0x0 0 5 (70029626330934) box36653_6_gram87 box36653_6_gram90
private theorem box36653_6_gram86_checked : box36653_6_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram78_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram86_run box36653_6_gram86_left_eq box36653_6_gram86_right_eq box36653_6_gram87_checked box36653_6_gram90_checked

def box36653_6_gram78 : Tree 11 := .split 0 0x0 5 8 (-146347924167766) box36653_6_gram79 box36653_6_gram86
private theorem box36653_6_gram78_checked : box36653_6_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram74_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram78_run box36653_6_gram78_left_eq box36653_6_gram78_right_eq box36653_6_gram79_checked box36653_6_gram86_checked

def box36653_6_gram74 : Tree 11 := .split 6 0x438082104210608340838130 0 5 (44590193718657) box36653_6_gram75 box36653_6_gram78
private theorem box36653_6_gram74_checked : box36653_6_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram74_run box36653_6_gram74_left_eq box36653_6_gram74_right_eq box36653_6_gram75_checked box36653_6_gram78_checked

def box36653_6_gram44 : Tree 11 := .split 0 0x0 0 8 (146347924167765) box36653_6_gram45 box36653_6_gram74
private theorem box36653_6_gram44_checked : box36653_6_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram44_run box36653_6_gram44_left_eq box36653_6_gram44_right_eq box36653_6_gram45_checked box36653_6_gram74_checked

private theorem box36653_6_gram97_run : box36653_6_gram43_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram43_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram43_right

private def box36653_6_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram43_right 0 0 0 8 (146347924167765) false).map Grid.toRows)
private def box36653_6_gram97_left : Option (Grid 11) := box36653_6_gram97_leftRows.map Grid.ofRows
private theorem box36653_6_gram97_left_eq : splitChild? row36653Orientation.signs box36653_6_gram43_right 0 0 0 8 (146347924167765) false = box36653_6_gram97_left := by decide +kernel

private def box36653_6_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram43_right 0 0 0 8 (146347924167765) true).map Grid.toRows)
private def box36653_6_gram97_right : Option (Grid 11) := box36653_6_gram97_rightRows.map Grid.ofRows
private theorem box36653_6_gram97_right_eq : splitChild? row36653Orientation.signs box36653_6_gram43_right 0 0 0 8 (146347924167765) true = box36653_6_gram97_right := by decide +kernel

private theorem box36653_6_gram98_run : box36653_6_gram97_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram97_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram97_left

private def box36653_6_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram97_left 0 0 5 8 (-44590193718658) false).map Grid.toRows)
private def box36653_6_gram98_left : Option (Grid 11) := box36653_6_gram98_leftRows.map Grid.ofRows
private theorem box36653_6_gram98_left_eq : splitChild? row36653Orientation.signs box36653_6_gram97_left 0 0 5 8 (-44590193718658) false = box36653_6_gram98_left := by decide +kernel

private def box36653_6_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram97_left 0 0 5 8 (-44590193718658) true).map Grid.toRows)
private def box36653_6_gram98_right : Option (Grid 11) := box36653_6_gram98_rightRows.map Grid.ofRows
private theorem box36653_6_gram98_right_eq : splitChild? row36653Orientation.signs box36653_6_gram97_left 0 0 5 8 (-44590193718658) true = box36653_6_gram98_right := by decide +kernel

private def box36653_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram98_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_6_gram99_run0 : Option (Grid 11) := box36653_6_gram99_run0Rows.map Grid.ofRows
private theorem box36653_6_gram99_run0_eq : (box36653_6_gram98_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_6_gram99_run0 := by decide +kernel

private theorem box36653_6_gram99_run : box36653_6_gram98_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_6_gram99_run0 :=
  box36653_6_gram99_run0_eq

private def box36653_6_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram99_run0 0 0 0 5 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram99_left : Option (Grid 11) := box36653_6_gram99_leftRows.map Grid.ofRows
private theorem box36653_6_gram99_left_eq : splitChild? row36653Orientation.signs box36653_6_gram99_run0 0 0 0 5 (44590193718657) false = box36653_6_gram99_left := by decide +kernel

private def box36653_6_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram99_run0 0 0 0 5 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram99_right : Option (Grid 11) := box36653_6_gram99_rightRows.map Grid.ofRows
private theorem box36653_6_gram99_right_eq : splitChild? row36653Orientation.signs box36653_6_gram99_run0 0 0 0 5 (44590193718657) true = box36653_6_gram99_right := by decide +kernel

private def box36653_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram99_left.bind (run row36653Orientation.signs 2 0x80535320))).map Grid.toRows)
private def box36653_6_gram100_run0 : Option (Grid 11) := box36653_6_gram100_run0Rows.map Grid.ofRows
private theorem box36653_6_gram100_run0_eq : (box36653_6_gram99_left.bind (run row36653Orientation.signs 2 0x80535320)) = box36653_6_gram100_run0 := by decide +kernel

private theorem box36653_6_gram100_run : box36653_6_gram99_left.bind (run row36653Orientation.signs 2 0x80535320) = box36653_6_gram100_run0 :=
  box36653_6_gram100_run0_eq

def box36653_6_gram100 : Tree 11 := .close 2 0x80535320
private theorem box36653_6_gram100_checked : box36653_6_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram99_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram100_run (by decide +kernel)

private theorem box36653_6_gram101_run : box36653_6_gram99_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram99_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram99_right

private def box36653_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram99_right 0 0 0 5 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram101_left : Option (Grid 11) := box36653_6_gram101_leftRows.map Grid.ofRows
private theorem box36653_6_gram101_left_eq : splitChild? row36653Orientation.signs box36653_6_gram99_right 0 0 0 5 (70029626330934) false = box36653_6_gram101_left := by decide +kernel

private def box36653_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram99_right 0 0 0 5 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram101_right : Option (Grid 11) := box36653_6_gram101_rightRows.map Grid.ofRows
private theorem box36653_6_gram101_right_eq : splitChild? row36653Orientation.signs box36653_6_gram99_right 0 0 0 5 (70029626330934) true = box36653_6_gram101_right := by decide +kernel

private def box36653_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram101_left.bind (run row36653Orientation.signs 8 0x53808530531053a85083805385305320312032103120321031802150))).map Grid.toRows)
private def box36653_6_gram102_run0 : Option (Grid 11) := box36653_6_gram102_run0Rows.map Grid.ofRows
private theorem box36653_6_gram102_run0_eq : (box36653_6_gram101_left.bind (run row36653Orientation.signs 8 0x53808530531053a85083805385305320312032103120321031802150)) = box36653_6_gram102_run0 := by decide +kernel

private def box36653_6_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram102_run0.bind (run row36653Orientation.signs 6 0x53808530531053a850838053))).map Grid.toRows)
private def box36653_6_gram102_run8 : Option (Grid 11) := box36653_6_gram102_run8Rows.map Grid.ofRows
private theorem box36653_6_gram102_run8_eq : (box36653_6_gram102_run0.bind (run row36653Orientation.signs 6 0x53808530531053a850838053)) = box36653_6_gram102_run8 := by decide +kernel

private theorem box36653_6_gram102_run : box36653_6_gram101_left.bind (run row36653Orientation.signs 14 0x53808530531053a85083805385305320312032103120321031802150) = box36653_6_gram102_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53808530531053a85083805385305320312032103120321031802150 box36653_6_gram102_run0_eq (box36653_6_gram102_run8_eq)

def box36653_6_gram102 : Tree 11 := .close 14 0x53808530531053a85083805385305320312032103120321031802150
private theorem box36653_6_gram102_checked : box36653_6_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram101_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram102_run (by decide +kernel)

private theorem box36653_6_gram103_run : box36653_6_gram101_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram101_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram101_right

private def box36653_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram101_right 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram103_left : Option (Grid 11) := box36653_6_gram103_leftRows.map Grid.ofRows
private theorem box36653_6_gram103_left_eq : splitChild? row36653Orientation.signs box36653_6_gram101_right 0 0 0 8 (120908491555488) false = box36653_6_gram103_left := by decide +kernel

private def box36653_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram101_right 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram103_right : Option (Grid 11) := box36653_6_gram103_rightRows.map Grid.ofRows
private theorem box36653_6_gram103_right_eq : splitChild? row36653Orientation.signs box36653_6_gram101_right 0 0 0 8 (120908491555488) true = box36653_6_gram103_right := by decide +kernel

private def box36653_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram103_left.bind (run row36653Orientation.signs 6 0x853053a8a385538053103180))).map Grid.toRows)
private def box36653_6_gram104_run0 : Option (Grid 11) := box36653_6_gram104_run0Rows.map Grid.ofRows
private theorem box36653_6_gram104_run0_eq : (box36653_6_gram103_left.bind (run row36653Orientation.signs 6 0x853053a8a385538053103180)) = box36653_6_gram104_run0 := by decide +kernel

private theorem box36653_6_gram104_run : box36653_6_gram103_left.bind (run row36653Orientation.signs 6 0x853053a8a385538053103180) = box36653_6_gram104_run0 :=
  box36653_6_gram104_run0_eq

def box36653_6_gram104 : Tree 11 := .close 6 0x853053a8a385538053103180
private theorem box36653_6_gram104_checked : box36653_6_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram103_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram104_run (by decide +kernel)

private def box36653_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram103_right.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_6_gram105_run0 : Option (Grid 11) := box36653_6_gram105_run0Rows.map Grid.ofRows
private theorem box36653_6_gram105_run0_eq : (box36653_6_gram103_right.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_6_gram105_run0 := by decide +kernel

private theorem box36653_6_gram105_run : box36653_6_gram103_right.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_6_gram105_run0 :=
  box36653_6_gram105_run0_eq

def box36653_6_gram105 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_6_gram105_checked : box36653_6_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram103_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram105_run (by decide +kernel)

def box36653_6_gram103 : Tree 11 := .split 0 0x0 0 8 (120908491555488) box36653_6_gram104 box36653_6_gram105
private theorem box36653_6_gram103_checked : box36653_6_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram101_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram103_run box36653_6_gram103_left_eq box36653_6_gram103_right_eq box36653_6_gram104_checked box36653_6_gram105_checked

def box36653_6_gram101 : Tree 11 := .split 0 0x0 0 5 (70029626330934) box36653_6_gram102 box36653_6_gram103
private theorem box36653_6_gram101_checked : box36653_6_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram99_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram101_run box36653_6_gram101_left_eq box36653_6_gram101_right_eq box36653_6_gram102_checked box36653_6_gram103_checked

def box36653_6_gram99 : Tree 11 := .split 1 0x53a8 0 5 (44590193718657) box36653_6_gram100 box36653_6_gram101
private theorem box36653_6_gram99_checked : box36653_6_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram98_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram99_run box36653_6_gram99_left_eq box36653_6_gram99_right_eq box36653_6_gram100_checked box36653_6_gram101_checked

private def box36653_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram98_right.bind (run row36653Orientation.signs 6 0x548040515480508353a8a285))).map Grid.toRows)
private def box36653_6_gram106_run0 : Option (Grid 11) := box36653_6_gram106_run0Rows.map Grid.ofRows
private theorem box36653_6_gram106_run0_eq : (box36653_6_gram98_right.bind (run row36653Orientation.signs 6 0x548040515480508353a8a285)) = box36653_6_gram106_run0 := by decide +kernel

private theorem box36653_6_gram106_run : box36653_6_gram98_right.bind (run row36653Orientation.signs 6 0x548040515480508353a8a285) = box36653_6_gram106_run0 :=
  box36653_6_gram106_run0_eq

private def box36653_6_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram106_run0 0 0 0 5 (69647769823098) false).map Grid.toRows)
private def box36653_6_gram106_left : Option (Grid 11) := box36653_6_gram106_leftRows.map Grid.ofRows
private theorem box36653_6_gram106_left_eq : splitChild? row36653Orientation.signs box36653_6_gram106_run0 0 0 0 5 (69647769823098) false = box36653_6_gram106_left := by decide +kernel

private def box36653_6_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram106_run0 0 0 0 5 (69647769823098) true).map Grid.toRows)
private def box36653_6_gram106_right : Option (Grid 11) := box36653_6_gram106_rightRows.map Grid.ofRows
private theorem box36653_6_gram106_right_eq : splitChild? row36653Orientation.signs box36653_6_gram106_run0 0 0 0 5 (69647769823098) true = box36653_6_gram106_right := by decide +kernel

private def box36653_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram106_left.bind (run row36653Orientation.signs 8 0x541040a54085a0838053a05254a1a385a1544051548053805320))).map Grid.toRows)
private def box36653_6_gram107_run0 : Option (Grid 11) := box36653_6_gram107_run0Rows.map Grid.ofRows
private theorem box36653_6_gram107_run0_eq : (box36653_6_gram106_left.bind (run row36653Orientation.signs 8 0x541040a54085a0838053a05254a1a385a1544051548053805320)) = box36653_6_gram107_run0 := by decide +kernel

private def box36653_6_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram107_run0.bind (run row36653Orientation.signs 5 0x541040a54085a0838053))).map Grid.toRows)
private def box36653_6_gram107_run8 : Option (Grid 11) := box36653_6_gram107_run8Rows.map Grid.ofRows
private theorem box36653_6_gram107_run8_eq : (box36653_6_gram107_run0.bind (run row36653Orientation.signs 5 0x541040a54085a0838053)) = box36653_6_gram107_run8 := by decide +kernel

private theorem box36653_6_gram107_run : box36653_6_gram106_left.bind (run row36653Orientation.signs 13 0x541040a54085a0838053a05254a1a385a1544051548053805320) = box36653_6_gram107_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x541040a54085a0838053a05254a1a385a1544051548053805320 box36653_6_gram107_run0_eq (box36653_6_gram107_run8_eq)

def box36653_6_gram107 : Tree 11 := .close 13 0x541040a54085a0838053a05254a1a385a1544051548053805320
private theorem box36653_6_gram107_checked : box36653_6_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram106_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram107_run (by decide +kernel)

private def box36653_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram106_right.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a083405154a0a340a054a0834380a385a05240515380))).map Grid.toRows)
private def box36653_6_gram108_run0 : Option (Grid 11) := box36653_6_gram108_run0Rows.map Grid.ofRows
private theorem box36653_6_gram108_run0_eq : (box36653_6_gram106_right.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a083405154a0a340a054a0834380a385a05240515380)) = box36653_6_gram108_run0 := by decide +kernel

private def box36653_6_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram108_run0.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a083405154a0))).map Grid.toRows)
private def box36653_6_gram108_run8 : Option (Grid 11) := box36653_6_gram108_run8Rows.map Grid.ofRows
private theorem box36653_6_gram108_run8_eq : (box36653_6_gram108_run0.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a083405154a0)) = box36653_6_gram108_run8 := by decide +kernel

private theorem box36653_6_gram108_run : box36653_6_gram106_right.bind (run row36653Orientation.signs 16 0xa05454a1a45154a0a450a083405154a0a340a054a0834380a385a05240515380) = box36653_6_gram108_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa05454a1a45154a0a450a083405154a0a340a054a0834380a385a05240515380 box36653_6_gram108_run0_eq (box36653_6_gram108_run8_eq)

def box36653_6_gram108 : Tree 11 := .close 16 0xa05454a1a45154a0a450a083405154a0a340a054a0834380a385a05240515380
private theorem box36653_6_gram108_checked : box36653_6_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram106_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram108_run (by decide +kernel)

def box36653_6_gram106 : Tree 11 := .split 6 0x548040515480508353a8a285 0 5 (69647769823098) box36653_6_gram107 box36653_6_gram108
private theorem box36653_6_gram106_checked : box36653_6_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram98_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram106_run box36653_6_gram106_left_eq box36653_6_gram106_right_eq box36653_6_gram107_checked box36653_6_gram108_checked

def box36653_6_gram98 : Tree 11 := .split 0 0x0 5 8 (-44590193718658) box36653_6_gram99 box36653_6_gram106
private theorem box36653_6_gram98_checked : box36653_6_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram97_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram98_run box36653_6_gram98_left_eq box36653_6_gram98_right_eq box36653_6_gram99_checked box36653_6_gram106_checked

private def box36653_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram97_right.bind (run row36653Orientation.signs 5 0x40834380326060834083))).map Grid.toRows)
private def box36653_6_gram109_run0 : Option (Grid 11) := box36653_6_gram109_run0Rows.map Grid.ofRows
private theorem box36653_6_gram109_run0_eq : (box36653_6_gram97_right.bind (run row36653Orientation.signs 5 0x40834380326060834083)) = box36653_6_gram109_run0 := by decide +kernel

private theorem box36653_6_gram109_run : box36653_6_gram97_right.bind (run row36653Orientation.signs 5 0x40834380326060834083) = box36653_6_gram109_run0 :=
  box36653_6_gram109_run0_eq

private def box36653_6_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram109_run0 0 0 5 8 (-44590193718658) false).map Grid.toRows)
private def box36653_6_gram109_left : Option (Grid 11) := box36653_6_gram109_leftRows.map Grid.ofRows
private theorem box36653_6_gram109_left_eq : splitChild? row36653Orientation.signs box36653_6_gram109_run0 0 0 5 8 (-44590193718658) false = box36653_6_gram109_left := by decide +kernel

private def box36653_6_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram109_run0 0 0 5 8 (-44590193718658) true).map Grid.toRows)
private def box36653_6_gram109_right : Option (Grid 11) := box36653_6_gram109_rightRows.map Grid.ofRows
private theorem box36653_6_gram109_right_eq : splitChild? row36653Orientation.signs box36653_6_gram109_run0 0 0 5 8 (-44590193718658) true = box36653_6_gram109_right := by decide +kernel

private def box36653_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram109_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_6_gram110_run0 : Option (Grid 11) := box36653_6_gram110_run0Rows.map Grid.ofRows
private theorem box36653_6_gram110_run0_eq : (box36653_6_gram109_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_6_gram110_run0 := by decide +kernel

private theorem box36653_6_gram110_run : box36653_6_gram109_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_6_gram110_run0 :=
  box36653_6_gram110_run0_eq

private def box36653_6_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram110_run0 0 0 0 5 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram110_left : Option (Grid 11) := box36653_6_gram110_leftRows.map Grid.ofRows
private theorem box36653_6_gram110_left_eq : splitChild? row36653Orientation.signs box36653_6_gram110_run0 0 0 0 5 (44590193718657) false = box36653_6_gram110_left := by decide +kernel

private def box36653_6_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram110_run0 0 0 0 5 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram110_right : Option (Grid 11) := box36653_6_gram110_rightRows.map Grid.ofRows
private theorem box36653_6_gram110_right_eq : splitChild? row36653Orientation.signs box36653_6_gram110_run0 0 0 0 5 (44590193718657) true = box36653_6_gram110_right := by decide +kernel

private def box36653_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram110_left.bind (run row36653Orientation.signs 8 0x60536052538053a8805350212150853065305320))).map Grid.toRows)
private def box36653_6_gram111_run0 : Option (Grid 11) := box36653_6_gram111_run0Rows.map Grid.ofRows
private theorem box36653_6_gram111_run0_eq : (box36653_6_gram110_left.bind (run row36653Orientation.signs 8 0x60536052538053a8805350212150853065305320)) = box36653_6_gram111_run0 := by decide +kernel

private def box36653_6_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram111_run0.bind (run row36653Orientation.signs 2 0x60536052))).map Grid.toRows)
private def box36653_6_gram111_run8 : Option (Grid 11) := box36653_6_gram111_run8Rows.map Grid.ofRows
private theorem box36653_6_gram111_run8_eq : (box36653_6_gram111_run0.bind (run row36653Orientation.signs 2 0x60536052)) = box36653_6_gram111_run8 := by decide +kernel

private theorem box36653_6_gram111_run : box36653_6_gram110_left.bind (run row36653Orientation.signs 10 0x60536052538053a8805350212150853065305320) = box36653_6_gram111_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x60536052538053a8805350212150853065305320 box36653_6_gram111_run0_eq (box36653_6_gram111_run8_eq)

def box36653_6_gram111 : Tree 11 := .close 10 0x60536052538053a8805350212150853065305320
private theorem box36653_6_gram111_checked : box36653_6_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram110_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram111_run (by decide +kernel)

private theorem box36653_6_gram112_run : box36653_6_gram110_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram110_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram110_right

private def box36653_6_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram110_right 0 0 0 5 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram112_left : Option (Grid 11) := box36653_6_gram112_leftRows.map Grid.ofRows
private theorem box36653_6_gram112_left_eq : splitChild? row36653Orientation.signs box36653_6_gram110_right 0 0 0 5 (70029626330934) false = box36653_6_gram112_left := by decide +kernel

private def box36653_6_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram110_right 0 0 0 5 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram112_right : Option (Grid 11) := box36653_6_gram112_rightRows.map Grid.ofRows
private theorem box36653_6_gram112_right_eq : splitChild? row36653Orientation.signs box36653_6_gram110_right 0 0 0 5 (70029626330934) true = box36653_6_gram112_right := by decide +kernel

private def box36653_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram112_left.bind (run row36653Orientation.signs 3 0x531031202150))).map Grid.toRows)
private def box36653_6_gram113_run0 : Option (Grid 11) := box36653_6_gram113_run0Rows.map Grid.ofRows
private theorem box36653_6_gram113_run0_eq : (box36653_6_gram112_left.bind (run row36653Orientation.signs 3 0x531031202150)) = box36653_6_gram113_run0 := by decide +kernel

private theorem box36653_6_gram113_run : box36653_6_gram112_left.bind (run row36653Orientation.signs 3 0x531031202150) = box36653_6_gram113_run0 :=
  box36653_6_gram113_run0_eq

private def box36653_6_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram113_run0 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram113_left : Option (Grid 11) := box36653_6_gram113_leftRows.map Grid.ofRows
private theorem box36653_6_gram113_left_eq : splitChild? row36653Orientation.signs box36653_6_gram113_run0 0 0 0 8 (171787356780042) false = box36653_6_gram113_left := by decide +kernel

private def box36653_6_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram113_run0 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram113_right : Option (Grid 11) := box36653_6_gram113_rightRows.map Grid.ofRows
private theorem box36653_6_gram113_right_eq : splitChild? row36653Orientation.signs box36653_6_gram113_run0 0 0 0 8 (171787356780042) true = box36653_6_gram113_right := by decide +kernel

private def box36653_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram113_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_6_gram114_run0 : Option (Grid 11) := box36653_6_gram114_run0Rows.map Grid.ofRows
private theorem box36653_6_gram114_run0_eq : (box36653_6_gram113_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_6_gram114_run0 := by decide +kernel

private theorem box36653_6_gram114_run : box36653_6_gram113_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_6_gram114_run0 :=
  box36653_6_gram114_run0_eq

def box36653_6_gram114 : Tree 11 := .close 2 0x80535380
private theorem box36653_6_gram114_checked : box36653_6_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram113_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram114_run (by decide +kernel)

private def box36653_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram113_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_6_gram115_run0 : Option (Grid 11) := box36653_6_gram115_run0Rows.map Grid.ofRows
private theorem box36653_6_gram115_run0_eq : (box36653_6_gram113_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_6_gram115_run0 := by decide +kernel

private theorem box36653_6_gram115_run : box36653_6_gram113_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_6_gram115_run0 :=
  box36653_6_gram115_run0_eq

def box36653_6_gram115 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_6_gram115_checked : box36653_6_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram113_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram115_run (by decide +kernel)

def box36653_6_gram113 : Tree 11 := .split 3 0x531031202150 0 8 (171787356780042) box36653_6_gram114 box36653_6_gram115
private theorem box36653_6_gram113_checked : box36653_6_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram112_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram113_run box36653_6_gram113_left_eq box36653_6_gram113_right_eq box36653_6_gram114_checked box36653_6_gram115_checked

private def box36653_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram112_right.bind (run row36653Orientation.signs 5 0x53103180815282102150))).map Grid.toRows)
private def box36653_6_gram116_run0 : Option (Grid 11) := box36653_6_gram116_run0Rows.map Grid.ofRows
private theorem box36653_6_gram116_run0_eq : (box36653_6_gram112_right.bind (run row36653Orientation.signs 5 0x53103180815282102150)) = box36653_6_gram116_run0 := by decide +kernel

private theorem box36653_6_gram116_run : box36653_6_gram112_right.bind (run row36653Orientation.signs 5 0x53103180815282102150) = box36653_6_gram116_run0 :=
  box36653_6_gram116_run0_eq

private def box36653_6_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram116_run0 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram116_left : Option (Grid 11) := box36653_6_gram116_leftRows.map Grid.ofRows
private theorem box36653_6_gram116_left_eq : splitChild? row36653Orientation.signs box36653_6_gram116_run0 0 0 0 8 (171787356780042) false = box36653_6_gram116_left := by decide +kernel

private def box36653_6_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram116_run0 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram116_right : Option (Grid 11) := box36653_6_gram116_rightRows.map Grid.ofRows
private theorem box36653_6_gram116_right_eq : splitChild? row36653Orientation.signs box36653_6_gram116_run0 0 0 0 8 (171787356780042) true = box36653_6_gram116_right := by decide +kernel

private def box36653_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram116_left.bind (run row36653Orientation.signs 8 0x8350853053a8a3845083805353804380))).map Grid.toRows)
private def box36653_6_gram117_run0 : Option (Grid 11) := box36653_6_gram117_run0Rows.map Grid.ofRows
private theorem box36653_6_gram117_run0_eq : (box36653_6_gram116_left.bind (run row36653Orientation.signs 8 0x8350853053a8a3845083805353804380)) = box36653_6_gram117_run0 := by decide +kernel

private theorem box36653_6_gram117_run : box36653_6_gram116_left.bind (run row36653Orientation.signs 8 0x8350853053a8a3845083805353804380) = box36653_6_gram117_run0 :=
  box36653_6_gram117_run0_eq

def box36653_6_gram117 : Tree 11 := .close 8 0x8350853053a8a3845083805353804380
private theorem box36653_6_gram117_checked : box36653_6_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram116_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram117_run (by decide +kernel)

private def box36653_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram116_right.bind (run row36653Orientation.signs 8 0x8350853053a8a34253804380531042104286a2854083438031808210))).map Grid.toRows)
private def box36653_6_gram118_run0 : Option (Grid 11) := box36653_6_gram118_run0Rows.map Grid.ofRows
private theorem box36653_6_gram118_run0_eq : (box36653_6_gram116_right.bind (run row36653Orientation.signs 8 0x8350853053a8a34253804380531042104286a2854083438031808210)) = box36653_6_gram118_run0 := by decide +kernel

private def box36653_6_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram118_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a34253804380))).map Grid.toRows)
private def box36653_6_gram118_run8 : Option (Grid 11) := box36653_6_gram118_run8Rows.map Grid.ofRows
private theorem box36653_6_gram118_run8_eq : (box36653_6_gram118_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a34253804380)) = box36653_6_gram118_run8 := by decide +kernel

private theorem box36653_6_gram118_run : box36653_6_gram116_right.bind (run row36653Orientation.signs 14 0x8350853053a8a34253804380531042104286a2854083438031808210) = box36653_6_gram118_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x8350853053a8a34253804380531042104286a2854083438031808210 box36653_6_gram118_run0_eq (box36653_6_gram118_run8_eq)

def box36653_6_gram118 : Tree 11 := .close 14 0x8350853053a8a34253804380531042104286a2854083438031808210
private theorem box36653_6_gram118_checked : box36653_6_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram116_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram118_run (by decide +kernel)

def box36653_6_gram116 : Tree 11 := .split 5 0x53103180815282102150 0 8 (171787356780042) box36653_6_gram117 box36653_6_gram118
private theorem box36653_6_gram116_checked : box36653_6_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram112_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram116_run box36653_6_gram116_left_eq box36653_6_gram116_right_eq box36653_6_gram117_checked box36653_6_gram118_checked

def box36653_6_gram112 : Tree 11 := .split 0 0x0 0 5 (70029626330934) box36653_6_gram113 box36653_6_gram116
private theorem box36653_6_gram112_checked : box36653_6_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram110_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram112_run box36653_6_gram112_left_eq box36653_6_gram112_right_eq box36653_6_gram113_checked box36653_6_gram116_checked

def box36653_6_gram110 : Tree 11 := .split 1 0x53a8 0 5 (44590193718657) box36653_6_gram111 box36653_6_gram112
private theorem box36653_6_gram110_checked : box36653_6_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram109_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram110_run box36653_6_gram110_left_eq box36653_6_gram110_right_eq box36653_6_gram111_checked box36653_6_gram112_checked

private def box36653_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram109_right.bind (run row36653Orientation.signs 8 0x318050838152532082108152821053a8))).map Grid.toRows)
private def box36653_6_gram119_run0 : Option (Grid 11) := box36653_6_gram119_run0Rows.map Grid.ofRows
private theorem box36653_6_gram119_run0_eq : (box36653_6_gram109_right.bind (run row36653Orientation.signs 8 0x318050838152532082108152821053a8)) = box36653_6_gram119_run0 := by decide +kernel

private theorem box36653_6_gram119_run : box36653_6_gram109_right.bind (run row36653Orientation.signs 8 0x318050838152532082108152821053a8) = box36653_6_gram119_run0 :=
  box36653_6_gram119_run0_eq

private def box36653_6_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram119_run0 0 0 0 5 (58848729245750) false).map Grid.toRows)
private def box36653_6_gram119_left : Option (Grid 11) := box36653_6_gram119_leftRows.map Grid.ofRows
private theorem box36653_6_gram119_left_eq : splitChild? row36653Orientation.signs box36653_6_gram119_run0 0 0 0 5 (58848729245750) false = box36653_6_gram119_left := by decide +kernel

private def box36653_6_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram119_run0 0 0 0 5 (58848729245750) true).map Grid.toRows)
private def box36653_6_gram119_right : Option (Grid 11) := box36653_6_gram119_rightRows.map Grid.ofRows
private theorem box36653_6_gram119_right_eq : splitChild? row36653Orientation.signs box36653_6_gram119_run0 0 0 0 5 (58848729245750) true = box36653_6_gram119_right := by decide +kernel

private def box36653_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram119_left.bind (run row36653Orientation.signs 3 0x805353805310))).map Grid.toRows)
private def box36653_6_gram120_run0 : Option (Grid 11) := box36653_6_gram120_run0Rows.map Grid.ofRows
private theorem box36653_6_gram120_run0_eq : (box36653_6_gram119_left.bind (run row36653Orientation.signs 3 0x805353805310)) = box36653_6_gram120_run0 := by decide +kernel

private theorem box36653_6_gram120_run : box36653_6_gram119_left.bind (run row36653Orientation.signs 3 0x805353805310) = box36653_6_gram120_run0 :=
  box36653_6_gram120_run0_eq

def box36653_6_gram120 : Tree 11 := .close 3 0x805353805310
private theorem box36653_6_gram120_checked : box36653_6_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram119_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram120_run (by decide +kernel)

private theorem box36653_6_gram121_run : box36653_6_gram119_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram119_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram119_right

private def box36653_6_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram119_right 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram121_left : Option (Grid 11) := box36653_6_gram121_leftRows.map Grid.ofRows
private theorem box36653_6_gram121_left_eq : splitChild? row36653Orientation.signs box36653_6_gram119_right 0 0 0 8 (171787356780042) false = box36653_6_gram121_left := by decide +kernel

private def box36653_6_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram119_right 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram121_right : Option (Grid 11) := box36653_6_gram121_rightRows.map Grid.ofRows
private theorem box36653_6_gram121_right_eq : splitChild? row36653Orientation.signs box36653_6_gram119_right 0 0 0 8 (171787356780042) true = box36653_6_gram121_right := by decide +kernel

private def box36653_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram121_left.bind (run row36653Orientation.signs 8 0xa054a04340515480438085305410a385a083508340834051548053804380))).map Grid.toRows)
private def box36653_6_gram122_run0 : Option (Grid 11) := box36653_6_gram122_run0Rows.map Grid.ofRows
private theorem box36653_6_gram122_run0_eq : (box36653_6_gram121_left.bind (run row36653Orientation.signs 8 0xa054a04340515480438085305410a385a083508340834051548053804380)) = box36653_6_gram122_run0 := by decide +kernel

private def box36653_6_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram122_run0.bind (run row36653Orientation.signs 7 0xa054a04340515480438085305410))).map Grid.toRows)
private def box36653_6_gram122_run8 : Option (Grid 11) := box36653_6_gram122_run8Rows.map Grid.ofRows
private theorem box36653_6_gram122_run8_eq : (box36653_6_gram122_run0.bind (run row36653Orientation.signs 7 0xa054a04340515480438085305410)) = box36653_6_gram122_run8 := by decide +kernel

private theorem box36653_6_gram122_run : box36653_6_gram121_left.bind (run row36653Orientation.signs 15 0xa054a04340515480438085305410a385a083508340834051548053804380) = box36653_6_gram122_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa054a04340515480438085305410a385a083508340834051548053804380 box36653_6_gram122_run0_eq (box36653_6_gram122_run8_eq)

def box36653_6_gram122 : Tree 11 := .close 15 0xa054a04340515480438085305410a385a083508340834051548053804380
private theorem box36653_6_gram122_checked : box36653_6_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram121_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram122_run (by decide +kernel)

private def box36653_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram121_right.bind (run row36653Orientation.signs 8 0x4083805340534051504154a05480438054104085a054a0834083a05243805410a385a28550834083405154805380438040834380))).map Grid.toRows)
private def box36653_6_gram123_run0 : Option (Grid 11) := box36653_6_gram123_run0Rows.map Grid.ofRows
private theorem box36653_6_gram123_run0_eq : (box36653_6_gram121_right.bind (run row36653Orientation.signs 8 0x4083805340534051504154a05480438054104085a054a0834083a05243805410a385a28550834083405154805380438040834380)) = box36653_6_gram123_run0 := by decide +kernel

private def box36653_6_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram123_run0.bind (run row36653Orientation.signs 8 0x4083805340534051504154a05480438054104085a054a0834083a05243805410a385a285))).map Grid.toRows)
private def box36653_6_gram123_run8 : Option (Grid 11) := box36653_6_gram123_run8Rows.map Grid.ofRows
private theorem box36653_6_gram123_run8_eq : (box36653_6_gram123_run0.bind (run row36653Orientation.signs 8 0x4083805340534051504154a05480438054104085a054a0834083a05243805410a385a285)) = box36653_6_gram123_run8 := by decide +kernel

private def box36653_6_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram123_run8.bind (run row36653Orientation.signs 8 0x4083805340534051504154a05480438054104085))).map Grid.toRows)
private def box36653_6_gram123_run16 : Option (Grid 11) := box36653_6_gram123_run16Rows.map Grid.ofRows
private theorem box36653_6_gram123_run16_eq : (box36653_6_gram123_run8.bind (run row36653Orientation.signs 8 0x4083805340534051504154a05480438054104085)) = box36653_6_gram123_run16 := by decide +kernel

private def box36653_6_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram123_run16.bind (run row36653Orientation.signs 2 0x40838053))).map Grid.toRows)
private def box36653_6_gram123_run24 : Option (Grid 11) := box36653_6_gram123_run24Rows.map Grid.ofRows
private theorem box36653_6_gram123_run24_eq : (box36653_6_gram123_run16.bind (run row36653Orientation.signs 2 0x40838053)) = box36653_6_gram123_run24 := by decide +kernel

private theorem box36653_6_gram123_run : box36653_6_gram121_right.bind (run row36653Orientation.signs 26 0x4083805340534051504154a05480438054104085a054a0834083a05243805410a385a28550834083405154805380438040834380) = box36653_6_gram123_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x4083805340534051504154a05480438054104085a054a0834083a05243805410a385a28550834083405154805380438040834380 box36653_6_gram123_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x4083805340534051504154a05480438054104085a054a0834083a05243805410a385a285 box36653_6_gram123_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x4083805340534051504154a05480438054104085 box36653_6_gram123_run16_eq (box36653_6_gram123_run24_eq)))

def box36653_6_gram123 : Tree 11 := .close 26 0x4083805340534051504154a05480438054104085a054a0834083a05243805410a385a28550834083405154805380438040834380
private theorem box36653_6_gram123_checked : box36653_6_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram121_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram123_run (by decide +kernel)

def box36653_6_gram121 : Tree 11 := .split 0 0x0 0 8 (171787356780042) box36653_6_gram122 box36653_6_gram123
private theorem box36653_6_gram121_checked : box36653_6_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram119_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram121_run box36653_6_gram121_left_eq box36653_6_gram121_right_eq box36653_6_gram122_checked box36653_6_gram123_checked

def box36653_6_gram119 : Tree 11 := .split 8 0x318050838152532082108152821053a8 0 5 (58848729245750) box36653_6_gram120 box36653_6_gram121
private theorem box36653_6_gram119_checked : box36653_6_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram109_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram119_run box36653_6_gram119_left_eq box36653_6_gram119_right_eq box36653_6_gram120_checked box36653_6_gram121_checked

def box36653_6_gram109 : Tree 11 := .split 5 0x40834380326060834083 5 8 (-44590193718658) box36653_6_gram110 box36653_6_gram119
private theorem box36653_6_gram109_checked : box36653_6_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram97_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram109_run box36653_6_gram109_left_eq box36653_6_gram109_right_eq box36653_6_gram110_checked box36653_6_gram119_checked

def box36653_6_gram97 : Tree 11 := .split 0 0x0 0 8 (146347924167765) box36653_6_gram98 box36653_6_gram109
private theorem box36653_6_gram97_checked : box36653_6_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram97_run box36653_6_gram97_left_eq box36653_6_gram97_right_eq box36653_6_gram98_checked box36653_6_gram109_checked

def box36653_6_gram43 : Tree 11 := .split 0 0x0 5 8 (-95469058943212) box36653_6_gram44 box36653_6_gram97
theorem box36653_6_gram43_checked : box36653_6_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram43_run box36653_6_gram43_left_eq box36653_6_gram43_right_eq box36653_6_gram44_checked box36653_6_gram97_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
