module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram687_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_12_gram779_run0 : Option (Grid 11) := box36647_12_gram779_run0Rows.map Grid.ofRows
private theorem box36647_12_gram779_run0_eq : (box36647_12_gram687_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_12_gram779_run0 := by decide +kernel

private theorem box36647_12_gram779_run : box36647_12_gram687_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_12_gram779_run0 :=
  box36647_12_gram779_run0_eq

private def box36647_12_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram779_run0 0 0 5 6 (50680265935300) false).map Grid.toRows)
private def box36647_12_gram779_left : Option (Grid 11) := box36647_12_gram779_leftRows.map Grid.ofRows
private theorem box36647_12_gram779_left_eq : splitChild? row36647Orientation.signs box36647_12_gram779_run0 0 0 5 6 (50680265935300) false = box36647_12_gram779_left := by decide +kernel

private def box36647_12_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram779_run0 0 0 5 6 (50680265935300) true).map Grid.toRows)
private def box36647_12_gram779_right : Option (Grid 11) := box36647_12_gram779_rightRows.map Grid.ofRows
private theorem box36647_12_gram779_right_eq : splitChild? row36647Orientation.signs box36647_12_gram779_run0 0 0 5 6 (50680265935300) true = box36647_12_gram779_right := by decide +kernel

private def box36647_12_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram779_left.bind (run row36647Orientation.signs 2 0xa26561a5))).map Grid.toRows)
private def box36647_12_gram780_run0 : Option (Grid 11) := box36647_12_gram780_run0Rows.map Grid.ofRows
private theorem box36647_12_gram780_run0_eq : (box36647_12_gram779_left.bind (run row36647Orientation.signs 2 0xa26561a5)) = box36647_12_gram780_run0 := by decide +kernel

private theorem box36647_12_gram780_run : box36647_12_gram779_left.bind (run row36647Orientation.signs 2 0xa26561a5) = box36647_12_gram780_run0 :=
  box36647_12_gram780_run0_eq

private def box36647_12_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram780_run0 0 0 4 5 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram780_left : Option (Grid 11) := box36647_12_gram780_leftRows.map Grid.ofRows
private theorem box36647_12_gram780_left_eq : splitChild? row36647Orientation.signs box36647_12_gram780_run0 0 0 4 5 (125243122861795) false = box36647_12_gram780_left := by decide +kernel

private def box36647_12_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram780_run0 0 0 4 5 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram780_right : Option (Grid 11) := box36647_12_gram780_rightRows.map Grid.ofRows
private theorem box36647_12_gram780_right_eq : splitChild? row36647Orientation.signs box36647_12_gram780_run0 0 0 4 5 (125243122861795) true = box36647_12_gram780_right := by decide +kernel

private def box36647_12_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram780_left.bind (run row36647Orientation.signs 4 0x61949164615465a2))).map Grid.toRows)
private def box36647_12_gram781_run0 : Option (Grid 11) := box36647_12_gram781_run0Rows.map Grid.ofRows
private theorem box36647_12_gram781_run0_eq : (box36647_12_gram780_left.bind (run row36647Orientation.signs 4 0x61949164615465a2)) = box36647_12_gram781_run0 := by decide +kernel

private theorem box36647_12_gram781_run : box36647_12_gram780_left.bind (run row36647Orientation.signs 4 0x61949164615465a2) = box36647_12_gram781_run0 :=
  box36647_12_gram781_run0_eq

def box36647_12_gram781 : Tree 11 := .close 4 0x61949164615465a2
private theorem box36647_12_gram781_checked : box36647_12_gram781.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram780_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram781_run (by decide +kernel)

private def box36647_12_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram780_right.bind (run row36647Orientation.signs 4 0x61949164615465a2))).map Grid.toRows)
private def box36647_12_gram782_run0 : Option (Grid 11) := box36647_12_gram782_run0Rows.map Grid.ofRows
private theorem box36647_12_gram782_run0_eq : (box36647_12_gram780_right.bind (run row36647Orientation.signs 4 0x61949164615465a2)) = box36647_12_gram782_run0 := by decide +kernel

private theorem box36647_12_gram782_run : box36647_12_gram780_right.bind (run row36647Orientation.signs 4 0x61949164615465a2) = box36647_12_gram782_run0 :=
  box36647_12_gram782_run0_eq

def box36647_12_gram782 : Tree 11 := .close 4 0x61949164615465a2
private theorem box36647_12_gram782_checked : box36647_12_gram782.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram780_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram782_run (by decide +kernel)

def box36647_12_gram780 : Tree 11 := .split 2 0xa26561a5 4 5 (125243122861795) box36647_12_gram781 box36647_12_gram782
private theorem box36647_12_gram780_checked : box36647_12_gram780.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram779_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram780_run box36647_12_gram780_left_eq box36647_12_gram780_right_eq box36647_12_gram781_checked box36647_12_gram782_checked

private def box36647_12_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram779_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_12_gram783_run0 : Option (Grid 11) := box36647_12_gram783_run0Rows.map Grid.ofRows
private theorem box36647_12_gram783_run0_eq : (box36647_12_gram779_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_12_gram783_run0 := by decide +kernel

private theorem box36647_12_gram783_run : box36647_12_gram779_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_12_gram783_run0 :=
  box36647_12_gram783_run0_eq

private def box36647_12_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram783_run0 0 0 4 5 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram783_left : Option (Grid 11) := box36647_12_gram783_leftRows.map Grid.ofRows
private theorem box36647_12_gram783_left_eq : splitChild? row36647Orientation.signs box36647_12_gram783_run0 0 0 4 5 (125243122861795) false = box36647_12_gram783_left := by decide +kernel

private def box36647_12_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram783_run0 0 0 4 5 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram783_right : Option (Grid 11) := box36647_12_gram783_rightRows.map Grid.ofRows
private theorem box36647_12_gram783_right_eq : splitChild? row36647Orientation.signs box36647_12_gram783_run0 0 0 4 5 (125243122861795) true = box36647_12_gram783_right := by decide +kernel

private def box36647_12_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram783_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_12_gram784_run0 : Option (Grid 11) := box36647_12_gram784_run0Rows.map Grid.ofRows
private theorem box36647_12_gram784_run0_eq : (box36647_12_gram783_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_12_gram784_run0 := by decide +kernel

private theorem box36647_12_gram784_run : box36647_12_gram783_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_12_gram784_run0 :=
  box36647_12_gram784_run0_eq

private def box36647_12_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram784_run0 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram784_left : Option (Grid 11) := box36647_12_gram784_leftRows.map Grid.ofRows
private theorem box36647_12_gram784_left_eq : splitChild? row36647Orientation.signs box36647_12_gram784_run0 0 0 4 6 (-125243122861796) false = box36647_12_gram784_left := by decide +kernel

private def box36647_12_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram784_run0 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram784_right : Option (Grid 11) := box36647_12_gram784_rightRows.map Grid.ofRows
private theorem box36647_12_gram784_right_eq : splitChild? row36647Orientation.signs box36647_12_gram784_run0 0 0 4 6 (-125243122861796) true = box36647_12_gram784_right := by decide +kernel

private def box36647_12_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram784_left.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_12_gram785_run0 : Option (Grid 11) := box36647_12_gram785_run0Rows.map Grid.ofRows
private theorem box36647_12_gram785_run0_eq : (box36647_12_gram784_left.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_12_gram785_run0 := by decide +kernel

private theorem box36647_12_gram785_run : box36647_12_gram784_left.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_12_gram785_run0 :=
  box36647_12_gram785_run0_eq

private def box36647_12_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram785_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram785_left : Option (Grid 11) := box36647_12_gram785_leftRows.map Grid.ofRows
private theorem box36647_12_gram785_left_eq : splitChild? row36647Orientation.signs box36647_12_gram785_run0 0 0 5 6 (75534551577465) false = box36647_12_gram785_left := by decide +kernel

private def box36647_12_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram785_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram785_right : Option (Grid 11) := box36647_12_gram785_rightRows.map Grid.ofRows
private theorem box36647_12_gram785_right_eq : splitChild? row36647Orientation.signs box36647_12_gram785_run0 0 0 5 6 (75534551577465) true = box36647_12_gram785_right := by decide +kernel

private def box36647_12_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram785_left.bind (run row36647Orientation.signs 5 0x5462425121a642656152))).map Grid.toRows)
private def box36647_12_gram786_run0 : Option (Grid 11) := box36647_12_gram786_run0Rows.map Grid.ofRows
private theorem box36647_12_gram786_run0_eq : (box36647_12_gram785_left.bind (run row36647Orientation.signs 5 0x5462425121a642656152)) = box36647_12_gram786_run0 := by decide +kernel

private theorem box36647_12_gram786_run : box36647_12_gram785_left.bind (run row36647Orientation.signs 5 0x5462425121a642656152) = box36647_12_gram786_run0 :=
  box36647_12_gram786_run0_eq

def box36647_12_gram786 : Tree 11 := .close 5 0x5462425121a642656152
private theorem box36647_12_gram786_checked : box36647_12_gram786.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram785_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram786_run (by decide +kernel)

private def box36647_12_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram785_right.bind (run row36647Orientation.signs 5 0x6542425142a621a6a265))).map Grid.toRows)
private def box36647_12_gram787_run0 : Option (Grid 11) := box36647_12_gram787_run0Rows.map Grid.ofRows
private theorem box36647_12_gram787_run0_eq : (box36647_12_gram785_right.bind (run row36647Orientation.signs 5 0x6542425142a621a6a265)) = box36647_12_gram787_run0 := by decide +kernel

private theorem box36647_12_gram787_run : box36647_12_gram785_right.bind (run row36647Orientation.signs 5 0x6542425142a621a6a265) = box36647_12_gram787_run0 :=
  box36647_12_gram787_run0_eq

def box36647_12_gram787 : Tree 11 := .close 5 0x6542425142a621a6a265
private theorem box36647_12_gram787_checked : box36647_12_gram787.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram785_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram787_run (by decide +kernel)

def box36647_12_gram785 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (75534551577465) box36647_12_gram786 box36647_12_gram787
private theorem box36647_12_gram785_checked : box36647_12_gram785.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram784_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram785_run box36647_12_gram785_left_eq box36647_12_gram785_right_eq box36647_12_gram786_checked box36647_12_gram787_checked

private def box36647_12_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram784_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194))).map Grid.toRows)
private def box36647_12_gram788_run0 : Option (Grid 11) := box36647_12_gram788_run0Rows.map Grid.ofRows
private theorem box36647_12_gram788_run0_eq : (box36647_12_gram784_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194)) = box36647_12_gram788_run0 := by decide +kernel

private theorem box36647_12_gram788_run : box36647_12_gram784_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194) = box36647_12_gram788_run0 :=
  box36647_12_gram788_run0_eq

def box36647_12_gram788 : Tree 11 := .close 6 0x54626542425142a621a66194
private theorem box36647_12_gram788_checked : box36647_12_gram788.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram784_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram788_run (by decide +kernel)

def box36647_12_gram784 : Tree 11 := .split 1 0x9154 4 6 (-125243122861796) box36647_12_gram785 box36647_12_gram788
private theorem box36647_12_gram784_checked : box36647_12_gram784.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram783_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram784_run box36647_12_gram784_left_eq box36647_12_gram784_right_eq box36647_12_gram785_checked box36647_12_gram788_checked

private def box36647_12_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram783_right.bind (run row36647Orientation.signs 6 0x21a6615221a661949154a451))).map Grid.toRows)
private def box36647_12_gram789_run0 : Option (Grid 11) := box36647_12_gram789_run0Rows.map Grid.ofRows
private theorem box36647_12_gram789_run0_eq : (box36647_12_gram783_right.bind (run row36647Orientation.signs 6 0x21a6615221a661949154a451)) = box36647_12_gram789_run0 := by decide +kernel

private theorem box36647_12_gram789_run : box36647_12_gram783_right.bind (run row36647Orientation.signs 6 0x21a6615221a661949154a451) = box36647_12_gram789_run0 :=
  box36647_12_gram789_run0_eq

private def box36647_12_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram789_run0 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram789_left : Option (Grid 11) := box36647_12_gram789_leftRows.map Grid.ofRows
private theorem box36647_12_gram789_left_eq : splitChild? row36647Orientation.signs box36647_12_gram789_run0 0 0 4 6 (-125243122861796) false = box36647_12_gram789_left := by decide +kernel

private def box36647_12_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram789_run0 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram789_right : Option (Grid 11) := box36647_12_gram789_rightRows.map Grid.ofRows
private theorem box36647_12_gram789_right_eq : splitChild? row36647Orientation.signs box36647_12_gram789_run0 0 0 4 6 (-125243122861796) true = box36647_12_gram789_right := by decide +kernel

private def box36647_12_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram789_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_12_gram790_run0 : Option (Grid 11) := box36647_12_gram790_run0Rows.map Grid.ofRows
private theorem box36647_12_gram790_run0_eq : (box36647_12_gram789_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_12_gram790_run0 := by decide +kernel

private theorem box36647_12_gram790_run : box36647_12_gram789_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_12_gram790_run0 :=
  box36647_12_gram790_run0_eq

private def box36647_12_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram790_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram790_left : Option (Grid 11) := box36647_12_gram790_leftRows.map Grid.ofRows
private theorem box36647_12_gram790_left_eq : splitChild? row36647Orientation.signs box36647_12_gram790_run0 0 0 5 6 (75534551577465) false = box36647_12_gram790_left := by decide +kernel

private def box36647_12_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram790_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram790_right : Option (Grid 11) := box36647_12_gram790_rightRows.map Grid.ofRows
private theorem box36647_12_gram790_right_eq : splitChild? row36647Orientation.signs box36647_12_gram790_run0 0 0 5 6 (75534551577465) true = box36647_12_gram790_right := by decide +kernel

private def box36647_12_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram790_left.bind (run row36647Orientation.signs 8 0x51646154546261526542425121a6a26542656152))).map Grid.toRows)
private def box36647_12_gram791_run0 : Option (Grid 11) := box36647_12_gram791_run0Rows.map Grid.ofRows
private theorem box36647_12_gram791_run0_eq : (box36647_12_gram790_left.bind (run row36647Orientation.signs 8 0x51646154546261526542425121a6a26542656152)) = box36647_12_gram791_run0 := by decide +kernel

private def box36647_12_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram791_run0.bind (run row36647Orientation.signs 2 0x51646154))).map Grid.toRows)
private def box36647_12_gram791_run8 : Option (Grid 11) := box36647_12_gram791_run8Rows.map Grid.ofRows
private theorem box36647_12_gram791_run8_eq : (box36647_12_gram791_run0.bind (run row36647Orientation.signs 2 0x51646154)) = box36647_12_gram791_run8 := by decide +kernel

private theorem box36647_12_gram791_run : box36647_12_gram790_left.bind (run row36647Orientation.signs 10 0x51646154546261526542425121a6a26542656152) = box36647_12_gram791_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x51646154546261526542425121a6a26542656152 box36647_12_gram791_run0_eq (box36647_12_gram791_run8_eq)

def box36647_12_gram791 : Tree 11 := .close 10 0x51646154546261526542425121a6a26542656152
private theorem box36647_12_gram791_checked : box36647_12_gram791.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram790_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram791_run (by decide +kernel)

private def box36647_12_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram790_right.bind (run row36647Orientation.signs 8 0x425142a6a465a26521546542425142a621a6a465a265))).map Grid.toRows)
private def box36647_12_gram792_run0 : Option (Grid 11) := box36647_12_gram792_run0Rows.map Grid.ofRows
private theorem box36647_12_gram792_run0_eq : (box36647_12_gram790_right.bind (run row36647Orientation.signs 8 0x425142a6a465a26521546542425142a621a6a465a265)) = box36647_12_gram792_run0 := by decide +kernel

private def box36647_12_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram792_run0.bind (run row36647Orientation.signs 3 0x425142a6a465))).map Grid.toRows)
private def box36647_12_gram792_run8 : Option (Grid 11) := box36647_12_gram792_run8Rows.map Grid.ofRows
private theorem box36647_12_gram792_run8_eq : (box36647_12_gram792_run0.bind (run row36647Orientation.signs 3 0x425142a6a465)) = box36647_12_gram792_run8 := by decide +kernel

private theorem box36647_12_gram792_run : box36647_12_gram790_right.bind (run row36647Orientation.signs 11 0x425142a6a465a26521546542425142a621a6a465a265) = box36647_12_gram792_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x425142a6a465a26521546542425142a621a6a465a265 box36647_12_gram792_run0_eq (box36647_12_gram792_run8_eq)

def box36647_12_gram792 : Tree 11 := .close 11 0x425142a6a465a26521546542425142a621a6a465a265
private theorem box36647_12_gram792_checked : box36647_12_gram792.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram790_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram792_run (by decide +kernel)

def box36647_12_gram790 : Tree 11 := .split 1 0x42a6 5 6 (75534551577465) box36647_12_gram791 box36647_12_gram792
private theorem box36647_12_gram790_checked : box36647_12_gram790.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram789_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram790_run box36647_12_gram790_left_eq box36647_12_gram790_right_eq box36647_12_gram791_checked box36647_12_gram792_checked

private def box36647_12_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram789_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194))).map Grid.toRows)
private def box36647_12_gram793_run0 : Option (Grid 11) := box36647_12_gram793_run0Rows.map Grid.ofRows
private theorem box36647_12_gram793_run0_eq : (box36647_12_gram789_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194)) = box36647_12_gram793_run0 := by decide +kernel

private theorem box36647_12_gram793_run : box36647_12_gram789_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194) = box36647_12_gram793_run0 :=
  box36647_12_gram793_run0_eq

def box36647_12_gram793 : Tree 11 := .close 5 0x6542425142a621a66194
private theorem box36647_12_gram793_checked : box36647_12_gram793.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram789_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram793_run (by decide +kernel)

def box36647_12_gram789 : Tree 11 := .split 6 0x21a6615221a661949154a451 4 6 (-125243122861796) box36647_12_gram790 box36647_12_gram793
private theorem box36647_12_gram789_checked : box36647_12_gram789.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram783_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram789_run box36647_12_gram789_left_eq box36647_12_gram789_right_eq box36647_12_gram790_checked box36647_12_gram793_checked

def box36647_12_gram783 : Tree 11 := .split 1 0xa265 4 5 (125243122861795) box36647_12_gram784 box36647_12_gram789
private theorem box36647_12_gram783_checked : box36647_12_gram783.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram779_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram783_run box36647_12_gram783_left_eq box36647_12_gram783_right_eq box36647_12_gram784_checked box36647_12_gram789_checked

def box36647_12_gram779 : Tree 11 := .split 1 0x6194 5 6 (50680265935300) box36647_12_gram780 box36647_12_gram783
theorem box36647_12_gram779_checked : box36647_12_gram779.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram687_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram779_run box36647_12_gram779_left_eq box36647_12_gram779_right_eq box36647_12_gram780_checked box36647_12_gram783_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
