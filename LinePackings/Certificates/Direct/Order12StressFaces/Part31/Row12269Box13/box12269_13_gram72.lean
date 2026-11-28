module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box13.Bounds

/-! # Gram checks for row 12269 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12269_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_13_gram72_run0 : Option (Grid 12) := box12269_13_gram72_run0Rows.map Grid.ofRows
private theorem box12269_13_gram72_run0_eq : (box12269_13_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_13_gram72_run0 := by decide +kernel

private theorem box12269_13_gram72_run : box12269_13_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_13_gram72_run0 :=
  box12269_13_gram72_run0_eq

private def box12269_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram72_run0 0 0 2 3 (91611540871397) false).map Grid.toRows)
private def box12269_13_gram72_left : Option (Grid 12) := box12269_13_gram72_leftRows.map Grid.ofRows
private theorem box12269_13_gram72_left_eq : splitChild? row12269Orientation.signs box12269_13_gram72_run0 0 0 2 3 (91611540871397) false = box12269_13_gram72_left := by decide +kernel

private def box12269_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram72_run0 0 0 2 3 (91611540871397) true).map Grid.toRows)
private def box12269_13_gram72_right : Option (Grid 12) := box12269_13_gram72_rightRows.map Grid.ofRows
private theorem box12269_13_gram72_right_eq : splitChild? row12269Orientation.signs box12269_13_gram72_run0 0 0 2 3 (91611540871397) true = box12269_13_gram72_right := by decide +kernel

private theorem box12269_13_gram73_run : box12269_13_gram72_left.bind (run row12269Orientation.signs 0 0x0) = box12269_13_gram72_left :=
  run_from_zero row12269Orientation.signs 0 box12269_13_gram72_left

private def box12269_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram72_left 0 0 2 8 (-91611540559708) false).map Grid.toRows)
private def box12269_13_gram73_left : Option (Grid 12) := box12269_13_gram73_leftRows.map Grid.ofRows
private theorem box12269_13_gram73_left_eq : splitChild? row12269Orientation.signs box12269_13_gram72_left 0 0 2 8 (-91611540559708) false = box12269_13_gram73_left := by decide +kernel

private def box12269_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram72_left 0 0 2 8 (-91611540559708) true).map Grid.toRows)
private def box12269_13_gram73_right : Option (Grid 12) := box12269_13_gram73_rightRows.map Grid.ofRows
private theorem box12269_13_gram73_right_eq : splitChild? row12269Orientation.signs box12269_13_gram72_left 0 0 2 8 (-91611540559708) true = box12269_13_gram73_right := by decide +kernel

private def box12269_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram73_left.bind (run row12269Orientation.signs 32 0x327672b1b1828130816280628632b13261322130612032b8b386b682863232b8b38682b5b285b183b68281628632613260322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582))).map Grid.toRows)
private def box12269_13_gram74_run0 : Option (Grid 12) := box12269_13_gram74_run0Rows.map Grid.ofRows
private theorem box12269_13_gram74_run0_eq : (box12269_13_gram73_left.bind (run row12269Orientation.signs 32 0x327672b1b1828130816280628632b13261322130612032b8b386b682863232b8b38682b5b285b183b68281628632613260322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582)) = box12269_13_gram74_run0 := by decide +kernel

private def box12269_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram74_run0.bind (run row12269Orientation.signs 14 0x327672b1b1828130816280628632b13261322130612032b8b386b682))).map Grid.toRows)
private def box12269_13_gram74_run32 : Option (Grid 12) := box12269_13_gram74_run32Rows.map Grid.ofRows
private theorem box12269_13_gram74_run32_eq : (box12269_13_gram74_run0.bind (run row12269Orientation.signs 14 0x327672b1b1828130816280628632b13261322130612032b8b386b682)) = box12269_13_gram74_run32 := by decide +kernel

private theorem box12269_13_gram74_run : box12269_13_gram73_left.bind (run row12269Orientation.signs 46 0x327672b1b1828130816280628632b13261322130612032b8b386b682863232b8b38682b5b285b183b68281628632613260322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582) = box12269_13_gram74_run32 :=
  run_from_eq row12269Orientation.signs 32 14 0x327672b1b1828130816280628632b13261322130612032b8b386b682863232b8b38682b5b285b183b68281628632613260322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582 box12269_13_gram74_run0_eq (box12269_13_gram74_run32_eq)

def box12269_13_gram74 : Tree 12 := .close 46 0x327672b1b1828130816280628632b13261322130612032b8b386b682863232b8b38682b5b285b183b68281628632613260322130612032b8b38682b5b285b6828632213032b8b38682b5b285b682863282b5b285b65282b5b2856582
private theorem box12269_13_gram74_checked : box12269_13_gram74.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram74_run (by decide +kernel)

private theorem box12269_13_gram75_run : box12269_13_gram73_right.bind (run row12269Orientation.signs 0 0x0) = box12269_13_gram73_right :=
  run_from_zero row12269Orientation.signs 0 box12269_13_gram73_right

private def box12269_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram73_right 0 0 3 6 (163640562402261) false).map Grid.toRows)
private def box12269_13_gram75_left : Option (Grid 12) := box12269_13_gram75_leftRows.map Grid.ofRows
private theorem box12269_13_gram75_left_eq : splitChild? row12269Orientation.signs box12269_13_gram73_right 0 0 3 6 (163640562402261) false = box12269_13_gram75_left := by decide +kernel

private def box12269_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram73_right 0 0 3 6 (163640562402261) true).map Grid.toRows)
private def box12269_13_gram75_right : Option (Grid 12) := box12269_13_gram75_rightRows.map Grid.ofRows
private theorem box12269_13_gram75_right_eq : splitChild? row12269Orientation.signs box12269_13_gram73_right 0 0 3 6 (163640562402261) true = box12269_13_gram75_right := by decide +kernel

private def box12269_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram75_left.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_13_gram76_run0 : Option (Grid 12) := box12269_13_gram76_run0Rows.map Grid.ofRows
private theorem box12269_13_gram76_run0_eq : (box12269_13_gram75_left.bind (run row12269Orientation.signs 1 0x6130)) = box12269_13_gram76_run0 := by decide +kernel

private theorem box12269_13_gram76_run : box12269_13_gram75_left.bind (run row12269Orientation.signs 1 0x6130) = box12269_13_gram76_run0 :=
  box12269_13_gram76_run0_eq

private def box12269_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram76_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box12269_13_gram76_left : Option (Grid 12) := box12269_13_gram76_leftRows.map Grid.ofRows
private theorem box12269_13_gram76_left_eq : splitChild? row12269Orientation.signs box12269_13_gram76_run0 0 0 2 3 (59646916486862) false = box12269_13_gram76_left := by decide +kernel

private def box12269_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram76_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box12269_13_gram76_right : Option (Grid 12) := box12269_13_gram76_rightRows.map Grid.ofRows
private theorem box12269_13_gram76_right_eq : splitChild? row12269Orientation.signs box12269_13_gram76_run0 0 0 2 3 (59646916486862) true = box12269_13_gram76_right := by decide +kernel

private def box12269_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram76_left.bind (run row12269Orientation.signs 17 0x32b8b386b685b2856582863282318120321021838163613086206082863260322130))).map Grid.toRows)
private def box12269_13_gram77_run0 : Option (Grid 12) := box12269_13_gram77_run0Rows.map Grid.ofRows
private theorem box12269_13_gram77_run0_eq : (box12269_13_gram76_left.bind (run row12269Orientation.signs 17 0x32b8b386b685b2856582863282318120321021838163613086206082863260322130)) = box12269_13_gram77_run0 := by decide +kernel

private theorem box12269_13_gram77_run : box12269_13_gram76_left.bind (run row12269Orientation.signs 17 0x32b8b386b685b2856582863282318120321021838163613086206082863260322130) = box12269_13_gram77_run0 :=
  box12269_13_gram77_run0_eq

def box12269_13_gram77 : Tree 12 := .close 17 0x32b8b386b685b2856582863282318120321021838163613086206082863260322130
private theorem box12269_13_gram77_checked : box12269_13_gram77.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram76_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram77_run (by decide +kernel)

private def box12269_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram76_right.bind (run row12269Orientation.signs 13 0x3210218381308062823186738721726381628632613260322130))).map Grid.toRows)
private def box12269_13_gram78_run0 : Option (Grid 12) := box12269_13_gram78_run0Rows.map Grid.ofRows
private theorem box12269_13_gram78_run0_eq : (box12269_13_gram76_right.bind (run row12269Orientation.signs 13 0x3210218381308062823186738721726381628632613260322130)) = box12269_13_gram78_run0 := by decide +kernel

private theorem box12269_13_gram78_run : box12269_13_gram76_right.bind (run row12269Orientation.signs 13 0x3210218381308062823186738721726381628632613260322130) = box12269_13_gram78_run0 :=
  box12269_13_gram78_run0_eq

def box12269_13_gram78 : Tree 12 := .close 13 0x3210218381308062823186738721726381628632613260322130
private theorem box12269_13_gram78_checked : box12269_13_gram78.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram78_run (by decide +kernel)

def box12269_13_gram76 : Tree 12 := .split 1 0x6130 2 3 (59646916486862) box12269_13_gram77 box12269_13_gram78
private theorem box12269_13_gram76_checked : box12269_13_gram76.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram76_run box12269_13_gram76_left_eq box12269_13_gram76_right_eq box12269_13_gram77_checked box12269_13_gram78_checked

private def box12269_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram75_right.bind (run row12269Orientation.signs 8 0x62808260863086206083806260328630))).map Grid.toRows)
private def box12269_13_gram79_run0 : Option (Grid 12) := box12269_13_gram79_run0Rows.map Grid.ofRows
private theorem box12269_13_gram79_run0_eq : (box12269_13_gram75_right.bind (run row12269Orientation.signs 8 0x62808260863086206083806260328630)) = box12269_13_gram79_run0 := by decide +kernel

private theorem box12269_13_gram79_run : box12269_13_gram75_right.bind (run row12269Orientation.signs 8 0x62808260863086206083806260328630) = box12269_13_gram79_run0 :=
  box12269_13_gram79_run0_eq

def box12269_13_gram79 : Tree 12 := .close 8 0x62808260863086206083806260328630
private theorem box12269_13_gram79_checked : box12269_13_gram79.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram79_run (by decide +kernel)

def box12269_13_gram75 : Tree 12 := .split 0 0x0 3 6 (163640562402261) box12269_13_gram76 box12269_13_gram79
private theorem box12269_13_gram75_checked : box12269_13_gram75.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram73_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram75_run box12269_13_gram75_left_eq box12269_13_gram75_right_eq box12269_13_gram76_checked box12269_13_gram79_checked

def box12269_13_gram73 : Tree 12 := .split 0 0x0 2 8 (-91611540559708) box12269_13_gram74 box12269_13_gram75
private theorem box12269_13_gram73_checked : box12269_13_gram73.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram73_run box12269_13_gram73_left_eq box12269_13_gram73_right_eq box12269_13_gram74_checked box12269_13_gram75_checked

private def box12269_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram72_right.bind (run row12269Orientation.signs 11 0x613221303210b3989362213032102130612032102130))).map Grid.toRows)
private def box12269_13_gram80_run0 : Option (Grid 12) := box12269_13_gram80_run0Rows.map Grid.ofRows
private theorem box12269_13_gram80_run0_eq : (box12269_13_gram72_right.bind (run row12269Orientation.signs 11 0x613221303210b3989362213032102130612032102130)) = box12269_13_gram80_run0 := by decide +kernel

private theorem box12269_13_gram80_run : box12269_13_gram72_right.bind (run row12269Orientation.signs 11 0x613221303210b3989362213032102130612032102130) = box12269_13_gram80_run0 :=
  box12269_13_gram80_run0_eq

private def box12269_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram80_run0 0 0 2 8 (-86265662131829) false).map Grid.toRows)
private def box12269_13_gram80_left : Option (Grid 12) := box12269_13_gram80_leftRows.map Grid.ofRows
private theorem box12269_13_gram80_left_eq : splitChild? row12269Orientation.signs box12269_13_gram80_run0 0 0 2 8 (-86265662131829) false = box12269_13_gram80_left := by decide +kernel

private def box12269_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram80_run0 0 0 2 8 (-86265662131829) true).map Grid.toRows)
private def box12269_13_gram80_right : Option (Grid 12) := box12269_13_gram80_rightRows.map Grid.ofRows
private theorem box12269_13_gram80_right_eq : splitChild? row12269Orientation.signs box12269_13_gram80_run0 0 0 2 8 (-86265662131829) true = box12269_13_gram80_right := by decide +kernel

private def box12269_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram80_left.bind (run row12269Orientation.signs 17 0xb172b132713272b17261b721b28572636382b1828162863282b5b285b18381328231))).map Grid.toRows)
private def box12269_13_gram81_run0 : Option (Grid 12) := box12269_13_gram81_run0Rows.map Grid.ofRows
private theorem box12269_13_gram81_run0_eq : (box12269_13_gram80_left.bind (run row12269Orientation.signs 17 0xb172b132713272b17261b721b28572636382b1828162863282b5b285b18381328231)) = box12269_13_gram81_run0 := by decide +kernel

private theorem box12269_13_gram81_run : box12269_13_gram80_left.bind (run row12269Orientation.signs 17 0xb172b132713272b17261b721b28572636382b1828162863282b5b285b18381328231) = box12269_13_gram81_run0 :=
  box12269_13_gram81_run0_eq

def box12269_13_gram81 : Tree 12 := .close 17 0xb172b132713272b17261b721b28572636382b1828162863282b5b285b18381328231
private theorem box12269_13_gram81_checked : box12269_13_gram81.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram81_run (by decide +kernel)

private def box12269_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram80_right.bind (run row12269Orientation.signs 9 0x218381628632823181628632823181628632))).map Grid.toRows)
private def box12269_13_gram82_run0 : Option (Grid 12) := box12269_13_gram82_run0Rows.map Grid.ofRows
private theorem box12269_13_gram82_run0_eq : (box12269_13_gram80_right.bind (run row12269Orientation.signs 9 0x218381628632823181628632823181628632)) = box12269_13_gram82_run0 := by decide +kernel

private theorem box12269_13_gram82_run : box12269_13_gram80_right.bind (run row12269Orientation.signs 9 0x218381628632823181628632823181628632) = box12269_13_gram82_run0 :=
  box12269_13_gram82_run0_eq

def box12269_13_gram82 : Tree 12 := .close 9 0x218381628632823181628632823181628632
private theorem box12269_13_gram82_checked : box12269_13_gram82.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram82_run (by decide +kernel)

def box12269_13_gram80 : Tree 12 := .split 11 0x613221303210b3989362213032102130612032102130 2 8 (-86265662131829) box12269_13_gram81 box12269_13_gram82
private theorem box12269_13_gram80_checked : box12269_13_gram80.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram72_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram80_run box12269_13_gram80_left_eq box12269_13_gram80_right_eq box12269_13_gram81_checked box12269_13_gram82_checked

def box12269_13_gram72 : Tree 12 := .split 1 0x8673 2 3 (91611540871397) box12269_13_gram73 box12269_13_gram80
theorem box12269_13_gram72_checked : box12269_13_gram72.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram72_run box12269_13_gram72_left_eq box12269_13_gram72_right_eq box12269_13_gram73_checked box12269_13_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
