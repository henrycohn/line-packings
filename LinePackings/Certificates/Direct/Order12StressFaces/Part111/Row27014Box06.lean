module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27014 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27014_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27014Pattern row27014Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27014_6_start : Option (Grid 12) := box27014_6_startRows.map Grid.ofRows
private theorem box27014_6_start_eq : (some (angleStart row27014Pattern row27014Cuts (206004498580110, 206373934487043))) = box27014_6_start := by decide +kernel

private def box27014_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_start.bind (run row27014Orientation.signs 14 0x92b7b28787b2b28787b22150b2877182615260528531502132802150))).map Grid.toRows)
private def box27014_6_gram0_run0 : Option (Grid 12) := box27014_6_gram0_run0Rows.map Grid.ofRows
private theorem box27014_6_gram0_run0_eq : (box27014_6_start.bind (run row27014Orientation.signs 14 0x92b7b28787b2b28787b22150b2877182615260528531502132802150)) = box27014_6_gram0_run0 := by decide +kernel

private theorem box27014_6_gram0_run : box27014_6_start.bind (run row27014Orientation.signs 14 0x92b7b28787b2b28787b22150b2877182615260528531502132802150) = box27014_6_gram0_run0 :=
  box27014_6_gram0_run0_eq

private def box27014_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram0_run0 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box27014_6_gram0_left : Option (Grid 12) := box27014_6_gram0_leftRows.map Grid.ofRows
private theorem box27014_6_gram0_left_eq : splitChild? row27014Orientation.signs box27014_6_gram0_run0 0 0 4 6 (-113219021286511) false = box27014_6_gram0_left := by decide +kernel

private def box27014_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram0_run0 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box27014_6_gram0_right : Option (Grid 12) := box27014_6_gram0_rightRows.map Grid.ofRows
private theorem box27014_6_gram0_right_eq : splitChild? row27014Orientation.signs box27014_6_gram0_run0 0 0 4 6 (-113219021286511) true = box27014_6_gram0_right := by decide +kernel

private theorem box27014_6_gram1_run : box27014_6_gram0_left.bind (run row27014Orientation.signs 0 0x0) = box27014_6_gram0_left :=
  run_from_zero row27014Orientation.signs 0 box27014_6_gram0_left

private def box27014_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram0_left 0 0 0 6 (114558382313193) false).map Grid.toRows)
private def box27014_6_gram1_left : Option (Grid 12) := box27014_6_gram1_leftRows.map Grid.ofRows
private theorem box27014_6_gram1_left_eq : splitChild? row27014Orientation.signs box27014_6_gram0_left 0 0 0 6 (114558382313193) false = box27014_6_gram1_left := by decide +kernel

private def box27014_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram0_left 0 0 0 6 (114558382313193) true).map Grid.toRows)
private def box27014_6_gram1_right : Option (Grid 12) := box27014_6_gram1_rightRows.map Grid.ofRows
private theorem box27014_6_gram1_right_eq : splitChild? row27014Orientation.signs box27014_6_gram0_left 0 0 0 6 (114558382313193) true = box27014_6_gram1_right := by decide +kernel

private theorem box27014_6_gram2_run : box27014_6_gram1_left.bind (run row27014Orientation.signs 0 0x0) = box27014_6_gram1_left :=
  run_from_zero row27014Orientation.signs 0 box27014_6_gram1_left

private def box27014_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram1_left 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27014_6_gram2_left : Option (Grid 12) := box27014_6_gram2_leftRows.map Grid.ofRows
private theorem box27014_6_gram2_left_eq : splitChild? row27014Orientation.signs box27014_6_gram1_left 0 0 4 6 (-159796477886777) false = box27014_6_gram2_left := by decide +kernel

private def box27014_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram1_left 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27014_6_gram2_right : Option (Grid 12) := box27014_6_gram2_rightRows.map Grid.ofRows
private theorem box27014_6_gram2_right_eq : splitChild? row27014Orientation.signs box27014_6_gram1_left 0 0 4 6 (-159796477886777) true = box27014_6_gram2_right := by decide +kernel

private def box27014_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram2_left.bind (run row27014Orientation.signs 2 0x84966394))).map Grid.toRows)
private def box27014_6_gram3_run0 : Option (Grid 12) := box27014_6_gram3_run0Rows.map Grid.ofRows
private theorem box27014_6_gram3_run0_eq : (box27014_6_gram2_left.bind (run row27014Orientation.signs 2 0x84966394)) = box27014_6_gram3_run0 := by decide +kernel

private theorem box27014_6_gram3_run : box27014_6_gram2_left.bind (run row27014Orientation.signs 2 0x84966394) = box27014_6_gram3_run0 :=
  box27014_6_gram3_run0_eq

private def box27014_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram3_run0 0 0 0 6 (68803698755954) false).map Grid.toRows)
private def box27014_6_gram3_left : Option (Grid 12) := box27014_6_gram3_leftRows.map Grid.ofRows
private theorem box27014_6_gram3_left_eq : splitChild? row27014Orientation.signs box27014_6_gram3_run0 0 0 0 6 (68803698755954) false = box27014_6_gram3_left := by decide +kernel

private def box27014_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram3_run0 0 0 0 6 (68803698755954) true).map Grid.toRows)
private def box27014_6_gram3_right : Option (Grid 12) := box27014_6_gram3_rightRows.map Grid.ofRows
private theorem box27014_6_gram3_right_eq : splitChild? row27014Orientation.signs box27014_6_gram3_run0 0 0 0 6 (68803698755954) true = box27014_6_gram3_right := by decide +kernel

private def box27014_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140))).map Grid.toRows)
private def box27014_6_gram4_run0 : Option (Grid 12) := box27014_6_gram4_run0Rows.map Grid.ofRows
private theorem box27014_6_gram4_run0_eq : (box27014_6_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140)) = box27014_6_gram4_run0 := by decide +kernel

private theorem box27014_6_gram4_run : box27014_6_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140) = box27014_6_gram4_run0 :=
  box27014_6_gram4_run0_eq

private def box27014_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram4_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27014_6_gram4_left : Option (Grid 12) := box27014_6_gram4_leftRows.map Grid.ofRows
private theorem box27014_6_gram4_left_eq : splitChild? row27014Orientation.signs box27014_6_gram4_run0 0 0 4 6 (-183085206186910) false = box27014_6_gram4_left := by decide +kernel

private def box27014_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram4_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27014_6_gram4_right : Option (Grid 12) := box27014_6_gram4_rightRows.map Grid.ofRows
private theorem box27014_6_gram4_right_eq : splitChild? row27014Orientation.signs box27014_6_gram4_run0 0 0 4 6 (-183085206186910) true = box27014_6_gram4_right := by decide +kernel

private def box27014_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340))).map Grid.toRows)
private def box27014_6_gram5_run0 : Option (Grid 12) := box27014_6_gram5_run0Rows.map Grid.ofRows
private theorem box27014_6_gram5_run0_eq : (box27014_6_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340)) = box27014_6_gram5_run0 := by decide +kernel

private theorem box27014_6_gram5_run : box27014_6_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340) = box27014_6_gram5_run0 :=
  box27014_6_gram5_run0_eq

def box27014_6_gram5 : Tree 12 := .close 5 0x60949064904393646340
private theorem box27014_6_gram5_checked : box27014_6_gram5.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27014_6_gram5_run (by decide +kernel)

private def box27014_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340))).map Grid.toRows)
private def box27014_6_gram6_run0 : Option (Grid 12) := box27014_6_gram6_run0Rows.map Grid.ofRows
private theorem box27014_6_gram6_run0_eq : (box27014_6_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340)) = box27014_6_gram6_run0 := by decide +kernel

private theorem box27014_6_gram6_run : box27014_6_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340) = box27014_6_gram6_run0 :=
  box27014_6_gram6_run0_eq

def box27014_6_gram6 : Tree 12 := .close 5 0x60949064904393646340
private theorem box27014_6_gram6_checked : box27014_6_gram6.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram6_run (by decide +kernel)

def box27014_6_gram4 : Tree 12 := .split 3 0x631090626140 4 6 (-183085206186910) box27014_6_gram5 box27014_6_gram6
private theorem box27014_6_gram4_checked : box27014_6_gram4.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27014_6_gram4_run box27014_6_gram4_left_eq box27014_6_gram4_right_eq box27014_6_gram5_checked box27014_6_gram6_checked

private def box27014_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram3_right.bind (run row27014Orientation.signs 6 0x914393649062806163406140))).map Grid.toRows)
private def box27014_6_gram7_run0 : Option (Grid 12) := box27014_6_gram7_run0Rows.map Grid.ofRows
private theorem box27014_6_gram7_run0_eq : (box27014_6_gram3_right.bind (run row27014Orientation.signs 6 0x914393649062806163406140)) = box27014_6_gram7_run0 := by decide +kernel

private theorem box27014_6_gram7_run : box27014_6_gram3_right.bind (run row27014Orientation.signs 6 0x914393649062806163406140) = box27014_6_gram7_run0 :=
  box27014_6_gram7_run0_eq

private def box27014_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram7_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27014_6_gram7_left : Option (Grid 12) := box27014_6_gram7_leftRows.map Grid.ofRows
private theorem box27014_6_gram7_left_eq : splitChild? row27014Orientation.signs box27014_6_gram7_run0 0 0 4 6 (-183085206186910) false = box27014_6_gram7_left := by decide +kernel

private def box27014_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram7_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27014_6_gram7_right : Option (Grid 12) := box27014_6_gram7_rightRows.map Grid.ofRows
private theorem box27014_6_gram7_right_eq : splitChild? row27014Orientation.signs box27014_6_gram7_run0 0 0 4 6 (-183085206186910) true = box27014_6_gram7_right := by decide +kernel

private def box27014_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram7_left.bind (run row27014Orientation.signs 19 0x9064908390628042928121408420429642659253914332802180986493648043634084966394))).map Grid.toRows)
private def box27014_6_gram8_run0 : Option (Grid 12) := box27014_6_gram8_run0Rows.map Grid.ofRows
private theorem box27014_6_gram8_run0_eq : (box27014_6_gram7_left.bind (run row27014Orientation.signs 19 0x9064908390628042928121408420429642659253914332802180986493648043634084966394)) = box27014_6_gram8_run0 := by decide +kernel

private theorem box27014_6_gram8_run : box27014_6_gram7_left.bind (run row27014Orientation.signs 19 0x9064908390628042928121408420429642659253914332802180986493648043634084966394) = box27014_6_gram8_run0 :=
  box27014_6_gram8_run0_eq

def box27014_6_gram8 : Tree 12 := .close 19 0x9064908390628042928121408420429642659253914332802180986493648043634084966394
private theorem box27014_6_gram8_checked : box27014_6_gram8.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27014_6_gram8_run (by decide +kernel)

private def box27014_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram7_right.bind (run row27014Orientation.signs 7 0x9031934091409086986493649064))).map Grid.toRows)
private def box27014_6_gram9_run0 : Option (Grid 12) := box27014_6_gram9_run0Rows.map Grid.ofRows
private theorem box27014_6_gram9_run0_eq : (box27014_6_gram7_right.bind (run row27014Orientation.signs 7 0x9031934091409086986493649064)) = box27014_6_gram9_run0 := by decide +kernel

private theorem box27014_6_gram9_run : box27014_6_gram7_right.bind (run row27014Orientation.signs 7 0x9031934091409086986493649064) = box27014_6_gram9_run0 :=
  box27014_6_gram9_run0_eq

def box27014_6_gram9 : Tree 12 := .close 7 0x9031934091409086986493649064
private theorem box27014_6_gram9_checked : box27014_6_gram9.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram9_run (by decide +kernel)

def box27014_6_gram7 : Tree 12 := .split 6 0x914393649062806163406140 4 6 (-183085206186910) box27014_6_gram8 box27014_6_gram9
private theorem box27014_6_gram7_checked : box27014_6_gram7.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27014_6_gram7_run box27014_6_gram7_left_eq box27014_6_gram7_right_eq box27014_6_gram8_checked box27014_6_gram9_checked

def box27014_6_gram3 : Tree 12 := .split 2 0x84966394 0 6 (68803698755954) box27014_6_gram4 box27014_6_gram7
private theorem box27014_6_gram3_checked : box27014_6_gram3.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27014_6_gram3_run box27014_6_gram3_left_eq box27014_6_gram3_right_eq box27014_6_gram4_checked box27014_6_gram7_checked

private def box27014_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram2_right.bind (run row27014Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27014_6_gram10_run0 : Option (Grid 12) := box27014_6_gram10_run0Rows.map Grid.ofRows
private theorem box27014_6_gram10_run0_eq : (box27014_6_gram2_right.bind (run row27014Orientation.signs 1 0x4296)) = box27014_6_gram10_run0 := by decide +kernel

private theorem box27014_6_gram10_run : box27014_6_gram2_right.bind (run row27014Orientation.signs 1 0x4296) = box27014_6_gram10_run0 :=
  box27014_6_gram10_run0_eq

private def box27014_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram10_run0 0 0 0 6 (68803698755954) false).map Grid.toRows)
private def box27014_6_gram10_left : Option (Grid 12) := box27014_6_gram10_leftRows.map Grid.ofRows
private theorem box27014_6_gram10_left_eq : splitChild? row27014Orientation.signs box27014_6_gram10_run0 0 0 0 6 (68803698755954) false = box27014_6_gram10_left := by decide +kernel

private def box27014_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram10_run0 0 0 0 6 (68803698755954) true).map Grid.toRows)
private def box27014_6_gram10_right : Option (Grid 12) := box27014_6_gram10_rightRows.map Grid.ofRows
private theorem box27014_6_gram10_right_eq : splitChild? row27014Orientation.signs box27014_6_gram10_run0 0 0 0 6 (68803698755954) true = box27014_6_gram10_right := by decide +kernel

private def box27014_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram10_left.bind (run row27014Orientation.signs 32 0x521021435042425052403240542054103210429650425041423154602160215061406520321092b7b28742966052504287614231546021506520321092b7b287718250628761426021606140))).map Grid.toRows)
private def box27014_6_gram11_run0 : Option (Grid 12) := box27014_6_gram11_run0Rows.map Grid.ofRows
private theorem box27014_6_gram11_run0_eq : (box27014_6_gram10_left.bind (run row27014Orientation.signs 32 0x521021435042425052403240542054103210429650425041423154602160215061406520321092b7b28742966052504287614231546021506520321092b7b287718250628761426021606140)) = box27014_6_gram11_run0 := by decide +kernel

private def box27014_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram11_run0.bind (run row27014Orientation.signs 6 0x521021435042425052403240))).map Grid.toRows)
private def box27014_6_gram11_run32 : Option (Grid 12) := box27014_6_gram11_run32Rows.map Grid.ofRows
private theorem box27014_6_gram11_run32_eq : (box27014_6_gram11_run0.bind (run row27014Orientation.signs 6 0x521021435042425052403240)) = box27014_6_gram11_run32 := by decide +kernel

private theorem box27014_6_gram11_run : box27014_6_gram10_left.bind (run row27014Orientation.signs 38 0x521021435042425052403240542054103210429650425041423154602160215061406520321092b7b28742966052504287614231546021506520321092b7b287718250628761426021606140) = box27014_6_gram11_run32 :=
  run_from_eq row27014Orientation.signs 32 6 0x521021435042425052403240542054103210429650425041423154602160215061406520321092b7b28742966052504287614231546021506520321092b7b287718250628761426021606140 box27014_6_gram11_run0_eq (box27014_6_gram11_run32_eq)

def box27014_6_gram11 : Tree 12 := .close 38 0x521021435042425052403240542054103210429650425041423154602160215061406520321092b7b28742966052504287614231546021506520321092b7b287718250628761426021606140
private theorem box27014_6_gram11_checked : box27014_6_gram11.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27014_6_gram11_run (by decide +kernel)

private def box27014_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340))).map Grid.toRows)
private def box27014_6_gram12_run0 : Option (Grid 12) := box27014_6_gram12_run0Rows.map Grid.ofRows
private theorem box27014_6_gram12_run0_eq : (box27014_6_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340)) = box27014_6_gram12_run0 := by decide +kernel

private theorem box27014_6_gram12_run : box27014_6_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340) = box27014_6_gram12_run0 :=
  box27014_6_gram12_run0_eq

private def box27014_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram12_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27014_6_gram12_left : Option (Grid 12) := box27014_6_gram12_leftRows.map Grid.ofRows
private theorem box27014_6_gram12_left_eq : splitChild? row27014Orientation.signs box27014_6_gram12_run0 0 0 4 6 (-136507749586644) false = box27014_6_gram12_left := by decide +kernel

private def box27014_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram12_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27014_6_gram12_right : Option (Grid 12) := box27014_6_gram12_rightRows.map Grid.ofRows
private theorem box27014_6_gram12_right_eq : splitChild? row27014Orientation.signs box27014_6_gram12_run0 0 0 4 6 (-136507749586644) true = box27014_6_gram12_right := by decide +kernel

private def box27014_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram12_left.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_6_gram13_run0 : Option (Grid 12) := box27014_6_gram13_run0Rows.map Grid.ofRows
private theorem box27014_6_gram13_run0_eq : (box27014_6_gram12_left.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_6_gram13_run0 := by decide +kernel

private theorem box27014_6_gram13_run : box27014_6_gram12_left.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_6_gram13_run0 :=
  box27014_6_gram13_run0_eq

def box27014_6_gram13 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_6_gram13_checked : box27014_6_gram13.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27014_6_gram13_run (by decide +kernel)

private def box27014_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram12_right.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_6_gram14_run0 : Option (Grid 12) := box27014_6_gram14_run0Rows.map Grid.ofRows
private theorem box27014_6_gram14_run0_eq : (box27014_6_gram12_right.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_6_gram14_run0 := by decide +kernel

private theorem box27014_6_gram14_run : box27014_6_gram12_right.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_6_gram14_run0 :=
  box27014_6_gram14_run0_eq

def box27014_6_gram14 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_6_gram14_checked : box27014_6_gram14.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram14_run (by decide +kernel)

def box27014_6_gram12 : Tree 12 := .split 5 0x91439043936490626340 4 6 (-136507749586644) box27014_6_gram13 box27014_6_gram14
private theorem box27014_6_gram12_checked : box27014_6_gram12.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27014_6_gram12_run box27014_6_gram12_left_eq box27014_6_gram12_right_eq box27014_6_gram13_checked box27014_6_gram14_checked

def box27014_6_gram10 : Tree 12 := .split 1 0x4296 0 6 (68803698755954) box27014_6_gram11 box27014_6_gram12
private theorem box27014_6_gram10_checked : box27014_6_gram10.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27014_6_gram10_run box27014_6_gram10_left_eq box27014_6_gram10_right_eq box27014_6_gram11_checked box27014_6_gram12_checked

def box27014_6_gram2 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box27014_6_gram3 box27014_6_gram10
private theorem box27014_6_gram2_checked : box27014_6_gram2.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27014_6_gram2_run box27014_6_gram2_left_eq box27014_6_gram2_right_eq box27014_6_gram3_checked box27014_6_gram10_checked

private def box27014_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram1_right.bind (run row27014Orientation.signs 2 0x32808062))).map Grid.toRows)
private def box27014_6_gram15_run0 : Option (Grid 12) := box27014_6_gram15_run0Rows.map Grid.ofRows
private theorem box27014_6_gram15_run0_eq : (box27014_6_gram1_right.bind (run row27014Orientation.signs 2 0x32808062)) = box27014_6_gram15_run0 := by decide +kernel

private theorem box27014_6_gram15_run : box27014_6_gram1_right.bind (run row27014Orientation.signs 2 0x32808062) = box27014_6_gram15_run0 :=
  box27014_6_gram15_run0_eq

private def box27014_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram15_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27014_6_gram15_left : Option (Grid 12) := box27014_6_gram15_leftRows.map Grid.ofRows
private theorem box27014_6_gram15_left_eq : splitChild? row27014Orientation.signs box27014_6_gram15_run0 0 0 4 6 (-159796477886777) false = box27014_6_gram15_left := by decide +kernel

private def box27014_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram15_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27014_6_gram15_right : Option (Grid 12) := box27014_6_gram15_rightRows.map Grid.ofRows
private theorem box27014_6_gram15_right_eq : splitChild? row27014Orientation.signs box27014_6_gram15_run0 0 0 4 6 (-159796477886777) true = box27014_6_gram15_right := by decide +kernel

private def box27014_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram15_left.bind (run row27014Orientation.signs 2 0x42314296))).map Grid.toRows)
private def box27014_6_gram16_run0 : Option (Grid 12) := box27014_6_gram16_run0Rows.map Grid.ofRows
private theorem box27014_6_gram16_run0_eq : (box27014_6_gram15_left.bind (run row27014Orientation.signs 2 0x42314296)) = box27014_6_gram16_run0 := by decide +kernel

private theorem box27014_6_gram16_run : box27014_6_gram15_left.bind (run row27014Orientation.signs 2 0x42314296) = box27014_6_gram16_run0 :=
  box27014_6_gram16_run0_eq

private def box27014_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram16_run0 0 0 0 6 (160313065870432) false).map Grid.toRows)
private def box27014_6_gram16_left : Option (Grid 12) := box27014_6_gram16_leftRows.map Grid.ofRows
private theorem box27014_6_gram16_left_eq : splitChild? row27014Orientation.signs box27014_6_gram16_run0 0 0 0 6 (160313065870432) false = box27014_6_gram16_left := by decide +kernel

private def box27014_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram16_run0 0 0 0 6 (160313065870432) true).map Grid.toRows)
private def box27014_6_gram16_right : Option (Grid 12) := box27014_6_gram16_rightRows.map Grid.ofRows
private theorem box27014_6_gram16_right_eq : splitChild? row27014Orientation.signs box27014_6_gram16_run0 0 0 0 6 (160313065870432) true = box27014_6_gram16_right := by decide +kernel

private def box27014_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram16_left.bind (run row27014Orientation.signs 4 0x9143936490626340))).map Grid.toRows)
private def box27014_6_gram17_run0 : Option (Grid 12) := box27014_6_gram17_run0Rows.map Grid.ofRows
private theorem box27014_6_gram17_run0_eq : (box27014_6_gram16_left.bind (run row27014Orientation.signs 4 0x9143936490626340)) = box27014_6_gram17_run0 := by decide +kernel

private theorem box27014_6_gram17_run : box27014_6_gram16_left.bind (run row27014Orientation.signs 4 0x9143936490626340) = box27014_6_gram17_run0 :=
  box27014_6_gram17_run0_eq

private def box27014_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram17_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27014_6_gram17_left : Option (Grid 12) := box27014_6_gram17_leftRows.map Grid.ofRows
private theorem box27014_6_gram17_left_eq : splitChild? row27014Orientation.signs box27014_6_gram17_run0 0 0 4 6 (-183085206186910) false = box27014_6_gram17_left := by decide +kernel

private def box27014_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram17_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27014_6_gram17_right : Option (Grid 12) := box27014_6_gram17_rightRows.map Grid.ofRows
private theorem box27014_6_gram17_right_eq : splitChild? row27014Orientation.signs box27014_6_gram17_run0 0 0 4 6 (-183085206186910) true = box27014_6_gram17_right := by decide +kernel

private def box27014_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram17_left.bind (run row27014Orientation.signs 16 0x9086906280429281428021809840824084204296928690864265986480438460))).map Grid.toRows)
private def box27014_6_gram18_run0 : Option (Grid 12) := box27014_6_gram18_run0Rows.map Grid.ofRows
private theorem box27014_6_gram18_run0_eq : (box27014_6_gram17_left.bind (run row27014Orientation.signs 16 0x9086906280429281428021809840824084204296928690864265986480438460)) = box27014_6_gram18_run0 := by decide +kernel

private theorem box27014_6_gram18_run : box27014_6_gram17_left.bind (run row27014Orientation.signs 16 0x9086906280429281428021809840824084204296928690864265986480438460) = box27014_6_gram18_run0 :=
  box27014_6_gram18_run0_eq

def box27014_6_gram18 : Tree 12 := .close 16 0x9086906280429281428021809840824084204296928690864265986480438460
private theorem box27014_6_gram18_checked : box27014_6_gram18.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box27014_6_gram18_run (by decide +kernel)

private def box27014_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram17_right.bind (run row27014Orientation.signs 18 0x428082408430842042969253804380424231218084204296809690869864936484636340))).map Grid.toRows)
private def box27014_6_gram19_run0 : Option (Grid 12) := box27014_6_gram19_run0Rows.map Grid.ofRows
private theorem box27014_6_gram19_run0_eq : (box27014_6_gram17_right.bind (run row27014Orientation.signs 18 0x428082408430842042969253804380424231218084204296809690869864936484636340)) = box27014_6_gram19_run0 := by decide +kernel

private theorem box27014_6_gram19_run : box27014_6_gram17_right.bind (run row27014Orientation.signs 18 0x428082408430842042969253804380424231218084204296809690869864936484636340) = box27014_6_gram19_run0 :=
  box27014_6_gram19_run0_eq

def box27014_6_gram19 : Tree 12 := .close 18 0x428082408430842042969253804380424231218084204296809690869864936484636340
private theorem box27014_6_gram19_checked : box27014_6_gram19.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram19_run (by decide +kernel)

def box27014_6_gram17 : Tree 12 := .split 4 0x9143936490626340 4 6 (-183085206186910) box27014_6_gram18 box27014_6_gram19
private theorem box27014_6_gram17_checked : box27014_6_gram17.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box27014_6_gram17_run box27014_6_gram17_left_eq box27014_6_gram17_right_eq box27014_6_gram18_checked box27014_6_gram19_checked

private def box27014_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram16_right.bind (run row27014Orientation.signs 18 0x964292818261982164804280218098606140918691846084986481438043906284606120))).map Grid.toRows)
private def box27014_6_gram20_run0 : Option (Grid 12) := box27014_6_gram20_run0Rows.map Grid.ofRows
private theorem box27014_6_gram20_run0_eq : (box27014_6_gram16_right.bind (run row27014Orientation.signs 18 0x964292818261982164804280218098606140918691846084986481438043906284606120)) = box27014_6_gram20_run0 := by decide +kernel

private theorem box27014_6_gram20_run : box27014_6_gram16_right.bind (run row27014Orientation.signs 18 0x964292818261982164804280218098606140918691846084986481438043906284606120) = box27014_6_gram20_run0 :=
  box27014_6_gram20_run0_eq

def box27014_6_gram20 : Tree 12 := .close 18 0x964292818261982164804280218098606140918691846084986481438043906284606120
private theorem box27014_6_gram20_checked : box27014_6_gram20.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram20_run (by decide +kernel)

def box27014_6_gram16 : Tree 12 := .split 2 0x42314296 0 6 (160313065870432) box27014_6_gram17 box27014_6_gram20
private theorem box27014_6_gram16_checked : box27014_6_gram16.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box27014_6_gram16_run box27014_6_gram16_left_eq box27014_6_gram16_right_eq box27014_6_gram17_checked box27014_6_gram20_checked

private def box27014_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram15_right.bind (run row27014Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27014_6_gram21_run0 : Option (Grid 12) := box27014_6_gram21_run0Rows.map Grid.ofRows
private theorem box27014_6_gram21_run0_eq : (box27014_6_gram15_right.bind (run row27014Orientation.signs 1 0x4296)) = box27014_6_gram21_run0 := by decide +kernel

private theorem box27014_6_gram21_run : box27014_6_gram15_right.bind (run row27014Orientation.signs 1 0x4296) = box27014_6_gram21_run0 :=
  box27014_6_gram21_run0_eq

private def box27014_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram21_run0 0 0 0 6 (160313065870432) false).map Grid.toRows)
private def box27014_6_gram21_left : Option (Grid 12) := box27014_6_gram21_leftRows.map Grid.ofRows
private theorem box27014_6_gram21_left_eq : splitChild? row27014Orientation.signs box27014_6_gram21_run0 0 0 0 6 (160313065870432) false = box27014_6_gram21_left := by decide +kernel

private def box27014_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram21_run0 0 0 0 6 (160313065870432) true).map Grid.toRows)
private def box27014_6_gram21_right : Option (Grid 12) := box27014_6_gram21_rightRows.map Grid.ofRows
private theorem box27014_6_gram21_right_eq : splitChild? row27014Orientation.signs box27014_6_gram21_run0 0 0 0 6 (160313065870432) true = box27014_6_gram21_right := by decide +kernel

private def box27014_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram21_left.bind (run row27014Orientation.signs 6 0x906292539143904393646340))).map Grid.toRows)
private def box27014_6_gram22_run0 : Option (Grid 12) := box27014_6_gram22_run0Rows.map Grid.ofRows
private theorem box27014_6_gram22_run0_eq : (box27014_6_gram21_left.bind (run row27014Orientation.signs 6 0x906292539143904393646340)) = box27014_6_gram22_run0 := by decide +kernel

private theorem box27014_6_gram22_run : box27014_6_gram21_left.bind (run row27014Orientation.signs 6 0x906292539143904393646340) = box27014_6_gram22_run0 :=
  box27014_6_gram22_run0_eq

private def box27014_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram22_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27014_6_gram22_left : Option (Grid 12) := box27014_6_gram22_leftRows.map Grid.ofRows
private theorem box27014_6_gram22_left_eq : splitChild? row27014Orientation.signs box27014_6_gram22_run0 0 0 4 6 (-136507749586644) false = box27014_6_gram22_left := by decide +kernel

private def box27014_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram22_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27014_6_gram22_right : Option (Grid 12) := box27014_6_gram22_rightRows.map Grid.ofRows
private theorem box27014_6_gram22_right_eq : splitChild? row27014Orientation.signs box27014_6_gram22_run0 0 0 4 6 (-136507749586644) true = box27014_6_gram22_right := by decide +kernel

private def box27014_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram22_left.bind (run row27014Orientation.signs 11 0x40323241423142603240213042963296925393646340))).map Grid.toRows)
private def box27014_6_gram23_run0 : Option (Grid 12) := box27014_6_gram23_run0Rows.map Grid.ofRows
private theorem box27014_6_gram23_run0_eq : (box27014_6_gram22_left.bind (run row27014Orientation.signs 11 0x40323241423142603240213042963296925393646340)) = box27014_6_gram23_run0 := by decide +kernel

private theorem box27014_6_gram23_run : box27014_6_gram22_left.bind (run row27014Orientation.signs 11 0x40323241423142603240213042963296925393646340) = box27014_6_gram23_run0 :=
  box27014_6_gram23_run0_eq

def box27014_6_gram23 : Tree 12 := .close 11 0x40323241423142603240213042963296925393646340
private theorem box27014_6_gram23_checked : box27014_6_gram23.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box27014_6_gram23_run (by decide +kernel)

private def box27014_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram22_right.bind (run row27014Orientation.signs 6 0x319093409140936490646340))).map Grid.toRows)
private def box27014_6_gram24_run0 : Option (Grid 12) := box27014_6_gram24_run0Rows.map Grid.ofRows
private theorem box27014_6_gram24_run0_eq : (box27014_6_gram22_right.bind (run row27014Orientation.signs 6 0x319093409140936490646340)) = box27014_6_gram24_run0 := by decide +kernel

private theorem box27014_6_gram24_run : box27014_6_gram22_right.bind (run row27014Orientation.signs 6 0x319093409140936490646340) = box27014_6_gram24_run0 :=
  box27014_6_gram24_run0_eq

def box27014_6_gram24 : Tree 12 := .close 6 0x319093409140936490646340
private theorem box27014_6_gram24_checked : box27014_6_gram24.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram24_run (by decide +kernel)

def box27014_6_gram22 : Tree 12 := .split 6 0x906292539143904393646340 4 6 (-136507749586644) box27014_6_gram23 box27014_6_gram24
private theorem box27014_6_gram22_checked : box27014_6_gram22.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box27014_6_gram22_run box27014_6_gram22_left_eq box27014_6_gram22_right_eq box27014_6_gram23_checked box27014_6_gram24_checked

private def box27014_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram21_right.bind (run row27014Orientation.signs 10 0x1086804242313280218080624261846061406120))).map Grid.toRows)
private def box27014_6_gram25_run0 : Option (Grid 12) := box27014_6_gram25_run0Rows.map Grid.ofRows
private theorem box27014_6_gram25_run0_eq : (box27014_6_gram21_right.bind (run row27014Orientation.signs 10 0x1086804242313280218080624261846061406120)) = box27014_6_gram25_run0 := by decide +kernel

private theorem box27014_6_gram25_run : box27014_6_gram21_right.bind (run row27014Orientation.signs 10 0x1086804242313280218080624261846061406120) = box27014_6_gram25_run0 :=
  box27014_6_gram25_run0_eq

def box27014_6_gram25 : Tree 12 := .close 10 0x1086804242313280218080624261846061406120
private theorem box27014_6_gram25_checked : box27014_6_gram25.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram25_run (by decide +kernel)

def box27014_6_gram21 : Tree 12 := .split 1 0x4296 0 6 (160313065870432) box27014_6_gram22 box27014_6_gram25
private theorem box27014_6_gram21_checked : box27014_6_gram21.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box27014_6_gram21_run box27014_6_gram21_left_eq box27014_6_gram21_right_eq box27014_6_gram22_checked box27014_6_gram25_checked

def box27014_6_gram15 : Tree 12 := .split 2 0x32808062 4 6 (-159796477886777) box27014_6_gram16 box27014_6_gram21
private theorem box27014_6_gram15_checked : box27014_6_gram15.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27014_6_gram15_run box27014_6_gram15_left_eq box27014_6_gram15_right_eq box27014_6_gram16_checked box27014_6_gram21_checked

def box27014_6_gram1 : Tree 12 := .split 0 0x0 0 6 (114558382313193) box27014_6_gram2 box27014_6_gram15
private theorem box27014_6_gram1_checked : box27014_6_gram1.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27014_6_gram1_run box27014_6_gram1_left_eq box27014_6_gram1_right_eq box27014_6_gram2_checked box27014_6_gram15_checked

private theorem box27014_6_gram26_run : box27014_6_gram0_right.bind (run row27014Orientation.signs 0 0x0) = box27014_6_gram0_right :=
  run_from_zero row27014Orientation.signs 0 box27014_6_gram0_right

private def box27014_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram0_right 0 0 0 6 (110372116545007) false).map Grid.toRows)
private def box27014_6_gram26_left : Option (Grid 12) := box27014_6_gram26_leftRows.map Grid.ofRows
private theorem box27014_6_gram26_left_eq : splitChild? row27014Orientation.signs box27014_6_gram0_right 0 0 0 6 (110372116545007) false = box27014_6_gram26_left := by decide +kernel

private def box27014_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram0_right 0 0 0 6 (110372116545007) true).map Grid.toRows)
private def box27014_6_gram26_right : Option (Grid 12) := box27014_6_gram26_rightRows.map Grid.ofRows
private theorem box27014_6_gram26_right_eq : splitChild? row27014Orientation.signs box27014_6_gram0_right 0 0 0 6 (110372116545007) true = box27014_6_gram26_right := by decide +kernel

private theorem box27014_6_gram27_run : box27014_6_gram26_left.bind (run row27014Orientation.signs 0 0x0) = box27014_6_gram26_left :=
  run_from_zero row27014Orientation.signs 0 box27014_6_gram26_left

private def box27014_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram26_left 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27014_6_gram27_left : Option (Grid 12) := box27014_6_gram27_leftRows.map Grid.ofRows
private theorem box27014_6_gram27_left_eq : splitChild? row27014Orientation.signs box27014_6_gram26_left 0 0 4 6 (-66641564686245) false = box27014_6_gram27_left := by decide +kernel

private def box27014_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram26_left 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27014_6_gram27_right : Option (Grid 12) := box27014_6_gram27_rightRows.map Grid.ofRows
private theorem box27014_6_gram27_right_eq : splitChild? row27014Orientation.signs box27014_6_gram26_left 0 0 4 6 (-66641564686245) true = box27014_6_gram27_right := by decide +kernel

private def box27014_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram27_left.bind (run row27014Orientation.signs 3 0x429661436340))).map Grid.toRows)
private def box27014_6_gram28_run0 : Option (Grid 12) := box27014_6_gram28_run0Rows.map Grid.ofRows
private theorem box27014_6_gram28_run0_eq : (box27014_6_gram27_left.bind (run row27014Orientation.signs 3 0x429661436340)) = box27014_6_gram28_run0 := by decide +kernel

private theorem box27014_6_gram28_run : box27014_6_gram27_left.bind (run row27014Orientation.signs 3 0x429661436340) = box27014_6_gram28_run0 :=
  box27014_6_gram28_run0_eq

private def box27014_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram28_run0 0 0 0 6 (66710565871861) false).map Grid.toRows)
private def box27014_6_gram28_left : Option (Grid 12) := box27014_6_gram28_leftRows.map Grid.ofRows
private theorem box27014_6_gram28_left_eq : splitChild? row27014Orientation.signs box27014_6_gram28_run0 0 0 0 6 (66710565871861) false = box27014_6_gram28_left := by decide +kernel

private def box27014_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram28_run0 0 0 0 6 (66710565871861) true).map Grid.toRows)
private def box27014_6_gram28_right : Option (Grid 12) := box27014_6_gram28_rightRows.map Grid.ofRows
private theorem box27014_6_gram28_right_eq : splitChild? row27014Orientation.signs box27014_6_gram28_run0 0 0 0 6 (66710565871861) true = box27014_6_gram28_right := by decide +kernel

private def box27014_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram28_left.bind (run row27014Orientation.signs 13 0x5260654052405420541050425041423154604260216061406520))).map Grid.toRows)
private def box27014_6_gram29_run0 : Option (Grid 12) := box27014_6_gram29_run0Rows.map Grid.ofRows
private theorem box27014_6_gram29_run0_eq : (box27014_6_gram28_left.bind (run row27014Orientation.signs 13 0x5260654052405420541050425041423154604260216061406520)) = box27014_6_gram29_run0 := by decide +kernel

private theorem box27014_6_gram29_run : box27014_6_gram28_left.bind (run row27014Orientation.signs 13 0x5260654052405420541050425041423154604260216061406520) = box27014_6_gram29_run0 :=
  box27014_6_gram29_run0_eq

def box27014_6_gram29 : Tree 12 := .close 13 0x5260654052405420541050425041423154604260216061406520
private theorem box27014_6_gram29_checked : box27014_6_gram29.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box27014_6_gram29_run (by decide +kernel)

private def box27014_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram28_right.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_6_gram30_run0 : Option (Grid 12) := box27014_6_gram30_run0Rows.map Grid.ofRows
private theorem box27014_6_gram30_run0_eq : (box27014_6_gram28_right.bind (run row27014Orientation.signs 1 0x9062)) = box27014_6_gram30_run0 := by decide +kernel

private theorem box27014_6_gram30_run : box27014_6_gram28_right.bind (run row27014Orientation.signs 1 0x9062) = box27014_6_gram30_run0 :=
  box27014_6_gram30_run0_eq

private def box27014_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram30_run0 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box27014_6_gram30_left : Option (Grid 12) := box27014_6_gram30_leftRows.map Grid.ofRows
private theorem box27014_6_gram30_left_eq : splitChild? row27014Orientation.signs box27014_6_gram30_run0 0 0 4 6 (-89930292986378) false = box27014_6_gram30_left := by decide +kernel

private def box27014_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram30_run0 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box27014_6_gram30_right : Option (Grid 12) := box27014_6_gram30_rightRows.map Grid.ofRows
private theorem box27014_6_gram30_right_eq : splitChild? row27014Orientation.signs box27014_6_gram30_run0 0 0 4 6 (-89930292986378) true = box27014_6_gram30_right := by decide +kernel

private def box27014_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram30_left.bind (run row27014Orientation.signs 7 0x9031913093649164906463406140))).map Grid.toRows)
private def box27014_6_gram31_run0 : Option (Grid 12) := box27014_6_gram31_run0Rows.map Grid.ofRows
private theorem box27014_6_gram31_run0_eq : (box27014_6_gram30_left.bind (run row27014Orientation.signs 7 0x9031913093649164906463406140)) = box27014_6_gram31_run0 := by decide +kernel

private theorem box27014_6_gram31_run : box27014_6_gram30_left.bind (run row27014Orientation.signs 7 0x9031913093649164906463406140) = box27014_6_gram31_run0 :=
  box27014_6_gram31_run0_eq

def box27014_6_gram31 : Tree 12 := .close 7 0x9031913093649164906463406140
private theorem box27014_6_gram31_checked : box27014_6_gram31.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box27014_6_gram31_run (by decide +kernel)

private def box27014_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram30_right.bind (run row27014Orientation.signs 7 0x6042423142303210429621606140))).map Grid.toRows)
private def box27014_6_gram32_run0 : Option (Grid 12) := box27014_6_gram32_run0Rows.map Grid.ofRows
private theorem box27014_6_gram32_run0_eq : (box27014_6_gram30_right.bind (run row27014Orientation.signs 7 0x6042423142303210429621606140)) = box27014_6_gram32_run0 := by decide +kernel

private theorem box27014_6_gram32_run : box27014_6_gram30_right.bind (run row27014Orientation.signs 7 0x6042423142303210429621606140) = box27014_6_gram32_run0 :=
  box27014_6_gram32_run0_eq

def box27014_6_gram32 : Tree 12 := .close 7 0x6042423142303210429621606140
private theorem box27014_6_gram32_checked : box27014_6_gram32.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram32_run (by decide +kernel)

def box27014_6_gram30 : Tree 12 := .split 1 0x9062 4 6 (-89930292986378) box27014_6_gram31 box27014_6_gram32
private theorem box27014_6_gram30_checked : box27014_6_gram30.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box27014_6_gram30_run box27014_6_gram30_left_eq box27014_6_gram30_right_eq box27014_6_gram31_checked box27014_6_gram32_checked

def box27014_6_gram28 : Tree 12 := .split 3 0x429661436340 0 6 (66710565871861) box27014_6_gram29 box27014_6_gram30
private theorem box27014_6_gram28_checked : box27014_6_gram28.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box27014_6_gram28_run box27014_6_gram28_left_eq box27014_6_gram28_right_eq box27014_6_gram29_checked box27014_6_gram30_checked

private def box27014_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram27_right.bind (run row27014Orientation.signs 32 0xa8b99364914350626052986193415460654063406140652091435062605293415460654065209143506260529341546065406520936491435062605293415460654091435062605254606540634065205062605293415460654050626052546065406520914350626052546065405062605254606540546065406520936461436052546065406340))).map Grid.toRows)
private def box27014_6_gram33_run0 : Option (Grid 12) := box27014_6_gram33_run0Rows.map Grid.ofRows
private theorem box27014_6_gram33_run0_eq : (box27014_6_gram27_right.bind (run row27014Orientation.signs 32 0xa8b99364914350626052986193415460654063406140652091435062605293415460654065209143506260529341546065406520936491435062605293415460654091435062605254606540634065205062605293415460654050626052546065406520914350626052546065405062605254606540546065406520936461436052546065406340)) = box27014_6_gram33_run0 := by decide +kernel

private def box27014_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram33_run0.bind (run row27014Orientation.signs 32 0xa8b993649143506260529861934154606540634061406520914350626052934154606540652091435062605293415460654065209364914350626052934154606540914350626052))).map Grid.toRows)
private def box27014_6_gram33_run32 : Option (Grid 12) := box27014_6_gram33_run32Rows.map Grid.ofRows
private theorem box27014_6_gram33_run32_eq : (box27014_6_gram33_run0.bind (run row27014Orientation.signs 32 0xa8b993649143506260529861934154606540634061406520914350626052934154606540652091435062605293415460654065209364914350626052934154606540914350626052)) = box27014_6_gram33_run32 := by decide +kernel

private def box27014_6_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram33_run32.bind (run row27014Orientation.signs 4 0xa8b9936491435062))).map Grid.toRows)
private def box27014_6_gram33_run64 : Option (Grid 12) := box27014_6_gram33_run64Rows.map Grid.ofRows
private theorem box27014_6_gram33_run64_eq : (box27014_6_gram33_run32.bind (run row27014Orientation.signs 4 0xa8b9936491435062)) = box27014_6_gram33_run64 := by decide +kernel

private theorem box27014_6_gram33_run : box27014_6_gram27_right.bind (run row27014Orientation.signs 68 0xa8b99364914350626052986193415460654063406140652091435062605293415460654065209143506260529341546065406520936491435062605293415460654091435062605254606540634065205062605293415460654050626052546065406520914350626052546065405062605254606540546065406520936461436052546065406340) = box27014_6_gram33_run64 :=
  run_from_eq row27014Orientation.signs 32 36 0xa8b99364914350626052986193415460654063406140652091435062605293415460654065209143506260529341546065406520936491435062605293415460654091435062605254606540634065205062605293415460654050626052546065406520914350626052546065405062605254606540546065406520936461436052546065406340 box27014_6_gram33_run0_eq (run_from_eq row27014Orientation.signs 32 4 0xa8b993649143506260529861934154606540634061406520914350626052934154606540652091435062605293415460654065209364914350626052934154606540914350626052 box27014_6_gram33_run32_eq (box27014_6_gram33_run64_eq))

private def box27014_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram33_run64 0 0 0 6 (74276574387061) false).map Grid.toRows)
private def box27014_6_gram33_left : Option (Grid 12) := box27014_6_gram33_leftRows.map Grid.ofRows
private theorem box27014_6_gram33_left_eq : splitChild? row27014Orientation.signs box27014_6_gram33_run64 0 0 0 6 (74276574387061) false = box27014_6_gram33_left := by decide +kernel

private def box27014_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram33_run64 0 0 0 6 (74276574387061) true).map Grid.toRows)
private def box27014_6_gram33_right : Option (Grid 12) := box27014_6_gram33_rightRows.map Grid.ofRows
private theorem box27014_6_gram33_right_eq : splitChild? row27014Orientation.signs box27014_6_gram33_run64 0 0 0 6 (74276574387061) true = box27014_6_gram33_right := by decide +kernel

private def box27014_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram33_left.bind (run row27014Orientation.signs 18 0x65838563635253415460635065408530652085a680648463605250415460654063406520))).map Grid.toRows)
private def box27014_6_gram34_run0 : Option (Grid 12) := box27014_6_gram34_run0Rows.map Grid.ofRows
private theorem box27014_6_gram34_run0_eq : (box27014_6_gram33_left.bind (run row27014Orientation.signs 18 0x65838563635253415460635065408530652085a680648463605250415460654063406520)) = box27014_6_gram34_run0 := by decide +kernel

private theorem box27014_6_gram34_run : box27014_6_gram33_left.bind (run row27014Orientation.signs 18 0x65838563635253415460635065408530652085a680648463605250415460654063406520) = box27014_6_gram34_run0 :=
  box27014_6_gram34_run0_eq

def box27014_6_gram34 : Tree 12 := .close 18 0x65838563635253415460635065408530652085a680648463605250415460654063406520
private theorem box27014_6_gram34_checked : box27014_6_gram34.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box27014_6_gram34_run (by decide +kernel)

private def box27014_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram33_right.bind (run row27014Orientation.signs 32 0x904390629352934192509540914052a6958690628532928150419031546065402130321085a6914365329341904150415460654021303210914365329341504154606540213065203210a8b9936491439861934150415460216021506540634061406520))).map Grid.toRows)
private def box27014_6_gram35_run0 : Option (Grid 12) := box27014_6_gram35_run0Rows.map Grid.ofRows
private theorem box27014_6_gram35_run0_eq : (box27014_6_gram33_right.bind (run row27014Orientation.signs 32 0x904390629352934192509540914052a6958690628532928150419031546065402130321085a6914365329341904150415460654021303210914365329341504154606540213065203210a8b9936491439861934150415460216021506540634061406520)) = box27014_6_gram35_run0 := by decide +kernel

private def box27014_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram35_run0.bind (run row27014Orientation.signs 18 0x904390629352934192509540914052a69586906285329281504190315460654021303210))).map Grid.toRows)
private def box27014_6_gram35_run32 : Option (Grid 12) := box27014_6_gram35_run32Rows.map Grid.ofRows
private theorem box27014_6_gram35_run32_eq : (box27014_6_gram35_run0.bind (run row27014Orientation.signs 18 0x904390629352934192509540914052a69586906285329281504190315460654021303210)) = box27014_6_gram35_run32 := by decide +kernel

private theorem box27014_6_gram35_run : box27014_6_gram33_right.bind (run row27014Orientation.signs 50 0x904390629352934192509540914052a6958690628532928150419031546065402130321085a6914365329341904150415460654021303210914365329341504154606540213065203210a8b9936491439861934150415460216021506540634061406520) = box27014_6_gram35_run32 :=
  run_from_eq row27014Orientation.signs 32 18 0x904390629352934192509540914052a6958690628532928150419031546065402130321085a6914365329341904150415460654021303210914365329341504154606540213065203210a8b9936491439861934150415460216021506540634061406520 box27014_6_gram35_run0_eq (box27014_6_gram35_run32_eq)

def box27014_6_gram35 : Tree 12 := .close 50 0x904390629352934192509540914052a6958690628532928150419031546065402130321085a6914365329341904150415460654021303210914365329341504154606540213065203210a8b9936491439861934150415460216021506540634061406520
private theorem box27014_6_gram35_checked : box27014_6_gram35.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram35_run (by decide +kernel)

def box27014_6_gram33 : Tree 12 := .split 68 0xa8b99364914350626052986193415460654063406140652091435062605293415460654065209143506260529341546065406520936491435062605293415460654091435062605254606540634065205062605293415460654050626052546065406520914350626052546065405062605254606540546065406520936461436052546065406340 0 6 (74276574387061) box27014_6_gram34 box27014_6_gram35
private theorem box27014_6_gram33_checked : box27014_6_gram33.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box27014_6_gram33_run box27014_6_gram33_left_eq box27014_6_gram33_right_eq box27014_6_gram34_checked box27014_6_gram35_checked

def box27014_6_gram27 : Tree 12 := .split 0 0x0 4 6 (-66641564686245) box27014_6_gram28 box27014_6_gram33
private theorem box27014_6_gram27_checked : box27014_6_gram27.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box27014_6_gram27_run box27014_6_gram27_left_eq box27014_6_gram27_right_eq box27014_6_gram28_checked box27014_6_gram33_checked

private theorem box27014_6_gram36_run : box27014_6_gram26_right.bind (run row27014Orientation.signs 0 0x0) = box27014_6_gram26_right :=
  run_from_zero row27014Orientation.signs 0 box27014_6_gram26_right

private def box27014_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram26_right 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27014_6_gram36_left : Option (Grid 12) := box27014_6_gram36_leftRows.map Grid.ofRows
private theorem box27014_6_gram36_left_eq : splitChild? row27014Orientation.signs box27014_6_gram26_right 0 0 4 6 (-66641564686245) false = box27014_6_gram36_left := by decide +kernel

private def box27014_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram26_right 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27014_6_gram36_right : Option (Grid 12) := box27014_6_gram36_rightRows.map Grid.ofRows
private theorem box27014_6_gram36_right_eq : splitChild? row27014Orientation.signs box27014_6_gram26_right 0 0 4 6 (-66641564686245) true = box27014_6_gram36_right := by decide +kernel

private def box27014_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram36_left.bind (run row27014Orientation.signs 4 0x6143634042966043))).map Grid.toRows)
private def box27014_6_gram37_run0 : Option (Grid 12) := box27014_6_gram37_run0Rows.map Grid.ofRows
private theorem box27014_6_gram37_run0_eq : (box27014_6_gram36_left.bind (run row27014Orientation.signs 4 0x6143634042966043)) = box27014_6_gram37_run0 := by decide +kernel

private theorem box27014_6_gram37_run : box27014_6_gram36_left.bind (run row27014Orientation.signs 4 0x6143634042966043) = box27014_6_gram37_run0 :=
  box27014_6_gram37_run0_eq

private def box27014_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram37_run0 0 0 0 6 (152108357094671) false).map Grid.toRows)
private def box27014_6_gram37_left : Option (Grid 12) := box27014_6_gram37_leftRows.map Grid.ofRows
private theorem box27014_6_gram37_left_eq : splitChild? row27014Orientation.signs box27014_6_gram37_run0 0 0 0 6 (152108357094671) false = box27014_6_gram37_left := by decide +kernel

private def box27014_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram37_run0 0 0 0 6 (152108357094671) true).map Grid.toRows)
private def box27014_6_gram37_right : Option (Grid 12) := box27014_6_gram37_rightRows.map Grid.ofRows
private theorem box27014_6_gram37_right_eq : splitChild? row27014Orientation.signs box27014_6_gram37_run0 0 0 0 6 (152108357094671) true = box27014_6_gram37_right := by decide +kernel

private def box27014_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram37_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_6_gram38_run0 : Option (Grid 12) := box27014_6_gram38_run0Rows.map Grid.ofRows
private theorem box27014_6_gram38_run0_eq : (box27014_6_gram37_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_6_gram38_run0 := by decide +kernel

private theorem box27014_6_gram38_run : box27014_6_gram37_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_6_gram38_run0 :=
  box27014_6_gram38_run0_eq

private def box27014_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram38_run0 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box27014_6_gram38_left : Option (Grid 12) := box27014_6_gram38_leftRows.map Grid.ofRows
private theorem box27014_6_gram38_left_eq : splitChild? row27014Orientation.signs box27014_6_gram38_run0 0 0 4 6 (-89930292986378) false = box27014_6_gram38_left := by decide +kernel

private def box27014_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram38_run0 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box27014_6_gram38_right : Option (Grid 12) := box27014_6_gram38_rightRows.map Grid.ofRows
private theorem box27014_6_gram38_right_eq : splitChild? row27014Orientation.signs box27014_6_gram38_run0 0 0 4 6 (-89930292986378) true = box27014_6_gram38_right := by decide +kernel

private def box27014_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram38_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140))).map Grid.toRows)
private def box27014_6_gram39_run0 : Option (Grid 12) := box27014_6_gram39_run0Rows.map Grid.ofRows
private theorem box27014_6_gram39_run0_eq : (box27014_6_gram38_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140)) = box27014_6_gram39_run0 := by decide +kernel

private theorem box27014_6_gram39_run : box27014_6_gram38_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140) = box27014_6_gram39_run0 :=
  box27014_6_gram39_run0_eq

def box27014_6_gram39 : Tree 12 := .close 7 0x3190934091409364916490646140
private theorem box27014_6_gram39_checked : box27014_6_gram39.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box27014_6_gram39_run (by decide +kernel)

private def box27014_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram38_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140))).map Grid.toRows)
private def box27014_6_gram40_run0 : Option (Grid 12) := box27014_6_gram40_run0Rows.map Grid.ofRows
private theorem box27014_6_gram40_run0_eq : (box27014_6_gram38_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140)) = box27014_6_gram40_run0 := by decide +kernel

private theorem box27014_6_gram40_run : box27014_6_gram38_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140) = box27014_6_gram40_run0 :=
  box27014_6_gram40_run0_eq

def box27014_6_gram40 : Tree 12 := .close 6 0x913093109364916490646140
private theorem box27014_6_gram40_checked : box27014_6_gram40.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram40_run (by decide +kernel)

def box27014_6_gram38 : Tree 12 := .split 1 0x9062 4 6 (-89930292986378) box27014_6_gram39 box27014_6_gram40
private theorem box27014_6_gram38_checked : box27014_6_gram38.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box27014_6_gram38_run box27014_6_gram38_left_eq box27014_6_gram38_right_eq box27014_6_gram39_checked box27014_6_gram40_checked

private def box27014_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram37_right.bind (run row27014Orientation.signs 8 0x10866042423132802180421080622160))).map Grid.toRows)
private def box27014_6_gram41_run0 : Option (Grid 12) := box27014_6_gram41_run0Rows.map Grid.ofRows
private theorem box27014_6_gram41_run0_eq : (box27014_6_gram37_right.bind (run row27014Orientation.signs 8 0x10866042423132802180421080622160)) = box27014_6_gram41_run0 := by decide +kernel

private theorem box27014_6_gram41_run : box27014_6_gram37_right.bind (run row27014Orientation.signs 8 0x10866042423132802180421080622160) = box27014_6_gram41_run0 :=
  box27014_6_gram41_run0_eq

def box27014_6_gram41 : Tree 12 := .close 8 0x10866042423132802180421080622160
private theorem box27014_6_gram41_checked : box27014_6_gram41.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram41_run (by decide +kernel)

def box27014_6_gram37 : Tree 12 := .split 4 0x6143634042966043 0 6 (152108357094671) box27014_6_gram38 box27014_6_gram41
private theorem box27014_6_gram37_checked : box27014_6_gram37.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box27014_6_gram37_run box27014_6_gram37_left_eq box27014_6_gram37_right_eq box27014_6_gram38_checked box27014_6_gram41_checked

private def box27014_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram36_right.bind (run row27014Orientation.signs 22 0x934191439341914393419143934191439341914393419276914376816140a496429693649064614360436340))).map Grid.toRows)
private def box27014_6_gram42_run0 : Option (Grid 12) := box27014_6_gram42_run0Rows.map Grid.ofRows
private theorem box27014_6_gram42_run0_eq : (box27014_6_gram36_right.bind (run row27014Orientation.signs 22 0x934191439341914393419143934191439341914393419276914376816140a496429693649064614360436340)) = box27014_6_gram42_run0 := by decide +kernel

private theorem box27014_6_gram42_run : box27014_6_gram36_right.bind (run row27014Orientation.signs 22 0x934191439341914393419143934191439341914393419276914376816140a496429693649064614360436340) = box27014_6_gram42_run0 :=
  box27014_6_gram42_run0_eq

private def box27014_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram42_run0 0 0 0 6 (138903802738494) false).map Grid.toRows)
private def box27014_6_gram42_left : Option (Grid 12) := box27014_6_gram42_leftRows.map Grid.ofRows
private theorem box27014_6_gram42_left_eq : splitChild? row27014Orientation.signs box27014_6_gram42_run0 0 0 0 6 (138903802738494) false = box27014_6_gram42_left := by decide +kernel

private def box27014_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_6_gram42_run0 0 0 0 6 (138903802738494) true).map Grid.toRows)
private def box27014_6_gram42_right : Option (Grid 12) := box27014_6_gram42_rightRows.map Grid.ofRows
private theorem box27014_6_gram42_right_eq : splitChild? row27014Orientation.signs box27014_6_gram42_run0 0 0 0 6 (138903802738494) true = box27014_6_gram42_right := by decide +kernel

private def box27014_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram42_left.bind (run row27014Orientation.signs 25 0x9341934093109143906293419031914093109276906276429341903142609140423032107496927690627681903121606140))).map Grid.toRows)
private def box27014_6_gram43_run0 : Option (Grid 12) := box27014_6_gram43_run0Rows.map Grid.ofRows
private theorem box27014_6_gram43_run0_eq : (box27014_6_gram42_left.bind (run row27014Orientation.signs 25 0x9341934093109143906293419031914093109276906276429341903142609140423032107496927690627681903121606140)) = box27014_6_gram43_run0 := by decide +kernel

private theorem box27014_6_gram43_run : box27014_6_gram42_left.bind (run row27014Orientation.signs 25 0x9341934093109143906293419031914093109276906276429341903142609140423032107496927690627681903121606140) = box27014_6_gram43_run0 :=
  box27014_6_gram43_run0_eq

def box27014_6_gram43 : Tree 12 := .close 25 0x9341934093109143906293419031914093109276906276429341903142609140423032107496927690627681903121606140
private theorem box27014_6_gram43_checked : box27014_6_gram43.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box27014_6_gram43_run (by decide +kernel)

private def box27014_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_6_gram42_right.bind (run row27014Orientation.signs 31 0xa290a26090a4a094a064904393629081a451a490321054639143936290626532a06190312180a16032102186927680636143a0627681a061216063406140))).map Grid.toRows)
private def box27014_6_gram44_run0 : Option (Grid 12) := box27014_6_gram44_run0Rows.map Grid.ofRows
private theorem box27014_6_gram44_run0_eq : (box27014_6_gram42_right.bind (run row27014Orientation.signs 31 0xa290a26090a4a094a064904393629081a451a490321054639143936290626532a06190312180a16032102186927680636143a0627681a061216063406140)) = box27014_6_gram44_run0 := by decide +kernel

private theorem box27014_6_gram44_run : box27014_6_gram42_right.bind (run row27014Orientation.signs 31 0xa290a26090a4a094a064904393629081a451a490321054639143936290626532a06190312180a16032102186927680636143a0627681a061216063406140) = box27014_6_gram44_run0 :=
  box27014_6_gram44_run0_eq

def box27014_6_gram44 : Tree 12 := .close 31 0xa290a26090a4a094a064904393629081a451a490321054639143936290626532a06190312180a16032102186927680636143a0627681a061216063406140
private theorem box27014_6_gram44_checked : box27014_6_gram44.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box27014_6_gram44_run (by decide +kernel)

def box27014_6_gram42 : Tree 12 := .split 22 0x934191439341914393419143934191439341914393419276914376816140a496429693649064614360436340 0 6 (138903802738494) box27014_6_gram43 box27014_6_gram44
private theorem box27014_6_gram42_checked : box27014_6_gram42.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box27014_6_gram42_run box27014_6_gram42_left_eq box27014_6_gram42_right_eq box27014_6_gram43_checked box27014_6_gram44_checked

def box27014_6_gram36 : Tree 12 := .split 0 0x0 4 6 (-66641564686245) box27014_6_gram37 box27014_6_gram42
private theorem box27014_6_gram36_checked : box27014_6_gram36.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box27014_6_gram36_run box27014_6_gram36_left_eq box27014_6_gram36_right_eq box27014_6_gram37_checked box27014_6_gram42_checked

def box27014_6_gram26 : Tree 12 := .split 0 0x0 0 6 (110372116545007) box27014_6_gram27 box27014_6_gram36
private theorem box27014_6_gram26_checked : box27014_6_gram26.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27014_6_gram26_run box27014_6_gram26_left_eq box27014_6_gram26_right_eq box27014_6_gram27_checked box27014_6_gram36_checked

def box27014_6_gram0 : Tree 12 := .split 14 0x92b7b28787b2b28787b22150b2877182615260528531502132802150 4 6 (-113219021286511) box27014_6_gram1 box27014_6_gram26
private theorem box27014_6_gram0_checked : box27014_6_gram0.checkToFrom row27014Orientation.signs (fun _ => false) box27014_6_start = true :=
  Tree.checkToFrom_split_eq box27014_6_gram0_run box27014_6_gram0_left_eq box27014_6_gram0_right_eq box27014_6_gram1_checked box27014_6_gram26_checked

def box27014_6 : CoherenceTree 12 := .box box27014_6_gram0

theorem box27014_6_checked : box27014_6.withAngles row27014Pattern row27014Orientation.signs row27014Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27014Pattern) (s := row27014Orientation.signs) (cuts := row27014Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27014_6_gram0)
    box27014_6_start_eq box27014_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
