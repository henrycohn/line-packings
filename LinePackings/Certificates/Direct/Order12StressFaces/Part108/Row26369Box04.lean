module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26369 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26369_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26369Pattern row26369Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box26369_4_start : Option (Grid 12) := box26369_4_startRows.map Grid.ofRows
private theorem box26369_4_start_eq : (some (angleStart row26369Pattern row26369Cuts (205265626766245, 205635062673177))) = box26369_4_start := by decide +kernel

private def box26369_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_start.bind (run row26369Orientation.signs 5 0x21605493915390438531))).map Grid.toRows)
private def box26369_4_gram0_run0 : Option (Grid 12) := box26369_4_gram0_run0Rows.map Grid.ofRows
private theorem box26369_4_gram0_run0_eq : (box26369_4_start.bind (run row26369Orientation.signs 5 0x21605493915390438531)) = box26369_4_gram0_run0 := by decide +kernel

private theorem box26369_4_gram0_run : box26369_4_start.bind (run row26369Orientation.signs 5 0x21605493915390438531) = box26369_4_gram0_run0 :=
  box26369_4_gram0_run0_eq

private def box26369_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram0_run0 0 0 0 7 (111770001300543) false).map Grid.toRows)
private def box26369_4_gram0_left : Option (Grid 12) := box26369_4_gram0_leftRows.map Grid.ofRows
private theorem box26369_4_gram0_left_eq : splitChild? row26369Orientation.signs box26369_4_gram0_run0 0 0 0 7 (111770001300543) false = box26369_4_gram0_left := by decide +kernel

private def box26369_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram0_run0 0 0 0 7 (111770001300543) true).map Grid.toRows)
private def box26369_4_gram0_right : Option (Grid 12) := box26369_4_gram0_rightRows.map Grid.ofRows
private theorem box26369_4_gram0_right_eq : splitChild? row26369Orientation.signs box26369_4_gram0_run0 0 0 0 7 (111770001300543) true = box26369_4_gram0_right := by decide +kernel

private theorem box26369_4_gram1_run : box26369_4_gram0_left.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram0_left :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram0_left

private def box26369_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram0_left 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box26369_4_gram1_left : Option (Grid 12) := box26369_4_gram1_leftRows.map Grid.ofRows
private theorem box26369_4_gram1_left_eq : splitChild? row26369Orientation.signs box26369_4_gram0_left 0 0 4 7 (-111770001300544) false = box26369_4_gram1_left := by decide +kernel

private def box26369_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram0_left 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box26369_4_gram1_right : Option (Grid 12) := box26369_4_gram1_rightRows.map Grid.ofRows
private theorem box26369_4_gram1_right_eq : splitChild? row26369Orientation.signs box26369_4_gram0_left 0 0 4 7 (-111770001300544) true = box26369_4_gram1_right := by decide +kernel

private def box26369_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_4_gram2_run0 : Option (Grid 12) := box26369_4_gram2_run0Rows.map Grid.ofRows
private theorem box26369_4_gram2_run0_eq : (box26369_4_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_4_gram2_run0 := by decide +kernel

private theorem box26369_4_gram2_run : box26369_4_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_4_gram2_run0 :=
  box26369_4_gram2_run0_eq

private def box26369_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram2_run0 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box26369_4_gram2_left : Option (Grid 12) := box26369_4_gram2_leftRows.map Grid.ofRows
private theorem box26369_4_gram2_left_eq : splitChild? row26369Orientation.signs box26369_4_gram2_run0 0 0 0 7 (64837470614226) false = box26369_4_gram2_left := by decide +kernel

private def box26369_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram2_run0 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box26369_4_gram2_right : Option (Grid 12) := box26369_4_gram2_rightRows.map Grid.ofRows
private theorem box26369_4_gram2_right_eq : splitChild? row26369Orientation.signs box26369_4_gram2_run0 0 0 0 7 (64837470614226) true = box26369_4_gram2_right := by decide +kernel

private def box26369_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130))).map Grid.toRows)
private def box26369_4_gram3_run0 : Option (Grid 12) := box26369_4_gram3_run0Rows.map Grid.ofRows
private theorem box26369_4_gram3_run0_eq : (box26369_4_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130)) = box26369_4_gram3_run0 := by decide +kernel

private theorem box26369_4_gram3_run : box26369_4_gram2_left.bind (run row26369Orientation.signs 9 0xa195a975a175917575937340714074307130) = box26369_4_gram3_run0 :=
  box26369_4_gram3_run0_eq

def box26369_4_gram3 : Tree 12 := .close 9 0xa195a975a175917575937340714074307130
private theorem box26369_4_gram3_checked : box26369_4_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram3_run (by decide +kernel)

private def box26369_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram2_right.bind (run row26369Orientation.signs 2 0x71309072))).map Grid.toRows)
private def box26369_4_gram4_run0 : Option (Grid 12) := box26369_4_gram4_run0Rows.map Grid.ofRows
private theorem box26369_4_gram4_run0_eq : (box26369_4_gram2_right.bind (run row26369Orientation.signs 2 0x71309072)) = box26369_4_gram4_run0 := by decide +kernel

private theorem box26369_4_gram4_run : box26369_4_gram2_right.bind (run row26369Orientation.signs 2 0x71309072) = box26369_4_gram4_run0 :=
  box26369_4_gram4_run0_eq

private def box26369_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram4_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box26369_4_gram4_left : Option (Grid 12) := box26369_4_gram4_leftRows.map Grid.ofRows
private theorem box26369_4_gram4_left_eq : splitChild? row26369Orientation.signs box26369_4_gram4_run0 0 0 4 7 (-158702531986861) false = box26369_4_gram4_left := by decide +kernel

private def box26369_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram4_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box26369_4_gram4_right : Option (Grid 12) := box26369_4_gram4_rightRows.map Grid.ofRows
private theorem box26369_4_gram4_right_eq : splitChild? row26369Orientation.signs box26369_4_gram4_run0 0 0 4 7 (-158702531986861) true = box26369_4_gram4_right := by decide +kernel

private def box26369_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340))).map Grid.toRows)
private def box26369_4_gram5_run0 : Option (Grid 12) := box26369_4_gram5_run0Rows.map Grid.ofRows
private theorem box26369_4_gram5_run0_eq : (box26369_4_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340)) = box26369_4_gram5_run0 := by decide +kernel

private theorem box26369_4_gram5_run : box26369_4_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340) = box26369_4_gram5_run0 :=
  box26369_4_gram5_run0_eq

def box26369_4_gram5 : Tree 12 := .close 5 0x71959184759384737340
private theorem box26369_4_gram5_checked : box26369_4_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram5_run (by decide +kernel)

private def box26369_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram4_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_4_gram6_run0 : Option (Grid 12) := box26369_4_gram6_run0Rows.map Grid.ofRows
private theorem box26369_4_gram6_run0_eq : (box26369_4_gram4_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_4_gram6_run0 := by decide +kernel

private theorem box26369_4_gram6_run : box26369_4_gram4_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_4_gram6_run0 :=
  box26369_4_gram6_run0_eq

def box26369_4_gram6 : Tree 12 := .close 2 0x70949074
private theorem box26369_4_gram6_checked : box26369_4_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box26369_4_gram6_run (by decide +kernel)

def box26369_4_gram4 : Tree 12 := .split 2 0x71309072 4 7 (-158702531986861) box26369_4_gram5 box26369_4_gram6
private theorem box26369_4_gram4_checked : box26369_4_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram4_run box26369_4_gram4_left_eq box26369_4_gram4_right_eq box26369_4_gram5_checked box26369_4_gram6_checked

def box26369_4_gram2 : Tree 12 := .split 1 0x7340 0 7 (64837470614226) box26369_4_gram3 box26369_4_gram4
private theorem box26369_4_gram2_checked : box26369_4_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_4_gram2_run box26369_4_gram2_left_eq box26369_4_gram2_right_eq box26369_4_gram3_checked box26369_4_gram4_checked

private theorem box26369_4_gram7_run : box26369_4_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram1_right

private def box26369_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram1_right 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box26369_4_gram7_left : Option (Grid 12) := box26369_4_gram7_leftRows.map Grid.ofRows
private theorem box26369_4_gram7_left_eq : splitChild? row26369Orientation.signs box26369_4_gram1_right 0 0 4 7 (-64837470614227) false = box26369_4_gram7_left := by decide +kernel

private def box26369_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram1_right 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box26369_4_gram7_right : Option (Grid 12) := box26369_4_gram7_rightRows.map Grid.ofRows
private theorem box26369_4_gram7_right_eq : splitChild? row26369Orientation.signs box26369_4_gram1_right 0 0 4 7 (-64837470614227) true = box26369_4_gram7_right := by decide +kernel

private def box26369_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram7_left.bind (run row26369Orientation.signs 11 0x80938073734173409072704171407041713071947340))).map Grid.toRows)
private def box26369_4_gram8_run0 : Option (Grid 12) := box26369_4_gram8_run0Rows.map Grid.ofRows
private theorem box26369_4_gram8_run0_eq : (box26369_4_gram7_left.bind (run row26369Orientation.signs 11 0x80938073734173409072704171407041713071947340)) = box26369_4_gram8_run0 := by decide +kernel

private theorem box26369_4_gram8_run : box26369_4_gram7_left.bind (run row26369Orientation.signs 11 0x80938073734173409072704171407041713071947340) = box26369_4_gram8_run0 :=
  box26369_4_gram8_run0_eq

private def box26369_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram8_run0 0 0 0 7 (86783467800482) false).map Grid.toRows)
private def box26369_4_gram8_left : Option (Grid 12) := box26369_4_gram8_leftRows.map Grid.ofRows
private theorem box26369_4_gram8_left_eq : splitChild? row26369Orientation.signs box26369_4_gram8_run0 0 0 0 7 (86783467800482) false = box26369_4_gram8_left := by decide +kernel

private def box26369_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram8_run0 0 0 0 7 (86783467800482) true).map Grid.toRows)
private def box26369_4_gram8_right : Option (Grid 12) := box26369_4_gram8_rightRows.map Grid.ofRows
private theorem box26369_4_gram8_right_eq : splitChild? row26369Orientation.signs box26369_4_gram8_run0 0 0 0 7 (86783467800482) true = box26369_4_gram8_right := by decide +kernel

private def box26369_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram8_left.bind (run row26369Orientation.signs 8 0x10949174907491545471754171407410))).map Grid.toRows)
private def box26369_4_gram9_run0 : Option (Grid 12) := box26369_4_gram9_run0Rows.map Grid.ofRows
private theorem box26369_4_gram9_run0_eq : (box26369_4_gram8_left.bind (run row26369Orientation.signs 8 0x10949174907491545471754171407410)) = box26369_4_gram9_run0 := by decide +kernel

private theorem box26369_4_gram9_run : box26369_4_gram8_left.bind (run row26369Orientation.signs 8 0x10949174907491545471754171407410) = box26369_4_gram9_run0 :=
  box26369_4_gram9_run0_eq

def box26369_4_gram9 : Tree 12 := .close 8 0x10949174907491545471754171407410
private theorem box26369_4_gram9_checked : box26369_4_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram9_run (by decide +kernel)

private def box26369_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram8_right.bind (run row26369Orientation.signs 8 0x70949074907292838271827032707340))).map Grid.toRows)
private def box26369_4_gram10_run0 : Option (Grid 12) := box26369_4_gram10_run0Rows.map Grid.ofRows
private theorem box26369_4_gram10_run0_eq : (box26369_4_gram8_right.bind (run row26369Orientation.signs 8 0x70949074907292838271827032707340)) = box26369_4_gram10_run0 := by decide +kernel

private theorem box26369_4_gram10_run : box26369_4_gram8_right.bind (run row26369Orientation.signs 8 0x70949074907292838271827032707340) = box26369_4_gram10_run0 :=
  box26369_4_gram10_run0_eq

def box26369_4_gram10 : Tree 12 := .close 8 0x70949074907292838271827032707340
private theorem box26369_4_gram10_checked : box26369_4_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box26369_4_gram10_run (by decide +kernel)

def box26369_4_gram8 : Tree 12 := .split 11 0x80938073734173409072704171407041713071947340 0 7 (86783467800482) box26369_4_gram9 box26369_4_gram10
private theorem box26369_4_gram8_checked : box26369_4_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box26369_4_gram8_run box26369_4_gram8_left_eq box26369_4_gram8_right_eq box26369_4_gram9_checked box26369_4_gram10_checked

private theorem box26369_4_gram11_run : box26369_4_gram7_right.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram7_right :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram7_right

private def box26369_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram7_right 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box26369_4_gram11_left : Option (Grid 12) := box26369_4_gram11_leftRows.map Grid.ofRows
private theorem box26369_4_gram11_left_eq : splitChild? row26369Orientation.signs box26369_4_gram7_right 0 0 0 7 (64837470614226) false = box26369_4_gram11_left := by decide +kernel

private def box26369_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram7_right 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box26369_4_gram11_right : Option (Grid 12) := box26369_4_gram11_rightRows.map Grid.ofRows
private theorem box26369_4_gram11_right_eq : splitChild? row26369Orientation.signs box26369_4_gram7_right 0 0 0 7 (64837470614226) true = box26369_4_gram11_right := by decide +kernel

private def box26369_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram11_left.bind (run row26369Orientation.signs 20 0x90739043937290727042924142314270213073203210928121303210917421743270734071407120))).map Grid.toRows)
private def box26369_4_gram12_run0 : Option (Grid 12) := box26369_4_gram12_run0Rows.map Grid.ofRows
private theorem box26369_4_gram12_run0_eq : (box26369_4_gram11_left.bind (run row26369Orientation.signs 20 0x90739043937290727042924142314270213073203210928121303210917421743270734071407120)) = box26369_4_gram12_run0 := by decide +kernel

private theorem box26369_4_gram12_run : box26369_4_gram11_left.bind (run row26369Orientation.signs 20 0x90739043937290727042924142314270213073203210928121303210917421743270734071407120) = box26369_4_gram12_run0 :=
  box26369_4_gram12_run0_eq

def box26369_4_gram12 : Tree 12 := .close 20 0x90739043937290727042924142314270213073203210928121303210917421743270734071407120
private theorem box26369_4_gram12_checked : box26369_4_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram12_run (by decide +kernel)

private def box26369_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram11_right.bind (run row26369Orientation.signs 29 0xa1958043847091308043907292818470827091302130321080438470213032102130321080939072213032109274827142703270734071407130))).map Grid.toRows)
private def box26369_4_gram13_run0 : Option (Grid 12) := box26369_4_gram13_run0Rows.map Grid.ofRows
private theorem box26369_4_gram13_run0_eq : (box26369_4_gram11_right.bind (run row26369Orientation.signs 29 0xa1958043847091308043907292818470827091302130321080438470213032102130321080939072213032109274827142703270734071407130)) = box26369_4_gram13_run0 := by decide +kernel

private theorem box26369_4_gram13_run : box26369_4_gram11_right.bind (run row26369Orientation.signs 29 0xa1958043847091308043907292818470827091302130321080438470213032102130321080939072213032109274827142703270734071407130) = box26369_4_gram13_run0 :=
  box26369_4_gram13_run0_eq

private def box26369_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram13_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box26369_4_gram13_left : Option (Grid 12) := box26369_4_gram13_leftRows.map Grid.ofRows
private theorem box26369_4_gram13_left_eq : splitChild? row26369Orientation.signs box26369_4_gram13_run0 0 0 0 7 (88303735957384) false = box26369_4_gram13_left := by decide +kernel

private def box26369_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram13_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box26369_4_gram13_right : Option (Grid 12) := box26369_4_gram13_rightRows.map Grid.ofRows
private theorem box26369_4_gram13_right_eq : splitChild? row26369Orientation.signs box26369_4_gram13_run0 0 0 0 7 (88303735957384) true = box26369_4_gram13_right := by decide +kernel

private def box26369_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram13_left.bind (run row26369Orientation.signs 20 0xa195a953a932a3219140923091302130a120a310a387a08780439072a82192808470827032707340))).map Grid.toRows)
private def box26369_4_gram14_run0 : Option (Grid 12) := box26369_4_gram14_run0Rows.map Grid.ofRows
private theorem box26369_4_gram14_run0_eq : (box26369_4_gram13_left.bind (run row26369Orientation.signs 20 0xa195a953a932a3219140923091302130a120a310a387a08780439072a82192808470827032707340)) = box26369_4_gram14_run0 := by decide +kernel

private theorem box26369_4_gram14_run : box26369_4_gram13_left.bind (run row26369Orientation.signs 20 0xa195a953a932a3219140923091302130a120a310a387a08780439072a82192808470827032707340) = box26369_4_gram14_run0 :=
  box26369_4_gram14_run0_eq

def box26369_4_gram14 : Tree 12 := .close 20 0xa195a953a932a3219140923091302130a120a310a387a08780439072a82192808470827032707340
private theorem box26369_4_gram14_checked : box26369_4_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram14_run (by decide +kernel)

private def box26369_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram13_right.bind (run row26369Orientation.signs 19 0xa25121305210509885a75297a18771a5a195a982a18290727541a82192808270327073407140))).map Grid.toRows)
private def box26369_4_gram15_run0 : Option (Grid 12) := box26369_4_gram15_run0Rows.map Grid.ofRows
private theorem box26369_4_gram15_run0_eq : (box26369_4_gram13_right.bind (run row26369Orientation.signs 19 0xa25121305210509885a75297a18771a5a195a982a18290727541a82192808270327073407140)) = box26369_4_gram15_run0 := by decide +kernel

private theorem box26369_4_gram15_run : box26369_4_gram13_right.bind (run row26369Orientation.signs 19 0xa25121305210509885a75297a18771a5a195a982a18290727541a82192808270327073407140) = box26369_4_gram15_run0 :=
  box26369_4_gram15_run0_eq

def box26369_4_gram15 : Tree 12 := .close 19 0xa25121305210509885a75297a18771a5a195a982a18290727541a82192808270327073407140
private theorem box26369_4_gram15_checked : box26369_4_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box26369_4_gram15_run (by decide +kernel)

def box26369_4_gram13 : Tree 12 := .split 29 0xa1958043847091308043907292818470827091302130321080438470213032102130321080939072213032109274827142703270734071407130 0 7 (88303735957384) box26369_4_gram14 box26369_4_gram15
private theorem box26369_4_gram13_checked : box26369_4_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram13_run box26369_4_gram13_left_eq box26369_4_gram13_right_eq box26369_4_gram14_checked box26369_4_gram15_checked

def box26369_4_gram11 : Tree 12 := .split 0 0x0 0 7 (64837470614226) box26369_4_gram12 box26369_4_gram13
private theorem box26369_4_gram11_checked : box26369_4_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram11_run box26369_4_gram11_left_eq box26369_4_gram11_right_eq box26369_4_gram12_checked box26369_4_gram13_checked

def box26369_4_gram7 : Tree 12 := .split 0 0x0 4 7 (-64837470614227) box26369_4_gram8 box26369_4_gram11
private theorem box26369_4_gram7_checked : box26369_4_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram7_run box26369_4_gram7_left_eq box26369_4_gram7_right_eq box26369_4_gram8_checked box26369_4_gram11_checked

def box26369_4_gram1 : Tree 12 := .split 0 0x0 4 7 (-111770001300544) box26369_4_gram2 box26369_4_gram7
private theorem box26369_4_gram1_checked : box26369_4_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_4_gram1_run box26369_4_gram1_left_eq box26369_4_gram1_right_eq box26369_4_gram2_checked box26369_4_gram7_checked

private theorem box26369_4_gram16_run : box26369_4_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram0_right

private def box26369_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram0_right 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box26369_4_gram16_left : Option (Grid 12) := box26369_4_gram16_leftRows.map Grid.ofRows
private theorem box26369_4_gram16_left_eq : splitChild? row26369Orientation.signs box26369_4_gram0_right 0 0 4 7 (-111770001300544) false = box26369_4_gram16_left := by decide +kernel

private def box26369_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram0_right 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box26369_4_gram16_right : Option (Grid 12) := box26369_4_gram16_rightRows.map Grid.ofRows
private theorem box26369_4_gram16_right_eq : splitChild? row26369Orientation.signs box26369_4_gram0_right 0 0 4 7 (-111770001300544) true = box26369_4_gram16_right := by decide +kernel

private theorem box26369_4_gram17_run : box26369_4_gram16_left.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram16_left :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram16_left

private def box26369_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram16_left 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box26369_4_gram17_left : Option (Grid 12) := box26369_4_gram17_leftRows.map Grid.ofRows
private theorem box26369_4_gram17_left_eq : splitChild? row26369Orientation.signs box26369_4_gram16_left 0 0 0 7 (158702531986860) false = box26369_4_gram17_left := by decide +kernel

private def box26369_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram16_left 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box26369_4_gram17_right : Option (Grid 12) := box26369_4_gram17_rightRows.map Grid.ofRows
private theorem box26369_4_gram17_right_eq : splitChild? row26369Orientation.signs box26369_4_gram16_left 0 0 0 7 (158702531986860) true = box26369_4_gram17_right := by decide +kernel

private theorem box26369_4_gram18_run : box26369_4_gram17_left.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram17_left :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram17_left

private def box26369_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram17_left 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box26369_4_gram18_left : Option (Grid 12) := box26369_4_gram18_leftRows.map Grid.ofRows
private theorem box26369_4_gram18_left_eq : splitChild? row26369Orientation.signs box26369_4_gram17_left 0 0 4 7 (-158702531986861) false = box26369_4_gram18_left := by decide +kernel

private def box26369_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram17_left 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box26369_4_gram18_right : Option (Grid 12) := box26369_4_gram18_rightRows.map Grid.ofRows
private theorem box26369_4_gram18_right_eq : splitChild? row26369Orientation.signs box26369_4_gram17_left 0 0 4 7 (-158702531986861) true = box26369_4_gram18_right := by decide +kernel

private def box26369_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram18_left.bind (run row26369Orientation.signs 9 0xa19791a571a5a195a9757184759384737340))).map Grid.toRows)
private def box26369_4_gram19_run0 : Option (Grid 12) := box26369_4_gram19_run0Rows.map Grid.ofRows
private theorem box26369_4_gram19_run0_eq : (box26369_4_gram18_left.bind (run row26369Orientation.signs 9 0xa19791a571a5a195a9757184759384737340)) = box26369_4_gram19_run0 := by decide +kernel

private theorem box26369_4_gram19_run : box26369_4_gram18_left.bind (run row26369Orientation.signs 9 0xa19791a571a5a195a9757184759384737340) = box26369_4_gram19_run0 :=
  box26369_4_gram19_run0_eq

def box26369_4_gram19 : Tree 12 := .close 9 0xa19791a571a5a195a9757184759384737340
private theorem box26369_4_gram19_checked : box26369_4_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram19_run (by decide +kernel)

private theorem box26369_4_gram20_run : box26369_4_gram18_right.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram18_right :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram18_right

private def box26369_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram18_right 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box26369_4_gram20_left : Option (Grid 12) := box26369_4_gram20_leftRows.map Grid.ofRows
private theorem box26369_4_gram20_left_eq : splitChild? row26369Orientation.signs box26369_4_gram18_right 0 0 0 7 (135236266643701) false = box26369_4_gram20_left := by decide +kernel

private def box26369_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram18_right 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box26369_4_gram20_right : Option (Grid 12) := box26369_4_gram20_rightRows.map Grid.ofRows
private theorem box26369_4_gram20_right_eq : splitChild? row26369Orientation.signs box26369_4_gram18_right 0 0 0 7 (135236266643701) true = box26369_4_gram20_right := by decide +kernel

private def box26369_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram20_left.bind (run row26369Orientation.signs 12 0x982192708270914021307094907490838073907232707340))).map Grid.toRows)
private def box26369_4_gram21_run0 : Option (Grid 12) := box26369_4_gram21_run0Rows.map Grid.ofRows
private theorem box26369_4_gram21_run0_eq : (box26369_4_gram20_left.bind (run row26369Orientation.signs 12 0x982192708270914021307094907490838073907232707340)) = box26369_4_gram21_run0 := by decide +kernel

private theorem box26369_4_gram21_run : box26369_4_gram20_left.bind (run row26369Orientation.signs 12 0x982192708270914021307094907490838073907232707340) = box26369_4_gram21_run0 :=
  box26369_4_gram21_run0_eq

def box26369_4_gram21 : Tree 12 := .close 12 0x982192708270914021307094907490838073907232707340
private theorem box26369_4_gram21_checked : box26369_4_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram21_run (by decide +kernel)

private def box26369_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram20_right.bind (run row26369Orientation.signs 13 0x7094907490729274928342318270213090838073427032707340))).map Grid.toRows)
private def box26369_4_gram22_run0 : Option (Grid 12) := box26369_4_gram22_run0Rows.map Grid.ofRows
private theorem box26369_4_gram22_run0_eq : (box26369_4_gram20_right.bind (run row26369Orientation.signs 13 0x7094907490729274928342318270213090838073427032707340)) = box26369_4_gram22_run0 := by decide +kernel

private theorem box26369_4_gram22_run : box26369_4_gram20_right.bind (run row26369Orientation.signs 13 0x7094907490729274928342318270213090838073427032707340) = box26369_4_gram22_run0 :=
  box26369_4_gram22_run0_eq

def box26369_4_gram22 : Tree 12 := .close 13 0x7094907490729274928342318270213090838073427032707340
private theorem box26369_4_gram22_checked : box26369_4_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box26369_4_gram22_run (by decide +kernel)

def box26369_4_gram20 : Tree 12 := .split 0 0x0 0 7 (135236266643701) box26369_4_gram21 box26369_4_gram22
private theorem box26369_4_gram20_checked : box26369_4_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram20_run box26369_4_gram20_left_eq box26369_4_gram20_right_eq box26369_4_gram21_checked box26369_4_gram22_checked

def box26369_4_gram18 : Tree 12 := .split 0 0x0 4 7 (-158702531986861) box26369_4_gram19 box26369_4_gram20
private theorem box26369_4_gram18_checked : box26369_4_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box26369_4_gram18_run box26369_4_gram18_left_eq box26369_4_gram18_right_eq box26369_4_gram19_checked box26369_4_gram20_checked

private def box26369_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram17_right.bind (run row26369Orientation.signs 3 0x908380747320))).map Grid.toRows)
private def box26369_4_gram23_run0 : Option (Grid 12) := box26369_4_gram23_run0Rows.map Grid.ofRows
private theorem box26369_4_gram23_run0_eq : (box26369_4_gram17_right.bind (run row26369Orientation.signs 3 0x908380747320)) = box26369_4_gram23_run0 := by decide +kernel

private theorem box26369_4_gram23_run : box26369_4_gram17_right.bind (run row26369Orientation.signs 3 0x908380747320) = box26369_4_gram23_run0 :=
  box26369_4_gram23_run0_eq

private def box26369_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram23_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box26369_4_gram23_left : Option (Grid 12) := box26369_4_gram23_leftRows.map Grid.ofRows
private theorem box26369_4_gram23_left_eq : splitChild? row26369Orientation.signs box26369_4_gram23_run0 0 0 4 7 (-158702531986861) false = box26369_4_gram23_left := by decide +kernel

private def box26369_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram23_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box26369_4_gram23_right : Option (Grid 12) := box26369_4_gram23_rightRows.map Grid.ofRows
private theorem box26369_4_gram23_right_eq : splitChild? row26369Orientation.signs box26369_4_gram23_run0 0 0 4 7 (-158702531986861) true = box26369_4_gram23_right := by decide +kernel

private def box26369_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram23_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340))).map Grid.toRows)
private def box26369_4_gram24_run0 : Option (Grid 12) := box26369_4_gram24_run0Rows.map Grid.ofRows
private theorem box26369_4_gram24_run0_eq : (box26369_4_gram23_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340)) = box26369_4_gram24_run0 := by decide +kernel

private theorem box26369_4_gram24_run : box26369_4_gram23_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340) = box26369_4_gram24_run0 :=
  box26369_4_gram24_run0_eq

def box26369_4_gram24 : Tree 12 := .close 6 0x719591847184759384737340
private theorem box26369_4_gram24_checked : box26369_4_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram24_run (by decide +kernel)

private def box26369_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram23_right.bind (run row26369Orientation.signs 2 0x76949640))).map Grid.toRows)
private def box26369_4_gram25_run0 : Option (Grid 12) := box26369_4_gram25_run0Rows.map Grid.ofRows
private theorem box26369_4_gram25_run0_eq : (box26369_4_gram23_right.bind (run row26369Orientation.signs 2 0x76949640)) = box26369_4_gram25_run0 := by decide +kernel

private theorem box26369_4_gram25_run : box26369_4_gram23_right.bind (run row26369Orientation.signs 2 0x76949640) = box26369_4_gram25_run0 :=
  box26369_4_gram25_run0_eq

private def box26369_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram25_run0 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box26369_4_gram25_left : Option (Grid 12) := box26369_4_gram25_leftRows.map Grid.ofRows
private theorem box26369_4_gram25_left_eq : splitChild? row26369Orientation.signs box26369_4_gram25_run0 0 0 0 7 (182168797330018) false = box26369_4_gram25_left := by decide +kernel

private def box26369_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram25_run0 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box26369_4_gram25_right : Option (Grid 12) := box26369_4_gram25_rightRows.map Grid.ofRows
private theorem box26369_4_gram25_right_eq : splitChild? row26369Orientation.signs box26369_4_gram25_run0 0 0 0 7 (182168797330018) true = box26369_4_gram25_right := by decide +kernel

private def box26369_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram25_left.bind (run row26369Orientation.signs 15 0x609776949674607276424231964021404297928390838073827032707340))).map Grid.toRows)
private def box26369_4_gram26_run0 : Option (Grid 12) := box26369_4_gram26_run0Rows.map Grid.ofRows
private theorem box26369_4_gram26_run0_eq : (box26369_4_gram25_left.bind (run row26369Orientation.signs 15 0x609776949674607276424231964021404297928390838073827032707340)) = box26369_4_gram26_run0 := by decide +kernel

private theorem box26369_4_gram26_run : box26369_4_gram25_left.bind (run row26369Orientation.signs 15 0x609776949674607276424231964021404297928390838073827032707340) = box26369_4_gram26_run0 :=
  box26369_4_gram26_run0_eq

def box26369_4_gram26 : Tree 12 := .close 15 0x609776949674607276424231964021404297928390838073827032707340
private theorem box26369_4_gram26_checked : box26369_4_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram26_run (by decide +kernel)

private def box26369_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram25_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320))).map Grid.toRows)
private def box26369_4_gram27_run0 : Option (Grid 12) := box26369_4_gram27_run0Rows.map Grid.ofRows
private theorem box26369_4_gram27_run0_eq : (box26369_4_gram25_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320)) = box26369_4_gram27_run0 := by decide +kernel

private theorem box26369_4_gram27_run : box26369_4_gram25_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320) = box26369_4_gram27_run0 :=
  box26369_4_gram27_run0_eq

def box26369_4_gram27 : Tree 12 := .close 7 0x4120429792838273327073407320
private theorem box26369_4_gram27_checked : box26369_4_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box26369_4_gram27_run (by decide +kernel)

def box26369_4_gram25 : Tree 12 := .split 2 0x76949640 0 7 (182168797330018) box26369_4_gram26 box26369_4_gram27
private theorem box26369_4_gram25_checked : box26369_4_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram25_run box26369_4_gram25_left_eq box26369_4_gram25_right_eq box26369_4_gram26_checked box26369_4_gram27_checked

def box26369_4_gram23 : Tree 12 := .split 3 0x908380747320 4 7 (-158702531986861) box26369_4_gram24 box26369_4_gram25
private theorem box26369_4_gram23_checked : box26369_4_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram23_run box26369_4_gram23_left_eq box26369_4_gram23_right_eq box26369_4_gram24_checked box26369_4_gram25_checked

def box26369_4_gram17 : Tree 12 := .split 0 0x0 0 7 (158702531986860) box26369_4_gram18 box26369_4_gram23
private theorem box26369_4_gram17_checked : box26369_4_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box26369_4_gram17_run box26369_4_gram17_left_eq box26369_4_gram17_right_eq box26369_4_gram18_checked box26369_4_gram23_checked

private theorem box26369_4_gram28_run : box26369_4_gram16_right.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram16_right :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram16_right

private def box26369_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram16_right 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box26369_4_gram28_left : Option (Grid 12) := box26369_4_gram28_leftRows.map Grid.ofRows
private theorem box26369_4_gram28_left_eq : splitChild? row26369Orientation.signs box26369_4_gram16_right 0 0 0 7 (158702531986860) false = box26369_4_gram28_left := by decide +kernel

private def box26369_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram16_right 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box26369_4_gram28_right : Option (Grid 12) := box26369_4_gram28_rightRows.map Grid.ofRows
private theorem box26369_4_gram28_right_eq : splitChild? row26369Orientation.signs box26369_4_gram16_right 0 0 0 7 (158702531986860) true = box26369_4_gram28_right := by decide +kernel

private theorem box26369_4_gram29_run : box26369_4_gram28_left.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram28_left :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram28_left

private def box26369_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram28_left 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box26369_4_gram29_left : Option (Grid 12) := box26369_4_gram29_leftRows.map Grid.ofRows
private theorem box26369_4_gram29_left_eq : splitChild? row26369Orientation.signs box26369_4_gram28_left 0 0 4 7 (-64837470614227) false = box26369_4_gram29_left := by decide +kernel

private def box26369_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram28_left 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box26369_4_gram29_right : Option (Grid 12) := box26369_4_gram29_rightRows.map Grid.ofRows
private theorem box26369_4_gram29_right_eq : splitChild? row26369Orientation.signs box26369_4_gram28_left 0 0 4 7 (-64837470614227) true = box26369_4_gram29_right := by decide +kernel

private theorem box26369_4_gram30_run : box26369_4_gram29_left.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram29_left :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram29_left

private def box26369_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram29_left 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box26369_4_gram30_left : Option (Grid 12) := box26369_4_gram30_leftRows.map Grid.ofRows
private theorem box26369_4_gram30_left_eq : splitChild? row26369Orientation.signs box26369_4_gram29_left 0 0 0 7 (135236266643701) false = box26369_4_gram30_left := by decide +kernel

private def box26369_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram29_left 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box26369_4_gram30_right : Option (Grid 12) := box26369_4_gram30_rightRows.map Grid.ofRows
private theorem box26369_4_gram30_right_eq : splitChild? row26369Orientation.signs box26369_4_gram29_left 0 0 0 7 (135236266643701) true = box26369_4_gram30_right := by decide +kernel

private def box26369_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram30_left.bind (run row26369Orientation.signs 8 0x40977094907292838270807332707340))).map Grid.toRows)
private def box26369_4_gram31_run0 : Option (Grid 12) := box26369_4_gram31_run0Rows.map Grid.ofRows
private theorem box26369_4_gram31_run0_eq : (box26369_4_gram30_left.bind (run row26369Orientation.signs 8 0x40977094907292838270807332707340)) = box26369_4_gram31_run0 := by decide +kernel

private theorem box26369_4_gram31_run : box26369_4_gram30_left.bind (run row26369Orientation.signs 8 0x40977094907292838270807332707340) = box26369_4_gram31_run0 :=
  box26369_4_gram31_run0_eq

def box26369_4_gram31 : Tree 12 := .close 8 0x40977094907292838270807332707340
private theorem box26369_4_gram31_checked : box26369_4_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram31_run (by decide +kernel)

private def box26369_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram30_right.bind (run row26369Orientation.signs 13 0x91a5a982a1822180827091309074809390729283827332707340))).map Grid.toRows)
private def box26369_4_gram32_run0 : Option (Grid 12) := box26369_4_gram32_run0Rows.map Grid.ofRows
private theorem box26369_4_gram32_run0_eq : (box26369_4_gram30_right.bind (run row26369Orientation.signs 13 0x91a5a982a1822180827091309074809390729283827332707340)) = box26369_4_gram32_run0 := by decide +kernel

private theorem box26369_4_gram32_run : box26369_4_gram30_right.bind (run row26369Orientation.signs 13 0x91a5a982a1822180827091309074809390729283827332707340) = box26369_4_gram32_run0 :=
  box26369_4_gram32_run0_eq

def box26369_4_gram32 : Tree 12 := .close 13 0x91a5a982a1822180827091309074809390729283827332707340
private theorem box26369_4_gram32_checked : box26369_4_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box26369_4_gram32_run (by decide +kernel)

def box26369_4_gram30 : Tree 12 := .split 0 0x0 0 7 (135236266643701) box26369_4_gram31 box26369_4_gram32
private theorem box26369_4_gram30_checked : box26369_4_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box26369_4_gram30_run box26369_4_gram30_left_eq box26369_4_gram30_right_eq box26369_4_gram31_checked box26369_4_gram32_checked

private def box26369_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram29_right.bind (run row26369Orientation.signs 4 0x8093907292744270))).map Grid.toRows)
private def box26369_4_gram33_run0 : Option (Grid 12) := box26369_4_gram33_run0Rows.map Grid.ofRows
private theorem box26369_4_gram33_run0_eq : (box26369_4_gram29_right.bind (run row26369Orientation.signs 4 0x8093907292744270)) = box26369_4_gram33_run0 := by decide +kernel

private theorem box26369_4_gram33_run : box26369_4_gram29_right.bind (run row26369Orientation.signs 4 0x8093907292744270) = box26369_4_gram33_run0 :=
  box26369_4_gram33_run0_eq

private def box26369_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram33_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box26369_4_gram33_left : Option (Grid 12) := box26369_4_gram33_leftRows.map Grid.ofRows
private theorem box26369_4_gram33_left_eq : splitChild? row26369Orientation.signs box26369_4_gram33_run0 0 0 0 7 (135236266643701) false = box26369_4_gram33_left := by decide +kernel

private def box26369_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram33_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box26369_4_gram33_right : Option (Grid 12) := box26369_4_gram33_rightRows.map Grid.ofRows
private theorem box26369_4_gram33_right_eq : splitChild? row26369Orientation.signs box26369_4_gram33_run0 0 0 0 7 (135236266643701) true = box26369_4_gram33_right := by decide +kernel

private def box26369_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram33_left.bind (run row26369Orientation.signs 16 0xa195a982a182a951218082709140913091a58093a982a1829072928021808270))).map Grid.toRows)
private def box26369_4_gram34_run0 : Option (Grid 12) := box26369_4_gram34_run0Rows.map Grid.ofRows
private theorem box26369_4_gram34_run0_eq : (box26369_4_gram33_left.bind (run row26369Orientation.signs 16 0xa195a982a182a951218082709140913091a58093a982a1829072928021808270)) = box26369_4_gram34_run0 := by decide +kernel

private theorem box26369_4_gram34_run : box26369_4_gram33_left.bind (run row26369Orientation.signs 16 0xa195a982a182a951218082709140913091a58093a982a1829072928021808270) = box26369_4_gram34_run0 :=
  box26369_4_gram34_run0_eq

def box26369_4_gram34 : Tree 12 := .close 16 0xa195a982a182a951218082709140913091a58093a982a1829072928021808270
private theorem box26369_4_gram34_checked : box26369_4_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram34_run (by decide +kernel)

private def box26369_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram33_right.bind (run row26369Orientation.signs 16 0xa195a982a1829281218082709140913091a58093a982a1829072928021808270))).map Grid.toRows)
private def box26369_4_gram35_run0 : Option (Grid 12) := box26369_4_gram35_run0Rows.map Grid.ofRows
private theorem box26369_4_gram35_run0_eq : (box26369_4_gram33_right.bind (run row26369Orientation.signs 16 0xa195a982a1829281218082709140913091a58093a982a1829072928021808270)) = box26369_4_gram35_run0 := by decide +kernel

private theorem box26369_4_gram35_run : box26369_4_gram33_right.bind (run row26369Orientation.signs 16 0xa195a982a1829281218082709140913091a58093a982a1829072928021808270) = box26369_4_gram35_run0 :=
  box26369_4_gram35_run0_eq

def box26369_4_gram35 : Tree 12 := .close 16 0xa195a982a1829281218082709140913091a58093a982a1829072928021808270
private theorem box26369_4_gram35_checked : box26369_4_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box26369_4_gram35_run (by decide +kernel)

def box26369_4_gram33 : Tree 12 := .split 4 0x8093907292744270 0 7 (135236266643701) box26369_4_gram34 box26369_4_gram35
private theorem box26369_4_gram33_checked : box26369_4_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram33_run box26369_4_gram33_left_eq box26369_4_gram33_right_eq box26369_4_gram34_checked box26369_4_gram35_checked

def box26369_4_gram29 : Tree 12 := .split 0 0x0 4 7 (-64837470614227) box26369_4_gram30 box26369_4_gram33
private theorem box26369_4_gram29_checked : box26369_4_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box26369_4_gram29_run box26369_4_gram29_left_eq box26369_4_gram29_right_eq box26369_4_gram30_checked box26369_4_gram33_checked

private def box26369_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram28_right.bind (run row26369Orientation.signs 2 0x80727320))).map Grid.toRows)
private def box26369_4_gram36_run0 : Option (Grid 12) := box26369_4_gram36_run0Rows.map Grid.ofRows
private theorem box26369_4_gram36_run0_eq : (box26369_4_gram28_right.bind (run row26369Orientation.signs 2 0x80727320)) = box26369_4_gram36_run0 := by decide +kernel

private theorem box26369_4_gram36_run : box26369_4_gram28_right.bind (run row26369Orientation.signs 2 0x80727320) = box26369_4_gram36_run0 :=
  box26369_4_gram36_run0_eq

private def box26369_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram36_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box26369_4_gram36_left : Option (Grid 12) := box26369_4_gram36_leftRows.map Grid.ofRows
private theorem box26369_4_gram36_left_eq : splitChild? row26369Orientation.signs box26369_4_gram36_run0 0 0 4 7 (-64837470614227) false = box26369_4_gram36_left := by decide +kernel

private def box26369_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram36_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box26369_4_gram36_right : Option (Grid 12) := box26369_4_gram36_rightRows.map Grid.ofRows
private theorem box26369_4_gram36_right_eq : splitChild? row26369Orientation.signs box26369_4_gram36_run0 0 0 4 7 (-64837470614227) true = box26369_4_gram36_right := by decide +kernel

private theorem box26369_4_gram37_run : box26369_4_gram36_left.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram36_left :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram36_left

private def box26369_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram36_left 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box26369_4_gram37_left : Option (Grid 12) := box26369_4_gram37_leftRows.map Grid.ofRows
private theorem box26369_4_gram37_left_eq : splitChild? row26369Orientation.signs box26369_4_gram36_left 0 0 0 7 (182168797330018) false = box26369_4_gram37_left := by decide +kernel

private def box26369_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram36_left 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box26369_4_gram37_right : Option (Grid 12) := box26369_4_gram37_rightRows.map Grid.ofRows
private theorem box26369_4_gram37_right_eq : splitChild? row26369Orientation.signs box26369_4_gram36_left 0 0 0 7 (182168797330018) true = box26369_4_gram37_right := by decide +kernel

private def box26369_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram37_left.bind (run row26369Orientation.signs 25 0x90729281904182709130908791a5a982a18290728072a8212180827080939283907280728271713021309283827032707340))).map Grid.toRows)
private def box26369_4_gram38_run0 : Option (Grid 12) := box26369_4_gram38_run0Rows.map Grid.ofRows
private theorem box26369_4_gram38_run0_eq : (box26369_4_gram37_left.bind (run row26369Orientation.signs 25 0x90729281904182709130908791a5a982a18290728072a8212180827080939283907280728271713021309283827032707340)) = box26369_4_gram38_run0 := by decide +kernel

private theorem box26369_4_gram38_run : box26369_4_gram37_left.bind (run row26369Orientation.signs 25 0x90729281904182709130908791a5a982a18290728072a8212180827080939283907280728271713021309283827032707340) = box26369_4_gram38_run0 :=
  box26369_4_gram38_run0_eq

def box26369_4_gram38 : Tree 12 := .close 25 0x90729281904182709130908791a5a982a18290728072a8212180827080939283907280728271713021309283827032707340
private theorem box26369_4_gram38_checked : box26369_4_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram38_run (by decide +kernel)

private def box26369_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram37_right.bind (run row26369Orientation.signs 32 0xa953a940a430a395a374a074a382a471a0518270a8408430a497a387a0748093a982a182a87290728072a4718271a0512140a4974297928382718270714071302130327073407320))).map Grid.toRows)
private def box26369_4_gram39_run0 : Option (Grid 12) := box26369_4_gram39_run0Rows.map Grid.ofRows
private theorem box26369_4_gram39_run0_eq : (box26369_4_gram37_right.bind (run row26369Orientation.signs 32 0xa953a940a430a395a374a074a382a471a0518270a8408430a497a387a0748093a982a182a87290728072a4718271a0512140a4974297928382718270714071302130327073407320)) = box26369_4_gram39_run0 := by decide +kernel

private def box26369_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram39_run0.bind (run row26369Orientation.signs 4 0xa953a940a430a395))).map Grid.toRows)
private def box26369_4_gram39_run32 : Option (Grid 12) := box26369_4_gram39_run32Rows.map Grid.ofRows
private theorem box26369_4_gram39_run32_eq : (box26369_4_gram39_run0.bind (run row26369Orientation.signs 4 0xa953a940a430a395)) = box26369_4_gram39_run32 := by decide +kernel

private theorem box26369_4_gram39_run : box26369_4_gram37_right.bind (run row26369Orientation.signs 36 0xa953a940a430a395a374a074a382a471a0518270a8408430a497a387a0748093a982a182a87290728072a4718271a0512140a4974297928382718270714071302130327073407320) = box26369_4_gram39_run32 :=
  run_from_eq row26369Orientation.signs 32 4 0xa953a940a430a395a374a074a382a471a0518270a8408430a497a387a0748093a982a182a87290728072a4718271a0512140a4974297928382718270714071302130327073407320 box26369_4_gram39_run0_eq (box26369_4_gram39_run32_eq)

def box26369_4_gram39 : Tree 12 := .close 36 0xa953a940a430a395a374a074a382a471a0518270a8408430a497a387a0748093a982a182a87290728072a4718271a0512140a4974297928382718270714071302130327073407320
private theorem box26369_4_gram39_checked : box26369_4_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box26369_4_gram39_run (by decide +kernel)

def box26369_4_gram37 : Tree 12 := .split 0 0x0 0 7 (182168797330018) box26369_4_gram38 box26369_4_gram39
private theorem box26369_4_gram37_checked : box26369_4_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box26369_4_gram37_run box26369_4_gram37_left_eq box26369_4_gram37_right_eq box26369_4_gram38_checked box26369_4_gram39_checked

private theorem box26369_4_gram40_run : box26369_4_gram36_right.bind (run row26369Orientation.signs 0 0x0) = box26369_4_gram36_right :=
  run_from_zero row26369Orientation.signs 0 box26369_4_gram36_right

private def box26369_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram36_right 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box26369_4_gram40_left : Option (Grid 12) := box26369_4_gram40_leftRows.map Grid.ofRows
private theorem box26369_4_gram40_left_eq : splitChild? row26369Orientation.signs box26369_4_gram36_right 0 0 0 7 (182168797330018) false = box26369_4_gram40_left := by decide +kernel

private def box26369_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_4_gram36_right 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box26369_4_gram40_right : Option (Grid 12) := box26369_4_gram40_rightRows.map Grid.ofRows
private theorem box26369_4_gram40_right_eq : splitChild? row26369Orientation.signs box26369_4_gram36_right 0 0 0 7 (182168797330018) true = box26369_4_gram40_right := by decide +kernel

private def box26369_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram40_left.bind (run row26369Orientation.signs 25 0x93a5a982a382a872827121808270a38780939283a872a3729072807282713270734021409274427173418270427071407130))).map Grid.toRows)
private def box26369_4_gram41_run0 : Option (Grid 12) := box26369_4_gram41_run0Rows.map Grid.ofRows
private theorem box26369_4_gram41_run0_eq : (box26369_4_gram40_left.bind (run row26369Orientation.signs 25 0x93a5a982a382a872827121808270a38780939283a872a3729072807282713270734021409274427173418270427071407130)) = box26369_4_gram41_run0 := by decide +kernel

private theorem box26369_4_gram41_run : box26369_4_gram40_left.bind (run row26369Orientation.signs 25 0x93a5a982a382a872827121808270a38780939283a872a3729072807282713270734021409274427173418270427071407130) = box26369_4_gram41_run0 :=
  box26369_4_gram41_run0_eq

def box26369_4_gram41 : Tree 12 := .close 25 0x93a5a982a382a872827121808270a38780939283a872a3729072807282713270734021409274427173418270427071407130
private theorem box26369_4_gram41_checked : box26369_4_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box26369_4_gram41_run (by decide +kernel)

private def box26369_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_4_gram40_right.bind (run row26369Orientation.signs 23 0xa953a982a382a83282712180a387a3958093a98290729283a3728271327073402130734182703270714071307320))).map Grid.toRows)
private def box26369_4_gram42_run0 : Option (Grid 12) := box26369_4_gram42_run0Rows.map Grid.ofRows
private theorem box26369_4_gram42_run0_eq : (box26369_4_gram40_right.bind (run row26369Orientation.signs 23 0xa953a982a382a83282712180a387a3958093a98290729283a3728271327073402130734182703270714071307320)) = box26369_4_gram42_run0 := by decide +kernel

private theorem box26369_4_gram42_run : box26369_4_gram40_right.bind (run row26369Orientation.signs 23 0xa953a982a382a83282712180a387a3958093a98290729283a3728271327073402130734182703270714071307320) = box26369_4_gram42_run0 :=
  box26369_4_gram42_run0_eq

def box26369_4_gram42 : Tree 12 := .close 23 0xa953a982a382a83282712180a387a3958093a98290729283a3728271327073402130734182703270714071307320
private theorem box26369_4_gram42_checked : box26369_4_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box26369_4_gram42_run (by decide +kernel)

def box26369_4_gram40 : Tree 12 := .split 0 0x0 0 7 (182168797330018) box26369_4_gram41 box26369_4_gram42
private theorem box26369_4_gram40_checked : box26369_4_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram40_run box26369_4_gram40_left_eq box26369_4_gram40_right_eq box26369_4_gram41_checked box26369_4_gram42_checked

def box26369_4_gram36 : Tree 12 := .split 2 0x80727320 4 7 (-64837470614227) box26369_4_gram37 box26369_4_gram40
private theorem box26369_4_gram36_checked : box26369_4_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram36_run box26369_4_gram36_left_eq box26369_4_gram36_right_eq box26369_4_gram37_checked box26369_4_gram40_checked

def box26369_4_gram28 : Tree 12 := .split 0 0x0 0 7 (158702531986860) box26369_4_gram29 box26369_4_gram36
private theorem box26369_4_gram28_checked : box26369_4_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram28_run box26369_4_gram28_left_eq box26369_4_gram28_right_eq box26369_4_gram29_checked box26369_4_gram36_checked

def box26369_4_gram16 : Tree 12 := .split 0 0x0 4 7 (-111770001300544) box26369_4_gram17 box26369_4_gram28
private theorem box26369_4_gram16_checked : box26369_4_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_4_gram16_run box26369_4_gram16_left_eq box26369_4_gram16_right_eq box26369_4_gram17_checked box26369_4_gram28_checked

def box26369_4_gram0 : Tree 12 := .split 5 0x21605493915390438531 0 7 (111770001300543) box26369_4_gram1 box26369_4_gram16
private theorem box26369_4_gram0_checked : box26369_4_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_4_start = true :=
  Tree.checkToFrom_split_eq box26369_4_gram0_run box26369_4_gram0_left_eq box26369_4_gram0_right_eq box26369_4_gram1_checked box26369_4_gram16_checked

def box26369_4 : CoherenceTree 12 := .box box26369_4_gram0

theorem box26369_4_checked : box26369_4.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box26369_4_gram0)
    box26369_4_start_eq box26369_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
