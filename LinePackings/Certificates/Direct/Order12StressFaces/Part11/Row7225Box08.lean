module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7225_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box7225_8_start : Option (Grid 12) := box7225_8_startRows.map Grid.ofRows
private theorem box7225_8_start_eq : (some (angleStart row7225Pattern row7225Cuts (206743370393976, 207112806300908))) = box7225_8_start := by decide +kernel

private def box7225_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_start.bind (run row7225Orientation.signs 10 0x2130826565823261403172302130321051635062))).map Grid.toRows)
private def box7225_8_gram0_run0 : Option (Grid 12) := box7225_8_gram0_run0Rows.map Grid.ofRows
private theorem box7225_8_gram0_run0_eq : (box7225_8_start.bind (run row7225Orientation.signs 10 0x2130826565823261403172302130321051635062)) = box7225_8_gram0_run0 := by decide +kernel

private theorem box7225_8_gram0_run : box7225_8_start.bind (run row7225Orientation.signs 10 0x2130826565823261403172302130321051635062) = box7225_8_gram0_run0 :=
  box7225_8_gram0_run0_eq

private def box7225_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram0_run0 0 0 3 5 (-114671920349500) false).map Grid.toRows)
private def box7225_8_gram0_left : Option (Grid 12) := box7225_8_gram0_leftRows.map Grid.ofRows
private theorem box7225_8_gram0_left_eq : splitChild? row7225Orientation.signs box7225_8_gram0_run0 0 0 3 5 (-114671920349500) false = box7225_8_gram0_left := by decide +kernel

private def box7225_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram0_run0 0 0 3 5 (-114671920349500) true).map Grid.toRows)
private def box7225_8_gram0_right : Option (Grid 12) := box7225_8_gram0_rightRows.map Grid.ofRows
private theorem box7225_8_gram0_right_eq : splitChild? row7225Orientation.signs box7225_8_gram0_run0 0 0 3 5 (-114671920349500) true = box7225_8_gram0_right := by decide +kernel

private def box7225_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram0_left.bind (run row7225Orientation.signs 9 0x618586738753536165315183536151835163))).map Grid.toRows)
private def box7225_8_gram1_run0 : Option (Grid 12) := box7225_8_gram1_run0Rows.map Grid.ofRows
private theorem box7225_8_gram1_run0_eq : (box7225_8_gram0_left.bind (run row7225Orientation.signs 9 0x618586738753536165315183536151835163)) = box7225_8_gram1_run0 := by decide +kernel

private theorem box7225_8_gram1_run : box7225_8_gram0_left.bind (run row7225Orientation.signs 9 0x618586738753536165315183536151835163) = box7225_8_gram1_run0 :=
  box7225_8_gram1_run0_eq

def box7225_8_gram1 : Tree 12 := .close 9 0x618586738753536165315183536151835163
private theorem box7225_8_gram1_checked : box7225_8_gram1.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram1_run (by decide +kernel)

private def box7225_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram0_right.bind (run row7225Orientation.signs 17 0x32107261a32121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box7225_8_gram2_run0 : Option (Grid 12) := box7225_8_gram2_run0Rows.map Grid.ofRows
private theorem box7225_8_gram2_run0_eq : (box7225_8_gram0_right.bind (run row7225Orientation.signs 17 0x32107261a32121303210326121303210326121303210326121303210326121303210)) = box7225_8_gram2_run0 := by decide +kernel

private theorem box7225_8_gram2_run : box7225_8_gram0_right.bind (run row7225Orientation.signs 17 0x32107261a32121303210326121303210326121303210326121303210326121303210) = box7225_8_gram2_run0 :=
  box7225_8_gram2_run0_eq

private def box7225_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram2_run0 0 0 3 10 (-109951679104935) false).map Grid.toRows)
private def box7225_8_gram2_left : Option (Grid 12) := box7225_8_gram2_leftRows.map Grid.ofRows
private theorem box7225_8_gram2_left_eq : splitChild? row7225Orientation.signs box7225_8_gram2_run0 0 0 3 10 (-109951679104935) false = box7225_8_gram2_left := by decide +kernel

private def box7225_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram2_run0 0 0 3 10 (-109951679104935) true).map Grid.toRows)
private def box7225_8_gram2_right : Option (Grid 12) := box7225_8_gram2_rightRows.map Grid.ofRows
private theorem box7225_8_gram2_right_eq : splitChild? row7225Orientation.signs box7225_8_gram2_run0 0 0 3 10 (-109951679104935) true = box7225_8_gram2_right := by decide +kernel

private def box7225_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram2_left.bind (run row7225Orientation.signs 8 0x2063608282a5a285a261a183a873a673))).map Grid.toRows)
private def box7225_8_gram3_run0 : Option (Grid 12) := box7225_8_gram3_run0Rows.map Grid.ofRows
private theorem box7225_8_gram3_run0_eq : (box7225_8_gram2_left.bind (run row7225Orientation.signs 8 0x2063608282a5a285a261a183a873a673)) = box7225_8_gram3_run0 := by decide +kernel

private theorem box7225_8_gram3_run : box7225_8_gram2_left.bind (run row7225Orientation.signs 8 0x2063608282a5a285a261a183a873a673) = box7225_8_gram3_run0 :=
  box7225_8_gram3_run0_eq

def box7225_8_gram3 : Tree 12 := .close 8 0x2063608282a5a285a261a183a873a673
private theorem box7225_8_gram3_checked : box7225_8_gram3.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram3_run (by decide +kernel)

private theorem box7225_8_gram4_run : box7225_8_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_8_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_8_gram2_right

private def box7225_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram2_right 0 0 0 5 (99177019760955) false).map Grid.toRows)
private def box7225_8_gram4_left : Option (Grid 12) := box7225_8_gram4_leftRows.map Grid.ofRows
private theorem box7225_8_gram4_left_eq : splitChild? row7225Orientation.signs box7225_8_gram2_right 0 0 0 5 (99177019760955) false = box7225_8_gram4_left := by decide +kernel

private def box7225_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram2_right 0 0 0 5 (99177019760955) true).map Grid.toRows)
private def box7225_8_gram4_right : Option (Grid 12) := box7225_8_gram4_rightRows.map Grid.ofRows
private theorem box7225_8_gram4_right_eq : splitChild? row7225Orientation.signs box7225_8_gram2_right 0 0 0 5 (99177019760955) true = box7225_8_gram4_right := by decide +kernel

private theorem box7225_8_gram5_run : box7225_8_gram4_left.bind (run row7225Orientation.signs 0 0x0) = box7225_8_gram4_left :=
  run_from_zero row7225Orientation.signs 0 box7225_8_gram4_left

private def box7225_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram4_left 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box7225_8_gram5_left : Option (Grid 12) := box7225_8_gram5_leftRows.map Grid.ofRows
private theorem box7225_8_gram5_left_eq : splitChild? row7225Orientation.signs box7225_8_gram4_left 0 0 3 5 (-68451477373796) false = box7225_8_gram5_left := by decide +kernel

private def box7225_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram4_left 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box7225_8_gram5_right : Option (Grid 12) := box7225_8_gram5_rightRows.map Grid.ofRows
private theorem box7225_8_gram5_right_eq : splitChild? row7225Orientation.signs box7225_8_gram4_left 0 0 3 5 (-68451477373796) true = box7225_8_gram5_right := by decide +kernel

private def box7225_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram5_left.bind (run row7225Orientation.signs 7 0x7580508665215170758351835163))).map Grid.toRows)
private def box7225_8_gram6_run0 : Option (Grid 12) := box7225_8_gram6_run0Rows.map Grid.ofRows
private theorem box7225_8_gram6_run0_eq : (box7225_8_gram5_left.bind (run row7225Orientation.signs 7 0x7580508665215170758351835163)) = box7225_8_gram6_run0 := by decide +kernel

private theorem box7225_8_gram6_run : box7225_8_gram5_left.bind (run row7225Orientation.signs 7 0x7580508665215170758351835163) = box7225_8_gram6_run0 :=
  box7225_8_gram6_run0_eq

private def box7225_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram6_run0 0 0 3 10 (-66091356751514) false).map Grid.toRows)
private def box7225_8_gram6_left : Option (Grid 12) := box7225_8_gram6_leftRows.map Grid.ofRows
private theorem box7225_8_gram6_left_eq : splitChild? row7225Orientation.signs box7225_8_gram6_run0 0 0 3 10 (-66091356751514) false = box7225_8_gram6_left := by decide +kernel

private def box7225_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram6_run0 0 0 3 10 (-66091356751514) true).map Grid.toRows)
private def box7225_8_gram6_right : Option (Grid 12) := box7225_8_gram6_rightRows.map Grid.ofRows
private theorem box7225_8_gram6_right_eq : splitChild? row7225Orientation.signs box7225_8_gram6_run0 0 0 3 10 (-66091356751514) true = box7225_8_gram6_right := by decide +kernel

private def box7225_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram6_left.bind (run row7225Orientation.signs 7 0x508787a5708587a375a3a873a853))).map Grid.toRows)
private def box7225_8_gram7_run0 : Option (Grid 12) := box7225_8_gram7_run0Rows.map Grid.ofRows
private theorem box7225_8_gram7_run0_eq : (box7225_8_gram6_left.bind (run row7225Orientation.signs 7 0x508787a5708587a375a3a873a853)) = box7225_8_gram7_run0 := by decide +kernel

private theorem box7225_8_gram7_run : box7225_8_gram6_left.bind (run row7225Orientation.signs 7 0x508787a5708587a375a3a873a853) = box7225_8_gram7_run0 :=
  box7225_8_gram7_run0_eq

def box7225_8_gram7 : Tree 12 := .close 7 0x508787a5708587a375a3a873a853
private theorem box7225_8_gram7_checked : box7225_8_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram7_run (by decide +kernel)

private theorem box7225_8_gram8_run : box7225_8_gram6_right.bind (run row7225Orientation.signs 0 0x0) = box7225_8_gram6_right :=
  run_from_zero row7225Orientation.signs 0 box7225_8_gram6_right

private def box7225_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram6_right 0 0 0 5 (70838438300575) false).map Grid.toRows)
private def box7225_8_gram8_left : Option (Grid 12) := box7225_8_gram8_leftRows.map Grid.ofRows
private theorem box7225_8_gram8_left_eq : splitChild? row7225Orientation.signs box7225_8_gram6_right 0 0 0 5 (70838438300575) false = box7225_8_gram8_left := by decide +kernel

private def box7225_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram6_right 0 0 0 5 (70838438300575) true).map Grid.toRows)
private def box7225_8_gram8_right : Option (Grid 12) := box7225_8_gram8_rightRows.map Grid.ofRows
private theorem box7225_8_gram8_right_eq : splitChild? row7225Orientation.signs box7225_8_gram6_right 0 0 0 5 (70838438300575) true = box7225_8_gram8_right := by decide +kernel

private def box7225_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram8_left.bind (run row7225Orientation.signs 2 0x51305310))).map Grid.toRows)
private def box7225_8_gram9_run0 : Option (Grid 12) := box7225_8_gram9_run0Rows.map Grid.ofRows
private theorem box7225_8_gram9_run0_eq : (box7225_8_gram8_left.bind (run row7225Orientation.signs 2 0x51305310)) = box7225_8_gram9_run0 := by decide +kernel

private theorem box7225_8_gram9_run : box7225_8_gram8_left.bind (run row7225Orientation.signs 2 0x51305310) = box7225_8_gram9_run0 :=
  box7225_8_gram9_run0_eq

def box7225_8_gram9 : Tree 12 := .close 2 0x51305310
private theorem box7225_8_gram9_checked : box7225_8_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram9_run (by decide +kernel)

private def box7225_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram8_right.bind (run row7225Orientation.signs 4 0x6085605265808650))).map Grid.toRows)
private def box7225_8_gram10_run0 : Option (Grid 12) := box7225_8_gram10_run0Rows.map Grid.ofRows
private theorem box7225_8_gram10_run0_eq : (box7225_8_gram8_right.bind (run row7225Orientation.signs 4 0x6085605265808650)) = box7225_8_gram10_run0 := by decide +kernel

private theorem box7225_8_gram10_run : box7225_8_gram8_right.bind (run row7225Orientation.signs 4 0x6085605265808650) = box7225_8_gram10_run0 :=
  box7225_8_gram10_run0_eq

def box7225_8_gram10 : Tree 12 := .close 4 0x6085605265808650
private theorem box7225_8_gram10_checked : box7225_8_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box7225_8_gram10_run (by decide +kernel)

def box7225_8_gram8 : Tree 12 := .split 0 0x0 0 5 (70838438300575) box7225_8_gram9 box7225_8_gram10
private theorem box7225_8_gram8_checked : box7225_8_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram8_run box7225_8_gram8_left_eq box7225_8_gram8_right_eq box7225_8_gram9_checked box7225_8_gram10_checked

def box7225_8_gram6 : Tree 12 := .split 7 0x7580508665215170758351835163 3 10 (-66091356751514) box7225_8_gram7 box7225_8_gram8
private theorem box7225_8_gram6_checked : box7225_8_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box7225_8_gram6_run box7225_8_gram6_left_eq box7225_8_gram6_right_eq box7225_8_gram7_checked box7225_8_gram8_checked

private theorem box7225_8_gram11_run : box7225_8_gram5_right.bind (run row7225Orientation.signs 0 0x0) = box7225_8_gram5_right :=
  run_from_zero row7225Orientation.signs 0 box7225_8_gram5_right

private def box7225_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram5_right 0 0 3 10 (-66091356751514) false).map Grid.toRows)
private def box7225_8_gram11_left : Option (Grid 12) := box7225_8_gram11_leftRows.map Grid.ofRows
private theorem box7225_8_gram11_left_eq : splitChild? row7225Orientation.signs box7225_8_gram5_right 0 0 3 10 (-66091356751514) false = box7225_8_gram11_left := by decide +kernel

private def box7225_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram5_right 0 0 3 10 (-66091356751514) true).map Grid.toRows)
private def box7225_8_gram11_right : Option (Grid 12) := box7225_8_gram11_rightRows.map Grid.ofRows
private theorem box7225_8_gram11_right_eq : splitChild? row7225Orientation.signs box7225_8_gram5_right 0 0 3 10 (-66091356751514) true = box7225_8_gram11_right := by decide +kernel

private def box7225_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram11_left.bind (run row7225Orientation.signs 9 0x2063608282a5a261a153517075a3a873a673))).map Grid.toRows)
private def box7225_8_gram12_run0 : Option (Grid 12) := box7225_8_gram12_run0Rows.map Grid.ofRows
private theorem box7225_8_gram12_run0_eq : (box7225_8_gram11_left.bind (run row7225Orientation.signs 9 0x2063608282a5a261a153517075a3a873a673)) = box7225_8_gram12_run0 := by decide +kernel

private theorem box7225_8_gram12_run : box7225_8_gram11_left.bind (run row7225Orientation.signs 9 0x2063608282a5a261a153517075a3a873a673) = box7225_8_gram12_run0 :=
  box7225_8_gram12_run0_eq

def box7225_8_gram12 : Tree 12 := .close 9 0x2063608282a5a261a153517075a3a873a673
private theorem box7225_8_gram12_checked : box7225_8_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram12_run (by decide +kernel)

private def box7225_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram11_right.bind (run row7225Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box7225_8_gram13_run0 : Option (Grid 12) := box7225_8_gram13_run0Rows.map Grid.ofRows
private theorem box7225_8_gram13_run0_eq : (box7225_8_gram11_right.bind (run row7225Orientation.signs 1 0x75a3)) = box7225_8_gram13_run0 := by decide +kernel

private theorem box7225_8_gram13_run : box7225_8_gram11_right.bind (run row7225Orientation.signs 1 0x75a3) = box7225_8_gram13_run0 :=
  box7225_8_gram13_run0_eq

private def box7225_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram13_run0 0 0 0 5 (60704027079523) false).map Grid.toRows)
private def box7225_8_gram13_left : Option (Grid 12) := box7225_8_gram13_leftRows.map Grid.ofRows
private theorem box7225_8_gram13_left_eq : splitChild? row7225Orientation.signs box7225_8_gram13_run0 0 0 0 5 (60704027079523) false = box7225_8_gram13_left := by decide +kernel

private def box7225_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram13_run0 0 0 0 5 (60704027079523) true).map Grid.toRows)
private def box7225_8_gram13_right : Option (Grid 12) := box7225_8_gram13_rightRows.map Grid.ofRows
private theorem box7225_8_gram13_right_eq : splitChild? row7225Orientation.signs box7225_8_gram13_run0 0 0 0 5 (60704027079523) true = box7225_8_gram13_right := by decide +kernel

private def box7225_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram13_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120))).map Grid.toRows)
private def box7225_8_gram14_run0 : Option (Grid 12) := box7225_8_gram14_run0Rows.map Grid.ofRows
private theorem box7225_8_gram14_run0_eq : (box7225_8_gram13_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120)) = box7225_8_gram14_run0 := by decide +kernel

private theorem box7225_8_gram14_run : box7225_8_gram13_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120) = box7225_8_gram14_run0 :=
  box7225_8_gram14_run0_eq

def box7225_8_gram14 : Tree 12 := .close 5 0x708575a1753151305120
private theorem box7225_8_gram14_checked : box7225_8_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram14_run (by decide +kernel)

private def box7225_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram13_right.bind (run row7225Orientation.signs 7 0x5183534143104051513051705120))).map Grid.toRows)
private def box7225_8_gram15_run0 : Option (Grid 12) := box7225_8_gram15_run0Rows.map Grid.ofRows
private theorem box7225_8_gram15_run0_eq : (box7225_8_gram13_right.bind (run row7225Orientation.signs 7 0x5183534143104051513051705120)) = box7225_8_gram15_run0 := by decide +kernel

private theorem box7225_8_gram15_run : box7225_8_gram13_right.bind (run row7225Orientation.signs 7 0x5183534143104051513051705120) = box7225_8_gram15_run0 :=
  box7225_8_gram15_run0_eq

def box7225_8_gram15 : Tree 12 := .close 7 0x5183534143104051513051705120
private theorem box7225_8_gram15_checked : box7225_8_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box7225_8_gram15_run (by decide +kernel)

def box7225_8_gram13 : Tree 12 := .split 1 0x75a3 0 5 (60704027079523) box7225_8_gram14 box7225_8_gram15
private theorem box7225_8_gram13_checked : box7225_8_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram13_run box7225_8_gram13_left_eq box7225_8_gram13_right_eq box7225_8_gram14_checked box7225_8_gram15_checked

def box7225_8_gram11 : Tree 12 := .split 0 0x0 3 10 (-66091356751514) box7225_8_gram12 box7225_8_gram13
private theorem box7225_8_gram11_checked : box7225_8_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram11_run box7225_8_gram11_left_eq box7225_8_gram11_right_eq box7225_8_gram12_checked box7225_8_gram13_checked

def box7225_8_gram5 : Tree 12 := .split 0 0x0 3 5 (-68451477373796) box7225_8_gram6 box7225_8_gram11
private theorem box7225_8_gram5_checked : box7225_8_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_8_gram5_run box7225_8_gram5_left_eq box7225_8_gram5_right_eq box7225_8_gram6_checked box7225_8_gram11_checked

private def box7225_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram4_right.bind (run row7225Orientation.signs 1 0x5120))).map Grid.toRows)
private def box7225_8_gram16_run0 : Option (Grid 12) := box7225_8_gram16_run0Rows.map Grid.ofRows
private theorem box7225_8_gram16_run0_eq : (box7225_8_gram4_right.bind (run row7225Orientation.signs 1 0x5120)) = box7225_8_gram16_run0 := by decide +kernel

private theorem box7225_8_gram16_run : box7225_8_gram4_right.bind (run row7225Orientation.signs 1 0x5120) = box7225_8_gram16_run0 :=
  box7225_8_gram16_run0_eq

private def box7225_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram16_run0 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box7225_8_gram16_left : Option (Grid 12) := box7225_8_gram16_leftRows.map Grid.ofRows
private theorem box7225_8_gram16_left_eq : splitChild? row7225Orientation.signs box7225_8_gram16_run0 0 0 3 5 (-68451477373796) false = box7225_8_gram16_left := by decide +kernel

private def box7225_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram16_run0 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box7225_8_gram16_right : Option (Grid 12) := box7225_8_gram16_rightRows.map Grid.ofRows
private theorem box7225_8_gram16_right_eq : splitChild? row7225Orientation.signs box7225_8_gram16_run0 0 0 3 5 (-68451477373796) true = box7225_8_gram16_right := by decide +kernel

private def box7225_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram16_left.bind (run row7225Orientation.signs 2 0x75835163))).map Grid.toRows)
private def box7225_8_gram17_run0 : Option (Grid 12) := box7225_8_gram17_run0Rows.map Grid.ofRows
private theorem box7225_8_gram17_run0_eq : (box7225_8_gram16_left.bind (run row7225Orientation.signs 2 0x75835163)) = box7225_8_gram17_run0 := by decide +kernel

private theorem box7225_8_gram17_run : box7225_8_gram16_left.bind (run row7225Orientation.signs 2 0x75835163) = box7225_8_gram17_run0 :=
  box7225_8_gram17_run0_eq

private def box7225_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram17_run0 0 0 3 10 (-66091356751514) false).map Grid.toRows)
private def box7225_8_gram17_left : Option (Grid 12) := box7225_8_gram17_leftRows.map Grid.ofRows
private theorem box7225_8_gram17_left_eq : splitChild? row7225Orientation.signs box7225_8_gram17_run0 0 0 3 10 (-66091356751514) false = box7225_8_gram17_left := by decide +kernel

private def box7225_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram17_run0 0 0 3 10 (-66091356751514) true).map Grid.toRows)
private def box7225_8_gram17_right : Option (Grid 12) := box7225_8_gram17_rightRows.map Grid.ofRows
private theorem box7225_8_gram17_right_eq : splitChild? row7225Orientation.signs box7225_8_gram17_run0 0 0 3 10 (-66091356751514) true = box7225_8_gram17_right := by decide +kernel

private def box7225_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram17_left.bind (run row7225Orientation.signs 4 0x53a7a38575a3a873))).map Grid.toRows)
private def box7225_8_gram18_run0 : Option (Grid 12) := box7225_8_gram18_run0Rows.map Grid.ofRows
private theorem box7225_8_gram18_run0_eq : (box7225_8_gram17_left.bind (run row7225Orientation.signs 4 0x53a7a38575a3a873)) = box7225_8_gram18_run0 := by decide +kernel

private theorem box7225_8_gram18_run : box7225_8_gram17_left.bind (run row7225Orientation.signs 4 0x53a7a38575a3a873) = box7225_8_gram18_run0 :=
  box7225_8_gram18_run0_eq

def box7225_8_gram18 : Tree 12 := .close 4 0x53a7a38575a3a873
private theorem box7225_8_gram18_checked : box7225_8_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram18_run (by decide +kernel)

private def box7225_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram17_right.bind (run row7225Orientation.signs 1 0xa052))).map Grid.toRows)
private def box7225_8_gram19_run0 : Option (Grid 12) := box7225_8_gram19_run0Rows.map Grid.ofRows
private theorem box7225_8_gram19_run0_eq : (box7225_8_gram17_right.bind (run row7225Orientation.signs 1 0xa052)) = box7225_8_gram19_run0 := by decide +kernel

private theorem box7225_8_gram19_run : box7225_8_gram17_right.bind (run row7225Orientation.signs 1 0xa052) = box7225_8_gram19_run0 :=
  box7225_8_gram19_run0_eq

private def box7225_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram19_run0 0 0 0 5 (137650012442387) false).map Grid.toRows)
private def box7225_8_gram19_left : Option (Grid 12) := box7225_8_gram19_leftRows.map Grid.ofRows
private theorem box7225_8_gram19_left_eq : splitChild? row7225Orientation.signs box7225_8_gram19_run0 0 0 0 5 (137650012442387) false = box7225_8_gram19_left := by decide +kernel

private def box7225_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram19_run0 0 0 0 5 (137650012442387) true).map Grid.toRows)
private def box7225_8_gram19_right : Option (Grid 12) := box7225_8_gram19_rightRows.map Grid.ofRows
private theorem box7225_8_gram19_right_eq : splitChild? row7225Orientation.signs box7225_8_gram19_run0 0 0 0 5 (137650012442387) true = box7225_8_gram19_right := by decide +kernel

private theorem box7225_8_gram20_run : box7225_8_gram19_left.bind (run row7225Orientation.signs 0 0x0) = box7225_8_gram19_left :=
  run_from_zero row7225Orientation.signs 0 box7225_8_gram19_left

private def box7225_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram19_left 0 0 3 5 (-91561698861648) false).map Grid.toRows)
private def box7225_8_gram20_left : Option (Grid 12) := box7225_8_gram20_leftRows.map Grid.ofRows
private theorem box7225_8_gram20_left_eq : splitChild? row7225Orientation.signs box7225_8_gram19_left 0 0 3 5 (-91561698861648) false = box7225_8_gram20_left := by decide +kernel

private def box7225_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram19_left 0 0 3 5 (-91561698861648) true).map Grid.toRows)
private def box7225_8_gram20_right : Option (Grid 12) := box7225_8_gram20_rightRows.map Grid.ofRows
private theorem box7225_8_gram20_right_eq : splitChild? row7225Orientation.signs box7225_8_gram19_left 0 0 3 5 (-91561698861648) true = box7225_8_gram20_right := by decide +kernel

private def box7225_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram20_left.bind (run row7225Orientation.signs 32 0xb651b5416541652151b664b561b5b465b165b15454a3b57164514351b54165212170b19454a3b451435172519165b19454a354a1b480431096b895b8b0868465b1659165a15454a16481b57140316521b87021706430431095b8b086b165b571b071725164314031652121704310b1657251843180314031652121704310b187815361537251405196b8b8a7b5a7b586a1547583a1837183518386735163a85387536053))).map Grid.toRows)
private def box7225_8_gram21_run0 : Option (Grid 12) := box7225_8_gram21_run0Rows.map Grid.ofRows
private theorem box7225_8_gram21_run0_eq : (box7225_8_gram20_left.bind (run row7225Orientation.signs 32 0xb651b5416541652151b664b561b5b465b165b15454a3b57164514351b54165212170b19454a3b451435172519165b19454a354a1b480431096b895b8b0868465b1659165a15454a16481b57140316521b87021706430431095b8b086b165b571b071725164314031652121704310b1657251843180314031652121704310b187815361537251405196b8b8a7b5a7b586a1547583a1837183518386735163a85387536053)) = box7225_8_gram21_run0 := by decide +kernel

private def box7225_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram21_run0.bind (run row7225Orientation.signs 32 0xb651b5416541652151b664b561b5b465b165b15454a3b57164514351b54165212170b19454a3b451435172519165b19454a354a1b480431096b895b8b0868465b1659165a15454a16481b57140316521b87021706430431095b8b086b165b571b0717251))).map Grid.toRows)
private def box7225_8_gram21_run32 : Option (Grid 12) := box7225_8_gram21_run32Rows.map Grid.ofRows
private theorem box7225_8_gram21_run32_eq : (box7225_8_gram21_run0.bind (run row7225Orientation.signs 32 0xb651b5416541652151b664b561b5b465b165b15454a3b57164514351b54165212170b19454a3b451435172519165b19454a354a1b480431096b895b8b0868465b1659165a15454a16481b57140316521b87021706430431095b8b086b165b571b0717251)) = box7225_8_gram21_run32 := by decide +kernel

private def box7225_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram21_run32.bind (run row7225Orientation.signs 18 0xb651b5416541652151b664b561b5b465b165b15454a3b57164514351b54165212170b194))).map Grid.toRows)
private def box7225_8_gram21_run64 : Option (Grid 12) := box7225_8_gram21_run64Rows.map Grid.ofRows
private theorem box7225_8_gram21_run64_eq : (box7225_8_gram21_run32.bind (run row7225Orientation.signs 18 0xb651b5416541652151b664b561b5b465b165b15454a3b57164514351b54165212170b194)) = box7225_8_gram21_run64 := by decide +kernel

private theorem box7225_8_gram21_run : box7225_8_gram20_left.bind (run row7225Orientation.signs 82 0xb651b5416541652151b664b561b5b465b165b15454a3b57164514351b54165212170b19454a3b451435172519165b19454a354a1b480431096b895b8b0868465b1659165a15454a16481b57140316521b87021706430431095b8b086b165b571b071725164314031652121704310b1657251843180314031652121704310b187815361537251405196b8b8a7b5a7b586a1547583a1837183518386735163a85387536053) = box7225_8_gram21_run64 :=
  run_from_eq row7225Orientation.signs 32 50 0xb651b5416541652151b664b561b5b465b165b15454a3b57164514351b54165212170b19454a3b451435172519165b19454a354a1b480431096b895b8b0868465b1659165a15454a16481b57140316521b87021706430431095b8b086b165b571b071725164314031652121704310b1657251843180314031652121704310b187815361537251405196b8b8a7b5a7b586a1547583a1837183518386735163a85387536053 box7225_8_gram21_run0_eq (run_from_eq row7225Orientation.signs 32 18 0xb651b5416541652151b664b561b5b465b165b15454a3b57164514351b54165212170b19454a3b451435172519165b19454a354a1b480431096b895b8b0868465b1659165a15454a16481b57140316521b87021706430431095b8b086b165b571b0717251 box7225_8_gram21_run32_eq (box7225_8_gram21_run64_eq))

def box7225_8_gram21 : Tree 12 := .close 82 0xb651b5416541652151b664b561b5b465b165b15454a3b57164514351b54165212170b19454a3b451435172519165b19454a354a1b480431096b895b8b0868465b1659165a15454a16481b57140316521b87021706430431095b8b086b165b571b071725164314031652121704310b1657251843180314031652121704310b187815361537251405196b8b8a7b5a7b586a1547583a1837183518386735163a85387536053
private theorem box7225_8_gram21_checked : box7225_8_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram21_run (by decide +kernel)

private def box7225_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram20_right.bind (run row7225Orientation.signs 3 0xa1835183a853))).map Grid.toRows)
private def box7225_8_gram22_run0 : Option (Grid 12) := box7225_8_gram22_run0Rows.map Grid.ofRows
private theorem box7225_8_gram22_run0_eq : (box7225_8_gram20_right.bind (run row7225Orientation.signs 3 0xa1835183a853)) = box7225_8_gram22_run0 := by decide +kernel

private theorem box7225_8_gram22_run : box7225_8_gram20_right.bind (run row7225Orientation.signs 3 0xa1835183a853) = box7225_8_gram22_run0 :=
  box7225_8_gram22_run0_eq

private def box7225_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram22_run0 0 0 3 10 (-44161195574803) false).map Grid.toRows)
private def box7225_8_gram22_left : Option (Grid 12) := box7225_8_gram22_leftRows.map Grid.ofRows
private theorem box7225_8_gram22_left_eq : splitChild? row7225Orientation.signs box7225_8_gram22_run0 0 0 3 10 (-44161195574803) false = box7225_8_gram22_left := by decide +kernel

private def box7225_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram22_run0 0 0 3 10 (-44161195574803) true).map Grid.toRows)
private def box7225_8_gram22_right : Option (Grid 12) := box7225_8_gram22_rightRows.map Grid.ofRows
private theorem box7225_8_gram22_right_eq : splitChild? row7225Orientation.signs box7225_8_gram22_run0 0 0 3 10 (-44161195574803) true = box7225_8_gram22_right := by decide +kernel

private def box7225_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram22_left.bind (run row7225Orientation.signs 21 0x726172515170217071306130718370836083867370636052725187a375a365a3a673a853a653a6316521))).map Grid.toRows)
private def box7225_8_gram23_run0 : Option (Grid 12) := box7225_8_gram23_run0Rows.map Grid.ofRows
private theorem box7225_8_gram23_run0_eq : (box7225_8_gram22_left.bind (run row7225Orientation.signs 21 0x726172515170217071306130718370836083867370636052725187a375a365a3a673a853a653a6316521)) = box7225_8_gram23_run0 := by decide +kernel

private theorem box7225_8_gram23_run : box7225_8_gram22_left.bind (run row7225Orientation.signs 21 0x726172515170217071306130718370836083867370636052725187a375a365a3a673a853a653a6316521) = box7225_8_gram23_run0 :=
  box7225_8_gram23_run0_eq

def box7225_8_gram23 : Tree 12 := .close 21 0x726172515170217071306130718370836083867370636052725187a375a365a3a673a853a653a6316521
private theorem box7225_8_gram23_checked : box7225_8_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram23_run (by decide +kernel)

private def box7225_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram22_right.bind (run row7225Orientation.signs 1 0xa631))).map Grid.toRows)
private def box7225_8_gram24_run0 : Option (Grid 12) := box7225_8_gram24_run0Rows.map Grid.ofRows
private theorem box7225_8_gram24_run0_eq : (box7225_8_gram22_right.bind (run row7225Orientation.signs 1 0xa631)) = box7225_8_gram24_run0 := by decide +kernel

private theorem box7225_8_gram24_run : box7225_8_gram22_right.bind (run row7225Orientation.signs 1 0xa631) = box7225_8_gram24_run0 :=
  box7225_8_gram24_run0_eq

private def box7225_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram24_run0 0 0 0 5 (118413516101671) false).map Grid.toRows)
private def box7225_8_gram24_left : Option (Grid 12) := box7225_8_gram24_leftRows.map Grid.ofRows
private theorem box7225_8_gram24_left_eq : splitChild? row7225Orientation.signs box7225_8_gram24_run0 0 0 0 5 (118413516101671) false = box7225_8_gram24_left := by decide +kernel

private def box7225_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram24_run0 0 0 0 5 (118413516101671) true).map Grid.toRows)
private def box7225_8_gram24_right : Option (Grid 12) := box7225_8_gram24_rightRows.map Grid.ofRows
private theorem box7225_8_gram24_right_eq : splitChild? row7225Orientation.signs box7225_8_gram24_run0 0 0 0 5 (118413516101671) true = box7225_8_gram24_right := by decide +kernel

private def box7225_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram24_left.bind (run row7225Orientation.signs 3 0x403143104051))).map Grid.toRows)
private def box7225_8_gram25_run0 : Option (Grid 12) := box7225_8_gram25_run0Rows.map Grid.ofRows
private theorem box7225_8_gram25_run0_eq : (box7225_8_gram24_left.bind (run row7225Orientation.signs 3 0x403143104051)) = box7225_8_gram25_run0 := by decide +kernel

private theorem box7225_8_gram25_run : box7225_8_gram24_left.bind (run row7225Orientation.signs 3 0x403143104051) = box7225_8_gram25_run0 :=
  box7225_8_gram25_run0_eq

private def box7225_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram25_run0 0 0 3 5 (-80006588117722) false).map Grid.toRows)
private def box7225_8_gram25_left : Option (Grid 12) := box7225_8_gram25_leftRows.map Grid.ofRows
private theorem box7225_8_gram25_left_eq : splitChild? row7225Orientation.signs box7225_8_gram25_run0 0 0 3 5 (-80006588117722) false = box7225_8_gram25_left := by decide +kernel

private def box7225_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram25_run0 0 0 3 5 (-80006588117722) true).map Grid.toRows)
private def box7225_8_gram25_right : Option (Grid 12) := box7225_8_gram25_rightRows.map Grid.ofRows
private theorem box7225_8_gram25_right_eq : splitChild? row7225Orientation.signs box7225_8_gram25_run0 0 0 3 5 (-80006588117722) true = box7225_8_gram25_right := by decide +kernel

private def box7225_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram25_left.bind (run row7225Orientation.signs 32 0xb56454a3b57164514351b5416521217064b5b465b165b19454a3b4539143b5716451b3514351b58664a5b16554a3a653865343517251652121704310b187758371838153615354a1b571725140512150b187b58691a4a15487a375a37583a1837183518386735163a85387536453))).map Grid.toRows)
private def box7225_8_gram26_run0 : Option (Grid 12) := box7225_8_gram26_run0Rows.map Grid.ofRows
private theorem box7225_8_gram26_run0_eq : (box7225_8_gram25_left.bind (run row7225Orientation.signs 32 0xb56454a3b57164514351b5416521217064b5b465b165b19454a3b4539143b5716451b3514351b58664a5b16554a3a653865343517251652121704310b187758371838153615354a1b571725140512150b187b58691a4a15487a375a37583a1837183518386735163a85387536453)) = box7225_8_gram26_run0 := by decide +kernel

private def box7225_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram26_run0.bind (run row7225Orientation.signs 23 0xb56454a3b57164514351b5416521217064b5b465b165b19454a3b4539143b5716451b3514351b58664a5b16554a3))).map Grid.toRows)
private def box7225_8_gram26_run32 : Option (Grid 12) := box7225_8_gram26_run32Rows.map Grid.ofRows
private theorem box7225_8_gram26_run32_eq : (box7225_8_gram26_run0.bind (run row7225Orientation.signs 23 0xb56454a3b57164514351b5416521217064b5b465b165b19454a3b4539143b5716451b3514351b58664a5b16554a3)) = box7225_8_gram26_run32 := by decide +kernel

private theorem box7225_8_gram26_run : box7225_8_gram25_left.bind (run row7225Orientation.signs 55 0xb56454a3b57164514351b5416521217064b5b465b165b19454a3b4539143b5716451b3514351b58664a5b16554a3a653865343517251652121704310b187758371838153615354a1b571725140512150b187b58691a4a15487a375a37583a1837183518386735163a85387536453) = box7225_8_gram26_run32 :=
  run_from_eq row7225Orientation.signs 32 23 0xb56454a3b57164514351b5416521217064b5b465b165b19454a3b4539143b5716451b3514351b58664a5b16554a3a653865343517251652121704310b187758371838153615354a1b571725140512150b187b58691a4a15487a375a37583a1837183518386735163a85387536453 box7225_8_gram26_run0_eq (box7225_8_gram26_run32_eq)

def box7225_8_gram26 : Tree 12 := .close 55 0xb56454a3b57164514351b5416521217064b5b465b165b19454a3b4539143b5716451b3514351b58664a5b16554a3a653865343517251652121704310b187758371838153615354a1b571725140512150b187b58691a4a15487a375a37583a1837183518386735163a85387536453
private theorem box7225_8_gram26_checked : box7225_8_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram26_run (by decide +kernel)

private def box7225_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram25_right.bind (run row7225Orientation.signs 32 0x403143b6408664b5b465b365b35454a3865384536053b571645143516521513021303210b586b16554a3b573756386536153b1727261725132516051843164318031503165212130541043103210b187b5865183865364538153615332514051652121505130))).map Grid.toRows)
private def box7225_8_gram27_run0 : Option (Grid 12) := box7225_8_gram27_run0Rows.map Grid.ofRows
private theorem box7225_8_gram27_run0_eq : (box7225_8_gram25_right.bind (run row7225Orientation.signs 32 0x403143b6408664b5b465b365b35454a3865384536053b571645143516521513021303210b586b16554a3b573756386536153b1727261725132516051843164318031503165212130541043103210b187b5865183865364538153615332514051652121505130)) = box7225_8_gram27_run0 := by decide +kernel

private def box7225_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram27_run0.bind (run row7225Orientation.signs 19 0x403143b6408664b5b465b365b35454a3865384536053b571645143516521513021303210b586))).map Grid.toRows)
private def box7225_8_gram27_run32 : Option (Grid 12) := box7225_8_gram27_run32Rows.map Grid.ofRows
private theorem box7225_8_gram27_run32_eq : (box7225_8_gram27_run0.bind (run row7225Orientation.signs 19 0x403143b6408664b5b465b365b35454a3865384536053b571645143516521513021303210b586)) = box7225_8_gram27_run32 := by decide +kernel

private theorem box7225_8_gram27_run : box7225_8_gram25_right.bind (run row7225Orientation.signs 51 0x403143b6408664b5b465b365b35454a3865384536053b571645143516521513021303210b586b16554a3b573756386536153b1727261725132516051843164318031503165212130541043103210b187b5865183865364538153615332514051652121505130) = box7225_8_gram27_run32 :=
  run_from_eq row7225Orientation.signs 32 19 0x403143b6408664b5b465b365b35454a3865384536053b571645143516521513021303210b586b16554a3b573756386536153b1727261725132516051843164318031503165212130541043103210b187b5865183865364538153615332514051652121505130 box7225_8_gram27_run0_eq (box7225_8_gram27_run32_eq)

def box7225_8_gram27 : Tree 12 := .close 51 0x403143b6408664b5b465b365b35454a3865384536053b571645143516521513021303210b586b16554a3b573756386536153b1727261725132516051843164318031503165212130541043103210b187b5865183865364538153615332514051652121505130
private theorem box7225_8_gram27_checked : box7225_8_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box7225_8_gram27_run (by decide +kernel)

def box7225_8_gram25 : Tree 12 := .split 3 0x403143104051 3 5 (-80006588117722) box7225_8_gram26 box7225_8_gram27
private theorem box7225_8_gram25_checked : box7225_8_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box7225_8_gram25_run box7225_8_gram25_left_eq box7225_8_gram25_right_eq box7225_8_gram26_checked box7225_8_gram27_checked

private def box7225_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram24_right.bind (run row7225Orientation.signs 32 0xa063a653b0624031652121704310b286b086a285826572617251425121707261725140315163b870217087306130652043107063615360536052725140515120))).map Grid.toRows)
private def box7225_8_gram28_run0 : Option (Grid 12) := box7225_8_gram28_run0Rows.map Grid.ofRows
private theorem box7225_8_gram28_run0_eq : (box7225_8_gram24_right.bind (run row7225Orientation.signs 32 0xa063a653b0624031652121704310b286b086a285826572617251425121707261725140315163b870217087306130652043107063615360536052725140515120)) = box7225_8_gram28_run0 := by decide +kernel

private theorem box7225_8_gram28_run : box7225_8_gram24_right.bind (run row7225Orientation.signs 32 0xa063a653b0624031652121704310b286b086a285826572617251425121707261725140315163b870217087306130652043107063615360536052725140515120) = box7225_8_gram28_run0 :=
  box7225_8_gram28_run0_eq

private def box7225_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram28_run0 0 0 3 5 (-80006588117722) false).map Grid.toRows)
private def box7225_8_gram28_left : Option (Grid 12) := box7225_8_gram28_leftRows.map Grid.ofRows
private theorem box7225_8_gram28_left_eq : splitChild? row7225Orientation.signs box7225_8_gram28_run0 0 0 3 5 (-80006588117722) false = box7225_8_gram28_left := by decide +kernel

private def box7225_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram28_run0 0 0 3 5 (-80006588117722) true).map Grid.toRows)
private def box7225_8_gram28_right : Option (Grid 12) := box7225_8_gram28_rightRows.map Grid.ofRows
private theorem box7225_8_gram28_right_eq : splitChild? row7225Orientation.signs box7225_8_gram28_run0 0 0 3 5 (-80006588117722) true = box7225_8_gram28_right := by decide +kernel

private def box7225_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram28_left.bind (run row7225Orientation.signs 32 0x65416521213064b5b46554a3516364a164516431432154a042a0b480b870b57032602160a250753061306520b586b086a2858265a154a1835163a06380635063a853a6538653645360534031432142a0b870a25032506530))).map Grid.toRows)
private def box7225_8_gram29_run0 : Option (Grid 12) := box7225_8_gram29_run0Rows.map Grid.ofRows
private theorem box7225_8_gram29_run0_eq : (box7225_8_gram28_left.bind (run row7225Orientation.signs 32 0x65416521213064b5b46554a3516364a164516431432154a042a0b480b870b57032602160a250753061306520b586b086a2858265a154a1835163a06380635063a853a6538653645360534031432142a0b870a25032506530)) = box7225_8_gram29_run0 := by decide +kernel

private def box7225_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram29_run0.bind (run row7225Orientation.signs 12 0x65416521213064b5b46554a3516364a164516431432154a0))).map Grid.toRows)
private def box7225_8_gram29_run32 : Option (Grid 12) := box7225_8_gram29_run32Rows.map Grid.ofRows
private theorem box7225_8_gram29_run32_eq : (box7225_8_gram29_run0.bind (run row7225Orientation.signs 12 0x65416521213064b5b46554a3516364a164516431432154a0)) = box7225_8_gram29_run32 := by decide +kernel

private theorem box7225_8_gram29_run : box7225_8_gram28_left.bind (run row7225Orientation.signs 44 0x65416521213064b5b46554a3516364a164516431432154a042a0b480b870b57032602160a250753061306520b586b086a2858265a154a1835163a06380635063a853a6538653645360534031432142a0b870a25032506530) = box7225_8_gram29_run32 :=
  run_from_eq row7225Orientation.signs 32 12 0x65416521213064b5b46554a3516364a164516431432154a042a0b480b870b57032602160a250753061306520b586b086a2858265a154a1835163a06380635063a853a6538653645360534031432142a0b870a25032506530 box7225_8_gram29_run0_eq (box7225_8_gram29_run32_eq)

def box7225_8_gram29 : Tree 12 := .close 44 0x65416521213064b5b46554a3516364a164516431432154a042a0b480b870b57032602160a250753061306520b586b086a2858265a154a1835163a06380635063a853a6538653645360534031432142a0b870a25032506530
private theorem box7225_8_gram29_checked : box7225_8_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram29_run (by decide +kernel)

private def box7225_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram28_right.bind (run row7225Orientation.signs 32 0x65b4b56454a3b57164514351b541b465b16554a3645143516521b480b5702170b450b586b08654a371837563b06272617251643140316521432154a042a0b8a7b187b28687a375a382a3a063a853a6538653a25381536153a2503210))).map Grid.toRows)
private def box7225_8_gram30_run0 : Option (Grid 12) := box7225_8_gram30_run0Rows.map Grid.ofRows
private theorem box7225_8_gram30_run0_eq : (box7225_8_gram28_right.bind (run row7225Orientation.signs 32 0x65b4b56454a3b57164514351b541b465b16554a3645143516521b480b5702170b450b586b08654a371837563b06272617251643140316521432154a042a0b8a7b187b28687a375a382a3a063a853a6538653a25381536153a2503210)) = box7225_8_gram30_run0 := by decide +kernel

private def box7225_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram30_run0.bind (run row7225Orientation.signs 14 0x65b4b56454a3b57164514351b541b465b16554a3645143516521b480))).map Grid.toRows)
private def box7225_8_gram30_run32 : Option (Grid 12) := box7225_8_gram30_run32Rows.map Grid.ofRows
private theorem box7225_8_gram30_run32_eq : (box7225_8_gram30_run0.bind (run row7225Orientation.signs 14 0x65b4b56454a3b57164514351b541b465b16554a3645143516521b480)) = box7225_8_gram30_run32 := by decide +kernel

private theorem box7225_8_gram30_run : box7225_8_gram28_right.bind (run row7225Orientation.signs 46 0x65b4b56454a3b57164514351b541b465b16554a3645143516521b480b5702170b450b586b08654a371837563b06272617251643140316521432154a042a0b8a7b187b28687a375a382a3a063a853a6538653a25381536153a2503210) = box7225_8_gram30_run32 :=
  run_from_eq row7225Orientation.signs 32 14 0x65b4b56454a3b57164514351b541b465b16554a3645143516521b480b5702170b450b586b08654a371837563b06272617251643140316521432154a042a0b8a7b187b28687a375a382a3a063a853a6538653a25381536153a2503210 box7225_8_gram30_run0_eq (box7225_8_gram30_run32_eq)

def box7225_8_gram30 : Tree 12 := .close 46 0x65b4b56454a3b57164514351b541b465b16554a3645143516521b480b5702170b450b586b08654a371837563b06272617251643140316521432154a042a0b8a7b187b28687a375a382a3a063a853a6538653a25381536153a2503210
private theorem box7225_8_gram30_checked : box7225_8_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box7225_8_gram30_run (by decide +kernel)

def box7225_8_gram28 : Tree 12 := .split 32 0xa063a653b0624031652121704310b286b086a285826572617251425121707261725140315163b870217087306130652043107063615360536052725140515120 3 5 (-80006588117722) box7225_8_gram29 box7225_8_gram30
private theorem box7225_8_gram28_checked : box7225_8_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram28_run box7225_8_gram28_left_eq box7225_8_gram28_right_eq box7225_8_gram29_checked box7225_8_gram30_checked

def box7225_8_gram24 : Tree 12 := .split 1 0xa631 0 5 (118413516101671) box7225_8_gram25 box7225_8_gram28
private theorem box7225_8_gram24_checked : box7225_8_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram24_run box7225_8_gram24_left_eq box7225_8_gram24_right_eq box7225_8_gram25_checked box7225_8_gram28_checked

def box7225_8_gram22 : Tree 12 := .split 3 0xa1835183a853 3 10 (-44161195574803) box7225_8_gram23 box7225_8_gram24
private theorem box7225_8_gram22_checked : box7225_8_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram22_run box7225_8_gram22_left_eq box7225_8_gram22_right_eq box7225_8_gram23_checked box7225_8_gram24_checked

def box7225_8_gram20 : Tree 12 := .split 0 0x0 3 5 (-91561698861648) box7225_8_gram21 box7225_8_gram22
private theorem box7225_8_gram20_checked : box7225_8_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box7225_8_gram20_run box7225_8_gram20_left_eq box7225_8_gram20_right_eq box7225_8_gram21_checked box7225_8_gram22_checked

private def box7225_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram19_right.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_8_gram31_run0 : Option (Grid 12) := box7225_8_gram31_run0Rows.map Grid.ofRows
private theorem box7225_8_gram31_run0_eq : (box7225_8_gram19_right.bind (run row7225Orientation.signs 1 0x5130)) = box7225_8_gram31_run0 := by decide +kernel

private theorem box7225_8_gram31_run : box7225_8_gram19_right.bind (run row7225Orientation.signs 1 0x5130) = box7225_8_gram31_run0 :=
  box7225_8_gram31_run0_eq

def box7225_8_gram31 : Tree 12 := .close 1 0x5130
private theorem box7225_8_gram31_checked : box7225_8_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box7225_8_gram31_run (by decide +kernel)

def box7225_8_gram19 : Tree 12 := .split 1 0xa052 0 5 (137650012442387) box7225_8_gram20 box7225_8_gram31
private theorem box7225_8_gram19_checked : box7225_8_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram19_run box7225_8_gram19_left_eq box7225_8_gram19_right_eq box7225_8_gram20_checked box7225_8_gram31_checked

def box7225_8_gram17 : Tree 12 := .split 2 0x75835163 3 10 (-66091356751514) box7225_8_gram18 box7225_8_gram19
private theorem box7225_8_gram17_checked : box7225_8_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box7225_8_gram17_run box7225_8_gram17_left_eq box7225_8_gram17_right_eq box7225_8_gram18_checked box7225_8_gram19_checked

private theorem box7225_8_gram32_run : box7225_8_gram16_right.bind (run row7225Orientation.signs 0 0x0) = box7225_8_gram16_right :=
  run_from_zero row7225Orientation.signs 0 box7225_8_gram16_right

private def box7225_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram16_right 0 0 3 10 (-66091356751514) false).map Grid.toRows)
private def box7225_8_gram32_left : Option (Grid 12) := box7225_8_gram32_leftRows.map Grid.ofRows
private theorem box7225_8_gram32_left_eq : splitChild? row7225Orientation.signs box7225_8_gram16_right 0 0 3 10 (-66091356751514) false = box7225_8_gram32_left := by decide +kernel

private def box7225_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram16_right 0 0 3 10 (-66091356751514) true).map Grid.toRows)
private def box7225_8_gram32_right : Option (Grid 12) := box7225_8_gram32_rightRows.map Grid.ofRows
private theorem box7225_8_gram32_right_eq : splitChild? row7225Orientation.signs box7225_8_gram16_right 0 0 3 10 (-66091356751514) true = box7225_8_gram32_right := by decide +kernel

private def box7225_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram32_left.bind (run row7225Orientation.signs 17 0x107371527052726172515021217051a6a685a163725175216521517075a3a873a673))).map Grid.toRows)
private def box7225_8_gram33_run0 : Option (Grid 12) := box7225_8_gram33_run0Rows.map Grid.ofRows
private theorem box7225_8_gram33_run0_eq : (box7225_8_gram32_left.bind (run row7225Orientation.signs 17 0x107371527052726172515021217051a6a685a163725175216521517075a3a873a673)) = box7225_8_gram33_run0 := by decide +kernel

private theorem box7225_8_gram33_run : box7225_8_gram32_left.bind (run row7225Orientation.signs 17 0x107371527052726172515021217051a6a685a163725175216521517075a3a873a673) = box7225_8_gram33_run0 :=
  box7225_8_gram33_run0_eq

def box7225_8_gram33 : Tree 12 := .close 17 0x107371527052726172515021217051a6a685a163725175216521517075a3a873a673
private theorem box7225_8_gram33_checked : box7225_8_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram33_run (by decide +kernel)

private def box7225_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram32_right.bind (run row7225Orientation.signs 2 0xa073a853))).map Grid.toRows)
private def box7225_8_gram34_run0 : Option (Grid 12) := box7225_8_gram34_run0Rows.map Grid.ofRows
private theorem box7225_8_gram34_run0_eq : (box7225_8_gram32_right.bind (run row7225Orientation.signs 2 0xa073a853)) = box7225_8_gram34_run0 := by decide +kernel

private theorem box7225_8_gram34_run : box7225_8_gram32_right.bind (run row7225Orientation.signs 2 0xa073a853) = box7225_8_gram34_run0 :=
  box7225_8_gram34_run0_eq

private def box7225_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram34_run0 0 0 0 5 (137650012442387) false).map Grid.toRows)
private def box7225_8_gram34_left : Option (Grid 12) := box7225_8_gram34_leftRows.map Grid.ofRows
private theorem box7225_8_gram34_left_eq : splitChild? row7225Orientation.signs box7225_8_gram34_run0 0 0 0 5 (137650012442387) false = box7225_8_gram34_left := by decide +kernel

private def box7225_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram34_run0 0 0 0 5 (137650012442387) true).map Grid.toRows)
private def box7225_8_gram34_right : Option (Grid 12) := box7225_8_gram34_rightRows.map Grid.ofRows
private theorem box7225_8_gram34_right_eq : splitChild? row7225Orientation.signs box7225_8_gram34_run0 0 0 0 5 (137650012442387) true = box7225_8_gram34_right := by decide +kernel

private theorem box7225_8_gram35_run : box7225_8_gram34_left.bind (run row7225Orientation.signs 0 0x0) = box7225_8_gram34_left :=
  run_from_zero row7225Orientation.signs 0 box7225_8_gram34_left

private def box7225_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram34_left 0 0 3 5 (-45341255885944) false).map Grid.toRows)
private def box7225_8_gram35_left : Option (Grid 12) := box7225_8_gram35_leftRows.map Grid.ofRows
private theorem box7225_8_gram35_left_eq : splitChild? row7225Orientation.signs box7225_8_gram34_left 0 0 3 5 (-45341255885944) false = box7225_8_gram35_left := by decide +kernel

private def box7225_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram34_left 0 0 3 5 (-45341255885944) true).map Grid.toRows)
private def box7225_8_gram35_right : Option (Grid 12) := box7225_8_gram35_rightRows.map Grid.ofRows
private theorem box7225_8_gram35_right_eq : splitChild? row7225Orientation.signs box7225_8_gram34_left 0 0 3 5 (-45341255885944) true = box7225_8_gram35_right := by decide +kernel

private def box7225_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram35_left.bind (run row7225Orientation.signs 2 0x65215163))).map Grid.toRows)
private def box7225_8_gram36_run0 : Option (Grid 12) := box7225_8_gram36_run0Rows.map Grid.ofRows
private theorem box7225_8_gram36_run0_eq : (box7225_8_gram35_left.bind (run row7225Orientation.signs 2 0x65215163)) = box7225_8_gram36_run0 := by decide +kernel

private theorem box7225_8_gram36_run : box7225_8_gram35_left.bind (run row7225Orientation.signs 2 0x65215163) = box7225_8_gram36_run0 :=
  box7225_8_gram36_run0_eq

private def box7225_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram36_run0 0 0 3 10 (-44161195574803) false).map Grid.toRows)
private def box7225_8_gram36_left : Option (Grid 12) := box7225_8_gram36_leftRows.map Grid.ofRows
private theorem box7225_8_gram36_left_eq : splitChild? row7225Orientation.signs box7225_8_gram36_run0 0 0 3 10 (-44161195574803) false = box7225_8_gram36_left := by decide +kernel

private def box7225_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram36_run0 0 0 3 10 (-44161195574803) true).map Grid.toRows)
private def box7225_8_gram36_right : Option (Grid 12) := box7225_8_gram36_rightRows.map Grid.ofRows
private theorem box7225_8_gram36_right_eq : splitChild? row7225Orientation.signs box7225_8_gram36_run0 0 0 3 10 (-44161195574803) true = box7225_8_gram36_right := by decide +kernel

private def box7225_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram36_left.bind (run row7225Orientation.signs 16 0x312032858265216565a386738273a653725165215170a68587a375a3a673a853))).map Grid.toRows)
private def box7225_8_gram37_run0 : Option (Grid 12) := box7225_8_gram37_run0Rows.map Grid.ofRows
private theorem box7225_8_gram37_run0_eq : (box7225_8_gram36_left.bind (run row7225Orientation.signs 16 0x312032858265216565a386738273a653725165215170a68587a375a3a673a853)) = box7225_8_gram37_run0 := by decide +kernel

private theorem box7225_8_gram37_run : box7225_8_gram36_left.bind (run row7225Orientation.signs 16 0x312032858265216565a386738273a653725165215170a68587a375a3a673a853) = box7225_8_gram37_run0 :=
  box7225_8_gram37_run0_eq

def box7225_8_gram37 : Tree 12 := .close 16 0x312032858265216565a386738273a653725165215170a68587a375a3a673a853
private theorem box7225_8_gram37_checked : box7225_8_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram37_run (by decide +kernel)

private def box7225_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram36_right.bind (run row7225Orientation.signs 2 0x75a3a673))).map Grid.toRows)
private def box7225_8_gram38_run0 : Option (Grid 12) := box7225_8_gram38_run0Rows.map Grid.ofRows
private theorem box7225_8_gram38_run0_eq : (box7225_8_gram36_right.bind (run row7225Orientation.signs 2 0x75a3a673)) = box7225_8_gram38_run0 := by decide +kernel

private theorem box7225_8_gram38_run : box7225_8_gram36_right.bind (run row7225Orientation.signs 2 0x75a3a673) = box7225_8_gram38_run0 :=
  box7225_8_gram38_run0_eq

private def box7225_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram38_run0 0 0 0 5 (118413516101671) false).map Grid.toRows)
private def box7225_8_gram38_left : Option (Grid 12) := box7225_8_gram38_leftRows.map Grid.ofRows
private theorem box7225_8_gram38_left_eq : splitChild? row7225Orientation.signs box7225_8_gram38_run0 0 0 0 5 (118413516101671) false = box7225_8_gram38_left := by decide +kernel

private def box7225_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram38_run0 0 0 0 5 (118413516101671) true).map Grid.toRows)
private def box7225_8_gram38_right : Option (Grid 12) := box7225_8_gram38_rightRows.map Grid.ofRows
private theorem box7225_8_gram38_right_eq : splitChild? row7225Orientation.signs box7225_8_gram38_run0 0 0 0 5 (118413516101671) true = box7225_8_gram38_right := by decide +kernel

private def box7225_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram38_left.bind (run row7225Orientation.signs 7 0x2053503232503210215332515130))).map Grid.toRows)
private def box7225_8_gram39_run0 : Option (Grid 12) := box7225_8_gram39_run0Rows.map Grid.ofRows
private theorem box7225_8_gram39_run0_eq : (box7225_8_gram38_left.bind (run row7225Orientation.signs 7 0x2053503232503210215332515130)) = box7225_8_gram39_run0 := by decide +kernel

private theorem box7225_8_gram39_run : box7225_8_gram38_left.bind (run row7225Orientation.signs 7 0x2053503232503210215332515130) = box7225_8_gram39_run0 :=
  box7225_8_gram39_run0_eq

def box7225_8_gram39 : Tree 12 := .close 7 0x2053503232503210215332515130
private theorem box7225_8_gram39_checked : box7225_8_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram39_run (by decide +kernel)

private def box7225_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram38_right.bind (run row7225Orientation.signs 20 0x3210b586b37676532170726172516521217072507261725151702170a250a0637063605272515120))).map Grid.toRows)
private def box7225_8_gram40_run0 : Option (Grid 12) := box7225_8_gram40_run0Rows.map Grid.ofRows
private theorem box7225_8_gram40_run0_eq : (box7225_8_gram38_right.bind (run row7225Orientation.signs 20 0x3210b586b37676532170726172516521217072507261725151702170a250a0637063605272515120)) = box7225_8_gram40_run0 := by decide +kernel

private theorem box7225_8_gram40_run : box7225_8_gram38_right.bind (run row7225Orientation.signs 20 0x3210b586b37676532170726172516521217072507261725151702170a250a0637063605272515120) = box7225_8_gram40_run0 :=
  box7225_8_gram40_run0_eq

private def box7225_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram40_run0 0 0 3 5 (-56896366629870) false).map Grid.toRows)
private def box7225_8_gram40_left : Option (Grid 12) := box7225_8_gram40_leftRows.map Grid.ofRows
private theorem box7225_8_gram40_left_eq : splitChild? row7225Orientation.signs box7225_8_gram40_run0 0 0 3 5 (-56896366629870) false = box7225_8_gram40_left := by decide +kernel

private def box7225_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram40_run0 0 0 3 5 (-56896366629870) true).map Grid.toRows)
private def box7225_8_gram40_right : Option (Grid 12) := box7225_8_gram40_rightRows.map Grid.ofRows
private theorem box7225_8_gram40_right_eq : splitChild? row7225Orientation.signs box7225_8_gram40_run0 0 0 3 5 (-56896366629870) true = box7225_8_gram40_right := by decide +kernel

private def box7225_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram40_left.bind (run row7225Orientation.signs 13 0xa6b7ba73b163b365b573a653603272616521b3767653a2536153))).map Grid.toRows)
private def box7225_8_gram41_run0 : Option (Grid 12) := box7225_8_gram41_run0Rows.map Grid.ofRows
private theorem box7225_8_gram41_run0_eq : (box7225_8_gram40_left.bind (run row7225Orientation.signs 13 0xa6b7ba73b163b365b573a653603272616521b3767653a2536153)) = box7225_8_gram41_run0 := by decide +kernel

private theorem box7225_8_gram41_run : box7225_8_gram40_left.bind (run row7225Orientation.signs 13 0xa6b7ba73b163b365b573a653603272616521b3767653a2536153) = box7225_8_gram41_run0 :=
  box7225_8_gram41_run0_eq

private def box7225_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram41_run0 0 0 3 10 (-33196114986448) false).map Grid.toRows)
private def box7225_8_gram41_left : Option (Grid 12) := box7225_8_gram41_leftRows.map Grid.ofRows
private theorem box7225_8_gram41_left_eq : splitChild? row7225Orientation.signs box7225_8_gram41_run0 0 0 3 10 (-33196114986448) false = box7225_8_gram41_left := by decide +kernel

private def box7225_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_8_gram41_run0 0 0 3 10 (-33196114986448) true).map Grid.toRows)
private def box7225_8_gram41_right : Option (Grid 12) := box7225_8_gram41_rightRows.map Grid.ofRows
private theorem box7225_8_gram41_right_eq : splitChild? row7225Orientation.signs box7225_8_gram41_run0 0 0 3 10 (-33196114986448) true = box7225_8_gram41_right := by decide +kernel

private def box7225_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram41_left.bind (run row7225Orientation.signs 8 0xa285a265826586a365a3a673a853a653))).map Grid.toRows)
private def box7225_8_gram42_run0 : Option (Grid 12) := box7225_8_gram42_run0Rows.map Grid.ofRows
private theorem box7225_8_gram42_run0_eq : (box7225_8_gram41_left.bind (run row7225Orientation.signs 8 0xa285a265826586a365a3a673a853a653)) = box7225_8_gram42_run0 := by decide +kernel

private theorem box7225_8_gram42_run : box7225_8_gram41_left.bind (run row7225Orientation.signs 8 0xa285a265826586a365a3a673a853a653) = box7225_8_gram42_run0 :=
  box7225_8_gram42_run0_eq

def box7225_8_gram42 : Tree 12 := .close 8 0xa285a265826586a365a3a673a853a653
private theorem box7225_8_gram42_checked : box7225_8_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box7225_8_gram42_run (by decide +kernel)

private def box7225_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram41_right.bind (run row7225Orientation.signs 32 0xb15454a3b563b453435165212170b16554a3726172516521432154a042a021704310a285826540a3b563a063725142514031652151704310a6b7b5a7b3a775a340a3ba73a063a853))).map Grid.toRows)
private def box7225_8_gram43_run0 : Option (Grid 12) := box7225_8_gram43_run0Rows.map Grid.ofRows
private theorem box7225_8_gram43_run0_eq : (box7225_8_gram41_right.bind (run row7225Orientation.signs 32 0xb15454a3b563b453435165212170b16554a3726172516521432154a042a021704310a285826540a3b563a063725142514031652151704310a6b7b5a7b3a775a340a3ba73a063a853)) = box7225_8_gram43_run0 := by decide +kernel

private def box7225_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram43_run0.bind (run row7225Orientation.signs 4 0xb15454a3b563b453))).map Grid.toRows)
private def box7225_8_gram43_run32 : Option (Grid 12) := box7225_8_gram43_run32Rows.map Grid.ofRows
private theorem box7225_8_gram43_run32_eq : (box7225_8_gram43_run0.bind (run row7225Orientation.signs 4 0xb15454a3b563b453)) = box7225_8_gram43_run32 := by decide +kernel

private theorem box7225_8_gram43_run : box7225_8_gram41_right.bind (run row7225Orientation.signs 36 0xb15454a3b563b453435165212170b16554a3726172516521432154a042a021704310a285826540a3b563a063725142514031652151704310a6b7b5a7b3a775a340a3ba73a063a853) = box7225_8_gram43_run32 :=
  run_from_eq row7225Orientation.signs 32 4 0xb15454a3b563b453435165212170b16554a3726172516521432154a042a021704310a285826540a3b563a063725142514031652151704310a6b7b5a7b3a775a340a3ba73a063a853 box7225_8_gram43_run0_eq (box7225_8_gram43_run32_eq)

def box7225_8_gram43 : Tree 12 := .close 36 0xb15454a3b563b453435165212170b16554a3726172516521432154a042a021704310a285826540a3b563a063725142514031652151704310a6b7b5a7b3a775a340a3ba73a063a853
private theorem box7225_8_gram43_checked : box7225_8_gram43.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box7225_8_gram43_run (by decide +kernel)

def box7225_8_gram41 : Tree 12 := .split 13 0xa6b7ba73b163b365b573a653603272616521b3767653a2536153 3 10 (-33196114986448) box7225_8_gram42 box7225_8_gram43
private theorem box7225_8_gram41_checked : box7225_8_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box7225_8_gram41_run box7225_8_gram41_left_eq box7225_8_gram41_right_eq box7225_8_gram42_checked box7225_8_gram43_checked

private def box7225_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram40_right.bind (run row7225Orientation.signs 31 0xb154b5a354a3b573b453b17254a1b571432142a043103210b365b165b57375637263a063a653a253a15361532153b1525132603242513251405165215130))).map Grid.toRows)
private def box7225_8_gram44_run0 : Option (Grid 12) := box7225_8_gram44_run0Rows.map Grid.ofRows
private theorem box7225_8_gram44_run0_eq : (box7225_8_gram40_right.bind (run row7225Orientation.signs 31 0xb154b5a354a3b573b453b17254a1b571432142a043103210b365b165b57375637263a063a653a253a15361532153b1525132603242513251405165215130)) = box7225_8_gram44_run0 := by decide +kernel

private theorem box7225_8_gram44_run : box7225_8_gram40_right.bind (run row7225Orientation.signs 31 0xb154b5a354a3b573b453b17254a1b571432142a043103210b365b165b57375637263a063a653a253a15361532153b1525132603242513251405165215130) = box7225_8_gram44_run0 :=
  box7225_8_gram44_run0_eq

def box7225_8_gram44 : Tree 12 := .close 31 0xb154b5a354a3b573b453b17254a1b571432142a043103210b365b165b57375637263a063a653a253a15361532153b1525132603242513251405165215130
private theorem box7225_8_gram44_checked : box7225_8_gram44.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box7225_8_gram44_run (by decide +kernel)

def box7225_8_gram40 : Tree 12 := .split 20 0x3210b586b37676532170726172516521217072507261725151702170a250a0637063605272515120 3 5 (-56896366629870) box7225_8_gram41 box7225_8_gram44
private theorem box7225_8_gram40_checked : box7225_8_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram40_run box7225_8_gram40_left_eq box7225_8_gram40_right_eq box7225_8_gram41_checked box7225_8_gram44_checked

def box7225_8_gram38 : Tree 12 := .split 2 0x75a3a673 0 5 (118413516101671) box7225_8_gram39 box7225_8_gram40
private theorem box7225_8_gram38_checked : box7225_8_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram38_run box7225_8_gram38_left_eq box7225_8_gram38_right_eq box7225_8_gram39_checked box7225_8_gram40_checked

def box7225_8_gram36 : Tree 12 := .split 2 0x65215163 3 10 (-44161195574803) box7225_8_gram37 box7225_8_gram38
private theorem box7225_8_gram36_checked : box7225_8_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box7225_8_gram36_run box7225_8_gram36_left_eq box7225_8_gram36_right_eq box7225_8_gram37_checked box7225_8_gram38_checked

private def box7225_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram35_right.bind (run row7225Orientation.signs 16 0x5130532032102153513250323251217051307063605372516521517075a35183))).map Grid.toRows)
private def box7225_8_gram45_run0 : Option (Grid 12) := box7225_8_gram45_run0Rows.map Grid.ofRows
private theorem box7225_8_gram45_run0_eq : (box7225_8_gram35_right.bind (run row7225Orientation.signs 16 0x5130532032102153513250323251217051307063605372516521517075a35183)) = box7225_8_gram45_run0 := by decide +kernel

private theorem box7225_8_gram45_run : box7225_8_gram35_right.bind (run row7225Orientation.signs 16 0x5130532032102153513250323251217051307063605372516521517075a35183) = box7225_8_gram45_run0 :=
  box7225_8_gram45_run0_eq

def box7225_8_gram45 : Tree 12 := .close 16 0x5130532032102153513250323251217051307063605372516521517075a35183
private theorem box7225_8_gram45_checked : box7225_8_gram45.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box7225_8_gram45_run (by decide +kernel)

def box7225_8_gram35 : Tree 12 := .split 0 0x0 3 5 (-45341255885944) box7225_8_gram36 box7225_8_gram45
private theorem box7225_8_gram35_checked : box7225_8_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box7225_8_gram35_run box7225_8_gram35_left_eq box7225_8_gram35_right_eq box7225_8_gram36_checked box7225_8_gram45_checked

private def box7225_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram34_right.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0516072306130213043103210a285a865b365b165a165a065b5a3a1838163a063a853a653a253b1729172536250626032ba71b571a261725142514051403175216521437032605160613021303210a6b7b3658265b16575a3ba53a153536250626032b5717251752165219780326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b172506260327261213061203210b5866521b8702130b1875186b086b376a685816332608730613065207610706360525120))).map Grid.toRows)
private def box7225_8_gram46_run0 : Option (Grid 12) := box7225_8_gram46_run0Rows.map Grid.ofRows
private theorem box7225_8_gram46_run0_eq : (box7225_8_gram34_right.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0516072306130213043103210a285a865b365b165a165a065b5a3a1838163a063a853a653a253b1729172536250626032ba71b571a261725142514051403175216521437032605160613021303210a6b7b3658265b16575a3ba53a153536250626032b5717251752165219780326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b172506260327261213061203210b5866521b8702130b1875186b086b376a685816332608730613065207610706360525120)) = box7225_8_gram46_run0 := by decide +kernel

private def box7225_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram46_run0.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0516072306130213043103210a285a865b365b165a165a065b5a3a1838163a063a853a653a253b1729172536250626032ba71b571a261725142514051403175216521437032605160613021303210a6b7b3658265b16575a3ba53a153536250626032b5717251752165219780326051608730723071306130213076103210b365))).map Grid.toRows)
private def box7225_8_gram46_run32 : Option (Grid 12) := box7225_8_gram46_run32Rows.map Grid.ofRows
private theorem box7225_8_gram46_run32_eq : (box7225_8_gram46_run0.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0516072306130213043103210a285a865b365b165a165a065b5a3a1838163a063a853a653a253b1729172536250626032ba71b571a261725142514051403175216521437032605160613021303210a6b7b3658265b16575a3ba53a153536250626032b5717251752165219780326051608730723071306130213076103210b365)) = box7225_8_gram46_run32 := by decide +kernel

private def box7225_8_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram46_run32.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0516072306130213043103210a285a865b365b165a165a065b5a3a1838163a063a853a653a253b1729172536250626032ba71b571a26172514251405140317521))).map Grid.toRows)
private def box7225_8_gram46_run64 : Option (Grid 12) := box7225_8_gram46_run64Rows.map Grid.ofRows
private theorem box7225_8_gram46_run64_eq : (box7225_8_gram46_run32.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0516072306130213043103210a285a865b365b165a165a065b5a3a1838163a063a853a653a253b1729172536250626032ba71b571a26172514251405140317521)) = box7225_8_gram46_run64 := by decide +kernel

private def box7225_8_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_8_gram46_run64.bind (run row7225Orientation.signs 13 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0))).map Grid.toRows)
private def box7225_8_gram46_run96 : Option (Grid 12) := box7225_8_gram46_run96Rows.map Grid.ofRows
private theorem box7225_8_gram46_run96_eq : (box7225_8_gram46_run64.bind (run row7225Orientation.signs 13 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0)) = box7225_8_gram46_run96 := by decide +kernel

private theorem box7225_8_gram46_run : box7225_8_gram34_right.bind (run row7225Orientation.signs 109 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0516072306130213043103210a285a865b365b165a165a065b5a3a1838163a063a853a653a253b1729172536250626032ba71b571a261725142514051403175216521437032605160613021303210a6b7b3658265b16575a3ba53a153536250626032b5717251752165219780326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b172506260327261213061203210b5866521b8702130b1875186b086b376a685816332608730613065207610706360525120) = box7225_8_gram46_run96 :=
  run_from_eq row7225Orientation.signs 32 77 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0516072306130213043103210a285a865b365b165a165a065b5a3a1838163a063a853a653a253b1729172536250626032ba71b571a261725142514051403175216521437032605160613021303210a6b7b3658265b16575a3ba53a153536250626032b5717251752165219780326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b172506260327261213061203210b5866521b8702130b1875186b086b376a685816332608730613065207610706360525120 box7225_8_gram46_run0_eq (run_from_eq row7225Orientation.signs 32 45 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0516072306130213043103210a285a865b365b165a165a065b5a3a1838163a063a853a653a253b1729172536250626032ba71b571a261725142514051403175216521437032605160613021303210a6b7b3658265b16575a3ba53a153536250626032b5717251752165219780326051608730723071306130213076103210b365 box7225_8_gram46_run32_eq (run_from_eq row7225Orientation.signs 32 13 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0516072306130213043103210a285a865b365b165a165a065b5a3a1838163a063a853a653a253b1729172536250626032ba71b571a26172514251405140317521 box7225_8_gram46_run64_eq (box7225_8_gram46_run96_eq)))

def box7225_8_gram46 : Tree 12 := .close 109 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a0516072306130213043103210a285a865b365b165a165a065b5a3a1838163a063a853a653a253b1729172536250626032ba71b571a261725142514051403175216521437032605160613021303210a6b7b3658265b16575a3ba53a153536250626032b5717251752165219780326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b172506260327261213061203210b5866521b8702130b1875186b086b376a685816332608730613065207610706360525120
private theorem box7225_8_gram46_checked : box7225_8_gram46.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box7225_8_gram46_run (by decide +kernel)

def box7225_8_gram34 : Tree 12 := .split 2 0xa073a853 0 5 (137650012442387) box7225_8_gram35 box7225_8_gram46
private theorem box7225_8_gram34_checked : box7225_8_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram34_run box7225_8_gram34_left_eq box7225_8_gram34_right_eq box7225_8_gram35_checked box7225_8_gram46_checked

def box7225_8_gram32 : Tree 12 := .split 0 0x0 3 10 (-66091356751514) box7225_8_gram33 box7225_8_gram34
private theorem box7225_8_gram32_checked : box7225_8_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram32_run box7225_8_gram32_left_eq box7225_8_gram32_right_eq box7225_8_gram33_checked box7225_8_gram34_checked

def box7225_8_gram16 : Tree 12 := .split 1 0x5120 3 5 (-68451477373796) box7225_8_gram17 box7225_8_gram32
private theorem box7225_8_gram16_checked : box7225_8_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram16_run box7225_8_gram16_left_eq box7225_8_gram16_right_eq box7225_8_gram17_checked box7225_8_gram32_checked

def box7225_8_gram4 : Tree 12 := .split 0 0x0 0 5 (99177019760955) box7225_8_gram5 box7225_8_gram16
private theorem box7225_8_gram4_checked : box7225_8_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram4_run box7225_8_gram4_left_eq box7225_8_gram4_right_eq box7225_8_gram5_checked box7225_8_gram16_checked

def box7225_8_gram2 : Tree 12 := .split 17 0x32107261a32121303210326121303210326121303210326121303210326121303210 3 10 (-109951679104935) box7225_8_gram3 box7225_8_gram4
private theorem box7225_8_gram2_checked : box7225_8_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_8_gram2_run box7225_8_gram2_left_eq box7225_8_gram2_right_eq box7225_8_gram3_checked box7225_8_gram4_checked

def box7225_8_gram0 : Tree 12 := .split 10 0x2130826565823261403172302130321051635062 3 5 (-114671920349500) box7225_8_gram1 box7225_8_gram2
private theorem box7225_8_gram0_checked : box7225_8_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_8_start = true :=
  Tree.checkToFrom_split_eq box7225_8_gram0_run box7225_8_gram0_left_eq box7225_8_gram0_right_eq box7225_8_gram1_checked box7225_8_gram2_checked

def box7225_8 : CoherenceTree 12 := .box box7225_8_gram0

theorem box7225_8_checked : box7225_8.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box7225_8_gram0)
    box7225_8_start_eq box7225_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
