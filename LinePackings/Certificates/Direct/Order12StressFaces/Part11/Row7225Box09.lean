module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7225_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box7225_9_start : Option (Grid 12) := box7225_9_startRows.map Grid.ofRows
private theorem box7225_9_start_eq : (some (angleStart row7225Pattern row7225Cuts (207112806300908, 207482242207841))) = box7225_9_start := by decide +kernel

private def box7225_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_start.bind (run row7225Orientation.signs 8 0x82657263516365825062326140313210))).map Grid.toRows)
private def box7225_9_gram0_run0 : Option (Grid 12) := box7225_9_gram0_run0Rows.map Grid.ofRows
private theorem box7225_9_gram0_run0_eq : (box7225_9_start.bind (run row7225Orientation.signs 8 0x82657263516365825062326140313210)) = box7225_9_gram0_run0 := by decide +kernel

private theorem box7225_9_gram0_run : box7225_9_start.bind (run row7225Orientation.signs 8 0x82657263516365825062326140313210) = box7225_9_gram0_run0 :=
  box7225_9_gram0_run0_eq

private def box7225_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram0_run0 0 0 3 5 (-115399824534878) false).map Grid.toRows)
private def box7225_9_gram0_left : Option (Grid 12) := box7225_9_gram0_leftRows.map Grid.ofRows
private theorem box7225_9_gram0_left_eq : splitChild? row7225Orientation.signs box7225_9_gram0_run0 0 0 3 5 (-115399824534878) false = box7225_9_gram0_left := by decide +kernel

private def box7225_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram0_run0 0 0 3 5 (-115399824534878) true).map Grid.toRows)
private def box7225_9_gram0_right : Option (Grid 12) := box7225_9_gram0_rightRows.map Grid.ofRows
private theorem box7225_9_gram0_right_eq : splitChild? row7225Orientation.signs box7225_9_gram0_run0 0 0 3 5 (-115399824534878) true = box7225_9_gram0_right := by decide +kernel

private def box7225_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram0_left.bind (run row7225Orientation.signs 11 0x31858165518386738753536165315183536151835163))).map Grid.toRows)
private def box7225_9_gram1_run0 : Option (Grid 12) := box7225_9_gram1_run0Rows.map Grid.ofRows
private theorem box7225_9_gram1_run0_eq : (box7225_9_gram0_left.bind (run row7225Orientation.signs 11 0x31858165518386738753536165315183536151835163)) = box7225_9_gram1_run0 := by decide +kernel

private theorem box7225_9_gram1_run : box7225_9_gram0_left.bind (run row7225Orientation.signs 11 0x31858165518386738753536165315183536151835163) = box7225_9_gram1_run0 :=
  box7225_9_gram1_run0_eq

def box7225_9_gram1 : Tree 12 := .close 11 0x31858165518386738753536165315183536151835163
private theorem box7225_9_gram1_checked : box7225_9_gram1.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram1_run (by decide +kernel)

private def box7225_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram0_right.bind (run row7225Orientation.signs 18 0x726121303261a32132102130321032612130321032612130321032612130321032612130))).map Grid.toRows)
private def box7225_9_gram2_run0 : Option (Grid 12) := box7225_9_gram2_run0Rows.map Grid.ofRows
private theorem box7225_9_gram2_run0_eq : (box7225_9_gram0_right.bind (run row7225Orientation.signs 18 0x726121303261a32132102130321032612130321032612130321032612130321032612130)) = box7225_9_gram2_run0 := by decide +kernel

private theorem box7225_9_gram2_run : box7225_9_gram0_right.bind (run row7225Orientation.signs 18 0x726121303261a32132102130321032612130321032612130321032612130321032612130) = box7225_9_gram2_run0 :=
  box7225_9_gram2_run0_eq

private def box7225_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram2_run0 0 0 3 10 (-110027219665188) false).map Grid.toRows)
private def box7225_9_gram2_left : Option (Grid 12) := box7225_9_gram2_leftRows.map Grid.ofRows
private theorem box7225_9_gram2_left_eq : splitChild? row7225Orientation.signs box7225_9_gram2_run0 0 0 3 10 (-110027219665188) false = box7225_9_gram2_left := by decide +kernel

private def box7225_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram2_run0 0 0 3 10 (-110027219665188) true).map Grid.toRows)
private def box7225_9_gram2_right : Option (Grid 12) := box7225_9_gram2_rightRows.map Grid.ofRows
private theorem box7225_9_gram2_right_eq : splitChild? row7225Orientation.signs box7225_9_gram2_run0 0 0 3 10 (-110027219665188) true = box7225_9_gram2_right := by decide +kernel

private def box7225_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram2_left.bind (run row7225Orientation.signs 8 0x2063608282a5a285a261a183a873a673))).map Grid.toRows)
private def box7225_9_gram3_run0 : Option (Grid 12) := box7225_9_gram3_run0Rows.map Grid.ofRows
private theorem box7225_9_gram3_run0_eq : (box7225_9_gram2_left.bind (run row7225Orientation.signs 8 0x2063608282a5a285a261a183a873a673)) = box7225_9_gram3_run0 := by decide +kernel

private theorem box7225_9_gram3_run : box7225_9_gram2_left.bind (run row7225Orientation.signs 8 0x2063608282a5a285a261a183a873a673) = box7225_9_gram3_run0 :=
  box7225_9_gram3_run0_eq

def box7225_9_gram3 : Tree 12 := .close 8 0x2063608282a5a285a261a183a873a673
private theorem box7225_9_gram3_checked : box7225_9_gram3.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram3_run (by decide +kernel)

private theorem box7225_9_gram4_run : box7225_9_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_9_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_9_gram2_right

private def box7225_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram2_right 0 0 0 5 (100068088020681) false).map Grid.toRows)
private def box7225_9_gram4_left : Option (Grid 12) := box7225_9_gram4_leftRows.map Grid.ofRows
private theorem box7225_9_gram4_left_eq : splitChild? row7225Orientation.signs box7225_9_gram2_right 0 0 0 5 (100068088020681) false = box7225_9_gram4_left := by decide +kernel

private def box7225_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram2_right 0 0 0 5 (100068088020681) true).map Grid.toRows)
private def box7225_9_gram4_right : Option (Grid 12) := box7225_9_gram4_rightRows.map Grid.ofRows
private theorem box7225_9_gram4_right_eq : splitChild? row7225Orientation.signs box7225_9_gram2_right 0 0 0 5 (100068088020681) true = box7225_9_gram4_right := by decide +kernel

private theorem box7225_9_gram5_run : box7225_9_gram4_left.bind (run row7225Orientation.signs 0 0x0) = box7225_9_gram4_left :=
  run_from_zero row7225Orientation.signs 0 box7225_9_gram4_left

private def box7225_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram4_left 0 0 3 5 (-69358615698396) false).map Grid.toRows)
private def box7225_9_gram5_left : Option (Grid 12) := box7225_9_gram5_leftRows.map Grid.ofRows
private theorem box7225_9_gram5_left_eq : splitChild? row7225Orientation.signs box7225_9_gram4_left 0 0 3 5 (-69358615698396) false = box7225_9_gram5_left := by decide +kernel

private def box7225_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram4_left 0 0 3 5 (-69358615698396) true).map Grid.toRows)
private def box7225_9_gram5_right : Option (Grid 12) := box7225_9_gram5_rightRows.map Grid.ofRows
private theorem box7225_9_gram5_right_eq : splitChild? row7225Orientation.signs box7225_9_gram4_left 0 0 3 5 (-69358615698396) true = box7225_9_gram5_right := by decide +kernel

private def box7225_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram5_left.bind (run row7225Orientation.signs 7 0x7580508665215170758351835163))).map Grid.toRows)
private def box7225_9_gram6_run0 : Option (Grid 12) := box7225_9_gram6_run0Rows.map Grid.ofRows
private theorem box7225_9_gram6_run0_eq : (box7225_9_gram5_left.bind (run row7225Orientation.signs 7 0x7580508665215170758351835163)) = box7225_9_gram6_run0 := by decide +kernel

private theorem box7225_9_gram6_run : box7225_9_gram5_left.bind (run row7225Orientation.signs 7 0x7580508665215170758351835163) = box7225_9_gram6_run0 :=
  box7225_9_gram6_run0_eq

private def box7225_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram6_run0 0 0 3 10 (-66672313263551) false).map Grid.toRows)
private def box7225_9_gram6_left : Option (Grid 12) := box7225_9_gram6_leftRows.map Grid.ofRows
private theorem box7225_9_gram6_left_eq : splitChild? row7225Orientation.signs box7225_9_gram6_run0 0 0 3 10 (-66672313263551) false = box7225_9_gram6_left := by decide +kernel

private def box7225_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram6_run0 0 0 3 10 (-66672313263551) true).map Grid.toRows)
private def box7225_9_gram6_right : Option (Grid 12) := box7225_9_gram6_rightRows.map Grid.ofRows
private theorem box7225_9_gram6_right_eq : splitChild? row7225Orientation.signs box7225_9_gram6_run0 0 0 3 10 (-66672313263551) true = box7225_9_gram6_right := by decide +kernel

private def box7225_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram6_left.bind (run row7225Orientation.signs 7 0xa38787a5a38587a375a3a873a853))).map Grid.toRows)
private def box7225_9_gram7_run0 : Option (Grid 12) := box7225_9_gram7_run0Rows.map Grid.ofRows
private theorem box7225_9_gram7_run0_eq : (box7225_9_gram6_left.bind (run row7225Orientation.signs 7 0xa38787a5a38587a375a3a873a853)) = box7225_9_gram7_run0 := by decide +kernel

private theorem box7225_9_gram7_run : box7225_9_gram6_left.bind (run row7225Orientation.signs 7 0xa38787a5a38587a375a3a873a853) = box7225_9_gram7_run0 :=
  box7225_9_gram7_run0_eq

def box7225_9_gram7 : Tree 12 := .close 7 0xa38787a5a38587a375a3a873a853
private theorem box7225_9_gram7_checked : box7225_9_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram7_run (by decide +kernel)

private theorem box7225_9_gram8_run : box7225_9_gram6_right.bind (run row7225Orientation.signs 0 0x0) = box7225_9_gram6_right :=
  run_from_zero row7225Orientation.signs 0 box7225_9_gram6_right

private def box7225_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram6_right 0 0 0 5 (69094512573924) false).map Grid.toRows)
private def box7225_9_gram8_left : Option (Grid 12) := box7225_9_gram8_leftRows.map Grid.ofRows
private theorem box7225_9_gram8_left_eq : splitChild? row7225Orientation.signs box7225_9_gram6_right 0 0 0 5 (69094512573924) false = box7225_9_gram8_left := by decide +kernel

private def box7225_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram6_right 0 0 0 5 (69094512573924) true).map Grid.toRows)
private def box7225_9_gram8_right : Option (Grid 12) := box7225_9_gram8_rightRows.map Grid.ofRows
private theorem box7225_9_gram8_right_eq : splitChild? row7225Orientation.signs box7225_9_gram6_right 0 0 0 5 (69094512573924) true = box7225_9_gram8_right := by decide +kernel

private def box7225_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram8_left.bind (run row7225Orientation.signs 2 0x51305310))).map Grid.toRows)
private def box7225_9_gram9_run0 : Option (Grid 12) := box7225_9_gram9_run0Rows.map Grid.ofRows
private theorem box7225_9_gram9_run0_eq : (box7225_9_gram8_left.bind (run row7225Orientation.signs 2 0x51305310)) = box7225_9_gram9_run0 := by decide +kernel

private theorem box7225_9_gram9_run : box7225_9_gram8_left.bind (run row7225Orientation.signs 2 0x51305310) = box7225_9_gram9_run0 :=
  box7225_9_gram9_run0_eq

def box7225_9_gram9 : Tree 12 := .close 2 0x51305310
private theorem box7225_9_gram9_checked : box7225_9_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram9_run (by decide +kernel)

private theorem box7225_9_gram10_run : box7225_9_gram8_right.bind (run row7225Orientation.signs 0 0x0) = box7225_9_gram8_right :=
  run_from_zero row7225Orientation.signs 0 box7225_9_gram8_right

private def box7225_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram8_right 0 0 3 5 (-92379220116637) false).map Grid.toRows)
private def box7225_9_gram10_left : Option (Grid 12) := box7225_9_gram10_leftRows.map Grid.ofRows
private theorem box7225_9_gram10_left_eq : splitChild? row7225Orientation.signs box7225_9_gram8_right 0 0 3 5 (-92379220116637) false = box7225_9_gram10_left := by decide +kernel

private def box7225_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram8_right 0 0 3 5 (-92379220116637) true).map Grid.toRows)
private def box7225_9_gram10_right : Option (Grid 12) := box7225_9_gram10_rightRows.map Grid.ofRows
private theorem box7225_9_gram10_right_eq : splitChild? row7225Orientation.signs box7225_9_gram8_right 0 0 3 5 (-92379220116637) true = box7225_9_gram10_right := by decide +kernel

private def box7225_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram10_left.bind (run row7225Orientation.signs 13 0x5280508682658065658086506085806565315183867351638753))).map Grid.toRows)
private def box7225_9_gram11_run0 : Option (Grid 12) := box7225_9_gram11_run0Rows.map Grid.ofRows
private theorem box7225_9_gram11_run0_eq : (box7225_9_gram10_left.bind (run row7225Orientation.signs 13 0x5280508682658065658086506085806565315183867351638753)) = box7225_9_gram11_run0 := by decide +kernel

private theorem box7225_9_gram11_run : box7225_9_gram10_left.bind (run row7225Orientation.signs 13 0x5280508682658065658086506085806565315183867351638753) = box7225_9_gram11_run0 :=
  box7225_9_gram11_run0_eq

def box7225_9_gram11 : Tree 12 := .close 13 0x5280508682658065658086506085806565315183867351638753
private theorem box7225_9_gram11_checked : box7225_9_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram11_run (by decide +kernel)

private def box7225_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram10_right.bind (run row7225Orientation.signs 4 0x3185518381535130))).map Grid.toRows)
private def box7225_9_gram12_run0 : Option (Grid 12) := box7225_9_gram12_run0Rows.map Grid.ofRows
private theorem box7225_9_gram12_run0_eq : (box7225_9_gram10_right.bind (run row7225Orientation.signs 4 0x3185518381535130)) = box7225_9_gram12_run0 := by decide +kernel

private theorem box7225_9_gram12_run : box7225_9_gram10_right.bind (run row7225Orientation.signs 4 0x3185518381535130) = box7225_9_gram12_run0 :=
  box7225_9_gram12_run0_eq

def box7225_9_gram12 : Tree 12 := .close 4 0x3185518381535130
private theorem box7225_9_gram12_checked : box7225_9_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box7225_9_gram12_run (by decide +kernel)

def box7225_9_gram10 : Tree 12 := .split 0 0x0 3 5 (-92379220116637) box7225_9_gram11 box7225_9_gram12
private theorem box7225_9_gram10_checked : box7225_9_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram10_run box7225_9_gram10_left_eq box7225_9_gram10_right_eq box7225_9_gram11_checked box7225_9_gram12_checked

def box7225_9_gram8 : Tree 12 := .split 0 0x0 0 5 (69094512573924) box7225_9_gram9 box7225_9_gram10
private theorem box7225_9_gram8_checked : box7225_9_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram8_run box7225_9_gram8_left_eq box7225_9_gram8_right_eq box7225_9_gram9_checked box7225_9_gram10_checked

def box7225_9_gram6 : Tree 12 := .split 7 0x7580508665215170758351835163 3 10 (-66672313263551) box7225_9_gram7 box7225_9_gram8
private theorem box7225_9_gram6_checked : box7225_9_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box7225_9_gram6_run box7225_9_gram6_left_eq box7225_9_gram6_right_eq box7225_9_gram7_checked box7225_9_gram8_checked

private theorem box7225_9_gram13_run : box7225_9_gram5_right.bind (run row7225Orientation.signs 0 0x0) = box7225_9_gram5_right :=
  run_from_zero row7225Orientation.signs 0 box7225_9_gram5_right

private def box7225_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram5_right 0 0 3 10 (-66672313263551) false).map Grid.toRows)
private def box7225_9_gram13_left : Option (Grid 12) := box7225_9_gram13_leftRows.map Grid.ofRows
private theorem box7225_9_gram13_left_eq : splitChild? row7225Orientation.signs box7225_9_gram5_right 0 0 3 10 (-66672313263551) false = box7225_9_gram13_left := by decide +kernel

private def box7225_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram5_right 0 0 3 10 (-66672313263551) true).map Grid.toRows)
private def box7225_9_gram13_right : Option (Grid 12) := box7225_9_gram13_rightRows.map Grid.ofRows
private theorem box7225_9_gram13_right_eq : splitChild? row7225Orientation.signs box7225_9_gram5_right 0 0 3 10 (-66672313263551) true = box7225_9_gram13_right := by decide +kernel

private def box7225_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram13_left.bind (run row7225Orientation.signs 13 0x632032106082213082a532a5a261a631a153517075a3a873a673))).map Grid.toRows)
private def box7225_9_gram14_run0 : Option (Grid 12) := box7225_9_gram14_run0Rows.map Grid.ofRows
private theorem box7225_9_gram14_run0_eq : (box7225_9_gram13_left.bind (run row7225Orientation.signs 13 0x632032106082213082a532a5a261a631a153517075a3a873a673)) = box7225_9_gram14_run0 := by decide +kernel

private theorem box7225_9_gram14_run : box7225_9_gram13_left.bind (run row7225Orientation.signs 13 0x632032106082213082a532a5a261a631a153517075a3a873a673) = box7225_9_gram14_run0 :=
  box7225_9_gram14_run0_eq

def box7225_9_gram14 : Tree 12 := .close 13 0x632032106082213082a532a5a261a631a153517075a3a873a673
private theorem box7225_9_gram14_checked : box7225_9_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram14_run (by decide +kernel)

private theorem box7225_9_gram15_run : box7225_9_gram13_right.bind (run row7225Orientation.signs 0 0x0) = box7225_9_gram13_right :=
  run_from_zero row7225Orientation.signs 0 box7225_9_gram13_right

private def box7225_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram13_right 0 0 0 5 (61692747441297) false).map Grid.toRows)
private def box7225_9_gram15_left : Option (Grid 12) := box7225_9_gram15_leftRows.map Grid.ofRows
private theorem box7225_9_gram15_left_eq : splitChild? row7225Orientation.signs box7225_9_gram13_right 0 0 0 5 (61692747441297) false = box7225_9_gram15_left := by decide +kernel

private def box7225_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram13_right 0 0 0 5 (61692747441297) true).map Grid.toRows)
private def box7225_9_gram15_right : Option (Grid 12) := box7225_9_gram15_rightRows.map Grid.ofRows
private theorem box7225_9_gram15_right_eq : splitChild? row7225Orientation.signs box7225_9_gram13_right 0 0 0 5 (61692747441297) true = box7225_9_gram15_right := by decide +kernel

private def box7225_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram15_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120))).map Grid.toRows)
private def box7225_9_gram16_run0 : Option (Grid 12) := box7225_9_gram16_run0Rows.map Grid.ofRows
private theorem box7225_9_gram16_run0_eq : (box7225_9_gram15_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120)) = box7225_9_gram16_run0 := by decide +kernel

private theorem box7225_9_gram16_run : box7225_9_gram15_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120) = box7225_9_gram16_run0 :=
  box7225_9_gram16_run0_eq

def box7225_9_gram16 : Tree 12 := .close 5 0x708575a1753151305120
private theorem box7225_9_gram16_checked : box7225_9_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram16_run (by decide +kernel)

private theorem box7225_9_gram17_run : box7225_9_gram15_right.bind (run row7225Orientation.signs 0 0x0) = box7225_9_gram15_right :=
  run_from_zero row7225Orientation.signs 0 box7225_9_gram15_right

private def box7225_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram15_right 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box7225_9_gram17_left : Option (Grid 12) := box7225_9_gram17_leftRows.map Grid.ofRows
private theorem box7225_9_gram17_left_eq : splitChild? row7225Orientation.signs box7225_9_gram15_right 0 0 3 5 (-46338011280155) false = box7225_9_gram17_left := by decide +kernel

private def box7225_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram15_right 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box7225_9_gram17_right : Option (Grid 12) := box7225_9_gram17_rightRows.map Grid.ofRows
private theorem box7225_9_gram17_right_eq : splitChild? row7225Orientation.signs box7225_9_gram15_right 0 0 3 5 (-46338011280155) true = box7225_9_gram17_right := by decide +kernel

private def box7225_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram17_left.bind (run row7225Orientation.signs 4 0x3150513051835163))).map Grid.toRows)
private def box7225_9_gram18_run0 : Option (Grid 12) := box7225_9_gram18_run0Rows.map Grid.ofRows
private theorem box7225_9_gram18_run0_eq : (box7225_9_gram17_left.bind (run row7225Orientation.signs 4 0x3150513051835163)) = box7225_9_gram18_run0 := by decide +kernel

private theorem box7225_9_gram18_run : box7225_9_gram17_left.bind (run row7225Orientation.signs 4 0x3150513051835163) = box7225_9_gram18_run0 :=
  box7225_9_gram18_run0_eq

def box7225_9_gram18 : Tree 12 := .close 4 0x3150513051835163
private theorem box7225_9_gram18_checked : box7225_9_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram18_run (by decide +kernel)

private def box7225_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram17_right.bind (run row7225Orientation.signs 10 0x3241325021305320431032a5a251425140515130))).map Grid.toRows)
private def box7225_9_gram19_run0 : Option (Grid 12) := box7225_9_gram19_run0Rows.map Grid.ofRows
private theorem box7225_9_gram19_run0_eq : (box7225_9_gram17_right.bind (run row7225Orientation.signs 10 0x3241325021305320431032a5a251425140515130)) = box7225_9_gram19_run0 := by decide +kernel

private theorem box7225_9_gram19_run : box7225_9_gram17_right.bind (run row7225Orientation.signs 10 0x3241325021305320431032a5a251425140515130) = box7225_9_gram19_run0 :=
  box7225_9_gram19_run0_eq

def box7225_9_gram19 : Tree 12 := .close 10 0x3241325021305320431032a5a251425140515130
private theorem box7225_9_gram19_checked : box7225_9_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box7225_9_gram19_run (by decide +kernel)

def box7225_9_gram17 : Tree 12 := .split 0 0x0 3 5 (-46338011280155) box7225_9_gram18 box7225_9_gram19
private theorem box7225_9_gram17_checked : box7225_9_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram17_run box7225_9_gram17_left_eq box7225_9_gram17_right_eq box7225_9_gram18_checked box7225_9_gram19_checked

def box7225_9_gram15 : Tree 12 := .split 0 0x0 0 5 (61692747441297) box7225_9_gram16 box7225_9_gram17
private theorem box7225_9_gram15_checked : box7225_9_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram15_run box7225_9_gram15_left_eq box7225_9_gram15_right_eq box7225_9_gram16_checked box7225_9_gram17_checked

def box7225_9_gram13 : Tree 12 := .split 0 0x0 3 10 (-66672313263551) box7225_9_gram14 box7225_9_gram15
private theorem box7225_9_gram13_checked : box7225_9_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram13_run box7225_9_gram13_left_eq box7225_9_gram13_right_eq box7225_9_gram14_checked box7225_9_gram15_checked

def box7225_9_gram5 : Tree 12 := .split 0 0x0 3 5 (-69358615698396) box7225_9_gram6 box7225_9_gram13
private theorem box7225_9_gram5_checked : box7225_9_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_9_gram5_run box7225_9_gram5_left_eq box7225_9_gram5_right_eq box7225_9_gram6_checked box7225_9_gram13_checked

private def box7225_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram4_right.bind (run row7225Orientation.signs 1 0x5120))).map Grid.toRows)
private def box7225_9_gram20_run0 : Option (Grid 12) := box7225_9_gram20_run0Rows.map Grid.ofRows
private theorem box7225_9_gram20_run0_eq : (box7225_9_gram4_right.bind (run row7225Orientation.signs 1 0x5120)) = box7225_9_gram20_run0 := by decide +kernel

private theorem box7225_9_gram20_run : box7225_9_gram4_right.bind (run row7225Orientation.signs 1 0x5120) = box7225_9_gram20_run0 :=
  box7225_9_gram20_run0_eq

private def box7225_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram20_run0 0 0 3 5 (-69358615698396) false).map Grid.toRows)
private def box7225_9_gram20_left : Option (Grid 12) := box7225_9_gram20_leftRows.map Grid.ofRows
private theorem box7225_9_gram20_left_eq : splitChild? row7225Orientation.signs box7225_9_gram20_run0 0 0 3 5 (-69358615698396) false = box7225_9_gram20_left := by decide +kernel

private def box7225_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram20_run0 0 0 3 5 (-69358615698396) true).map Grid.toRows)
private def box7225_9_gram20_right : Option (Grid 12) := box7225_9_gram20_rightRows.map Grid.ofRows
private theorem box7225_9_gram20_right_eq : splitChild? row7225Orientation.signs box7225_9_gram20_run0 0 0 3 5 (-69358615698396) true = box7225_9_gram20_right := by decide +kernel

private def box7225_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram20_left.bind (run row7225Orientation.signs 2 0x75835163))).map Grid.toRows)
private def box7225_9_gram21_run0 : Option (Grid 12) := box7225_9_gram21_run0Rows.map Grid.ofRows
private theorem box7225_9_gram21_run0_eq : (box7225_9_gram20_left.bind (run row7225Orientation.signs 2 0x75835163)) = box7225_9_gram21_run0 := by decide +kernel

private theorem box7225_9_gram21_run : box7225_9_gram20_left.bind (run row7225Orientation.signs 2 0x75835163) = box7225_9_gram21_run0 :=
  box7225_9_gram21_run0_eq

private def box7225_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram21_run0 0 0 3 10 (-66672313263551) false).map Grid.toRows)
private def box7225_9_gram21_left : Option (Grid 12) := box7225_9_gram21_leftRows.map Grid.ofRows
private theorem box7225_9_gram21_left_eq : splitChild? row7225Orientation.signs box7225_9_gram21_run0 0 0 3 10 (-66672313263551) false = box7225_9_gram21_left := by decide +kernel

private def box7225_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram21_run0 0 0 3 10 (-66672313263551) true).map Grid.toRows)
private def box7225_9_gram21_right : Option (Grid 12) := box7225_9_gram21_rightRows.map Grid.ofRows
private theorem box7225_9_gram21_right_eq : splitChild? row7225Orientation.signs box7225_9_gram21_run0 0 0 3 10 (-66672313263551) true = box7225_9_gram21_right := by decide +kernel

private def box7225_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram21_left.bind (run row7225Orientation.signs 5 0x53a7a38575a3a873a853))).map Grid.toRows)
private def box7225_9_gram22_run0 : Option (Grid 12) := box7225_9_gram22_run0Rows.map Grid.ofRows
private theorem box7225_9_gram22_run0_eq : (box7225_9_gram21_left.bind (run row7225Orientation.signs 5 0x53a7a38575a3a873a853)) = box7225_9_gram22_run0 := by decide +kernel

private theorem box7225_9_gram22_run : box7225_9_gram21_left.bind (run row7225Orientation.signs 5 0x53a7a38575a3a873a853) = box7225_9_gram22_run0 :=
  box7225_9_gram22_run0_eq

def box7225_9_gram22 : Tree 12 := .close 5 0x53a7a38575a3a873a853
private theorem box7225_9_gram22_checked : box7225_9_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram22_run (by decide +kernel)

private def box7225_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram21_right.bind (run row7225Orientation.signs 1 0xa053))).map Grid.toRows)
private def box7225_9_gram23_run0 : Option (Grid 12) := box7225_9_gram23_run0Rows.map Grid.ofRows
private theorem box7225_9_gram23_run0_eq : (box7225_9_gram21_right.bind (run row7225Orientation.signs 1 0xa053)) = box7225_9_gram23_run0 := by decide +kernel

private theorem box7225_9_gram23_run : box7225_9_gram21_right.bind (run row7225Orientation.signs 1 0xa053) = box7225_9_gram23_run0 :=
  box7225_9_gram23_run0_eq

private def box7225_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram23_run0 0 0 0 5 (138443428600064) false).map Grid.toRows)
private def box7225_9_gram23_left : Option (Grid 12) := box7225_9_gram23_leftRows.map Grid.ofRows
private theorem box7225_9_gram23_left_eq : splitChild? row7225Orientation.signs box7225_9_gram23_run0 0 0 0 5 (138443428600064) false = box7225_9_gram23_left := by decide +kernel

private def box7225_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram23_run0 0 0 0 5 (138443428600064) true).map Grid.toRows)
private def box7225_9_gram23_right : Option (Grid 12) := box7225_9_gram23_rightRows.map Grid.ofRows
private theorem box7225_9_gram23_right_eq : splitChild? row7225Orientation.signs box7225_9_gram23_run0 0 0 0 5 (138443428600064) true = box7225_9_gram23_right := by decide +kernel

private theorem box7225_9_gram24_run : box7225_9_gram23_left.bind (run row7225Orientation.signs 0 0x0) = box7225_9_gram23_left :=
  run_from_zero row7225Orientation.signs 0 box7225_9_gram23_left

private def box7225_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram23_left 0 0 3 5 (-92379220116637) false).map Grid.toRows)
private def box7225_9_gram24_left : Option (Grid 12) := box7225_9_gram24_leftRows.map Grid.ofRows
private theorem box7225_9_gram24_left_eq : splitChild? row7225Orientation.signs box7225_9_gram23_left 0 0 3 5 (-92379220116637) false = box7225_9_gram24_left := by decide +kernel

private def box7225_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram23_left 0 0 3 5 (-92379220116637) true).map Grid.toRows)
private def box7225_9_gram24_right : Option (Grid 12) := box7225_9_gram24_rightRows.map Grid.ofRows
private theorem box7225_9_gram24_right_eq : splitChild? row7225Orientation.signs box7225_9_gram23_left 0 0 3 5 (-92379220116637) true = box7225_9_gram24_right := by decide +kernel

private def box7225_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram24_left.bind (run row7225Orientation.signs 32 0xb561b541b165b15454a3b571b4514351b54165212170b465b19454a3b571b45164514351b450b086b165916554a3403165215410431096b895b872514031b87021704310b571b0716431803140314310b086b16581536153b5717251405150316521b8a7b187b58675837183518386735163a8538753815361536053))).map Grid.toRows)
private def box7225_9_gram25_run0 : Option (Grid 12) := box7225_9_gram25_run0Rows.map Grid.ofRows
private theorem box7225_9_gram25_run0_eq : (box7225_9_gram24_left.bind (run row7225Orientation.signs 32 0xb561b541b165b15454a3b571b4514351b54165212170b465b19454a3b571b45164514351b450b086b165916554a3403165215410431096b895b872514031b87021704310b571b0716431803140314310b086b16581536153b5717251405150316521b8a7b187b58675837183518386735163a8538753815361536053)) = box7225_9_gram25_run0 := by decide +kernel

private def box7225_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram25_run0.bind (run row7225Orientation.signs 30 0xb561b541b165b15454a3b571b4514351b54165212170b465b19454a3b571b45164514351b450b086b165916554a3403165215410431096b895b87251))).map Grid.toRows)
private def box7225_9_gram25_run32 : Option (Grid 12) := box7225_9_gram25_run32Rows.map Grid.ofRows
private theorem box7225_9_gram25_run32_eq : (box7225_9_gram25_run0.bind (run row7225Orientation.signs 30 0xb561b541b165b15454a3b571b4514351b54165212170b465b19454a3b571b45164514351b450b086b165916554a3403165215410431096b895b87251)) = box7225_9_gram25_run32 := by decide +kernel

private theorem box7225_9_gram25_run : box7225_9_gram24_left.bind (run row7225Orientation.signs 62 0xb561b541b165b15454a3b571b4514351b54165212170b465b19454a3b571b45164514351b450b086b165916554a3403165215410431096b895b872514031b87021704310b571b0716431803140314310b086b16581536153b5717251405150316521b8a7b187b58675837183518386735163a8538753815361536053) = box7225_9_gram25_run32 :=
  run_from_eq row7225Orientation.signs 32 30 0xb561b541b165b15454a3b571b4514351b54165212170b465b19454a3b571b45164514351b450b086b165916554a3403165215410431096b895b872514031b87021704310b571b0716431803140314310b086b16581536153b5717251405150316521b8a7b187b58675837183518386735163a8538753815361536053 box7225_9_gram25_run0_eq (box7225_9_gram25_run32_eq)

def box7225_9_gram25 : Tree 12 := .close 62 0xb561b541b165b15454a3b571b4514351b54165212170b465b19454a3b571b45164514351b450b086b165916554a3403165215410431096b895b872514031b87021704310b571b0716431803140314310b086b16581536153b5717251405150316521b8a7b187b58675837183518386735163a8538753815361536053
private theorem box7225_9_gram25_checked : box7225_9_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram25_run (by decide +kernel)

private def box7225_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram24_right.bind (run row7225Orientation.signs 4 0x4051a1835183a853))).map Grid.toRows)
private def box7225_9_gram26_run0 : Option (Grid 12) := box7225_9_gram26_run0Rows.map Grid.ofRows
private theorem box7225_9_gram26_run0_eq : (box7225_9_gram24_right.bind (run row7225Orientation.signs 4 0x4051a1835183a853)) = box7225_9_gram26_run0 := by decide +kernel

private theorem box7225_9_gram26_run : box7225_9_gram24_right.bind (run row7225Orientation.signs 4 0x4051a1835183a853) = box7225_9_gram26_run0 :=
  box7225_9_gram26_run0_eq

private def box7225_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram26_run0 0 0 3 10 (-44994860062733) false).map Grid.toRows)
private def box7225_9_gram26_left : Option (Grid 12) := box7225_9_gram26_leftRows.map Grid.ofRows
private theorem box7225_9_gram26_left_eq : splitChild? row7225Orientation.signs box7225_9_gram26_run0 0 0 3 10 (-44994860062733) false = box7225_9_gram26_left := by decide +kernel

private def box7225_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram26_run0 0 0 3 10 (-44994860062733) true).map Grid.toRows)
private def box7225_9_gram26_right : Option (Grid 12) := box7225_9_gram26_rightRows.map Grid.ofRows
private theorem box7225_9_gram26_right_eq : splitChild? row7225Orientation.signs box7225_9_gram26_run0 0 0 3 10 (-44994860062733) true = box7225_9_gram26_right := by decide +kernel

private def box7225_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram26_left.bind (run row7225Orientation.signs 32 0xb271b261725121706130b165b19491725172605292717261725197807680b48051702170b8a7b18784a6b586b2869286b08690a465a340a3a983a683718370836083a873867390738073a06370636153b06260527251643140314310b8a7b28687a375a365a364a3a873a673a853a653a63140316521213043103210))).map Grid.toRows)
private def box7225_9_gram27_run0 : Option (Grid 12) := box7225_9_gram27_run0Rows.map Grid.ofRows
private theorem box7225_9_gram27_run0_eq : (box7225_9_gram26_left.bind (run row7225Orientation.signs 32 0xb271b261725121706130b165b19491725172605292717261725197807680b48051702170b8a7b18784a6b586b2869286b08690a465a340a3a983a683718370836083a873867390738073a06370636153b06260527251643140314310b8a7b28687a375a365a364a3a873a673a853a653a63140316521213043103210)) = box7225_9_gram27_run0 := by decide +kernel

private def box7225_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram27_run0.bind (run row7225Orientation.signs 30 0xb271b261725121706130b165b19491725172605292717261725197807680b48051702170b8a7b18784a6b586b2869286b08690a465a340a3a983a683))).map Grid.toRows)
private def box7225_9_gram27_run32 : Option (Grid 12) := box7225_9_gram27_run32Rows.map Grid.ofRows
private theorem box7225_9_gram27_run32_eq : (box7225_9_gram27_run0.bind (run row7225Orientation.signs 30 0xb271b261725121706130b165b19491725172605292717261725197807680b48051702170b8a7b18784a6b586b2869286b08690a465a340a3a983a683)) = box7225_9_gram27_run32 := by decide +kernel

private theorem box7225_9_gram27_run : box7225_9_gram26_left.bind (run row7225Orientation.signs 62 0xb271b261725121706130b165b19491725172605292717261725197807680b48051702170b8a7b18784a6b586b2869286b08690a465a340a3a983a683718370836083a873867390738073a06370636153b06260527251643140314310b8a7b28687a375a365a364a3a873a673a853a653a63140316521213043103210) = box7225_9_gram27_run32 :=
  run_from_eq row7225Orientation.signs 32 30 0xb271b261725121706130b165b19491725172605292717261725197807680b48051702170b8a7b18784a6b586b2869286b08690a465a340a3a983a683718370836083a873867390738073a06370636153b06260527251643140314310b8a7b28687a375a365a364a3a873a673a853a653a63140316521213043103210 box7225_9_gram27_run0_eq (box7225_9_gram27_run32_eq)

def box7225_9_gram27 : Tree 12 := .close 62 0xb271b261725121706130b165b19491725172605292717261725197807680b48051702170b8a7b18784a6b586b2869286b08690a465a340a3a983a683718370836083a873867390738073a06370636153b06260527251643140314310b8a7b28687a375a365a364a3a873a673a853a653a63140316521213043103210
private theorem box7225_9_gram27_checked : box7225_9_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram27_run (by decide +kernel)

private def box7225_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram26_right.bind (run row7225Orientation.signs 7 0x40314310a63140314310a853a153))).map Grid.toRows)
private def box7225_9_gram28_run0 : Option (Grid 12) := box7225_9_gram28_run0Rows.map Grid.ofRows
private theorem box7225_9_gram28_run0_eq : (box7225_9_gram26_right.bind (run row7225Orientation.signs 7 0x40314310a63140314310a853a153)) = box7225_9_gram28_run0 := by decide +kernel

private theorem box7225_9_gram28_run : box7225_9_gram26_right.bind (run row7225Orientation.signs 7 0x40314310a63140314310a853a153) = box7225_9_gram28_run0 :=
  box7225_9_gram28_run0_eq

private def box7225_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram28_run0 0 0 0 5 (119255758310372) false).map Grid.toRows)
private def box7225_9_gram28_left : Option (Grid 12) := box7225_9_gram28_leftRows.map Grid.ofRows
private theorem box7225_9_gram28_left_eq : splitChild? row7225Orientation.signs box7225_9_gram28_run0 0 0 0 5 (119255758310372) false = box7225_9_gram28_left := by decide +kernel

private def box7225_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram28_run0 0 0 0 5 (119255758310372) true).map Grid.toRows)
private def box7225_9_gram28_right : Option (Grid 12) := box7225_9_gram28_rightRows.map Grid.ofRows
private theorem box7225_9_gram28_right_eq : splitChild? row7225Orientation.signs box7225_9_gram28_run0 0 0 0 5 (119255758310372) true = box7225_9_gram28_right := by decide +kernel

private theorem box7225_9_gram29_run : box7225_9_gram28_left.bind (run row7225Orientation.signs 0 0x0) = box7225_9_gram28_left :=
  run_from_zero row7225Orientation.signs 0 box7225_9_gram28_left

private def box7225_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram28_left 0 0 3 5 (-80868917907517) false).map Grid.toRows)
private def box7225_9_gram29_left : Option (Grid 12) := box7225_9_gram29_leftRows.map Grid.ofRows
private theorem box7225_9_gram29_left_eq : splitChild? row7225Orientation.signs box7225_9_gram28_left 0 0 3 5 (-80868917907517) false = box7225_9_gram29_left := by decide +kernel

private def box7225_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram28_left 0 0 3 5 (-80868917907517) true).map Grid.toRows)
private def box7225_9_gram29_right : Option (Grid 12) := box7225_9_gram29_rightRows.map Grid.ofRows
private theorem box7225_9_gram29_right_eq : splitChild? row7225Orientation.signs box7225_9_gram28_left 0 0 3 5 (-80868917907517) true = box7225_9_gram29_right := by decide +kernel

private def box7225_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram29_left.bind (run row7225Orientation.signs 32 0x65b4b56454a3b571b45164514351b5416521213054a3b4514351b450b1a454a3ba71b571b07132614351403143103210b086b16554a1b5714051643165212150b8a7b187b586a15487a37583a1837183518386735163a853875381536153))).map Grid.toRows)
private def box7225_9_gram30_run0 : Option (Grid 12) := box7225_9_gram30_run0Rows.map Grid.ofRows
private theorem box7225_9_gram30_run0_eq : (box7225_9_gram29_left.bind (run row7225Orientation.signs 32 0x65b4b56454a3b571b45164514351b5416521213054a3b4514351b450b1a454a3ba71b571b07132614351403143103210b086b16554a1b5714051643165212150b8a7b187b586a15487a37583a1837183518386735163a853875381536153)) = box7225_9_gram30_run0 := by decide +kernel

private def box7225_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram30_run0.bind (run row7225Orientation.signs 15 0x65b4b56454a3b571b45164514351b5416521213054a3b4514351b450b1a4))).map Grid.toRows)
private def box7225_9_gram30_run32 : Option (Grid 12) := box7225_9_gram30_run32Rows.map Grid.ofRows
private theorem box7225_9_gram30_run32_eq : (box7225_9_gram30_run0.bind (run row7225Orientation.signs 15 0x65b4b56454a3b571b45164514351b5416521213054a3b4514351b450b1a4)) = box7225_9_gram30_run32 := by decide +kernel

private theorem box7225_9_gram30_run : box7225_9_gram29_left.bind (run row7225Orientation.signs 47 0x65b4b56454a3b571b45164514351b5416521213054a3b4514351b450b1a454a3ba71b571b07132614351403143103210b086b16554a1b5714051643165212150b8a7b187b586a15487a37583a1837183518386735163a853875381536153) = box7225_9_gram30_run32 :=
  run_from_eq row7225Orientation.signs 32 15 0x65b4b56454a3b571b45164514351b5416521213054a3b4514351b450b1a454a3ba71b571b07132614351403143103210b086b16554a1b5714051643165212150b8a7b187b586a15487a37583a1837183518386735163a853875381536153 box7225_9_gram30_run0_eq (box7225_9_gram30_run32_eq)

def box7225_9_gram30 : Tree 12 := .close 47 0x65b4b56454a3b571b45164514351b5416521213054a3b4514351b450b1a454a3ba71b571b07132614351403143103210b086b16554a1b5714051643165212150b8a7b187b586a15487a37583a1837183518386735163a853875381536153
private theorem box7225_9_gram30_checked : box7225_9_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram30_run (by decide +kernel)

private def box7225_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram29_right.bind (run row7225Orientation.signs 4 0x4051518381536153))).map Grid.toRows)
private def box7225_9_gram31_run0 : Option (Grid 12) := box7225_9_gram31_run0Rows.map Grid.ofRows
private theorem box7225_9_gram31_run0_eq : (box7225_9_gram29_right.bind (run row7225Orientation.signs 4 0x4051518381536153)) = box7225_9_gram31_run0 := by decide +kernel

private theorem box7225_9_gram31_run : box7225_9_gram29_right.bind (run row7225Orientation.signs 4 0x4051518381536153) = box7225_9_gram31_run0 :=
  box7225_9_gram31_run0_eq

private def box7225_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram31_run0 0 0 3 10 (-34156133462324) false).map Grid.toRows)
private def box7225_9_gram31_left : Option (Grid 12) := box7225_9_gram31_leftRows.map Grid.ofRows
private theorem box7225_9_gram31_left_eq : splitChild? row7225Orientation.signs box7225_9_gram31_run0 0 0 3 10 (-34156133462324) false = box7225_9_gram31_left := by decide +kernel

private def box7225_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram31_run0 0 0 3 10 (-34156133462324) true).map Grid.toRows)
private def box7225_9_gram31_right : Option (Grid 12) := box7225_9_gram31_rightRows.map Grid.ofRows
private theorem box7225_9_gram31_right_eq : splitChild? row7225Orientation.signs box7225_9_gram31_run0 0 0 3 10 (-34156133462324) true = box7225_9_gram31_right := by decide +kernel

private def box7225_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram31_left.bind (run row7225Orientation.signs 12 0x8750873080637063605287a386a375a365a3a673a6536521))).map Grid.toRows)
private def box7225_9_gram32_run0 : Option (Grid 12) := box7225_9_gram32_run0Rows.map Grid.ofRows
private theorem box7225_9_gram32_run0_eq : (box7225_9_gram31_left.bind (run row7225Orientation.signs 12 0x8750873080637063605287a386a375a365a3a673a6536521)) = box7225_9_gram32_run0 := by decide +kernel

private theorem box7225_9_gram32_run : box7225_9_gram31_left.bind (run row7225Orientation.signs 12 0x8750873080637063605287a386a375a365a3a673a6536521) = box7225_9_gram32_run0 :=
  box7225_9_gram32_run0_eq

def box7225_9_gram32 : Tree 12 := .close 12 0x8750873080637063605287a386a375a365a3a673a6536521
private theorem box7225_9_gram32_checked : box7225_9_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram32_run (by decide +kernel)

private def box7225_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram31_right.bind (run row7225Orientation.signs 29 0xb5a742512170a063a653725165212170431071836083ba63a0537251b3a7b187b586b38687a386a375a3a183ba73a063a853a653403165214310))).map Grid.toRows)
private def box7225_9_gram33_run0 : Option (Grid 12) := box7225_9_gram33_run0Rows.map Grid.ofRows
private theorem box7225_9_gram33_run0_eq : (box7225_9_gram31_right.bind (run row7225Orientation.signs 29 0xb5a742512170a063a653725165212170431071836083ba63a0537251b3a7b187b586b38687a386a375a3a183ba73a063a853a653403165214310)) = box7225_9_gram33_run0 := by decide +kernel

private theorem box7225_9_gram33_run : box7225_9_gram31_right.bind (run row7225Orientation.signs 29 0xb5a742512170a063a653725165212170431071836083ba63a0537251b3a7b187b586b38687a386a375a3a183ba73a063a853a653403165214310) = box7225_9_gram33_run0 :=
  box7225_9_gram33_run0_eq

private def box7225_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram33_run0 0 0 0 5 (109661923165526) false).map Grid.toRows)
private def box7225_9_gram33_left : Option (Grid 12) := box7225_9_gram33_leftRows.map Grid.ofRows
private theorem box7225_9_gram33_left_eq : splitChild? row7225Orientation.signs box7225_9_gram33_run0 0 0 0 5 (109661923165526) false = box7225_9_gram33_left := by decide +kernel

private def box7225_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram33_run0 0 0 0 5 (109661923165526) true).map Grid.toRows)
private def box7225_9_gram33_right : Option (Grid 12) := box7225_9_gram33_rightRows.map Grid.ofRows
private theorem box7225_9_gram33_right_eq : splitChild? row7225Orientation.signs box7225_9_gram33_run0 0 0 0 5 (109661923165526) true = box7225_9_gram33_right := by decide +kernel

private def box7225_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram33_left.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_9_gram34_run0 : Option (Grid 12) := box7225_9_gram34_run0Rows.map Grid.ofRows
private theorem box7225_9_gram34_run0_eq : (box7225_9_gram33_left.bind (run row7225Orientation.signs 1 0x5130)) = box7225_9_gram34_run0 := by decide +kernel

private theorem box7225_9_gram34_run : box7225_9_gram33_left.bind (run row7225Orientation.signs 1 0x5130) = box7225_9_gram34_run0 :=
  box7225_9_gram34_run0_eq

def box7225_9_gram34 : Tree 12 := .close 1 0x5130
private theorem box7225_9_gram34_checked : box7225_9_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram34_run (by decide +kernel)

private def box7225_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram33_right.bind (run row7225Orientation.signs 26 0xb15454a3b563b453435165212170b365b165b1a4a15454a3ba637063a653605254a1726172516521432142a0a250215051303210))).map Grid.toRows)
private def box7225_9_gram35_run0 : Option (Grid 12) := box7225_9_gram35_run0Rows.map Grid.ofRows
private theorem box7225_9_gram35_run0_eq : (box7225_9_gram33_right.bind (run row7225Orientation.signs 26 0xb15454a3b563b453435165212170b365b165b1a4a15454a3ba637063a653605254a1726172516521432142a0a250215051303210)) = box7225_9_gram35_run0 := by decide +kernel

private theorem box7225_9_gram35_run : box7225_9_gram33_right.bind (run row7225Orientation.signs 26 0xb15454a3b563b453435165212170b365b165b1a4a15454a3ba637063a653605254a1726172516521432142a0a250215051303210) = box7225_9_gram35_run0 :=
  box7225_9_gram35_run0_eq

def box7225_9_gram35 : Tree 12 := .close 26 0xb15454a3b563b453435165212170b365b165b1a4a15454a3ba637063a653605254a1726172516521432142a0a250215051303210
private theorem box7225_9_gram35_checked : box7225_9_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box7225_9_gram35_run (by decide +kernel)

def box7225_9_gram33 : Tree 12 := .split 29 0xb5a742512170a063a653725165212170431071836083ba63a0537251b3a7b187b586b38687a386a375a3a183ba73a063a853a653403165214310 0 5 (109661923165526) box7225_9_gram34 box7225_9_gram35
private theorem box7225_9_gram33_checked : box7225_9_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram33_run box7225_9_gram33_left_eq box7225_9_gram33_right_eq box7225_9_gram34_checked box7225_9_gram35_checked

def box7225_9_gram31 : Tree 12 := .split 4 0x4051518381536153 3 10 (-34156133462324) box7225_9_gram32 box7225_9_gram33
private theorem box7225_9_gram31_checked : box7225_9_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram31_run box7225_9_gram31_left_eq box7225_9_gram31_right_eq box7225_9_gram32_checked box7225_9_gram33_checked

def box7225_9_gram29 : Tree 12 := .split 0 0x0 3 5 (-80868917907517) box7225_9_gram30 box7225_9_gram31
private theorem box7225_9_gram29_checked : box7225_9_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box7225_9_gram29_run box7225_9_gram29_left_eq box7225_9_gram29_right_eq box7225_9_gram30_checked box7225_9_gram31_checked

private def box7225_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram28_right.bind (run row7225Orientation.signs 32 0xb561b541b570b086b165b194b8709170b465b08484539780b480b870b586b086846554a386538453b57164514351904140316521b8709170217054a3b172b06272614351b286b08682a554a390416431403154a091702170a2504310a063a6537261725140519041403165219780b870213043103210b187516332619041403121708730753061304310b08690737063615360536052725140515120))).map Grid.toRows)
private def box7225_9_gram36_run0 : Option (Grid 12) := box7225_9_gram36_run0Rows.map Grid.ofRows
private theorem box7225_9_gram36_run0_eq : (box7225_9_gram28_right.bind (run row7225Orientation.signs 32 0xb561b541b570b086b165b194b8709170b465b08484539780b480b870b586b086846554a386538453b57164514351904140316521b8709170217054a3b172b06272614351b286b08682a554a390416431403154a091702170a2504310a063a6537261725140519041403165219780b870213043103210b187516332619041403121708730753061304310b08690737063615360536052725140515120)) = box7225_9_gram36_run0 := by decide +kernel

private def box7225_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram36_run0.bind (run row7225Orientation.signs 32 0xb561b541b570b086b165b194b8709170b465b08484539780b480b870b586b086846554a386538453b57164514351904140316521b8709170217054a3b172b06272614351b286b08682a554a390416431403154a091702170a2504310))).map Grid.toRows)
private def box7225_9_gram36_run32 : Option (Grid 12) := box7225_9_gram36_run32Rows.map Grid.ofRows
private theorem box7225_9_gram36_run32_eq : (box7225_9_gram36_run0.bind (run row7225Orientation.signs 32 0xb561b541b570b086b165b194b8709170b465b08484539780b480b870b586b086846554a386538453b57164514351904140316521b8709170217054a3b172b06272614351b286b08682a554a390416431403154a091702170a2504310)) = box7225_9_gram36_run32 := by decide +kernel

private def box7225_9_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram36_run32.bind (run row7225Orientation.signs 14 0xb561b541b570b086b165b194b8709170b465b08484539780b480b870))).map Grid.toRows)
private def box7225_9_gram36_run64 : Option (Grid 12) := box7225_9_gram36_run64Rows.map Grid.ofRows
private theorem box7225_9_gram36_run64_eq : (box7225_9_gram36_run32.bind (run row7225Orientation.signs 14 0xb561b541b570b086b165b194b8709170b465b08484539780b480b870)) = box7225_9_gram36_run64 := by decide +kernel

private theorem box7225_9_gram36_run : box7225_9_gram28_right.bind (run row7225Orientation.signs 78 0xb561b541b570b086b165b194b8709170b465b08484539780b480b870b586b086846554a386538453b57164514351904140316521b8709170217054a3b172b06272614351b286b08682a554a390416431403154a091702170a2504310a063a6537261725140519041403165219780b870213043103210b187516332619041403121708730753061304310b08690737063615360536052725140515120) = box7225_9_gram36_run64 :=
  run_from_eq row7225Orientation.signs 32 46 0xb561b541b570b086b165b194b8709170b465b08484539780b480b870b586b086846554a386538453b57164514351904140316521b8709170217054a3b172b06272614351b286b08682a554a390416431403154a091702170a2504310a063a6537261725140519041403165219780b870213043103210b187516332619041403121708730753061304310b08690737063615360536052725140515120 box7225_9_gram36_run0_eq (run_from_eq row7225Orientation.signs 32 14 0xb561b541b570b086b165b194b8709170b465b08484539780b480b870b586b086846554a386538453b57164514351904140316521b8709170217054a3b172b06272614351b286b08682a554a390416431403154a091702170a2504310 box7225_9_gram36_run32_eq (box7225_9_gram36_run64_eq))

def box7225_9_gram36 : Tree 12 := .close 78 0xb561b541b570b086b165b194b8709170b465b08484539780b480b870b586b086846554a386538453b57164514351904140316521b8709170217054a3b172b06272614351b286b08682a554a390416431403154a091702170a2504310a063a6537261725140519041403165219780b870213043103210b187516332619041403121708730753061304310b08690737063615360536052725140515120
private theorem box7225_9_gram36_checked : box7225_9_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box7225_9_gram36_run (by decide +kernel)

def box7225_9_gram28 : Tree 12 := .split 7 0x40314310a63140314310a853a153 0 5 (119255758310372) box7225_9_gram29 box7225_9_gram36
private theorem box7225_9_gram28_checked : box7225_9_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram28_run box7225_9_gram28_left_eq box7225_9_gram28_right_eq box7225_9_gram29_checked box7225_9_gram36_checked

def box7225_9_gram26 : Tree 12 := .split 4 0x4051a1835183a853 3 10 (-44994860062733) box7225_9_gram27 box7225_9_gram28
private theorem box7225_9_gram26_checked : box7225_9_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram26_run box7225_9_gram26_left_eq box7225_9_gram26_right_eq box7225_9_gram27_checked box7225_9_gram28_checked

def box7225_9_gram24 : Tree 12 := .split 0 0x0 3 5 (-92379220116637) box7225_9_gram25 box7225_9_gram26
private theorem box7225_9_gram24_checked : box7225_9_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box7225_9_gram24_run box7225_9_gram24_left_eq box7225_9_gram24_right_eq box7225_9_gram25_checked box7225_9_gram26_checked

private def box7225_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram23_right.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_9_gram37_run0 : Option (Grid 12) := box7225_9_gram37_run0Rows.map Grid.ofRows
private theorem box7225_9_gram37_run0_eq : (box7225_9_gram23_right.bind (run row7225Orientation.signs 1 0x5130)) = box7225_9_gram37_run0 := by decide +kernel

private theorem box7225_9_gram37_run : box7225_9_gram23_right.bind (run row7225Orientation.signs 1 0x5130) = box7225_9_gram37_run0 :=
  box7225_9_gram37_run0_eq

def box7225_9_gram37 : Tree 12 := .close 1 0x5130
private theorem box7225_9_gram37_checked : box7225_9_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box7225_9_gram37_run (by decide +kernel)

def box7225_9_gram23 : Tree 12 := .split 1 0xa053 0 5 (138443428600064) box7225_9_gram24 box7225_9_gram37
private theorem box7225_9_gram23_checked : box7225_9_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram23_run box7225_9_gram23_left_eq box7225_9_gram23_right_eq box7225_9_gram24_checked box7225_9_gram37_checked

def box7225_9_gram21 : Tree 12 := .split 2 0x75835163 3 10 (-66672313263551) box7225_9_gram22 box7225_9_gram23
private theorem box7225_9_gram21_checked : box7225_9_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box7225_9_gram21_run box7225_9_gram21_left_eq box7225_9_gram21_right_eq box7225_9_gram22_checked box7225_9_gram23_checked

private theorem box7225_9_gram38_run : box7225_9_gram20_right.bind (run row7225Orientation.signs 0 0x0) = box7225_9_gram20_right :=
  run_from_zero row7225Orientation.signs 0 box7225_9_gram20_right

private def box7225_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram20_right 0 0 3 10 (-66672313263551) false).map Grid.toRows)
private def box7225_9_gram38_left : Option (Grid 12) := box7225_9_gram38_leftRows.map Grid.ofRows
private theorem box7225_9_gram38_left_eq : splitChild? row7225Orientation.signs box7225_9_gram20_right 0 0 3 10 (-66672313263551) false = box7225_9_gram38_left := by decide +kernel

private def box7225_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram20_right 0 0 3 10 (-66672313263551) true).map Grid.toRows)
private def box7225_9_gram38_right : Option (Grid 12) := box7225_9_gram38_rightRows.map Grid.ofRows
private theorem box7225_9_gram38_right_eq : splitChild? row7225Orientation.signs box7225_9_gram20_right 0 0 3 10 (-66672313263551) true = box7225_9_gram38_right := by decide +kernel

private def box7225_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram38_left.bind (run row7225Orientation.signs 22 0x608565a38063a653507250626052726176516521217051a6a6856573a163725175216521517075a3a873a673))).map Grid.toRows)
private def box7225_9_gram39_run0 : Option (Grid 12) := box7225_9_gram39_run0Rows.map Grid.ofRows
private theorem box7225_9_gram39_run0_eq : (box7225_9_gram38_left.bind (run row7225Orientation.signs 22 0x608565a38063a653507250626052726176516521217051a6a6856573a163725175216521517075a3a873a673)) = box7225_9_gram39_run0 := by decide +kernel

private theorem box7225_9_gram39_run : box7225_9_gram38_left.bind (run row7225Orientation.signs 22 0x608565a38063a653507250626052726176516521217051a6a6856573a163725175216521517075a3a873a673) = box7225_9_gram39_run0 :=
  box7225_9_gram39_run0_eq

def box7225_9_gram39 : Tree 12 := .close 22 0x608565a38063a653507250626052726176516521217051a6a6856573a163725175216521517075a3a873a673
private theorem box7225_9_gram39_checked : box7225_9_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram39_run (by decide +kernel)

private def box7225_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram38_right.bind (run row7225Orientation.signs 1 0xa853))).map Grid.toRows)
private def box7225_9_gram40_run0 : Option (Grid 12) := box7225_9_gram40_run0Rows.map Grid.ofRows
private theorem box7225_9_gram40_run0_eq : (box7225_9_gram38_right.bind (run row7225Orientation.signs 1 0xa853)) = box7225_9_gram40_run0 := by decide +kernel

private theorem box7225_9_gram40_run : box7225_9_gram38_right.bind (run row7225Orientation.signs 1 0xa853) = box7225_9_gram40_run0 :=
  box7225_9_gram40_run0_eq

private def box7225_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram40_run0 0 0 0 5 (138443428600064) false).map Grid.toRows)
private def box7225_9_gram40_left : Option (Grid 12) := box7225_9_gram40_leftRows.map Grid.ofRows
private theorem box7225_9_gram40_left_eq : splitChild? row7225Orientation.signs box7225_9_gram40_run0 0 0 0 5 (138443428600064) false = box7225_9_gram40_left := by decide +kernel

private def box7225_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram40_run0 0 0 0 5 (138443428600064) true).map Grid.toRows)
private def box7225_9_gram40_right : Option (Grid 12) := box7225_9_gram40_rightRows.map Grid.ofRows
private theorem box7225_9_gram40_right_eq : splitChild? row7225Orientation.signs box7225_9_gram40_run0 0 0 0 5 (138443428600064) true = box7225_9_gram40_right := by decide +kernel

private theorem box7225_9_gram41_run : box7225_9_gram40_left.bind (run row7225Orientation.signs 0 0x0) = box7225_9_gram40_left :=
  run_from_zero row7225Orientation.signs 0 box7225_9_gram40_left

private def box7225_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram40_left 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box7225_9_gram41_left : Option (Grid 12) := box7225_9_gram41_leftRows.map Grid.ofRows
private theorem box7225_9_gram41_left_eq : splitChild? row7225Orientation.signs box7225_9_gram40_left 0 0 3 5 (-46338011280155) false = box7225_9_gram41_left := by decide +kernel

private def box7225_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram40_left 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box7225_9_gram41_right : Option (Grid 12) := box7225_9_gram41_rightRows.map Grid.ofRows
private theorem box7225_9_gram41_right_eq : splitChild? row7225Orientation.signs box7225_9_gram40_left 0 0 3 5 (-46338011280155) true = box7225_9_gram41_right := by decide +kernel

private def box7225_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram41_left.bind (run row7225Orientation.signs 2 0x51835163))).map Grid.toRows)
private def box7225_9_gram42_run0 : Option (Grid 12) := box7225_9_gram42_run0Rows.map Grid.ofRows
private theorem box7225_9_gram42_run0_eq : (box7225_9_gram41_left.bind (run row7225Orientation.signs 2 0x51835163)) = box7225_9_gram42_run0 := by decide +kernel

private theorem box7225_9_gram42_run : box7225_9_gram41_left.bind (run row7225Orientation.signs 2 0x51835163) = box7225_9_gram42_run0 :=
  box7225_9_gram42_run0_eq

private def box7225_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram42_run0 0 0 3 10 (-44994860062733) false).map Grid.toRows)
private def box7225_9_gram42_left : Option (Grid 12) := box7225_9_gram42_leftRows.map Grid.ofRows
private theorem box7225_9_gram42_left_eq : splitChild? row7225Orientation.signs box7225_9_gram42_run0 0 0 3 10 (-44994860062733) false = box7225_9_gram42_left := by decide +kernel

private def box7225_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram42_run0 0 0 3 10 (-44994860062733) true).map Grid.toRows)
private def box7225_9_gram42_right : Option (Grid 12) := box7225_9_gram42_rightRows.map Grid.ofRows
private theorem box7225_9_gram42_right_eq : splitChild? row7225Orientation.signs box7225_9_gram42_run0 0 0 3 10 (-44994860062733) true = box7225_9_gram42_right := by decide +kernel

private def box7225_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram42_left.bind (run row7225Orientation.signs 7 0x605260838673657387a375a3a853))).map Grid.toRows)
private def box7225_9_gram43_run0 : Option (Grid 12) := box7225_9_gram43_run0Rows.map Grid.ofRows
private theorem box7225_9_gram43_run0_eq : (box7225_9_gram42_left.bind (run row7225Orientation.signs 7 0x605260838673657387a375a3a853)) = box7225_9_gram43_run0 := by decide +kernel

private theorem box7225_9_gram43_run : box7225_9_gram42_left.bind (run row7225Orientation.signs 7 0x605260838673657387a375a3a853) = box7225_9_gram43_run0 :=
  box7225_9_gram43_run0_eq

def box7225_9_gram43 : Tree 12 := .close 7 0x605260838673657387a375a3a853
private theorem box7225_9_gram43_checked : box7225_9_gram43.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram43_run (by decide +kernel)

private def box7225_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram42_right.bind (run row7225Orientation.signs 2 0x75a3a673))).map Grid.toRows)
private def box7225_9_gram44_run0 : Option (Grid 12) := box7225_9_gram44_run0Rows.map Grid.ofRows
private theorem box7225_9_gram44_run0_eq : (box7225_9_gram42_right.bind (run row7225Orientation.signs 2 0x75a3a673)) = box7225_9_gram44_run0 := by decide +kernel

private theorem box7225_9_gram44_run : box7225_9_gram42_right.bind (run row7225Orientation.signs 2 0x75a3a673) = box7225_9_gram44_run0 :=
  box7225_9_gram44_run0_eq

private def box7225_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram44_run0 0 0 0 5 (119255758310372) false).map Grid.toRows)
private def box7225_9_gram44_left : Option (Grid 12) := box7225_9_gram44_leftRows.map Grid.ofRows
private theorem box7225_9_gram44_left_eq : splitChild? row7225Orientation.signs box7225_9_gram44_run0 0 0 0 5 (119255758310372) false = box7225_9_gram44_left := by decide +kernel

private def box7225_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram44_run0 0 0 0 5 (119255758310372) true).map Grid.toRows)
private def box7225_9_gram44_right : Option (Grid 12) := box7225_9_gram44_rightRows.map Grid.ofRows
private theorem box7225_9_gram44_right_eq : splitChild? row7225Orientation.signs box7225_9_gram44_run0 0 0 0 5 (119255758310372) true = box7225_9_gram44_right := by decide +kernel

private def box7225_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram44_left.bind (run row7225Orientation.signs 9 0x205350323210325021303210325121505130))).map Grid.toRows)
private def box7225_9_gram45_run0 : Option (Grid 12) := box7225_9_gram45_run0Rows.map Grid.ofRows
private theorem box7225_9_gram45_run0_eq : (box7225_9_gram44_left.bind (run row7225Orientation.signs 9 0x205350323210325021303210325121505130)) = box7225_9_gram45_run0 := by decide +kernel

private theorem box7225_9_gram45_run : box7225_9_gram44_left.bind (run row7225Orientation.signs 9 0x205350323210325021303210325121505130) = box7225_9_gram45_run0 :=
  box7225_9_gram45_run0_eq

def box7225_9_gram45 : Tree 12 := .close 9 0x205350323210325021303210325121505130
private theorem box7225_9_gram45_checked : box7225_9_gram45.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram45_run (by decide +kernel)

private def box7225_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram44_right.bind (run row7225Orientation.signs 19 0x3210b586b376765365212170726121707250725151702170a250a0637063a053605272515120))).map Grid.toRows)
private def box7225_9_gram46_run0 : Option (Grid 12) := box7225_9_gram46_run0Rows.map Grid.ofRows
private theorem box7225_9_gram46_run0_eq : (box7225_9_gram44_right.bind (run row7225Orientation.signs 19 0x3210b586b376765365212170726121707250725151702170a250a0637063a053605272515120)) = box7225_9_gram46_run0 := by decide +kernel

private theorem box7225_9_gram46_run : box7225_9_gram44_right.bind (run row7225Orientation.signs 19 0x3210b586b376765365212170726121707250725151702170a250a0637063a053605272515120) = box7225_9_gram46_run0 :=
  box7225_9_gram46_run0_eq

private def box7225_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram46_run0 0 0 3 5 (-57848313489276) false).map Grid.toRows)
private def box7225_9_gram46_left : Option (Grid 12) := box7225_9_gram46_leftRows.map Grid.ofRows
private theorem box7225_9_gram46_left_eq : splitChild? row7225Orientation.signs box7225_9_gram46_run0 0 0 3 5 (-57848313489276) false = box7225_9_gram46_left := by decide +kernel

private def box7225_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram46_run0 0 0 3 5 (-57848313489276) true).map Grid.toRows)
private def box7225_9_gram46_right : Option (Grid 12) := box7225_9_gram46_rightRows.map Grid.ofRows
private theorem box7225_9_gram46_right_eq : splitChild? row7225Orientation.signs box7225_9_gram46_run0 0 0 3 5 (-57848313489276) true = box7225_9_gram46_right := by decide +kernel

private def box7225_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram46_left.bind (run row7225Orientation.signs 16 0xa6b7ba737653b365b57375636521517021707250b37675a3a653765364536153))).map Grid.toRows)
private def box7225_9_gram47_run0 : Option (Grid 12) := box7225_9_gram47_run0Rows.map Grid.ofRows
private theorem box7225_9_gram47_run0_eq : (box7225_9_gram46_left.bind (run row7225Orientation.signs 16 0xa6b7ba737653b365b57375636521517021707250b37675a3a653765364536153)) = box7225_9_gram47_run0 := by decide +kernel

private theorem box7225_9_gram47_run : box7225_9_gram46_left.bind (run row7225Orientation.signs 16 0xa6b7ba737653b365b57375636521517021707250b37675a3a653765364536153) = box7225_9_gram47_run0 :=
  box7225_9_gram47_run0_eq

private def box7225_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram47_run0 0 0 3 10 (-34156133462324) false).map Grid.toRows)
private def box7225_9_gram47_left : Option (Grid 12) := box7225_9_gram47_leftRows.map Grid.ofRows
private theorem box7225_9_gram47_left_eq : splitChild? row7225Orientation.signs box7225_9_gram47_run0 0 0 3 10 (-34156133462324) false = box7225_9_gram47_left := by decide +kernel

private def box7225_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_9_gram47_run0 0 0 3 10 (-34156133462324) true).map Grid.toRows)
private def box7225_9_gram47_right : Option (Grid 12) := box7225_9_gram47_rightRows.map Grid.ofRows
private theorem box7225_9_gram47_right_eq : splitChild? row7225Orientation.signs box7225_9_gram47_run0 0 0 3 10 (-34156133462324) true = box7225_9_gram47_right := by decide +kernel

private def box7225_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram47_left.bind (run row7225Orientation.signs 11 0xa83232a832a6a286826586a365a3a673a853a653a253))).map Grid.toRows)
private def box7225_9_gram48_run0 : Option (Grid 12) := box7225_9_gram48_run0Rows.map Grid.ofRows
private theorem box7225_9_gram48_run0_eq : (box7225_9_gram47_left.bind (run row7225Orientation.signs 11 0xa83232a832a6a286826586a365a3a673a853a653a253)) = box7225_9_gram48_run0 := by decide +kernel

private theorem box7225_9_gram48_run : box7225_9_gram47_left.bind (run row7225Orientation.signs 11 0xa83232a832a6a286826586a365a3a673a853a653a253) = box7225_9_gram48_run0 :=
  box7225_9_gram48_run0_eq

def box7225_9_gram48 : Tree 12 := .close 11 0xa83232a832a6a286826586a365a3a673a853a653a253
private theorem box7225_9_gram48_checked : box7225_9_gram48.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box7225_9_gram48_run (by decide +kernel)

private def box7225_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram47_right.bind (run row7225Orientation.signs 32 0x6541652151b664b5b465b15454a3b453b1726451435154a3b56364316521432154a042a0217043103210b28682a340a3a063a2536032726132617251425140315170217072504310a6b7b5a7b3a775a340a3ba73a063a853))).map Grid.toRows)
private def box7225_9_gram49_run0 : Option (Grid 12) := box7225_9_gram49_run0Rows.map Grid.ofRows
private theorem box7225_9_gram49_run0_eq : (box7225_9_gram47_right.bind (run row7225Orientation.signs 32 0x6541652151b664b5b465b15454a3b453b1726451435154a3b56364316521432154a042a0217043103210b28682a340a3a063a2536032726132617251425140315170217072504310a6b7b5a7b3a775a340a3ba73a063a853)) = box7225_9_gram49_run0 := by decide +kernel

private def box7225_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram49_run0.bind (run row7225Orientation.signs 12 0x6541652151b664b5b465b15454a3b453b1726451435154a3))).map Grid.toRows)
private def box7225_9_gram49_run32 : Option (Grid 12) := box7225_9_gram49_run32Rows.map Grid.ofRows
private theorem box7225_9_gram49_run32_eq : (box7225_9_gram49_run0.bind (run row7225Orientation.signs 12 0x6541652151b664b5b465b15454a3b453b1726451435154a3)) = box7225_9_gram49_run32 := by decide +kernel

private theorem box7225_9_gram49_run : box7225_9_gram47_right.bind (run row7225Orientation.signs 44 0x6541652151b664b5b465b15454a3b453b1726451435154a3b56364316521432154a042a0217043103210b28682a340a3a063a2536032726132617251425140315170217072504310a6b7b5a7b3a775a340a3ba73a063a853) = box7225_9_gram49_run32 :=
  run_from_eq row7225Orientation.signs 32 12 0x6541652151b664b5b465b15454a3b453b1726451435154a3b56364316521432154a042a0217043103210b28682a340a3a063a2536032726132617251425140315170217072504310a6b7b5a7b3a775a340a3ba73a063a853 box7225_9_gram49_run0_eq (box7225_9_gram49_run32_eq)

def box7225_9_gram49 : Tree 12 := .close 44 0x6541652151b664b5b465b15454a3b453b1726451435154a3b56364316521432154a042a0217043103210b28682a340a3a063a2536032726132617251425140315170217072504310a6b7b5a7b3a775a340a3ba73a063a853
private theorem box7225_9_gram49_checked : box7225_9_gram49.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box7225_9_gram49_run (by decide +kernel)

def box7225_9_gram47 : Tree 12 := .split 16 0xa6b7ba737653b365b57375636521517021707250b37675a3a653765364536153 3 10 (-34156133462324) box7225_9_gram48 box7225_9_gram49
private theorem box7225_9_gram47_checked : box7225_9_gram47.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box7225_9_gram47_run box7225_9_gram47_left_eq box7225_9_gram47_right_eq box7225_9_gram48_checked box7225_9_gram49_checked

private def box7225_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram46_right.bind (run row7225Orientation.signs 31 0x403143214230213043b5b365b5a354a3ba73b573756340316521432142a0325021304310b365b5737563a063a653a2536153513242513251405165215130))).map Grid.toRows)
private def box7225_9_gram50_run0 : Option (Grid 12) := box7225_9_gram50_run0Rows.map Grid.ofRows
private theorem box7225_9_gram50_run0_eq : (box7225_9_gram46_right.bind (run row7225Orientation.signs 31 0x403143214230213043b5b365b5a354a3ba73b573756340316521432142a0325021304310b365b5737563a063a653a2536153513242513251405165215130)) = box7225_9_gram50_run0 := by decide +kernel

private theorem box7225_9_gram50_run : box7225_9_gram46_right.bind (run row7225Orientation.signs 31 0x403143214230213043b5b365b5a354a3ba73b573756340316521432142a0325021304310b365b5737563a063a653a2536153513242513251405165215130) = box7225_9_gram50_run0 :=
  box7225_9_gram50_run0_eq

def box7225_9_gram50 : Tree 12 := .close 31 0x403143214230213043b5b365b5a354a3ba73b573756340316521432142a0325021304310b365b5737563a063a653a2536153513242513251405165215130
private theorem box7225_9_gram50_checked : box7225_9_gram50.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box7225_9_gram50_run (by decide +kernel)

def box7225_9_gram46 : Tree 12 := .split 19 0x3210b586b376765365212170726121707250725151702170a250a0637063a053605272515120 3 5 (-57848313489276) box7225_9_gram47 box7225_9_gram50
private theorem box7225_9_gram46_checked : box7225_9_gram46.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram46_run box7225_9_gram46_left_eq box7225_9_gram46_right_eq box7225_9_gram47_checked box7225_9_gram50_checked

def box7225_9_gram44 : Tree 12 := .split 2 0x75a3a673 0 5 (119255758310372) box7225_9_gram45 box7225_9_gram46
private theorem box7225_9_gram44_checked : box7225_9_gram44.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram44_run box7225_9_gram44_left_eq box7225_9_gram44_right_eq box7225_9_gram45_checked box7225_9_gram46_checked

def box7225_9_gram42 : Tree 12 := .split 2 0x51835163 3 10 (-44994860062733) box7225_9_gram43 box7225_9_gram44
private theorem box7225_9_gram42_checked : box7225_9_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box7225_9_gram42_run box7225_9_gram42_left_eq box7225_9_gram42_right_eq box7225_9_gram43_checked box7225_9_gram44_checked

private def box7225_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram41_right.bind (run row7225Orientation.signs 7 0x3150513232515130517075a35183))).map Grid.toRows)
private def box7225_9_gram51_run0 : Option (Grid 12) := box7225_9_gram51_run0Rows.map Grid.ofRows
private theorem box7225_9_gram51_run0_eq : (box7225_9_gram41_right.bind (run row7225Orientation.signs 7 0x3150513232515130517075a35183)) = box7225_9_gram51_run0 := by decide +kernel

private theorem box7225_9_gram51_run : box7225_9_gram41_right.bind (run row7225Orientation.signs 7 0x3150513232515130517075a35183) = box7225_9_gram51_run0 :=
  box7225_9_gram51_run0_eq

def box7225_9_gram51 : Tree 12 := .close 7 0x3150513232515130517075a35183
private theorem box7225_9_gram51_checked : box7225_9_gram51.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box7225_9_gram51_run (by decide +kernel)

def box7225_9_gram41 : Tree 12 := .split 0 0x0 3 5 (-46338011280155) box7225_9_gram42 box7225_9_gram51
private theorem box7225_9_gram41_checked : box7225_9_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box7225_9_gram41_run box7225_9_gram41_left_eq box7225_9_gram41_right_eq box7225_9_gram42_checked box7225_9_gram51_checked

private def box7225_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram40_right.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b3658265b165a165a065a1838163a063a853a653a253b1729172536250626032b571a26172514251405140317521652197804370326051607230613021303210a6b7b16575a3ba53a153b172536250626032b5717251405175216521326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b17250626032725165217230213061203210b586b28651864031752165212130b1875186b376a68581636521b8704370326051608730613076107063b062a05260525120))).map Grid.toRows)
private def box7225_9_gram52_run0 : Option (Grid 12) := box7225_9_gram52_run0Rows.map Grid.ofRows
private theorem box7225_9_gram52_run0_eq : (box7225_9_gram40_right.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b3658265b165a165a065a1838163a063a853a653a253b1729172536250626032b571a26172514251405140317521652197804370326051607230613021303210a6b7b16575a3ba53a153b172536250626032b5717251405175216521326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b17250626032725165217230213061203210b586b28651864031752165212130b1875186b376a68581636521b8704370326051608730613076107063b062a05260525120)) = box7225_9_gram52_run0 := by decide +kernel

private def box7225_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram52_run0.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b3658265b165a165a065a1838163a063a853a653a253b1729172536250626032b571a26172514251405140317521652197804370326051607230613021303210a6b7b16575a3ba53a153b172536250626032b5717251405175216521326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b1725062))).map Grid.toRows)
private def box7225_9_gram52_run32 : Option (Grid 12) := box7225_9_gram52_run32Rows.map Grid.ofRows
private theorem box7225_9_gram52_run32_eq : (box7225_9_gram52_run0.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b3658265b165a165a065a1838163a063a853a653a253b1729172536250626032b571a26172514251405140317521652197804370326051607230613021303210a6b7b16575a3ba53a153b172536250626032b5717251405175216521326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b1725062)) = box7225_9_gram52_run32 := by decide +kernel

private def box7225_9_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram52_run32.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b3658265b165a165a065a1838163a063a853a653a253b1729172536250626032b571a26172514251405140317521652197804370326051607230613021303210a6b7))).map Grid.toRows)
private def box7225_9_gram52_run64 : Option (Grid 12) := box7225_9_gram52_run64Rows.map Grid.ofRows
private theorem box7225_9_gram52_run64_eq : (box7225_9_gram52_run32.bind (run row7225Orientation.signs 32 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b3658265b165a165a065a1838163a063a853a653a253b1729172536250626032b571a26172514251405140317521652197804370326051607230613021303210a6b7)) = box7225_9_gram52_run64 := by decide +kernel

private def box7225_9_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_9_gram52_run64.bind (run row7225Orientation.signs 23 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b365))).map Grid.toRows)
private def box7225_9_gram52_run96 : Option (Grid 12) := box7225_9_gram52_run96Rows.map Grid.ofRows
private theorem box7225_9_gram52_run96_eq : (box7225_9_gram52_run64.bind (run row7225Orientation.signs 23 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b365)) = box7225_9_gram52_run96 := by decide +kernel

private theorem box7225_9_gram52_run : box7225_9_gram40_right.bind (run row7225Orientation.signs 119 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b3658265b165a165a065a1838163a063a853a653a253b1729172536250626032b571a26172514251405140317521652197804370326051607230613021303210a6b7b16575a3ba53a153b172536250626032b5717251405175216521326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b17250626032725165217230213061203210b586b28651864031752165212130b1875186b376a68581636521b8704370326051608730613076107063b062a05260525120) = box7225_9_gram52_run96 :=
  run_from_eq row7225Orientation.signs 32 87 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b3658265b165a165a065a1838163a063a853a653a253b1729172536250626032b571a26172514251405140317521652197804370326051607230613021303210a6b7b16575a3ba53a153b172536250626032b5717251405175216521326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b17250626032725165217230213061203210b586b28651864031752165212130b1875186b376a68581636521b8704370326051608730613076107063b062a05260525120 box7225_9_gram52_run0_eq (run_from_eq row7225Orientation.signs 32 55 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b3658265b165a165a065a1838163a063a853a653a253b1729172536250626032b571a26172514251405140317521652197804370326051607230613021303210a6b7b16575a3ba53a153b172536250626032b5717251405175216521326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b1725062 box7225_9_gram52_run32_eq (run_from_eq row7225Orientation.signs 32 23 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b3658265b165a165a065a1838163a063a853a653a253b1729172536250626032b571a26172514251405140317521652197804370326051607230613021303210a6b7 box7225_9_gram52_run64_eq (box7225_9_gram52_run96_eq)))

def box7225_9_gram52 : Tree 12 := .close 119 0xb194b154b5a354a3b453536254a1ba71b57175216521432142a05160723061302130612043103210a285a865b3658265b165a165a065a1838163a063a853a653a253b1729172536250626032b571a26172514251405140317521652197804370326051607230613021303210a6b7b16575a3ba53a153b172536250626032b5717251405175216521326051608730723071306130213076103210b365b16590a4a9839073a0637063a653b17250626032725165217230213061203210b586b28651864031752165212130b1875186b376a68581636521b8704370326051608730613076107063b062a05260525120
private theorem box7225_9_gram52_checked : box7225_9_gram52.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box7225_9_gram52_run (by decide +kernel)

def box7225_9_gram40 : Tree 12 := .split 1 0xa853 0 5 (138443428600064) box7225_9_gram41 box7225_9_gram52
private theorem box7225_9_gram40_checked : box7225_9_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram40_run box7225_9_gram40_left_eq box7225_9_gram40_right_eq box7225_9_gram41_checked box7225_9_gram52_checked

def box7225_9_gram38 : Tree 12 := .split 0 0x0 3 10 (-66672313263551) box7225_9_gram39 box7225_9_gram40
private theorem box7225_9_gram38_checked : box7225_9_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram38_run box7225_9_gram38_left_eq box7225_9_gram38_right_eq box7225_9_gram39_checked box7225_9_gram40_checked

def box7225_9_gram20 : Tree 12 := .split 1 0x5120 3 5 (-69358615698396) box7225_9_gram21 box7225_9_gram38
private theorem box7225_9_gram20_checked : box7225_9_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram20_run box7225_9_gram20_left_eq box7225_9_gram20_right_eq box7225_9_gram21_checked box7225_9_gram38_checked

def box7225_9_gram4 : Tree 12 := .split 0 0x0 0 5 (100068088020681) box7225_9_gram5 box7225_9_gram20
private theorem box7225_9_gram4_checked : box7225_9_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram4_run box7225_9_gram4_left_eq box7225_9_gram4_right_eq box7225_9_gram5_checked box7225_9_gram20_checked

def box7225_9_gram2 : Tree 12 := .split 18 0x726121303261a32132102130321032612130321032612130321032612130321032612130 3 10 (-110027219665188) box7225_9_gram3 box7225_9_gram4
private theorem box7225_9_gram2_checked : box7225_9_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_9_gram2_run box7225_9_gram2_left_eq box7225_9_gram2_right_eq box7225_9_gram3_checked box7225_9_gram4_checked

def box7225_9_gram0 : Tree 12 := .split 8 0x82657263516365825062326140313210 3 5 (-115399824534878) box7225_9_gram1 box7225_9_gram2
private theorem box7225_9_gram0_checked : box7225_9_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_9_start = true :=
  Tree.checkToFrom_split_eq box7225_9_gram0_run box7225_9_gram0_left_eq box7225_9_gram0_right_eq box7225_9_gram1_checked box7225_9_gram2_checked

def box7225_9 : CoherenceTree 12 := .box box7225_9_gram0

theorem box7225_9_checked : box7225_9.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box7225_9_gram0)
    box7225_9_start_eq box7225_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
