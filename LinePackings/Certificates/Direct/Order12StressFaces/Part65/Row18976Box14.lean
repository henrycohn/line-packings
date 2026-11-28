module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box18976_14_start : Option (Grid 12) := box18976_14_startRows.map Grid.ofRows
private theorem box18976_14_start_eq : (some (angleStart row18976Pattern row18976Cuts (208959985835573, 209329421742506))) = box18976_14_start := by decide +kernel

private def box18976_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_start.bind (run row18976Orientation.signs 14 0x215321303210215321303210215321303210215365a254b121303210))).map Grid.toRows)
private def box18976_14_gram0_run0 : Option (Grid 12) := box18976_14_gram0_run0Rows.map Grid.ofRows
private theorem box18976_14_gram0_run0_eq : (box18976_14_start.bind (run row18976Orientation.signs 14 0x215321303210215321303210215321303210215365a254b121303210)) = box18976_14_gram0_run0 := by decide +kernel

private theorem box18976_14_gram0_run : box18976_14_start.bind (run row18976Orientation.signs 14 0x215321303210215321303210215321303210215365a254b121303210) = box18976_14_gram0_run0 :=
  box18976_14_gram0_run0_eq

private def box18976_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram0_run0 0 0 4 5 (117249782644779) false).map Grid.toRows)
private def box18976_14_gram0_left : Option (Grid 12) := box18976_14_gram0_leftRows.map Grid.ofRows
private theorem box18976_14_gram0_left_eq : splitChild? row18976Orientation.signs box18976_14_gram0_run0 0 0 4 5 (117249782644779) false = box18976_14_gram0_left := by decide +kernel

private def box18976_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram0_run0 0 0 4 5 (117249782644779) true).map Grid.toRows)
private def box18976_14_gram0_right : Option (Grid 12) := box18976_14_gram0_rightRows.map Grid.ofRows
private theorem box18976_14_gram0_right_eq : splitChild? row18976Orientation.signs box18976_14_gram0_run0 0 0 4 5 (117249782644779) true = box18976_14_gram0_right := by decide +kernel

private def box18976_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram0_left.bind (run row18976Orientation.signs 19 0x2130321021536032213032102153213032102153213032102153213032102153435121303210))).map Grid.toRows)
private def box18976_14_gram1_run0 : Option (Grid 12) := box18976_14_gram1_run0Rows.map Grid.ofRows
private theorem box18976_14_gram1_run0_eq : (box18976_14_gram0_left.bind (run row18976Orientation.signs 19 0x2130321021536032213032102153213032102153213032102153213032102153435121303210)) = box18976_14_gram1_run0 := by decide +kernel

private theorem box18976_14_gram1_run : box18976_14_gram0_left.bind (run row18976Orientation.signs 19 0x2130321021536032213032102153213032102153213032102153213032102153435121303210) = box18976_14_gram1_run0 :=
  box18976_14_gram1_run0_eq

private def box18976_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram1_run0 0 0 3 4 (147140207525735) false).map Grid.toRows)
private def box18976_14_gram1_left : Option (Grid 12) := box18976_14_gram1_leftRows.map Grid.ofRows
private theorem box18976_14_gram1_left_eq : splitChild? row18976Orientation.signs box18976_14_gram1_run0 0 0 3 4 (147140207525735) false = box18976_14_gram1_left := by decide +kernel

private def box18976_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram1_run0 0 0 3 4 (147140207525735) true).map Grid.toRows)
private def box18976_14_gram1_right : Option (Grid 12) := box18976_14_gram1_rightRows.map Grid.ofRows
private theorem box18976_14_gram1_right_eq : splitChild? row18976Orientation.signs box18976_14_gram1_run0 0 0 3 4 (147140207525735) true = box18976_14_gram1_right := by decide +kernel

private def box18976_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram1_left.bind (run row18976Orientation.signs 15 0x213032102153213032102153213032102153321021303210215353415431))).map Grid.toRows)
private def box18976_14_gram2_run0 : Option (Grid 12) := box18976_14_gram2_run0Rows.map Grid.ofRows
private theorem box18976_14_gram2_run0_eq : (box18976_14_gram1_left.bind (run row18976Orientation.signs 15 0x213032102153213032102153213032102153321021303210215353415431)) = box18976_14_gram2_run0 := by decide +kernel

private theorem box18976_14_gram2_run : box18976_14_gram1_left.bind (run row18976Orientation.signs 15 0x213032102153213032102153213032102153321021303210215353415431) = box18976_14_gram2_run0 :=
  box18976_14_gram2_run0_eq

private def box18976_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram2_run0 0 0 3 4 (116045600417350) false).map Grid.toRows)
private def box18976_14_gram2_left : Option (Grid 12) := box18976_14_gram2_leftRows.map Grid.ofRows
private theorem box18976_14_gram2_left_eq : splitChild? row18976Orientation.signs box18976_14_gram2_run0 0 0 3 4 (116045600417350) false = box18976_14_gram2_left := by decide +kernel

private def box18976_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram2_run0 0 0 3 4 (116045600417350) true).map Grid.toRows)
private def box18976_14_gram2_right : Option (Grid 12) := box18976_14_gram2_rightRows.map Grid.ofRows
private theorem box18976_14_gram2_right_eq : splitChild? row18976Orientation.signs box18976_14_gram2_run0 0 0 3 4 (116045600417350) true = box18976_14_gram2_right := by decide +kernel

private def box18976_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram2_left.bind (run row18976Orientation.signs 9 0x506250316084645365435043653253414031))).map Grid.toRows)
private def box18976_14_gram3_run0 : Option (Grid 12) := box18976_14_gram3_run0Rows.map Grid.ofRows
private theorem box18976_14_gram3_run0_eq : (box18976_14_gram2_left.bind (run row18976Orientation.signs 9 0x506250316084645365435043653253414031)) = box18976_14_gram3_run0 := by decide +kernel

private theorem box18976_14_gram3_run : box18976_14_gram2_left.bind (run row18976Orientation.signs 9 0x506250316084645365435043653253414031) = box18976_14_gram3_run0 :=
  box18976_14_gram3_run0_eq

def box18976_14_gram3 : Tree 12 := .close 9 0x506250316084645365435043653253414031
private theorem box18976_14_gram3_checked : box18976_14_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box18976_14_gram3_run (by decide +kernel)

private def box18976_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram2_right.bind (run row18976Orientation.signs 32 0x6143436263426432613232614231632121303210426321633261643142312130321061846354216364536532613221303210618421636453653221303210618421636453653261322130321021632130612032106184608464532153814365326032403121303210))).map Grid.toRows)
private def box18976_14_gram4_run0 : Option (Grid 12) := box18976_14_gram4_run0Rows.map Grid.ofRows
private theorem box18976_14_gram4_run0_eq : (box18976_14_gram2_right.bind (run row18976Orientation.signs 32 0x6143436263426432613232614231632121303210426321633261643142312130321061846354216364536532613221303210618421636453653221303210618421636453653261322130321021632130612032106184608464532153814365326032403121303210)) = box18976_14_gram4_run0 := by decide +kernel

private def box18976_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram4_run0.bind (run row18976Orientation.signs 20 0x61434362634264326132326142316321213032104263216332616431423121303210618463542163))).map Grid.toRows)
private def box18976_14_gram4_run32 : Option (Grid 12) := box18976_14_gram4_run32Rows.map Grid.ofRows
private theorem box18976_14_gram4_run32_eq : (box18976_14_gram4_run0.bind (run row18976Orientation.signs 20 0x61434362634264326132326142316321213032104263216332616431423121303210618463542163)) = box18976_14_gram4_run32 := by decide +kernel

private theorem box18976_14_gram4_run : box18976_14_gram2_right.bind (run row18976Orientation.signs 52 0x6143436263426432613232614231632121303210426321633261643142312130321061846354216364536532613221303210618421636453653221303210618421636453653261322130321021632130612032106184608464532153814365326032403121303210) = box18976_14_gram4_run32 :=
  run_from_eq row18976Orientation.signs 32 20 0x6143436263426432613232614231632121303210426321633261643142312130321061846354216364536532613221303210618421636453653221303210618421636453653261322130321021632130612032106184608464532153814365326032403121303210 box18976_14_gram4_run0_eq (box18976_14_gram4_run32_eq)

def box18976_14_gram4 : Tree 12 := .close 52 0x6143436263426432613232614231632121303210426321633261643142312130321061846354216364536532613221303210618421636453653221303210618421636453653261322130321021632130612032106184608464532153814365326032403121303210
private theorem box18976_14_gram4_checked : box18976_14_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box18976_14_gram4_run (by decide +kernel)

def box18976_14_gram2 : Tree 12 := .split 15 0x213032102153213032102153213032102153321021303210215353415431 3 4 (116045600417350) box18976_14_gram3 box18976_14_gram4
private theorem box18976_14_gram2_checked : box18976_14_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box18976_14_gram2_run box18976_14_gram2_left_eq box18976_14_gram2_right_eq box18976_14_gram3_checked box18976_14_gram4_checked

private theorem box18976_14_gram5_run : box18976_14_gram1_right.bind (run row18976Orientation.signs 0 0x0) = box18976_14_gram1_right :=
  run_from_zero row18976Orientation.signs 0 box18976_14_gram1_right

private def box18976_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram1_right 0 0 4 5 (74983650737726) false).map Grid.toRows)
private def box18976_14_gram5_left : Option (Grid 12) := box18976_14_gram5_leftRows.map Grid.ofRows
private theorem box18976_14_gram5_left_eq : splitChild? row18976Orientation.signs box18976_14_gram1_right 0 0 4 5 (74983650737726) false = box18976_14_gram5_left := by decide +kernel

private def box18976_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram1_right 0 0 4 5 (74983650737726) true).map Grid.toRows)
private def box18976_14_gram5_right : Option (Grid 12) := box18976_14_gram5_rightRows.map Grid.ofRows
private theorem box18976_14_gram5_right_eq : splitChild? row18976Orientation.signs box18976_14_gram1_right 0 0 4 5 (74983650737726) true = box18976_14_gram5_right := by decide +kernel

private theorem box18976_14_gram6_run : box18976_14_gram5_left.bind (run row18976Orientation.signs 0 0x0) = box18976_14_gram5_left :=
  run_from_zero row18976Orientation.signs 0 box18976_14_gram5_left

private def box18976_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram5_left 0 0 3 4 (178234814634120) false).map Grid.toRows)
private def box18976_14_gram6_left : Option (Grid 12) := box18976_14_gram6_leftRows.map Grid.ofRows
private theorem box18976_14_gram6_left_eq : splitChild? row18976Orientation.signs box18976_14_gram5_left 0 0 3 4 (178234814634120) false = box18976_14_gram6_left := by decide +kernel

private def box18976_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram5_left 0 0 3 4 (178234814634120) true).map Grid.toRows)
private def box18976_14_gram6_right : Option (Grid 12) := box18976_14_gram6_rightRows.map Grid.ofRows
private theorem box18976_14_gram6_right_eq : splitChild? row18976Orientation.signs box18976_14_gram5_left 0 0 3 4 (178234814634120) true = box18976_14_gram6_right := by decide +kernel

private def box18976_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram6_left.bind (run row18976Orientation.signs 32 0x432121303210428643658265856453646354856354638263216364536543653253415431213032106184536463542163653261325341543181402130612032106184608463546453215381436532534154314031))).map Grid.toRows)
private def box18976_14_gram7_run0 : Option (Grid 12) := box18976_14_gram7_run0Rows.map Grid.ofRows
private theorem box18976_14_gram7_run0_eq : (box18976_14_gram6_left.bind (run row18976Orientation.signs 32 0x432121303210428643658265856453646354856354638263216364536543653253415431213032106184536463542163653261325341543181402130612032106184608463546453215381436532534154314031)) = box18976_14_gram7_run0 := by decide +kernel

private def box18976_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram7_run0.bind (run row18976Orientation.signs 10 0x4321213032104286436582658564536463548563))).map Grid.toRows)
private def box18976_14_gram7_run32 : Option (Grid 12) := box18976_14_gram7_run32Rows.map Grid.ofRows
private theorem box18976_14_gram7_run32_eq : (box18976_14_gram7_run0.bind (run row18976Orientation.signs 10 0x4321213032104286436582658564536463548563)) = box18976_14_gram7_run32 := by decide +kernel

private theorem box18976_14_gram7_run : box18976_14_gram6_left.bind (run row18976Orientation.signs 42 0x432121303210428643658265856453646354856354638263216364536543653253415431213032106184536463542163653261325341543181402130612032106184608463546453215381436532534154314031) = box18976_14_gram7_run32 :=
  run_from_eq row18976Orientation.signs 32 10 0x432121303210428643658265856453646354856354638263216364536543653253415431213032106184536463542163653261325341543181402130612032106184608463546453215381436532534154314031 box18976_14_gram7_run0_eq (box18976_14_gram7_run32_eq)

def box18976_14_gram7 : Tree 12 := .close 42 0x432121303210428643658265856453646354856354638263216364536543653253415431213032106184536463542163653261325341543181402130612032106184608463546453215381436532534154314031
private theorem box18976_14_gram7_checked : box18976_14_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box18976_14_gram7_run (by decide +kernel)

private def box18976_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram6_right.bind (run row18976Orientation.signs 6 0x748387b17081814081434031))).map Grid.toRows)
private def box18976_14_gram8_run0 : Option (Grid 12) := box18976_14_gram8_run0Rows.map Grid.ofRows
private theorem box18976_14_gram8_run0_eq : (box18976_14_gram6_right.bind (run row18976Orientation.signs 6 0x748387b17081814081434031)) = box18976_14_gram8_run0 := by decide +kernel

private theorem box18976_14_gram8_run : box18976_14_gram6_right.bind (run row18976Orientation.signs 6 0x748387b17081814081434031) = box18976_14_gram8_run0 :=
  box18976_14_gram8_run0_eq

private def box18976_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram8_run0 0 0 4 5 (53850584784200) false).map Grid.toRows)
private def box18976_14_gram8_left : Option (Grid 12) := box18976_14_gram8_leftRows.map Grid.ofRows
private theorem box18976_14_gram8_left_eq : splitChild? row18976Orientation.signs box18976_14_gram8_run0 0 0 4 5 (53850584784200) false = box18976_14_gram8_left := by decide +kernel

private def box18976_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram8_run0 0 0 4 5 (53850584784200) true).map Grid.toRows)
private def box18976_14_gram8_right : Option (Grid 12) := box18976_14_gram8_rightRows.map Grid.ofRows
private theorem box18976_14_gram8_right_eq : splitChild? row18976Orientation.signs box18976_14_gram8_run0 0 0 4 5 (53850584784200) true = box18976_14_gram8_right := by decide +kernel

private def box18976_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram8_left.bind (run row18976Orientation.signs 15 0x74a575b495a470a3a4537453a051a354a154a4b5ba7575b4a45375415041))).map Grid.toRows)
private def box18976_14_gram9_run0 : Option (Grid 12) := box18976_14_gram9_run0Rows.map Grid.ofRows
private theorem box18976_14_gram9_run0_eq : (box18976_14_gram8_left.bind (run row18976Orientation.signs 15 0x74a575b495a470a3a4537453a051a354a154a4b5ba7575b4a45375415041)) = box18976_14_gram9_run0 := by decide +kernel

private theorem box18976_14_gram9_run : box18976_14_gram8_left.bind (run row18976Orientation.signs 15 0x74a575b495a470a3a4537453a051a354a154a4b5ba7575b4a45375415041) = box18976_14_gram9_run0 :=
  box18976_14_gram9_run0_eq

private def box18976_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram9_run0 0 0 3 4 (193782118188313) false).map Grid.toRows)
private def box18976_14_gram9_left : Option (Grid 12) := box18976_14_gram9_leftRows.map Grid.ofRows
private theorem box18976_14_gram9_left_eq : splitChild? row18976Orientation.signs box18976_14_gram9_run0 0 0 3 4 (193782118188313) false = box18976_14_gram9_left := by decide +kernel

private def box18976_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram9_run0 0 0 3 4 (193782118188313) true).map Grid.toRows)
private def box18976_14_gram9_right : Option (Grid 12) := box18976_14_gram9_rightRows.map Grid.ofRows
private theorem box18976_14_gram9_right_eq : splitChild? row18976Orientation.signs box18976_14_gram9_run0 0 0 3 4 (193782118188313) true = box18976_14_gram9_right := by decide +kernel

private def box18976_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram9_left.bind (run row18976Orientation.signs 6 0x64a9a654a453645365325341))).map Grid.toRows)
private def box18976_14_gram10_run0 : Option (Grid 12) := box18976_14_gram10_run0Rows.map Grid.ofRows
private theorem box18976_14_gram10_run0_eq : (box18976_14_gram9_left.bind (run row18976Orientation.signs 6 0x64a9a654a453645365325341)) = box18976_14_gram10_run0 := by decide +kernel

private theorem box18976_14_gram10_run : box18976_14_gram9_left.bind (run row18976Orientation.signs 6 0x64a9a654a453645365325341) = box18976_14_gram10_run0 :=
  box18976_14_gram10_run0_eq

def box18976_14_gram10 : Tree 12 := .close 6 0x64a9a654a453645365325341
private theorem box18976_14_gram10_checked : box18976_14_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box18976_14_gram10_run (by decide +kernel)

private def box18976_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram9_right.bind (run row18976Orientation.signs 30 0x43b8b3a7b4a5a495ba7575b495a475a4a35474839563a45365328740743053a774a575b470b4a3549354b0547483b073b34153417041403187407430))).map Grid.toRows)
private def box18976_14_gram11_run0 : Option (Grid 12) := box18976_14_gram11_run0Rows.map Grid.ofRows
private theorem box18976_14_gram11_run0_eq : (box18976_14_gram9_right.bind (run row18976Orientation.signs 30 0x43b8b3a7b4a5a495ba7575b495a475a4a35474839563a45365328740743053a774a575b470b4a3549354b0547483b073b34153417041403187407430)) = box18976_14_gram11_run0 := by decide +kernel

private theorem box18976_14_gram11_run : box18976_14_gram9_right.bind (run row18976Orientation.signs 30 0x43b8b3a7b4a5a495ba7575b495a475a4a35474839563a45365328740743053a774a575b470b4a3549354b0547483b073b34153417041403187407430) = box18976_14_gram11_run0 :=
  box18976_14_gram11_run0_eq

def box18976_14_gram11 : Tree 12 := .close 30 0x43b8b3a7b4a5a495ba7575b495a475a4a35474839563a45365328740743053a774a575b470b4a3549354b0547483b073b34153417041403187407430
private theorem box18976_14_gram11_checked : box18976_14_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box18976_14_gram11_run (by decide +kernel)

def box18976_14_gram9 : Tree 12 := .split 15 0x74a575b495a470a3a4537453a051a354a154a4b5ba7575b4a45375415041 3 4 (193782118188313) box18976_14_gram10 box18976_14_gram11
private theorem box18976_14_gram9_checked : box18976_14_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box18976_14_gram9_run box18976_14_gram9_left_eq box18976_14_gram9_right_eq box18976_14_gram10_checked box18976_14_gram11_checked

private theorem box18976_14_gram12_run : box18976_14_gram8_right.bind (run row18976Orientation.signs 0 0x0) = box18976_14_gram8_right :=
  run_from_zero row18976Orientation.signs 0 box18976_14_gram8_right

private def box18976_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram8_right 0 0 3 4 (193782118188313) false).map Grid.toRows)
private def box18976_14_gram12_left : Option (Grid 12) := box18976_14_gram12_leftRows.map Grid.ofRows
private theorem box18976_14_gram12_left_eq : splitChild? row18976Orientation.signs box18976_14_gram8_right 0 0 3 4 (193782118188313) false = box18976_14_gram12_left := by decide +kernel

private def box18976_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram8_right 0 0 3 4 (193782118188313) true).map Grid.toRows)
private def box18976_14_gram12_right : Option (Grid 12) := box18976_14_gram12_rightRows.map Grid.ofRows
private theorem box18976_14_gram12_right_eq : splitChild? row18976Orientation.signs box18976_14_gram8_right 0 0 3 4 (193782118188313) true = box18976_14_gram12_right := by decide +kernel

private def box18976_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram12_left.bind (run row18976Orientation.signs 17 0x63212130612032106184216381406320612061846084645381438043653253414031))).map Grid.toRows)
private def box18976_14_gram13_run0 : Option (Grid 12) := box18976_14_gram13_run0Rows.map Grid.ofRows
private theorem box18976_14_gram13_run0_eq : (box18976_14_gram12_left.bind (run row18976Orientation.signs 17 0x63212130612032106184216381406320612061846084645381438043653253414031)) = box18976_14_gram13_run0 := by decide +kernel

private theorem box18976_14_gram13_run : box18976_14_gram12_left.bind (run row18976Orientation.signs 17 0x63212130612032106184216381406320612061846084645381438043653253414031) = box18976_14_gram13_run0 :=
  box18976_14_gram13_run0_eq

def box18976_14_gram13 : Tree 12 := .close 17 0x63212130612032106184216381406320612061846084645381438043653253414031
private theorem box18976_14_gram13_checked : box18976_14_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box18976_14_gram13_run (by decide +kernel)

private def box18976_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram12_right.bind (run row18976Orientation.signs 24 0x632121306184816361323261213032106184216361328140213061203210618460846453215381438043653253414031))).map Grid.toRows)
private def box18976_14_gram14_run0 : Option (Grid 12) := box18976_14_gram14_run0Rows.map Grid.ofRows
private theorem box18976_14_gram14_run0_eq : (box18976_14_gram12_right.bind (run row18976Orientation.signs 24 0x632121306184816361323261213032106184216361328140213061203210618460846453215381438043653253414031)) = box18976_14_gram14_run0 := by decide +kernel

private theorem box18976_14_gram14_run : box18976_14_gram12_right.bind (run row18976Orientation.signs 24 0x632121306184816361323261213032106184216361328140213061203210618460846453215381438043653253414031) = box18976_14_gram14_run0 :=
  box18976_14_gram14_run0_eq

def box18976_14_gram14 : Tree 12 := .close 24 0x632121306184816361323261213032106184216361328140213061203210618460846453215381438043653253414031
private theorem box18976_14_gram14_checked : box18976_14_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box18976_14_gram14_run (by decide +kernel)

def box18976_14_gram12 : Tree 12 := .split 0 0x0 3 4 (193782118188313) box18976_14_gram13 box18976_14_gram14
private theorem box18976_14_gram12_checked : box18976_14_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box18976_14_gram12_run box18976_14_gram12_left_eq box18976_14_gram12_right_eq box18976_14_gram13_checked box18976_14_gram14_checked

def box18976_14_gram8 : Tree 12 := .split 6 0x748387b17081814081434031 4 5 (53850584784200) box18976_14_gram9 box18976_14_gram12
private theorem box18976_14_gram8_checked : box18976_14_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box18976_14_gram8_run box18976_14_gram8_left_eq box18976_14_gram8_right_eq box18976_14_gram9_checked box18976_14_gram12_checked

def box18976_14_gram6 : Tree 12 := .split 0 0x0 3 4 (178234814634120) box18976_14_gram7 box18976_14_gram8
private theorem box18976_14_gram6_checked : box18976_14_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box18976_14_gram6_run box18976_14_gram6_left_eq box18976_14_gram6_right_eq box18976_14_gram7_checked box18976_14_gram8_checked

private def box18976_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram5_right.bind (run row18976Orientation.signs 2 0x21535341))).map Grid.toRows)
private def box18976_14_gram15_run0 : Option (Grid 12) := box18976_14_gram15_run0Rows.map Grid.ofRows
private theorem box18976_14_gram15_run0_eq : (box18976_14_gram5_right.bind (run row18976Orientation.signs 2 0x21535341)) = box18976_14_gram15_run0 := by decide +kernel

private theorem box18976_14_gram15_run : box18976_14_gram5_right.bind (run row18976Orientation.signs 2 0x21535341) = box18976_14_gram15_run0 :=
  box18976_14_gram15_run0_eq

private def box18976_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram15_run0 0 0 3 4 (178234814634120) false).map Grid.toRows)
private def box18976_14_gram15_left : Option (Grid 12) := box18976_14_gram15_leftRows.map Grid.ofRows
private theorem box18976_14_gram15_left_eq : splitChild? row18976Orientation.signs box18976_14_gram15_run0 0 0 3 4 (178234814634120) false = box18976_14_gram15_left := by decide +kernel

private def box18976_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram15_run0 0 0 3 4 (178234814634120) true).map Grid.toRows)
private def box18976_14_gram15_right : Option (Grid 12) := box18976_14_gram15_rightRows.map Grid.ofRows
private theorem box18976_14_gram15_right_eq : splitChild? row18976Orientation.signs box18976_14_gram15_run0 0 0 3 4 (178234814634120) true = box18976_14_gram15_right := by decide +kernel

private def box18976_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram15_left.bind (run row18976Orientation.signs 29 0x61434362613232616431423163212130321042862163643182312130321061842153613281402130612032106084645321538143653253414031))).map Grid.toRows)
private def box18976_14_gram16_run0 : Option (Grid 12) := box18976_14_gram16_run0Rows.map Grid.ofRows
private theorem box18976_14_gram16_run0_eq : (box18976_14_gram15_left.bind (run row18976Orientation.signs 29 0x61434362613232616431423163212130321042862163643182312130321061842153613281402130612032106084645321538143653253414031)) = box18976_14_gram16_run0 := by decide +kernel

private theorem box18976_14_gram16_run : box18976_14_gram15_left.bind (run row18976Orientation.signs 29 0x61434362613232616431423163212130321042862163643182312130321061842153613281402130612032106084645321538143653253414031) = box18976_14_gram16_run0 :=
  box18976_14_gram16_run0_eq

def box18976_14_gram16 : Tree 12 := .close 29 0x61434362613232616431423163212130321042862163643182312130321061842153613281402130612032106084645321538143653253414031
private theorem box18976_14_gram16_checked : box18976_14_gram16.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box18976_14_gram16_run (by decide +kernel)

private def box18976_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram15_right.bind (run row18976Orientation.signs 32 0x653232616321532121506540213053205410321061846084814360324051643150212150814021304310321061848163613240515021215021306120321060846453215381436532534150414031502121303210))).map Grid.toRows)
private def box18976_14_gram17_run0 : Option (Grid 12) := box18976_14_gram17_run0Rows.map Grid.ofRows
private theorem box18976_14_gram17_run0_eq : (box18976_14_gram15_right.bind (run row18976Orientation.signs 32 0x653232616321532121506540213053205410321061846084814360324051643150212150814021304310321061848163613240515021215021306120321060846453215381436532534150414031502121303210)) = box18976_14_gram17_run0 := by decide +kernel

private def box18976_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram17_run0.bind (run row18976Orientation.signs 10 0x6532326163215321215065402130532054103210))).map Grid.toRows)
private def box18976_14_gram17_run32 : Option (Grid 12) := box18976_14_gram17_run32Rows.map Grid.ofRows
private theorem box18976_14_gram17_run32_eq : (box18976_14_gram17_run0.bind (run row18976Orientation.signs 10 0x6532326163215321215065402130532054103210)) = box18976_14_gram17_run32 := by decide +kernel

private theorem box18976_14_gram17_run : box18976_14_gram15_right.bind (run row18976Orientation.signs 42 0x653232616321532121506540213053205410321061846084814360324051643150212150814021304310321061848163613240515021215021306120321060846453215381436532534150414031502121303210) = box18976_14_gram17_run32 :=
  run_from_eq row18976Orientation.signs 32 10 0x653232616321532121506540213053205410321061846084814360324051643150212150814021304310321061848163613240515021215021306120321060846453215381436532534150414031502121303210 box18976_14_gram17_run0_eq (box18976_14_gram17_run32_eq)

def box18976_14_gram17 : Tree 12 := .close 42 0x653232616321532121506540213053205410321061846084814360324051643150212150814021304310321061848163613240515021215021306120321060846453215381436532534150414031502121303210
private theorem box18976_14_gram17_checked : box18976_14_gram17.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box18976_14_gram17_run (by decide +kernel)

def box18976_14_gram15 : Tree 12 := .split 2 0x21535341 3 4 (178234814634120) box18976_14_gram16 box18976_14_gram17
private theorem box18976_14_gram15_checked : box18976_14_gram15.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box18976_14_gram15_run box18976_14_gram15_left_eq box18976_14_gram15_right_eq box18976_14_gram16_checked box18976_14_gram17_checked

def box18976_14_gram5 : Tree 12 := .split 0 0x0 4 5 (74983650737726) box18976_14_gram6 box18976_14_gram15
private theorem box18976_14_gram5_checked : box18976_14_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_14_gram5_run box18976_14_gram5_left_eq box18976_14_gram5_right_eq box18976_14_gram6_checked box18976_14_gram15_checked

def box18976_14_gram1 : Tree 12 := .split 19 0x2130321021536032213032102153213032102153213032102153213032102153435121303210 3 4 (147140207525735) box18976_14_gram2 box18976_14_gram5
private theorem box18976_14_gram1_checked : box18976_14_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_14_gram1_run box18976_14_gram1_left_eq box18976_14_gram1_right_eq box18976_14_gram2_checked box18976_14_gram5_checked

private def box18976_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram0_right.bind (run row18976Orientation.signs 32 0x425321534051502154802130431032102153405150315021548021303210615321534051534150315021548021303210215361524051534150215480213032102153405153415031502154802130321021536532534150215480213032104385215342514051502121303210))).map Grid.toRows)
private def box18976_14_gram18_run0 : Option (Grid 12) := box18976_14_gram18_run0Rows.map Grid.ofRows
private theorem box18976_14_gram18_run0_eq : (box18976_14_gram0_right.bind (run row18976Orientation.signs 32 0x425321534051502154802130431032102153405150315021548021303210615321534051534150315021548021303210215361524051534150215480213032102153405153415031502154802130321021536532534150215480213032104385215342514051502121303210)) = box18976_14_gram18_run0 := by decide +kernel

private def box18976_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram18_run0.bind (run row18976Orientation.signs 22 0x4253215340515021548021304310321021534051503150215480213032106153215340515341503150215480))).map Grid.toRows)
private def box18976_14_gram18_run32 : Option (Grid 12) := box18976_14_gram18_run32Rows.map Grid.ofRows
private theorem box18976_14_gram18_run32_eq : (box18976_14_gram18_run0.bind (run row18976Orientation.signs 22 0x4253215340515021548021304310321021534051503150215480213032106153215340515341503150215480)) = box18976_14_gram18_run32 := by decide +kernel

private theorem box18976_14_gram18_run : box18976_14_gram0_right.bind (run row18976Orientation.signs 54 0x425321534051502154802130431032102153405150315021548021303210615321534051534150315021548021303210215361524051534150215480213032102153405153415031502154802130321021536532534150215480213032104385215342514051502121303210) = box18976_14_gram18_run32 :=
  run_from_eq row18976Orientation.signs 32 22 0x425321534051502154802130431032102153405150315021548021303210615321534051534150315021548021303210215361524051534150215480213032102153405153415031502154802130321021536532534150215480213032104385215342514051502121303210 box18976_14_gram18_run0_eq (box18976_14_gram18_run32_eq)

private def box18976_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram18_run32 0 0 3 4 (142655578548373) false).map Grid.toRows)
private def box18976_14_gram18_left : Option (Grid 12) := box18976_14_gram18_leftRows.map Grid.ofRows
private theorem box18976_14_gram18_left_eq : splitChild? row18976Orientation.signs box18976_14_gram18_run32 0 0 3 4 (142655578548373) false = box18976_14_gram18_left := by decide +kernel

private def box18976_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram18_run32 0 0 3 4 (142655578548373) true).map Grid.toRows)
private def box18976_14_gram18_right : Option (Grid 12) := box18976_14_gram18_rightRows.map Grid.ofRows
private theorem box18976_14_gram18_right_eq : splitChild? row18976Orientation.signs box18976_14_gram18_run32 0 0 3 4 (142655578548373) true = box18976_14_gram18_right := by decide +kernel

private def box18976_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram18_left.bind (run row18976Orientation.signs 1 0x4231))).map Grid.toRows)
private def box18976_14_gram19_run0 : Option (Grid 12) := box18976_14_gram19_run0Rows.map Grid.ofRows
private theorem box18976_14_gram19_run0_eq : (box18976_14_gram18_left.bind (run row18976Orientation.signs 1 0x4231)) = box18976_14_gram19_run0 := by decide +kernel

private theorem box18976_14_gram19_run : box18976_14_gram18_left.bind (run row18976Orientation.signs 1 0x4231) = box18976_14_gram19_run0 :=
  box18976_14_gram19_run0_eq

private def box18976_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram19_run0 0 0 4 5 (145486048182624) false).map Grid.toRows)
private def box18976_14_gram19_left : Option (Grid 12) := box18976_14_gram19_leftRows.map Grid.ofRows
private theorem box18976_14_gram19_left_eq : splitChild? row18976Orientation.signs box18976_14_gram19_run0 0 0 4 5 (145486048182624) false = box18976_14_gram19_left := by decide +kernel

private def box18976_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram19_run0 0 0 4 5 (145486048182624) true).map Grid.toRows)
private def box18976_14_gram19_right : Option (Grid 12) := box18976_14_gram19_rightRows.map Grid.ofRows
private theorem box18976_14_gram19_right_eq : splitChild? row18976Orientation.signs box18976_14_gram19_run0 0 0 4 5 (145486048182624) true = box18976_14_gram19_right := by decide +kernel

private def box18976_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram19_left.bind (run row18976Orientation.signs 11 0x21303210618464312153814361325341438581545341))).map Grid.toRows)
private def box18976_14_gram20_run0 : Option (Grid 12) := box18976_14_gram20_run0Rows.map Grid.ofRows
private theorem box18976_14_gram20_run0_eq : (box18976_14_gram19_left.bind (run row18976Orientation.signs 11 0x21303210618464312153814361325341438581545341)) = box18976_14_gram20_run0 := by decide +kernel

private theorem box18976_14_gram20_run : box18976_14_gram19_left.bind (run row18976Orientation.signs 11 0x21303210618464312153814361325341438581545341) = box18976_14_gram20_run0 :=
  box18976_14_gram20_run0_eq

private def box18976_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram20_run0 0 0 3 4 (120784417481678) false).map Grid.toRows)
private def box18976_14_gram20_left : Option (Grid 12) := box18976_14_gram20_leftRows.map Grid.ofRows
private theorem box18976_14_gram20_left_eq : splitChild? row18976Orientation.signs box18976_14_gram20_run0 0 0 3 4 (120784417481678) false = box18976_14_gram20_left := by decide +kernel

private def box18976_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_14_gram20_run0 0 0 3 4 (120784417481678) true).map Grid.toRows)
private def box18976_14_gram20_right : Option (Grid 12) := box18976_14_gram20_rightRows.map Grid.ofRows
private theorem box18976_14_gram20_right_eq : splitChild? row18976Orientation.signs box18976_14_gram20_run0 0 0 3 4 (120784417481678) true = box18976_14_gram20_right := by decide +kernel

private def box18976_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram20_left.bind (run row18976Orientation.signs 32 0x61434362634264326132326142316321426021306120321061846084216380436432603242314031324021306320321043856184608442636453215381438043653253414231403121303210))).map Grid.toRows)
private def box18976_14_gram21_run0 : Option (Grid 12) := box18976_14_gram21_run0Rows.map Grid.ofRows
private theorem box18976_14_gram21_run0_eq : (box18976_14_gram20_left.bind (run row18976Orientation.signs 32 0x61434362634264326132326142316321426021306120321061846084216380436432603242314031324021306320321043856184608442636453215381438043653253414231403121303210)) = box18976_14_gram21_run0 := by decide +kernel

private def box18976_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram21_run0.bind (run row18976Orientation.signs 6 0x614343626342643261323261))).map Grid.toRows)
private def box18976_14_gram21_run32 : Option (Grid 12) := box18976_14_gram21_run32Rows.map Grid.ofRows
private theorem box18976_14_gram21_run32_eq : (box18976_14_gram21_run0.bind (run row18976Orientation.signs 6 0x614343626342643261323261)) = box18976_14_gram21_run32 := by decide +kernel

private theorem box18976_14_gram21_run : box18976_14_gram20_left.bind (run row18976Orientation.signs 38 0x61434362634264326132326142316321426021306120321061846084216380436432603242314031324021306320321043856184608442636453215381438043653253414231403121303210) = box18976_14_gram21_run32 :=
  run_from_eq row18976Orientation.signs 32 6 0x61434362634264326132326142316321426021306120321061846084216380436432603242314031324021306320321043856184608442636453215381438043653253414231403121303210 box18976_14_gram21_run0_eq (box18976_14_gram21_run32_eq)

def box18976_14_gram21 : Tree 12 := .close 38 0x61434362634264326132326142316321426021306120321061846084216380436432603242314031324021306320321043856184608442636453215381438043653253414231403121303210
private theorem box18976_14_gram21_checked : box18976_14_gram21.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box18976_14_gram21_run (by decide +kernel)

private def box18976_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram20_right.bind (run row18976Orientation.signs 15 0x602121602130612032106184608421538143804360323251534164314031))).map Grid.toRows)
private def box18976_14_gram22_run0 : Option (Grid 12) := box18976_14_gram22_run0Rows.map Grid.ofRows
private theorem box18976_14_gram22_run0_eq : (box18976_14_gram20_right.bind (run row18976Orientation.signs 15 0x602121602130612032106184608421538143804360323251534164314031)) = box18976_14_gram22_run0 := by decide +kernel

private theorem box18976_14_gram22_run : box18976_14_gram20_right.bind (run row18976Orientation.signs 15 0x602121602130612032106184608421538143804360323251534164314031) = box18976_14_gram22_run0 :=
  box18976_14_gram22_run0_eq

def box18976_14_gram22 : Tree 12 := .close 15 0x602121602130612032106184608421538143804360323251534164314031
private theorem box18976_14_gram22_checked : box18976_14_gram22.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box18976_14_gram22_run (by decide +kernel)

def box18976_14_gram20 : Tree 12 := .split 11 0x21303210618464312153814361325341438581545341 3 4 (120784417481678) box18976_14_gram21 box18976_14_gram22
private theorem box18976_14_gram20_checked : box18976_14_gram20.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box18976_14_gram20_run box18976_14_gram20_left_eq box18976_14_gram20_right_eq box18976_14_gram21_checked box18976_14_gram22_checked

private def box18976_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram19_right.bind (run row18976Orientation.signs 1 0xb254))).map Grid.toRows)
private def box18976_14_gram23_run0 : Option (Grid 12) := box18976_14_gram23_run0Rows.map Grid.ofRows
private theorem box18976_14_gram23_run0_eq : (box18976_14_gram19_right.bind (run row18976Orientation.signs 1 0xb254)) = box18976_14_gram23_run0 := by decide +kernel

private theorem box18976_14_gram23_run : box18976_14_gram19_right.bind (run row18976Orientation.signs 1 0xb254) = box18976_14_gram23_run0 :=
  box18976_14_gram23_run0_eq

def box18976_14_gram23 : Tree 12 := .close 1 0xb254
private theorem box18976_14_gram23_checked : box18976_14_gram23.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box18976_14_gram23_run (by decide +kernel)

def box18976_14_gram19 : Tree 12 := .split 1 0x4231 4 5 (145486048182624) box18976_14_gram20 box18976_14_gram23
private theorem box18976_14_gram19_checked : box18976_14_gram19.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box18976_14_gram19_run box18976_14_gram19_left_eq box18976_14_gram19_right_eq box18976_14_gram20_checked box18976_14_gram23_checked

private def box18976_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_14_gram18_right.bind (run row18976Orientation.signs 15 0x326432546453425343525342653254323251534142315480213043103210))).map Grid.toRows)
private def box18976_14_gram24_run0 : Option (Grid 12) := box18976_14_gram24_run0Rows.map Grid.ofRows
private theorem box18976_14_gram24_run0_eq : (box18976_14_gram18_right.bind (run row18976Orientation.signs 15 0x326432546453425343525342653254323251534142315480213043103210)) = box18976_14_gram24_run0 := by decide +kernel

private theorem box18976_14_gram24_run : box18976_14_gram18_right.bind (run row18976Orientation.signs 15 0x326432546453425343525342653254323251534142315480213043103210) = box18976_14_gram24_run0 :=
  box18976_14_gram24_run0_eq

def box18976_14_gram24 : Tree 12 := .close 15 0x326432546453425343525342653254323251534142315480213043103210
private theorem box18976_14_gram24_checked : box18976_14_gram24.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box18976_14_gram24_run (by decide +kernel)

def box18976_14_gram18 : Tree 12 := .split 54 0x425321534051502154802130431032102153405150315021548021303210615321534051534150315021548021303210215361524051534150215480213032102153405153415031502154802130321021536532534150215480213032104385215342514051502121303210 3 4 (142655578548373) box18976_14_gram19 box18976_14_gram24
private theorem box18976_14_gram18_checked : box18976_14_gram18.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_14_gram18_run box18976_14_gram18_left_eq box18976_14_gram18_right_eq box18976_14_gram19_checked box18976_14_gram24_checked

def box18976_14_gram0 : Tree 12 := .split 14 0x215321303210215321303210215321303210215365a254b121303210 4 5 (117249782644779) box18976_14_gram1 box18976_14_gram18
private theorem box18976_14_gram0_checked : box18976_14_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_14_start = true :=
  Tree.checkToFrom_split_eq box18976_14_gram0_run box18976_14_gram0_left_eq box18976_14_gram0_right_eq box18976_14_gram1_checked box18976_14_gram18_checked

def box18976_14 : CoherenceTree 12 := .box box18976_14_gram0

theorem box18976_14_checked : box18976_14.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box18976_14_gram0)
    box18976_14_start_eq box18976_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
