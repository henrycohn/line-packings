module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35034Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35034Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35034 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35034_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35034Pattern row35034Cuts (198516384590305, 198946249656300)))).map Grid.toRows)
private def box35034_10_start : Option (Grid 11) := box35034_10_startRows.map Grid.ofRows
private theorem box35034_10_start_eq : (some (angleStart row35034Pattern row35034Cuts (198516384590305, 198946249656300))) = box35034_10_start := by decide +kernel

private def box35034_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_start.bind (run row35034Orientation.signs 5 0x50213210439021509140))).map Grid.toRows)
private def box35034_10_gram0_run0 : Option (Grid 11) := box35034_10_gram0_run0Rows.map Grid.ofRows
private theorem box35034_10_gram0_run0_eq : (box35034_10_start.bind (run row35034Orientation.signs 5 0x50213210439021509140)) = box35034_10_gram0_run0 := by decide +kernel

private theorem box35034_10_gram0_run : box35034_10_start.bind (run row35034Orientation.signs 5 0x50213210439021509140) = box35034_10_gram0_run0 :=
  box35034_10_gram0_run0_eq

private def box35034_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram0_run0 0 0 1 7 (-98743659251047) false).map Grid.toRows)
private def box35034_10_gram0_left : Option (Grid 11) := box35034_10_gram0_leftRows.map Grid.ofRows
private theorem box35034_10_gram0_left_eq : splitChild? row35034Orientation.signs box35034_10_gram0_run0 0 0 1 7 (-98743659251047) false = box35034_10_gram0_left := by decide +kernel

private def box35034_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram0_run0 0 0 1 7 (-98743659251047) true).map Grid.toRows)
private def box35034_10_gram0_right : Option (Grid 11) := box35034_10_gram0_rightRows.map Grid.ofRows
private theorem box35034_10_gram0_right_eq : splitChild? row35034Orientation.signs box35034_10_gram0_run0 0 0 1 7 (-98743659251047) true = box35034_10_gram0_right := by decide +kernel

private def box35034_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram0_left.bind (run row35034Orientation.signs 1 0x9174))).map Grid.toRows)
private def box35034_10_gram1_run0 : Option (Grid 11) := box35034_10_gram1_run0Rows.map Grid.ofRows
private theorem box35034_10_gram1_run0_eq : (box35034_10_gram0_left.bind (run row35034Orientation.signs 1 0x9174)) = box35034_10_gram1_run0 := by decide +kernel

private theorem box35034_10_gram1_run : box35034_10_gram0_left.bind (run row35034Orientation.signs 1 0x9174) = box35034_10_gram1_run0 :=
  box35034_10_gram1_run0_eq

private def box35034_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram1_run0 0 0 3 7 (83649066281196) false).map Grid.toRows)
private def box35034_10_gram1_left : Option (Grid 11) := box35034_10_gram1_leftRows.map Grid.ofRows
private theorem box35034_10_gram1_left_eq : splitChild? row35034Orientation.signs box35034_10_gram1_run0 0 0 3 7 (83649066281196) false = box35034_10_gram1_left := by decide +kernel

private def box35034_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram1_run0 0 0 3 7 (83649066281196) true).map Grid.toRows)
private def box35034_10_gram1_right : Option (Grid 11) := box35034_10_gram1_rightRows.map Grid.ofRows
private theorem box35034_10_gram1_right_eq : splitChild? row35034Orientation.signs box35034_10_gram1_run0 0 0 3 7 (83649066281196) true = box35034_10_gram1_right := by decide +kernel

private theorem box35034_10_gram2_run : box35034_10_gram1_left.bind (run row35034Orientation.signs 0 0x0) = box35034_10_gram1_left :=
  run_from_zero row35034Orientation.signs 0 box35034_10_gram1_left

private def box35034_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram1_left 0 0 1 7 (-148844954453674) false).map Grid.toRows)
private def box35034_10_gram2_left : Option (Grid 11) := box35034_10_gram2_leftRows.map Grid.ofRows
private theorem box35034_10_gram2_left_eq : splitChild? row35034Orientation.signs box35034_10_gram1_left 0 0 1 7 (-148844954453674) false = box35034_10_gram2_left := by decide +kernel

private def box35034_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram1_left 0 0 1 7 (-148844954453674) true).map Grid.toRows)
private def box35034_10_gram2_right : Option (Grid 11) := box35034_10_gram2_rightRows.map Grid.ofRows
private theorem box35034_10_gram2_right_eq : splitChild? row35034Orientation.signs box35034_10_gram1_left 0 0 1 7 (-148844954453674) true = box35034_10_gram2_right := by decide +kernel

private def box35034_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram2_left.bind (run row35034Orientation.signs 8 0x21303210a175a78121303210213032108271a751a45195412130a175a78154713271))).map Grid.toRows)
private def box35034_10_gram3_run0 : Option (Grid 11) := box35034_10_gram3_run0Rows.map Grid.ofRows
private theorem box35034_10_gram3_run0_eq : (box35034_10_gram2_left.bind (run row35034Orientation.signs 8 0x21303210a175a78121303210213032108271a751a45195412130a175a78154713271)) = box35034_10_gram3_run0 := by decide +kernel

private def box35034_10_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram3_run0.bind (run row35034Orientation.signs 8 0x21303210a175a78121303210213032108271))).map Grid.toRows)
private def box35034_10_gram3_run8 : Option (Grid 11) := box35034_10_gram3_run8Rows.map Grid.ofRows
private theorem box35034_10_gram3_run8_eq : (box35034_10_gram3_run0.bind (run row35034Orientation.signs 8 0x21303210a175a78121303210213032108271)) = box35034_10_gram3_run8 := by decide +kernel

private def box35034_10_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram3_run8.bind (run row35034Orientation.signs 1 0x2130))).map Grid.toRows)
private def box35034_10_gram3_run16 : Option (Grid 11) := box35034_10_gram3_run16Rows.map Grid.ofRows
private theorem box35034_10_gram3_run16_eq : (box35034_10_gram3_run8.bind (run row35034Orientation.signs 1 0x2130)) = box35034_10_gram3_run16 := by decide +kernel

private theorem box35034_10_gram3_run : box35034_10_gram2_left.bind (run row35034Orientation.signs 17 0x21303210a175a78121303210213032108271a751a45195412130a175a78154713271) = box35034_10_gram3_run16 :=
  run_from_eq row35034Orientation.signs 8 9 0x21303210a175a78121303210213032108271a751a45195412130a175a78154713271 box35034_10_gram3_run0_eq (run_from_eq row35034Orientation.signs 8 1 0x21303210a175a78121303210213032108271 box35034_10_gram3_run8_eq (box35034_10_gram3_run16_eq))

private def box35034_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram3_run16 0 0 3 7 (41095067563495) false).map Grid.toRows)
private def box35034_10_gram3_left : Option (Grid 11) := box35034_10_gram3_leftRows.map Grid.ofRows
private theorem box35034_10_gram3_left_eq : splitChild? row35034Orientation.signs box35034_10_gram3_run16 0 0 3 7 (41095067563495) false = box35034_10_gram3_left := by decide +kernel

private def box35034_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram3_run16 0 0 3 7 (41095067563495) true).map Grid.toRows)
private def box35034_10_gram3_right : Option (Grid 11) := box35034_10_gram3_rightRows.map Grid.ofRows
private theorem box35034_10_gram3_right_eq : splitChild? row35034Orientation.signs box35034_10_gram3_run16 0 0 3 7 (41095067563495) true = box35034_10_gram3_right := by decide +kernel

private def box35034_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram3_left.bind (run row35034Orientation.signs 8 0x6497974086219840a175619491749073a481a7519740a17595735273a7517031))).map Grid.toRows)
private def box35034_10_gram4_run0 : Option (Grid 11) := box35034_10_gram4_run0Rows.map Grid.ofRows
private theorem box35034_10_gram4_run0_eq : (box35034_10_gram3_left.bind (run row35034Orientation.signs 8 0x6497974086219840a175619491749073a481a7519740a17595735273a7517031)) = box35034_10_gram4_run0 := by decide +kernel

private def box35034_10_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram4_run0.bind (run row35034Orientation.signs 8 0x6497974086219840a175619491749073))).map Grid.toRows)
private def box35034_10_gram4_run8 : Option (Grid 11) := box35034_10_gram4_run8Rows.map Grid.ofRows
private theorem box35034_10_gram4_run8_eq : (box35034_10_gram4_run0.bind (run row35034Orientation.signs 8 0x6497974086219840a175619491749073)) = box35034_10_gram4_run8 := by decide +kernel

private theorem box35034_10_gram4_run : box35034_10_gram3_left.bind (run row35034Orientation.signs 16 0x6497974086219840a175619491749073a481a7519740a17595735273a7517031) = box35034_10_gram4_run8 :=
  run_from_eq row35034Orientation.signs 8 8 0x6497974086219840a175619491749073a481a7519740a17595735273a7517031 box35034_10_gram4_run0_eq (box35034_10_gram4_run8_eq)

private def box35034_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram4_run8 0 0 1 7 (-173895602054987) false).map Grid.toRows)
private def box35034_10_gram4_left : Option (Grid 11) := box35034_10_gram4_leftRows.map Grid.ofRows
private theorem box35034_10_gram4_left_eq : splitChild? row35034Orientation.signs box35034_10_gram4_run8 0 0 1 7 (-173895602054987) false = box35034_10_gram4_left := by decide +kernel

private def box35034_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram4_run8 0 0 1 7 (-173895602054987) true).map Grid.toRows)
private def box35034_10_gram4_right : Option (Grid 11) := box35034_10_gram4_rightRows.map Grid.ofRows
private theorem box35034_10_gram4_right_eq : splitChild? row35034Orientation.signs box35034_10_gram4_run8 0 0 1 7 (-173895602054987) true = box35034_10_gram4_right := by decide +kernel

private def box35034_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram4_left.bind (run row35034Orientation.signs 8 0xa741a721a490a97097407130a21070a5a175a094a983a083907380735073a452a352a052a781a2815471827132718071a7517031))).map Grid.toRows)
private def box35034_10_gram5_run0 : Option (Grid 11) := box35034_10_gram5_run0Rows.map Grid.ofRows
private theorem box35034_10_gram5_run0_eq : (box35034_10_gram4_left.bind (run row35034Orientation.signs 8 0xa741a721a490a97097407130a21070a5a175a094a983a083907380735073a452a352a052a781a2815471827132718071a7517031)) = box35034_10_gram5_run0 := by decide +kernel

private def box35034_10_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram5_run0.bind (run row35034Orientation.signs 8 0xa741a721a490a97097407130a21070a5a175a094a983a083907380735073a452a352a052))).map Grid.toRows)
private def box35034_10_gram5_run8 : Option (Grid 11) := box35034_10_gram5_run8Rows.map Grid.ofRows
private theorem box35034_10_gram5_run8_eq : (box35034_10_gram5_run0.bind (run row35034Orientation.signs 8 0xa741a721a490a97097407130a21070a5a175a094a983a083907380735073a452a352a052)) = box35034_10_gram5_run8 := by decide +kernel

private def box35034_10_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram5_run8.bind (run row35034Orientation.signs 8 0xa741a721a490a97097407130a21070a5a175a094))).map Grid.toRows)
private def box35034_10_gram5_run16 : Option (Grid 11) := box35034_10_gram5_run16Rows.map Grid.ofRows
private theorem box35034_10_gram5_run16_eq : (box35034_10_gram5_run8.bind (run row35034Orientation.signs 8 0xa741a721a490a97097407130a21070a5a175a094)) = box35034_10_gram5_run16 := by decide +kernel

private def box35034_10_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram5_run16.bind (run row35034Orientation.signs 2 0xa741a721))).map Grid.toRows)
private def box35034_10_gram5_run24 : Option (Grid 11) := box35034_10_gram5_run24Rows.map Grid.ofRows
private theorem box35034_10_gram5_run24_eq : (box35034_10_gram5_run16.bind (run row35034Orientation.signs 2 0xa741a721)) = box35034_10_gram5_run24 := by decide +kernel

private theorem box35034_10_gram5_run : box35034_10_gram4_left.bind (run row35034Orientation.signs 26 0xa741a721a490a97097407130a21070a5a175a094a983a083907380735073a452a352a052a781a2815471827132718071a7517031) = box35034_10_gram5_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0xa741a721a490a97097407130a21070a5a175a094a983a083907380735073a452a352a052a781a2815471827132718071a7517031 box35034_10_gram5_run0_eq (run_from_eq row35034Orientation.signs 8 10 0xa741a721a490a97097407130a21070a5a175a094a983a083907380735073a452a352a052 box35034_10_gram5_run8_eq (run_from_eq row35034Orientation.signs 8 2 0xa741a721a490a97097407130a21070a5a175a094 box35034_10_gram5_run16_eq (box35034_10_gram5_run24_eq)))

def box35034_10_gram5 : Tree 11 := .close 26 0xa741a721a490a97097407130a21070a5a175a094a983a083907380735073a452a352a052a781a2815471827132718071a7517031
private theorem box35034_10_gram5_checked : box35034_10_gram5.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram5_run (by decide +kernel)

private def box35034_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram4_right.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197a296a17561949174927390737692a981a781a971a75140518541504150219740a17592739173617390735471a7517031))).map Grid.toRows)
private def box35034_10_gram6_run0 : Option (Grid 11) := box35034_10_gram6_run0Rows.map Grid.ofRows
private theorem box35034_10_gram6_run0_eq : (box35034_10_gram4_right.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197a296a17561949174927390737692a981a781a971a75140518541504150219740a17592739173617390735471a7517031)) = box35034_10_gram6_run0 := by decide +kernel

private def box35034_10_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram6_run0.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197a296a17561949174927390737692a981a781a971a75140518541504150219740))).map Grid.toRows)
private def box35034_10_gram6_run8 : Option (Grid 11) := box35034_10_gram6_run8Rows.map Grid.ofRows
private theorem box35034_10_gram6_run8_eq : (box35034_10_gram6_run0.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197a296a17561949174927390737692a981a781a971a75140518541504150219740)) = box35034_10_gram6_run8 := by decide +kernel

private def box35034_10_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram6_run8.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197a296a17561949174927390737692a981))).map Grid.toRows)
private def box35034_10_gram6_run16 : Option (Grid 11) := box35034_10_gram6_run16Rows.map Grid.ofRows
private theorem box35034_10_gram6_run16_eq : (box35034_10_gram6_run8.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197a296a17561949174927390737692a981)) = box35034_10_gram6_run16 := by decide +kernel

private def box35034_10_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram6_run16.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197))).map Grid.toRows)
private def box35034_10_gram6_run24 : Option (Grid 11) := box35034_10_gram6_run24Rows.map Grid.ofRows
private theorem box35034_10_gram6_run24_eq : (box35034_10_gram6_run16.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197)) = box35034_10_gram6_run24 := by decide +kernel

private def box35034_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram6_run24.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175))).map Grid.toRows)
private def box35034_10_gram6_run32 : Option (Grid 11) := box35034_10_gram6_run32Rows.map Grid.ofRows
private theorem box35034_10_gram6_run32_eq : (box35034_10_gram6_run24.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175)) = box35034_10_gram6_run32 := by decide +kernel

private def box35034_10_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram6_run32.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a981))).map Grid.toRows)
private def box35034_10_gram6_run40 : Option (Grid 11) := box35034_10_gram6_run40Rows.map Grid.ofRows
private theorem box35034_10_gram6_run40_eq : (box35034_10_gram6_run32.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a981)) = box35034_10_gram6_run40 := by decide +kernel

private def box35034_10_gram6_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram6_run40.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a6))).map Grid.toRows)
private def box35034_10_gram6_run48 : Option (Grid 11) := box35034_10_gram6_run48Rows.map Grid.ofRows
private theorem box35034_10_gram6_run48_eq : (box35034_10_gram6_run40.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a6)) = box35034_10_gram6_run48 := by decide +kernel

private def box35034_10_gram6_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram6_run48.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a2969276))).map Grid.toRows)
private def box35034_10_gram6_run56 : Option (Grid 11) := box35034_10_gram6_run56Rows.map Grid.ofRows
private theorem box35034_10_gram6_run56_eq : (box35034_10_gram6_run48.bind (run row35034Orientation.signs 8 0x9054549395a2a962956292a6a2969276)) = box35034_10_gram6_run56 := by decide +kernel

private theorem box35034_10_gram6_run : box35034_10_gram4_right.bind (run row35034Orientation.signs 64 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197a296a17561949174927390737692a981a781a971a75140518541504150219740a17592739173617390735471a7517031) = box35034_10_gram6_run56 :=
  run_from_eq row35034Orientation.signs 8 56 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197a296a17561949174927390737692a981a781a971a75140518541504150219740a17592739173617390735471a7517031 box35034_10_gram6_run0_eq (run_from_eq row35034Orientation.signs 8 48 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197a296a17561949174927390737692a981a781a971a75140518541504150219740 box35034_10_gram6_run8_eq (run_from_eq row35034Orientation.signs 8 40 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197a296a17561949174927390737692a981 box35034_10_gram6_run16_eq (run_from_eq row35034Orientation.signs 8 32 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197 box35034_10_gram6_run24_eq (run_from_eq row35034Orientation.signs 8 24 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175 box35034_10_gram6_run32_eq (run_from_eq row35034Orientation.signs 8 16 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a981 box35034_10_gram6_run40_eq (run_from_eq row35034Orientation.signs 8 8 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a6 box35034_10_gram6_run48_eq (box35034_10_gram6_run56_eq)))))))

def box35034_10_gram6 : Tree 11 := .close 64 0x9054549395a2a962956292a6a296927692a5527365a27692a9523210219795a692a6a29692a56584527365a286a1a9814350984095403210219792a6a296a175618486a192a1a981a751974064972197a296a17561949174927390737692a981a781a971a75140518541504150219740a17592739173617390735471a7517031
private theorem box35034_10_gram6_checked : box35034_10_gram6.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram6_run (by decide +kernel)

def box35034_10_gram4 : Tree 11 := .split 16 0x6497974086219840a175619491749073a481a7519740a17595735273a7517031 1 7 (-173895602054987) box35034_10_gram5 box35034_10_gram6
private theorem box35034_10_gram4_checked : box35034_10_gram4.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram4_run box35034_10_gram4_left_eq box35034_10_gram4_right_eq box35034_10_gram5_checked box35034_10_gram6_checked

private def box35034_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram3_right.bind (run row35034Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box35034_10_gram7_run0 : Option (Grid 11) := box35034_10_gram7_run0Rows.map Grid.ofRows
private theorem box35034_10_gram7_run0_eq : (box35034_10_gram3_right.bind (run row35034Orientation.signs 2 0x31203271)) = box35034_10_gram7_run0 := by decide +kernel

private theorem box35034_10_gram7_run : box35034_10_gram3_right.bind (run row35034Orientation.signs 2 0x31203271) = box35034_10_gram7_run0 :=
  box35034_10_gram7_run0_eq

def box35034_10_gram7 : Tree 11 := .close 2 0x31203271
private theorem box35034_10_gram7_checked : box35034_10_gram7.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram7_run (by decide +kernel)

def box35034_10_gram3 : Tree 11 := .split 17 0x21303210a175a78121303210213032108271a751a45195412130a175a78154713271 3 7 (41095067563495) box35034_10_gram4 box35034_10_gram7
private theorem box35034_10_gram3_checked : box35034_10_gram3.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram3_run box35034_10_gram3_left_eq box35034_10_gram3_right_eq box35034_10_gram4_checked box35034_10_gram7_checked

private def box35034_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741))).map Grid.toRows)
private def box35034_10_gram8_run0 : Option (Grid 11) := box35034_10_gram8_run0Rows.map Grid.ofRows
private theorem box35034_10_gram8_run0_eq : (box35034_10_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741)) = box35034_10_gram8_run0 := by decide +kernel

private theorem box35034_10_gram8_run : box35034_10_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741) = box35034_10_gram8_run0 :=
  box35034_10_gram8_run0_eq

private def box35034_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram8_run0 0 0 3 7 (41095067563495) false).map Grid.toRows)
private def box35034_10_gram8_left : Option (Grid 11) := box35034_10_gram8_leftRows.map Grid.ofRows
private theorem box35034_10_gram8_left_eq : splitChild? row35034Orientation.signs box35034_10_gram8_run0 0 0 3 7 (41095067563495) false = box35034_10_gram8_left := by decide +kernel

private def box35034_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram8_run0 0 0 3 7 (41095067563495) true).map Grid.toRows)
private def box35034_10_gram8_right : Option (Grid 11) := box35034_10_gram8_rightRows.map Grid.ofRows
private theorem box35034_10_gram8_right_eq : splitChild? row35034Orientation.signs box35034_10_gram8_run0 0 0 3 7 (41095067563495) true = box35034_10_gram8_right := by decide +kernel

private def box35034_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram8_left.bind (run row35034Orientation.signs 1 0x4375))).map Grid.toRows)
private def box35034_10_gram9_run0 : Option (Grid 11) := box35034_10_gram9_run0Rows.map Grid.ofRows
private theorem box35034_10_gram9_run0_eq : (box35034_10_gram8_left.bind (run row35034Orientation.signs 1 0x4375)) = box35034_10_gram9_run0 := by decide +kernel

private theorem box35034_10_gram9_run : box35034_10_gram8_left.bind (run row35034Orientation.signs 1 0x4375) = box35034_10_gram9_run0 :=
  box35034_10_gram9_run0_eq

private def box35034_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram9_run0 0 0 1 7 (-123794306852361) false).map Grid.toRows)
private def box35034_10_gram9_left : Option (Grid 11) := box35034_10_gram9_leftRows.map Grid.ofRows
private theorem box35034_10_gram9_left_eq : splitChild? row35034Orientation.signs box35034_10_gram9_run0 0 0 1 7 (-123794306852361) false = box35034_10_gram9_left := by decide +kernel

private def box35034_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram9_run0 0 0 1 7 (-123794306852361) true).map Grid.toRows)
private def box35034_10_gram9_right : Option (Grid 11) := box35034_10_gram9_rightRows.map Grid.ofRows
private theorem box35034_10_gram9_right_eq : splitChild? row35034Orientation.signs box35034_10_gram9_run0 0 0 1 7 (-123794306852361) true = box35034_10_gram9_right := by decide +kernel

private def box35034_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram9_left.bind (run row35034Orientation.signs 8 0xa052a481a971a751a451854150419740a1759174a78154717031))).map Grid.toRows)
private def box35034_10_gram10_run0 : Option (Grid 11) := box35034_10_gram10_run0Rows.map Grid.ofRows
private theorem box35034_10_gram10_run0_eq : (box35034_10_gram9_left.bind (run row35034Orientation.signs 8 0xa052a481a971a751a451854150419740a1759174a78154717031)) = box35034_10_gram10_run0 := by decide +kernel

private def box35034_10_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram10_run0.bind (run row35034Orientation.signs 5 0xa052a481a971a751a451))).map Grid.toRows)
private def box35034_10_gram10_run8 : Option (Grid 11) := box35034_10_gram10_run8Rows.map Grid.ofRows
private theorem box35034_10_gram10_run8_eq : (box35034_10_gram10_run0.bind (run row35034Orientation.signs 5 0xa052a481a971a751a451)) = box35034_10_gram10_run8 := by decide +kernel

private theorem box35034_10_gram10_run : box35034_10_gram9_left.bind (run row35034Orientation.signs 13 0xa052a481a971a751a451854150419740a1759174a78154717031) = box35034_10_gram10_run8 :=
  run_from_eq row35034Orientation.signs 8 5 0xa052a481a971a751a451854150419740a1759174a78154717031 box35034_10_gram10_run0_eq (box35034_10_gram10_run8_eq)

private def box35034_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram10_run8 0 0 3 7 (19818068204644) false).map Grid.toRows)
private def box35034_10_gram10_left : Option (Grid 11) := box35034_10_gram10_leftRows.map Grid.ofRows
private theorem box35034_10_gram10_left_eq : splitChild? row35034Orientation.signs box35034_10_gram10_run8 0 0 3 7 (19818068204644) false = box35034_10_gram10_left := by decide +kernel

private def box35034_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram10_run8 0 0 3 7 (19818068204644) true).map Grid.toRows)
private def box35034_10_gram10_right : Option (Grid 11) := box35034_10_gram10_rightRows.map Grid.ofRows
private theorem box35034_10_gram10_right_eq : splitChild? row35034Orientation.signs box35034_10_gram10_run8 0 0 3 7 (19818068204644) true = box35034_10_gram10_right := by decide +kernel

private def box35034_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram10_left.bind (run row35034Orientation.signs 8 0x956292a565a2a29692a592a6a296957392735273a98153413270a940984097409540a08491739073807343717031))).map Grid.toRows)
private def box35034_10_gram11_run0 : Option (Grid 11) := box35034_10_gram11_run0Rows.map Grid.ofRows
private theorem box35034_10_gram11_run0_eq : (box35034_10_gram10_left.bind (run row35034Orientation.signs 8 0x956292a565a2a29692a592a6a296957392735273a98153413270a940984097409540a08491739073807343717031)) = box35034_10_gram11_run0 := by decide +kernel

private def box35034_10_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram11_run0.bind (run row35034Orientation.signs 8 0x956292a565a2a29692a592a6a296957392735273a98153413270a9409840))).map Grid.toRows)
private def box35034_10_gram11_run8 : Option (Grid 11) := box35034_10_gram11_run8Rows.map Grid.ofRows
private theorem box35034_10_gram11_run8_eq : (box35034_10_gram11_run0.bind (run row35034Orientation.signs 8 0x956292a565a2a29692a592a6a296957392735273a98153413270a9409840)) = box35034_10_gram11_run8 := by decide +kernel

private def box35034_10_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram11_run8.bind (run row35034Orientation.signs 7 0x956292a565a2a29692a592a6a296))).map Grid.toRows)
private def box35034_10_gram11_run16 : Option (Grid 11) := box35034_10_gram11_run16Rows.map Grid.ofRows
private theorem box35034_10_gram11_run16_eq : (box35034_10_gram11_run8.bind (run row35034Orientation.signs 7 0x956292a565a2a29692a592a6a296)) = box35034_10_gram11_run16 := by decide +kernel

private theorem box35034_10_gram11_run : box35034_10_gram10_left.bind (run row35034Orientation.signs 23 0x956292a565a2a29692a592a6a296957392735273a98153413270a940984097409540a08491739073807343717031) = box35034_10_gram11_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0x956292a565a2a29692a592a6a296957392735273a98153413270a940984097409540a08491739073807343717031 box35034_10_gram11_run0_eq (run_from_eq row35034Orientation.signs 8 7 0x956292a565a2a29692a592a6a296957392735273a98153413270a9409840 box35034_10_gram11_run8_eq (box35034_10_gram11_run16_eq))

def box35034_10_gram11 : Tree 11 := .close 23 0x956292a565a2a29692a592a6a296957392735273a98153413270a940984097409540a08491739073807343717031
private theorem box35034_10_gram11_checked : box35034_10_gram11.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram11_run (by decide +kernel)

private def box35034_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram10_right.bind (run row35034Orientation.signs 8 0xa3989873a97198409740917380737031))).map Grid.toRows)
private def box35034_10_gram12_run0 : Option (Grid 11) := box35034_10_gram12_run0Rows.map Grid.ofRows
private theorem box35034_10_gram12_run0_eq : (box35034_10_gram10_right.bind (run row35034Orientation.signs 8 0xa3989873a97198409740917380737031)) = box35034_10_gram12_run0 := by decide +kernel

private theorem box35034_10_gram12_run : box35034_10_gram10_right.bind (run row35034Orientation.signs 8 0xa3989873a97198409740917380737031) = box35034_10_gram12_run0 :=
  box35034_10_gram12_run0_eq

private def box35034_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram12_run0 0 0 1 7 (-136319630653018) false).map Grid.toRows)
private def box35034_10_gram12_left : Option (Grid 11) := box35034_10_gram12_leftRows.map Grid.ofRows
private theorem box35034_10_gram12_left_eq : splitChild? row35034Orientation.signs box35034_10_gram12_run0 0 0 1 7 (-136319630653018) false = box35034_10_gram12_left := by decide +kernel

private def box35034_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram12_run0 0 0 1 7 (-136319630653018) true).map Grid.toRows)
private def box35034_10_gram12_right : Option (Grid 11) := box35034_10_gram12_rightRows.map Grid.ofRows
private theorem box35034_10_gram12_right_eq : splitChild? row35034Orientation.signs box35034_10_gram12_run0 0 0 1 7 (-136319630653018) true = box35034_10_gram12_right := by decide +kernel

private def box35034_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram12_left.bind (run row35034Orientation.signs 8 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a08398739273527391739073a481a9714031974021303210a785a375a175817585739173217390738073a78185715471537143713271a7517031))).map Grid.toRows)
private def box35034_10_gram13_run0 : Option (Grid 11) := box35034_10_gram13_run0Rows.map Grid.ofRows
private theorem box35034_10_gram13_run0_eq : (box35034_10_gram12_left.bind (run row35034Orientation.signs 8 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a08398739273527391739073a481a9714031974021303210a785a375a175817585739173217390738073a78185715471537143713271a7517031)) = box35034_10_gram13_run0 := by decide +kernel

private def box35034_10_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram13_run0.bind (run row35034Orientation.signs 8 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a08398739273527391739073a481a9714031974021303210a785a375a175817585739173217390738073))).map Grid.toRows)
private def box35034_10_gram13_run8 : Option (Grid 11) := box35034_10_gram13_run8Rows.map Grid.ofRows
private theorem box35034_10_gram13_run8_eq : (box35034_10_gram13_run0.bind (run row35034Orientation.signs 8 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a08398739273527391739073a481a9714031974021303210a785a375a175817585739173217390738073)) = box35034_10_gram13_run8 := by decide +kernel

private def box35034_10_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram13_run8.bind (run row35034Orientation.signs 8 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a08398739273527391739073a481a9714031974021303210a785))).map Grid.toRows)
private def box35034_10_gram13_run16 : Option (Grid 11) := box35034_10_gram13_run16Rows.map Grid.ofRows
private theorem box35034_10_gram13_run16_eq : (box35034_10_gram13_run8.bind (run row35034Orientation.signs 8 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a08398739273527391739073a481a9714031974021303210a785)) = box35034_10_gram13_run16 := by decide +kernel

private def box35034_10_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram13_run16.bind (run row35034Orientation.signs 8 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a0839873927352739173))).map Grid.toRows)
private def box35034_10_gram13_run24 : Option (Grid 11) := box35034_10_gram13_run24Rows.map Grid.ofRows
private theorem box35034_10_gram13_run24_eq : (box35034_10_gram13_run16.bind (run row35034Orientation.signs 8 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a0839873927352739173)) = box35034_10_gram13_run24 := by decide +kernel

private def box35034_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram13_run24.bind (run row35034Orientation.signs 8 0x95a2a962a95292a195402130a210321095a892a6a296))).map Grid.toRows)
private def box35034_10_gram13_run32 : Option (Grid 11) := box35034_10_gram13_run32Rows.map Grid.ofRows
private theorem box35034_10_gram13_run32_eq : (box35034_10_gram13_run24.bind (run row35034Orientation.signs 8 0x95a2a962a95292a195402130a210321095a892a6a296)) = box35034_10_gram13_run32 := by decide +kernel

private def box35034_10_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram13_run32.bind (run row35034Orientation.signs 3 0x95a2a962a952))).map Grid.toRows)
private def box35034_10_gram13_run40 : Option (Grid 11) := box35034_10_gram13_run40Rows.map Grid.ofRows
private theorem box35034_10_gram13_run40_eq : (box35034_10_gram13_run32.bind (run row35034Orientation.signs 3 0x95a2a962a952)) = box35034_10_gram13_run40 := by decide +kernel

private theorem box35034_10_gram13_run : box35034_10_gram12_left.bind (run row35034Orientation.signs 43 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a08398739273527391739073a481a9714031974021303210a785a375a175817585739173217390738073a78185715471537143713271a7517031) = box35034_10_gram13_run40 :=
  run_from_eq row35034Orientation.signs 8 35 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a08398739273527391739073a481a9714031974021303210a785a375a175817585739173217390738073a78185715471537143713271a7517031 box35034_10_gram13_run0_eq (run_from_eq row35034Orientation.signs 8 27 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a08398739273527391739073a481a9714031974021303210a785a375a175817585739173217390738073 box35034_10_gram13_run8_eq (run_from_eq row35034Orientation.signs 8 19 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a08398739273527391739073a481a9714031974021303210a785 box35034_10_gram13_run16_eq (run_from_eq row35034Orientation.signs 8 11 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a0839873927352739173 box35034_10_gram13_run24_eq (run_from_eq row35034Orientation.signs 8 3 0x95a2a962a95292a195402130a210321095a892a6a296 box35034_10_gram13_run32_eq (box35034_10_gram13_run40_eq)))))

def box35034_10_gram13 : Tree 11 := .close 43 0x95a2a962a95292a195402130a210321095a892a6a296a175a094a793a08398739273527391739073a481a9714031974021303210a785a375a175817585739173217390738073a78185715471537143713271a7517031
private theorem box35034_10_gram13_checked : box35034_10_gram13.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram13_run (by decide +kernel)

private def box35034_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram12_right.bind (run row35034Orientation.signs 8 0x95a2a962a952a28192a6a296a1759273827352732173a981a781a97132709740954091738173907354717031))).map Grid.toRows)
private def box35034_10_gram14_run0 : Option (Grid 11) := box35034_10_gram14_run0Rows.map Grid.ofRows
private theorem box35034_10_gram14_run0_eq : (box35034_10_gram12_right.bind (run row35034Orientation.signs 8 0x95a2a962a952a28192a6a296a1759273827352732173a981a781a97132709740954091738173907354717031)) = box35034_10_gram14_run0 := by decide +kernel

private def box35034_10_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram14_run0.bind (run row35034Orientation.signs 8 0x95a2a962a952a28192a6a296a1759273827352732173a981a781a971))).map Grid.toRows)
private def box35034_10_gram14_run8 : Option (Grid 11) := box35034_10_gram14_run8Rows.map Grid.ofRows
private theorem box35034_10_gram14_run8_eq : (box35034_10_gram14_run0.bind (run row35034Orientation.signs 8 0x95a2a962a952a28192a6a296a1759273827352732173a981a781a971)) = box35034_10_gram14_run8 := by decide +kernel

private def box35034_10_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram14_run8.bind (run row35034Orientation.signs 6 0x95a2a962a952a28192a6a296))).map Grid.toRows)
private def box35034_10_gram14_run16 : Option (Grid 11) := box35034_10_gram14_run16Rows.map Grid.ofRows
private theorem box35034_10_gram14_run16_eq : (box35034_10_gram14_run8.bind (run row35034Orientation.signs 6 0x95a2a962a952a28192a6a296)) = box35034_10_gram14_run16 := by decide +kernel

private theorem box35034_10_gram14_run : box35034_10_gram12_right.bind (run row35034Orientation.signs 22 0x95a2a962a952a28192a6a296a1759273827352732173a981a781a97132709740954091738173907354717031) = box35034_10_gram14_run16 :=
  run_from_eq row35034Orientation.signs 8 14 0x95a2a962a952a28192a6a296a1759273827352732173a981a781a97132709740954091738173907354717031 box35034_10_gram14_run0_eq (run_from_eq row35034Orientation.signs 8 6 0x95a2a962a952a28192a6a296a1759273827352732173a981a781a971 box35034_10_gram14_run8_eq (box35034_10_gram14_run16_eq))

def box35034_10_gram14 : Tree 11 := .close 22 0x95a2a962a952a28192a6a296a1759273827352732173a981a781a97132709740954091738173907354717031
private theorem box35034_10_gram14_checked : box35034_10_gram14.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram14_run (by decide +kernel)

def box35034_10_gram12 : Tree 11 := .split 8 0xa3989873a97198409740917380737031 1 7 (-136319630653018) box35034_10_gram13 box35034_10_gram14
private theorem box35034_10_gram12_checked : box35034_10_gram12.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram12_run box35034_10_gram12_left_eq box35034_10_gram12_right_eq box35034_10_gram13_checked box35034_10_gram14_checked

def box35034_10_gram10 : Tree 11 := .split 13 0xa052a481a971a751a451854150419740a1759174a78154717031 3 7 (19818068204644) box35034_10_gram11 box35034_10_gram12
private theorem box35034_10_gram10_checked : box35034_10_gram10.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram10_run box35034_10_gram10_left_eq box35034_10_gram10_right_eq box35034_10_gram11_checked box35034_10_gram12_checked

private def box35034_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram9_right.bind (run row35034Orientation.signs 8 0xa451a1759173a781a48198409740a175a7818541534140315471437197417031))).map Grid.toRows)
private def box35034_10_gram15_run0 : Option (Grid 11) := box35034_10_gram15_run0Rows.map Grid.ofRows
private theorem box35034_10_gram15_run0_eq : (box35034_10_gram9_right.bind (run row35034Orientation.signs 8 0xa451a1759173a781a48198409740a175a7818541534140315471437197417031)) = box35034_10_gram15_run0 := by decide +kernel

private def box35034_10_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram15_run0.bind (run row35034Orientation.signs 8 0xa451a1759173a781a48198409740a175))).map Grid.toRows)
private def box35034_10_gram15_run8 : Option (Grid 11) := box35034_10_gram15_run8Rows.map Grid.ofRows
private theorem box35034_10_gram15_run8_eq : (box35034_10_gram15_run0.bind (run row35034Orientation.signs 8 0xa451a1759173a781a48198409740a175)) = box35034_10_gram15_run8 := by decide +kernel

private theorem box35034_10_gram15_run : box35034_10_gram9_right.bind (run row35034Orientation.signs 16 0xa451a1759173a781a48198409740a175a7818541534140315471437197417031) = box35034_10_gram15_run8 :=
  run_from_eq row35034Orientation.signs 8 8 0xa451a1759173a781a48198409740a175a7818541534140315471437197417031 box35034_10_gram15_run0_eq (box35034_10_gram15_run8_eq)

private def box35034_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram15_run8 0 0 3 7 (19818068204644) false).map Grid.toRows)
private def box35034_10_gram15_left : Option (Grid 11) := box35034_10_gram15_leftRows.map Grid.ofRows
private theorem box35034_10_gram15_left_eq : splitChild? row35034Orientation.signs box35034_10_gram15_run8 0 0 3 7 (19818068204644) false = box35034_10_gram15_left := by decide +kernel

private def box35034_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram15_run8 0 0 3 7 (19818068204644) true).map Grid.toRows)
private def box35034_10_gram15_right : Option (Grid 11) := box35034_10_gram15_rightRows.map Grid.ofRows
private theorem box35034_10_gram15_right_eq : splitChild? row35034Orientation.signs box35034_10_gram15_run8 0 0 3 7 (19818068204644) true = box35034_10_gram15_right := by decide +kernel

private def box35034_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram15_left.bind (run row35034Orientation.signs 8 0x97545493975395a292a6a29692a5a983a35292a6a296a983a352a296a983a352a29692733250a940984097409540a084a983a0835273504140313270a3758073507343717031))).map Grid.toRows)
private def box35034_10_gram16_run0 : Option (Grid 11) := box35034_10_gram16_run0Rows.map Grid.ofRows
private theorem box35034_10_gram16_run0_eq : (box35034_10_gram15_left.bind (run row35034Orientation.signs 8 0x97545493975395a292a6a29692a5a983a35292a6a296a983a352a296a983a352a29692733250a940984097409540a084a983a0835273504140313270a3758073507343717031)) = box35034_10_gram16_run0 := by decide +kernel

private def box35034_10_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram16_run0.bind (run row35034Orientation.signs 8 0x97545493975395a292a6a29692a5a983a35292a6a296a983a352a296a983a352a29692733250a940984097409540a084a983a0835273))).map Grid.toRows)
private def box35034_10_gram16_run8 : Option (Grid 11) := box35034_10_gram16_run8Rows.map Grid.ofRows
private theorem box35034_10_gram16_run8_eq : (box35034_10_gram16_run0.bind (run row35034Orientation.signs 8 0x97545493975395a292a6a29692a5a983a35292a6a296a983a352a296a983a352a29692733250a940984097409540a084a983a0835273)) = box35034_10_gram16_run8 := by decide +kernel

private def box35034_10_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram16_run8.bind (run row35034Orientation.signs 8 0x97545493975395a292a6a29692a5a983a35292a6a296a983a352a296a983a352a29692733250))).map Grid.toRows)
private def box35034_10_gram16_run16 : Option (Grid 11) := box35034_10_gram16_run16Rows.map Grid.ofRows
private theorem box35034_10_gram16_run16_eq : (box35034_10_gram16_run8.bind (run row35034Orientation.signs 8 0x97545493975395a292a6a29692a5a983a35292a6a296a983a352a296a983a352a29692733250)) = box35034_10_gram16_run16 := by decide +kernel

private def box35034_10_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram16_run16.bind (run row35034Orientation.signs 8 0x97545493975395a292a6a29692a5a983a35292a6a296))).map Grid.toRows)
private def box35034_10_gram16_run24 : Option (Grid 11) := box35034_10_gram16_run24Rows.map Grid.ofRows
private theorem box35034_10_gram16_run24_eq : (box35034_10_gram16_run16.bind (run row35034Orientation.signs 8 0x97545493975395a292a6a29692a5a983a35292a6a296)) = box35034_10_gram16_run24 := by decide +kernel

private def box35034_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram16_run24.bind (run row35034Orientation.signs 3 0x975454939753))).map Grid.toRows)
private def box35034_10_gram16_run32 : Option (Grid 11) := box35034_10_gram16_run32Rows.map Grid.ofRows
private theorem box35034_10_gram16_run32_eq : (box35034_10_gram16_run24.bind (run row35034Orientation.signs 3 0x975454939753)) = box35034_10_gram16_run32 := by decide +kernel

private theorem box35034_10_gram16_run : box35034_10_gram15_left.bind (run row35034Orientation.signs 35 0x97545493975395a292a6a29692a5a983a35292a6a296a983a352a296a983a352a29692733250a940984097409540a084a983a0835273504140313270a3758073507343717031) = box35034_10_gram16_run32 :=
  run_from_eq row35034Orientation.signs 8 27 0x97545493975395a292a6a29692a5a983a35292a6a296a983a352a296a983a352a29692733250a940984097409540a084a983a0835273504140313270a3758073507343717031 box35034_10_gram16_run0_eq (run_from_eq row35034Orientation.signs 8 19 0x97545493975395a292a6a29692a5a983a35292a6a296a983a352a296a983a352a29692733250a940984097409540a084a983a0835273 box35034_10_gram16_run8_eq (run_from_eq row35034Orientation.signs 8 11 0x97545493975395a292a6a29692a5a983a35292a6a296a983a352a296a983a352a29692733250 box35034_10_gram16_run16_eq (run_from_eq row35034Orientation.signs 8 3 0x97545493975395a292a6a29692a5a983a35292a6a296 box35034_10_gram16_run24_eq (box35034_10_gram16_run32_eq))))

def box35034_10_gram16 : Tree 11 := .close 35 0x97545493975395a292a6a29692a5a983a35292a6a296a983a352a296a983a352a29692733250a940984097409540a084a983a0835273504140313270a3758073507343717031
private theorem box35034_10_gram16_checked : box35034_10_gram16.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram16_run (by decide +kernel)

private def box35034_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram15_right.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375a983a783a352a15292a6a296a983a352a29692738273527391732173a9713270984097409540a7858573817380737031))).map Grid.toRows)
private def box35034_10_gram17_run0 : Option (Grid 11) := box35034_10_gram17_run0Rows.map Grid.ofRows
private theorem box35034_10_gram17_run0_eq : (box35034_10_gram15_right.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375a983a783a352a15292a6a296a983a352a29692738273527391732173a9713270984097409540a7858573817380737031)) = box35034_10_gram17_run0 := by decide +kernel

private def box35034_10_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram17_run0.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375a983a783a352a15292a6a296a983a352a29692738273527391732173a9713270))).map Grid.toRows)
private def box35034_10_gram17_run8 : Option (Grid 11) := box35034_10_gram17_run8Rows.map Grid.ofRows
private theorem box35034_10_gram17_run8_eq : (box35034_10_gram17_run0.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375a983a783a352a15292a6a296a983a352a29692738273527391732173a9713270)) = box35034_10_gram17_run8 := by decide +kernel

private def box35034_10_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram17_run8.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375a983a783a352a15292a6a296a983a352))).map Grid.toRows)
private def box35034_10_gram17_run16 : Option (Grid 11) := box35034_10_gram17_run16Rows.map Grid.ofRows
private theorem box35034_10_gram17_run16_eq : (box35034_10_gram17_run8.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375a983a783a352a15292a6a296a983a352)) = box35034_10_gram17_run16 := by decide +kernel

private def box35034_10_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram17_run16.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375))).map Grid.toRows)
private def box35034_10_gram17_run24 : Option (Grid 11) := box35034_10_gram17_run24Rows.map Grid.ofRows
private theorem box35034_10_gram17_run24_eq : (box35034_10_gram17_run16.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375)) = box35034_10_gram17_run24 := by decide +kernel

private def box35034_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram17_run24.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352))).map Grid.toRows)
private def box35034_10_gram17_run32 : Option (Grid 11) := box35034_10_gram17_run32Rows.map Grid.ofRows
private theorem box35034_10_gram17_run32_eq : (box35034_10_gram17_run24.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352)) = box35034_10_gram17_run32 := by decide +kernel

private def box35034_10_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram17_run32.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8))).map Grid.toRows)
private def box35034_10_gram17_run40 : Option (Grid 11) := box35034_10_gram17_run40Rows.map Grid.ofRows
private theorem box35034_10_gram17_run40_eq : (box35034_10_gram17_run32.bind (run row35034Orientation.signs 8 0xa952953292a1a28182713271213095a8)) = box35034_10_gram17_run40 := by decide +kernel

private theorem box35034_10_gram17_run : box35034_10_gram15_right.bind (run row35034Orientation.signs 48 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375a983a783a352a15292a6a296a983a352a29692738273527391732173a9713270984097409540a7858573817380737031) = box35034_10_gram17_run40 :=
  run_from_eq row35034Orientation.signs 8 40 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375a983a783a352a15292a6a296a983a352a29692738273527391732173a9713270984097409540a7858573817380737031 box35034_10_gram17_run0_eq (run_from_eq row35034Orientation.signs 8 32 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375a983a783a352a15292a6a296a983a352a29692738273527391732173a9713270 box35034_10_gram17_run8_eq (run_from_eq row35034Orientation.signs 8 24 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375a983a783a352a15292a6a296a983a352 box35034_10_gram17_run16_eq (run_from_eq row35034Orientation.signs 8 16 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375 box35034_10_gram17_run24_eq (run_from_eq row35034Orientation.signs 8 8 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352 box35034_10_gram17_run32_eq (box35034_10_gram17_run40_eq)))))

def box35034_10_gram17 : Tree 11 := .close 48 0xa952953292a1a28182713271213095a8328792a6a29682a598a3a9835273a352a152a2812130328792a6a29682a5a375a983a783a352a15292a6a296a983a352a29692738273527391732173a9713270984097409540a7858573817380737031
private theorem box35034_10_gram17_checked : box35034_10_gram17.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram17_run (by decide +kernel)

def box35034_10_gram15 : Tree 11 := .split 16 0xa451a1759173a781a48198409740a175a7818541534140315471437197417031 3 7 (19818068204644) box35034_10_gram16 box35034_10_gram17
private theorem box35034_10_gram15_checked : box35034_10_gram15.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram15_run box35034_10_gram15_left_eq box35034_10_gram15_right_eq box35034_10_gram16_checked box35034_10_gram17_checked

def box35034_10_gram9 : Tree 11 := .split 1 0x4375 1 7 (-123794306852361) box35034_10_gram10 box35034_10_gram15
private theorem box35034_10_gram9_checked : box35034_10_gram9.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram9_run box35034_10_gram9_left_eq box35034_10_gram9_right_eq box35034_10_gram10_checked box35034_10_gram15_checked

private theorem box35034_10_gram18_run : box35034_10_gram8_right.bind (run row35034Orientation.signs 0 0x0) = box35034_10_gram8_right :=
  run_from_zero row35034Orientation.signs 0 box35034_10_gram8_right

private def box35034_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram8_right 0 0 1 7 (-123794306852361) false).map Grid.toRows)
private def box35034_10_gram18_left : Option (Grid 11) := box35034_10_gram18_leftRows.map Grid.ofRows
private theorem box35034_10_gram18_left_eq : splitChild? row35034Orientation.signs box35034_10_gram8_right 0 0 1 7 (-123794306852361) false = box35034_10_gram18_left := by decide +kernel

private def box35034_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram8_right 0 0 1 7 (-123794306852361) true).map Grid.toRows)
private def box35034_10_gram18_right : Option (Grid 11) := box35034_10_gram18_rightRows.map Grid.ofRows
private theorem box35034_10_gram18_right_eq : splitChild? row35034Orientation.signs box35034_10_gram8_right 0 0 1 7 (-123794306852361) true = box35034_10_gram18_right := by decide +kernel

private def box35034_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram18_left.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a971827121303210a785a17585738273a78153212130321021303210a17597408540213032109174917321738073a781547132717031))).map Grid.toRows)
private def box35034_10_gram19_run0 : Option (Grid 11) := box35034_10_gram19_run0Rows.map Grid.ofRows
private theorem box35034_10_gram19_run0_eq : (box35034_10_gram18_left.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a971827121303210a785a17585738273a78153212130321021303210a17597408540213032109174917321738073a781547132717031)) = box35034_10_gram19_run0 := by decide +kernel

private def box35034_10_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram19_run0.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a971827121303210a785a17585738273a78153212130321021303210a1759740854021303210))).map Grid.toRows)
private def box35034_10_gram19_run8 : Option (Grid 11) := box35034_10_gram19_run8Rows.map Grid.ofRows
private theorem box35034_10_gram19_run8_eq : (box35034_10_gram19_run0.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a971827121303210a785a17585738273a78153212130321021303210a1759740854021303210)) = box35034_10_gram19_run8 := by decide +kernel

private def box35034_10_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram19_run8.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a971827121303210a785a17585738273a78153212130))).map Grid.toRows)
private def box35034_10_gram19_run16 : Option (Grid 11) := box35034_10_gram19_run16Rows.map Grid.ofRows
private theorem box35034_10_gram19_run16_eq : (box35034_10_gram19_run8.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a971827121303210a785a17585738273a78153212130)) = box35034_10_gram19_run16 := by decide +kernel

private def box35034_10_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram19_run16.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a97182712130))).map Grid.toRows)
private def box35034_10_gram19_run24 : Option (Grid 11) := box35034_10_gram19_run24Rows.map Grid.ofRows
private theorem box35034_10_gram19_run24_eq : (box35034_10_gram19_run16.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a97182712130)) = box35034_10_gram19_run24 := by decide +kernel

private def box35034_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram19_run24.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a92132105287))).map Grid.toRows)
private def box35034_10_gram19_run32 : Option (Grid 11) := box35034_10_gram19_run32Rows.map Grid.ofRows
private theorem box35034_10_gram19_run32_eq : (box35034_10_gram19_run24.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a92132105287)) = box35034_10_gram19_run32 := by decide +kernel

private def box35034_10_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram19_run32.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a9215321))).map Grid.toRows)
private def box35034_10_gram19_run40 : Option (Grid 11) := box35034_10_gram19_run40Rows.map Grid.ofRows
private theorem box35034_10_gram19_run40_eq : (box35034_10_gram19_run32.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a9215321)) = box35034_10_gram19_run40 := by decide +kernel

private def box35034_10_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram19_run40.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a9215321))).map Grid.toRows)
private def box35034_10_gram19_run48 : Option (Grid 11) := box35034_10_gram19_run48Rows.map Grid.ofRows
private theorem box35034_10_gram19_run48_eq : (box35034_10_gram19_run40.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a9215321)) = box35034_10_gram19_run48 := by decide +kernel

private def box35034_10_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram19_run48.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297))).map Grid.toRows)
private def box35034_10_gram19_run56 : Option (Grid 11) := box35034_10_gram19_run56Rows.map Grid.ofRows
private theorem box35034_10_gram19_run56_eq : (box35034_10_gram19_run48.bind (run row35034Orientation.signs 8 0xa192a962a1529132a281a921213032103297)) = box35034_10_gram19_run56 := by decide +kernel

private def box35034_10_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram19_run56.bind (run row35034Orientation.signs 1 0xa192))).map Grid.toRows)
private def box35034_10_gram19_run64 : Option (Grid 11) := box35034_10_gram19_run64Rows.map Grid.ofRows
private theorem box35034_10_gram19_run64_eq : (box35034_10_gram19_run56.bind (run row35034Orientation.signs 1 0xa192)) = box35034_10_gram19_run64 := by decide +kernel

private theorem box35034_10_gram19_run : box35034_10_gram18_left.bind (run row35034Orientation.signs 65 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a971827121303210a785a17585738273a78153212130321021303210a17597408540213032109174917321738073a781547132717031) = box35034_10_gram19_run64 :=
  run_from_eq row35034Orientation.signs 8 57 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a971827121303210a785a17585738273a78153212130321021303210a17597408540213032109174917321738073a781547132717031 box35034_10_gram19_run0_eq (run_from_eq row35034Orientation.signs 8 49 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a971827121303210a785a17585738273a78153212130321021303210a1759740854021303210 box35034_10_gram19_run8_eq (run_from_eq row35034Orientation.signs 8 41 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a971827121303210a785a17585738273a78153212130 box35034_10_gram19_run16_eq (run_from_eq row35034Orientation.signs 8 33 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a97182712130 box35034_10_gram19_run24_eq (run_from_eq row35034Orientation.signs 8 25 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a92132105287 box35034_10_gram19_run32_eq (run_from_eq row35034Orientation.signs 8 17 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a9215321 box35034_10_gram19_run40_eq (run_from_eq row35034Orientation.signs 8 9 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a9215321 box35034_10_gram19_run48_eq (run_from_eq row35034Orientation.signs 8 1 0xa192a962a1529132a281a921213032103297 box35034_10_gram19_run56_eq (box35034_10_gram19_run64_eq))))))))

def box35034_10_gram19 : Tree 11 := .close 65 0xa192a962a1529132a281a921213032103297528792a6a296857382a1a281a92153212130528792a6a2968573a281a921532192a6a29692738273a281a9213210528792a6a29692738273a281a971827121303210a785a17585738273a78153212130321021303210a17597408540213032109174917321738073a781547132717031
private theorem box35034_10_gram19_checked : box35034_10_gram19.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram19_run (by decide +kernel)

private def box35034_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram18_right.bind (run row35034Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box35034_10_gram20_run0 : Option (Grid 11) := box35034_10_gram20_run0Rows.map Grid.ofRows
private theorem box35034_10_gram20_run0_eq : (box35034_10_gram18_right.bind (run row35034Orientation.signs 2 0x85415471)) = box35034_10_gram20_run0 := by decide +kernel

private theorem box35034_10_gram20_run : box35034_10_gram18_right.bind (run row35034Orientation.signs 2 0x85415471) = box35034_10_gram20_run0 :=
  box35034_10_gram20_run0_eq

private def box35034_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram20_run0 0 0 3 7 (62372066922345) false).map Grid.toRows)
private def box35034_10_gram20_left : Option (Grid 11) := box35034_10_gram20_leftRows.map Grid.ofRows
private theorem box35034_10_gram20_left_eq : splitChild? row35034Orientation.signs box35034_10_gram20_run0 0 0 3 7 (62372066922345) false = box35034_10_gram20_left := by decide +kernel

private def box35034_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram20_run0 0 0 3 7 (62372066922345) true).map Grid.toRows)
private def box35034_10_gram20_right : Option (Grid 11) := box35034_10_gram20_rightRows.map Grid.ofRows
private theorem box35034_10_gram20_right_eq : splitChild? row35034Orientation.signs box35034_10_gram20_run0 0 0 3 7 (62372066922345) true = box35034_10_gram20_right := by decide +kernel

private def box35034_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram20_left.bind (run row35034Orientation.signs 8 0xa175927352739173a78197404031a785437585735341437132709840437580737031))).map Grid.toRows)
private def box35034_10_gram21_run0 : Option (Grid 11) := box35034_10_gram21_run0Rows.map Grid.ofRows
private theorem box35034_10_gram21_run0_eq : (box35034_10_gram20_left.bind (run row35034Orientation.signs 8 0xa175927352739173a78197404031a785437585735341437132709840437580737031)) = box35034_10_gram21_run0 := by decide +kernel

private def box35034_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram21_run0.bind (run row35034Orientation.signs 8 0xa175927352739173a78197404031a7854375))).map Grid.toRows)
private def box35034_10_gram21_run8 : Option (Grid 11) := box35034_10_gram21_run8Rows.map Grid.ofRows
private theorem box35034_10_gram21_run8_eq : (box35034_10_gram21_run0.bind (run row35034Orientation.signs 8 0xa175927352739173a78197404031a7854375)) = box35034_10_gram21_run8 := by decide +kernel

private def box35034_10_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram21_run8.bind (run row35034Orientation.signs 1 0xa175))).map Grid.toRows)
private def box35034_10_gram21_run16 : Option (Grid 11) := box35034_10_gram21_run16Rows.map Grid.ofRows
private theorem box35034_10_gram21_run16_eq : (box35034_10_gram21_run8.bind (run row35034Orientation.signs 1 0xa175)) = box35034_10_gram21_run16 := by decide +kernel

private theorem box35034_10_gram21_run : box35034_10_gram20_left.bind (run row35034Orientation.signs 17 0xa175927352739173a78197404031a785437585735341437132709840437580737031) = box35034_10_gram21_run16 :=
  run_from_eq row35034Orientation.signs 8 9 0xa175927352739173a78197404031a785437585735341437132709840437580737031 box35034_10_gram21_run0_eq (run_from_eq row35034Orientation.signs 8 1 0xa175927352739173a78197404031a7854375 box35034_10_gram21_run8_eq (box35034_10_gram21_run16_eq))

private def box35034_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram21_run16 0 0 1 7 (-111268983051704) false).map Grid.toRows)
private def box35034_10_gram21_left : Option (Grid 11) := box35034_10_gram21_leftRows.map Grid.ofRows
private theorem box35034_10_gram21_left_eq : splitChild? row35034Orientation.signs box35034_10_gram21_run16 0 0 1 7 (-111268983051704) false = box35034_10_gram21_left := by decide +kernel

private def box35034_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram21_run16 0 0 1 7 (-111268983051704) true).map Grid.toRows)
private def box35034_10_gram21_right : Option (Grid 11) := box35034_10_gram21_rightRows.map Grid.ofRows
private theorem box35034_10_gram21_right_eq : splitChild? row35034Orientation.signs box35034_10_gram21_run16 0 0 1 7 (-111268983051704) true = box35034_10_gram21_right := by decide +kernel

private def box35034_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram21_left.bind (run row35034Orientation.signs 8 0xa962a952a281827195402130329792a6a2969073a281a97140312180927032709740a175827391738173907380739143a78154714371827132717031))).map Grid.toRows)
private def box35034_10_gram22_run0 : Option (Grid 11) := box35034_10_gram22_run0Rows.map Grid.ofRows
private theorem box35034_10_gram22_run0_eq : (box35034_10_gram21_left.bind (run row35034Orientation.signs 8 0xa962a952a281827195402130329792a6a2969073a281a97140312180927032709740a175827391738173907380739143a78154714371827132717031)) = box35034_10_gram22_run0 := by decide +kernel

private def box35034_10_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram22_run0.bind (run row35034Orientation.signs 8 0xa962a952a281827195402130329792a6a2969073a281a97140312180927032709740a1758273917381739073))).map Grid.toRows)
private def box35034_10_gram22_run8 : Option (Grid 11) := box35034_10_gram22_run8Rows.map Grid.ofRows
private theorem box35034_10_gram22_run8_eq : (box35034_10_gram22_run0.bind (run row35034Orientation.signs 8 0xa962a952a281827195402130329792a6a2969073a281a97140312180927032709740a1758273917381739073)) = box35034_10_gram22_run8 := by decide +kernel

private def box35034_10_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram22_run8.bind (run row35034Orientation.signs 8 0xa962a952a281827195402130329792a6a2969073a281a97140312180))).map Grid.toRows)
private def box35034_10_gram22_run16 : Option (Grid 11) := box35034_10_gram22_run16Rows.map Grid.ofRows
private theorem box35034_10_gram22_run16_eq : (box35034_10_gram22_run8.bind (run row35034Orientation.signs 8 0xa962a952a281827195402130329792a6a2969073a281a97140312180)) = box35034_10_gram22_run16 := by decide +kernel

private def box35034_10_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram22_run16.bind (run row35034Orientation.signs 6 0xa962a952a281827195402130))).map Grid.toRows)
private def box35034_10_gram22_run24 : Option (Grid 11) := box35034_10_gram22_run24Rows.map Grid.ofRows
private theorem box35034_10_gram22_run24_eq : (box35034_10_gram22_run16.bind (run row35034Orientation.signs 6 0xa962a952a281827195402130)) = box35034_10_gram22_run24 := by decide +kernel

private theorem box35034_10_gram22_run : box35034_10_gram21_left.bind (run row35034Orientation.signs 30 0xa962a952a281827195402130329792a6a2969073a281a97140312180927032709740a175827391738173907380739143a78154714371827132717031) = box35034_10_gram22_run24 :=
  run_from_eq row35034Orientation.signs 8 22 0xa962a952a281827195402130329792a6a2969073a281a97140312180927032709740a175827391738173907380739143a78154714371827132717031 box35034_10_gram22_run0_eq (run_from_eq row35034Orientation.signs 8 14 0xa962a952a281827195402130329792a6a2969073a281a97140312180927032709740a1758273917381739073 box35034_10_gram22_run8_eq (run_from_eq row35034Orientation.signs 8 6 0xa962a952a281827195402130329792a6a2969073a281a97140312180 box35034_10_gram22_run16_eq (box35034_10_gram22_run24_eq)))

def box35034_10_gram22 : Tree 11 := .close 30 0xa962a952a281827195402130329792a6a2969073a281a97140312180927032709740a175827391738173907380739143a78154714371827132717031
private theorem box35034_10_gram22_checked : box35034_10_gram22.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram22_run (by decide +kernel)

private def box35034_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram21_right.bind (run row35034Orientation.signs 8 0x92a6a285a98398738573827352739253a3525341327097409540a296a971547143717031))).map Grid.toRows)
private def box35034_10_gram23_run0 : Option (Grid 11) := box35034_10_gram23_run0Rows.map Grid.ofRows
private theorem box35034_10_gram23_run0_eq : (box35034_10_gram21_right.bind (run row35034Orientation.signs 8 0x92a6a285a98398738573827352739253a3525341327097409540a296a971547143717031)) = box35034_10_gram23_run0 := by decide +kernel

private def box35034_10_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram23_run0.bind (run row35034Orientation.signs 8 0x92a6a285a98398738573827352739253a3525341))).map Grid.toRows)
private def box35034_10_gram23_run8 : Option (Grid 11) := box35034_10_gram23_run8Rows.map Grid.ofRows
private theorem box35034_10_gram23_run8_eq : (box35034_10_gram23_run0.bind (run row35034Orientation.signs 8 0x92a6a285a98398738573827352739253a3525341)) = box35034_10_gram23_run8 := by decide +kernel

private def box35034_10_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram23_run8.bind (run row35034Orientation.signs 2 0x92a6a285))).map Grid.toRows)
private def box35034_10_gram23_run16 : Option (Grid 11) := box35034_10_gram23_run16Rows.map Grid.ofRows
private theorem box35034_10_gram23_run16_eq : (box35034_10_gram23_run8.bind (run row35034Orientation.signs 2 0x92a6a285)) = box35034_10_gram23_run16 := by decide +kernel

private theorem box35034_10_gram23_run : box35034_10_gram21_right.bind (run row35034Orientation.signs 18 0x92a6a285a98398738573827352739253a3525341327097409540a296a971547143717031) = box35034_10_gram23_run16 :=
  run_from_eq row35034Orientation.signs 8 10 0x92a6a285a98398738573827352739253a3525341327097409540a296a971547143717031 box35034_10_gram23_run0_eq (run_from_eq row35034Orientation.signs 8 2 0x92a6a285a98398738573827352739253a3525341 box35034_10_gram23_run8_eq (box35034_10_gram23_run16_eq))

def box35034_10_gram23 : Tree 11 := .close 18 0x92a6a285a98398738573827352739253a3525341327097409540a296a971547143717031
private theorem box35034_10_gram23_checked : box35034_10_gram23.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram23_run (by decide +kernel)

def box35034_10_gram21 : Tree 11 := .split 17 0xa175927352739173a78197404031a785437585735341437132709840437580737031 1 7 (-111268983051704) box35034_10_gram22 box35034_10_gram23
private theorem box35034_10_gram21_checked : box35034_10_gram21.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram21_run box35034_10_gram21_left_eq box35034_10_gram21_right_eq box35034_10_gram22_checked box35034_10_gram23_checked

private def box35034_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram20_right.bind (run row35034Orientation.signs 8 0x213032102130957391738173807332717031))).map Grid.toRows)
private def box35034_10_gram24_run0 : Option (Grid 11) := box35034_10_gram24_run0Rows.map Grid.ofRows
private theorem box35034_10_gram24_run0_eq : (box35034_10_gram20_right.bind (run row35034Orientation.signs 8 0x213032102130957391738173807332717031)) = box35034_10_gram24_run0 := by decide +kernel

private def box35034_10_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram24_run0.bind (run row35034Orientation.signs 1 0x2130))).map Grid.toRows)
private def box35034_10_gram24_run8 : Option (Grid 11) := box35034_10_gram24_run8Rows.map Grid.ofRows
private theorem box35034_10_gram24_run8_eq : (box35034_10_gram24_run0.bind (run row35034Orientation.signs 1 0x2130)) = box35034_10_gram24_run8 := by decide +kernel

private theorem box35034_10_gram24_run : box35034_10_gram20_right.bind (run row35034Orientation.signs 9 0x213032102130957391738173807332717031) = box35034_10_gram24_run8 :=
  run_from_eq row35034Orientation.signs 8 1 0x213032102130957391738173807332717031 box35034_10_gram24_run0_eq (box35034_10_gram24_run8_eq)

private def box35034_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram24_run8 0 0 1 7 (-111268983051704) false).map Grid.toRows)
private def box35034_10_gram24_left : Option (Grid 11) := box35034_10_gram24_leftRows.map Grid.ofRows
private theorem box35034_10_gram24_left_eq : splitChild? row35034Orientation.signs box35034_10_gram24_run8 0 0 1 7 (-111268983051704) false = box35034_10_gram24_left := by decide +kernel

private def box35034_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram24_run8 0 0 1 7 (-111268983051704) true).map Grid.toRows)
private def box35034_10_gram24_right : Option (Grid 11) := box35034_10_gram24_rightRows.map Grid.ofRows
private theorem box35034_10_gram24_right_eq : splitChild? row35034Orientation.signs box35034_10_gram24_run8 0 0 1 7 (-111268983051704) true = box35034_10_gram24_right := by decide +kernel

private def box35034_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram24_left.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a29692738273a281a9718571974021303210a785a175917485738273917381732173a781827132717031))).map Grid.toRows)
private def box35034_10_gram25_run0 : Option (Grid 11) := box35034_10_gram25_run0Rows.map Grid.ofRows
private theorem box35034_10_gram25_run0_eq : (box35034_10_gram24_left.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a29692738273a281a9718571974021303210a785a175917485738273917381732173a781827132717031)) = box35034_10_gram25_run0 := by decide +kernel

private def box35034_10_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram25_run0.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a29692738273a281a9718571974021303210a785a17591748573))).map Grid.toRows)
private def box35034_10_gram25_run8 : Option (Grid 11) := box35034_10_gram25_run8Rows.map Grid.ofRows
private theorem box35034_10_gram25_run8_eq : (box35034_10_gram25_run0.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a29692738273a281a9718571974021303210a785a17591748573)) = box35034_10_gram25_run8 := by decide +kernel

private def box35034_10_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram25_run8.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a29692738273a281a971))).map Grid.toRows)
private def box35034_10_gram25_run16 : Option (Grid 11) := box35034_10_gram25_run16Rows.map Grid.ofRows
private theorem box35034_10_gram25_run16_eq : (box35034_10_gram25_run8.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a29692738273a281a971)) = box35034_10_gram25_run16 := by decide +kernel

private def box35034_10_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram25_run16.bind (run row35034Orientation.signs 8 0xa962a9529532a28152715321954021303210))).map Grid.toRows)
private def box35034_10_gram25_run24 : Option (Grid 11) := box35034_10_gram25_run24Rows.map Grid.ofRows
private theorem box35034_10_gram25_run24_eq : (box35034_10_gram25_run16.bind (run row35034Orientation.signs 8 0xa962a9529532a28152715321954021303210)) = box35034_10_gram25_run24 := by decide +kernel

private def box35034_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram25_run24.bind (run row35034Orientation.signs 1 0xa962))).map Grid.toRows)
private def box35034_10_gram25_run32 : Option (Grid 11) := box35034_10_gram25_run32Rows.map Grid.ofRows
private theorem box35034_10_gram25_run32_eq : (box35034_10_gram25_run24.bind (run row35034Orientation.signs 1 0xa962)) = box35034_10_gram25_run32 := by decide +kernel

private theorem box35034_10_gram25_run : box35034_10_gram24_left.bind (run row35034Orientation.signs 33 0xa962a9529532a281527153219540213032103297528792a6a29692738273a281a9718571974021303210a785a175917485738273917381732173a781827132717031) = box35034_10_gram25_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0xa962a9529532a281527153219540213032103297528792a6a29692738273a281a9718571974021303210a785a175917485738273917381732173a781827132717031 box35034_10_gram25_run0_eq (run_from_eq row35034Orientation.signs 8 17 0xa962a9529532a281527153219540213032103297528792a6a29692738273a281a9718571974021303210a785a17591748573 box35034_10_gram25_run8_eq (run_from_eq row35034Orientation.signs 8 9 0xa962a9529532a281527153219540213032103297528792a6a29692738273a281a971 box35034_10_gram25_run16_eq (run_from_eq row35034Orientation.signs 8 1 0xa962a9529532a28152715321954021303210 box35034_10_gram25_run24_eq (box35034_10_gram25_run32_eq))))

def box35034_10_gram25 : Tree 11 := .close 33 0xa962a9529532a281527153219540213032103297528792a6a29692738273a281a9718571974021303210a785a175917485738273917381732173a781827132717031
private theorem box35034_10_gram25_checked : box35034_10_gram25.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram25_run (by decide +kernel)

private def box35034_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram24_right.bind (run row35034Orientation.signs 8 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253a281a9715341403121809740a785a17585738273527380739143a7814081847154715371437182717031435095403210))).map Grid.toRows)
private def box35034_10_gram26_run0 : Option (Grid 11) := box35034_10_gram26_run0Rows.map Grid.ofRows
private theorem box35034_10_gram26_run0_eq : (box35034_10_gram24_right.bind (run row35034Orientation.signs 8 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253a281a9715341403121809740a785a17585738273527380739143a7814081847154715371437182717031435095403210)) = box35034_10_gram26_run0 := by decide +kernel

private def box35034_10_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram26_run0.bind (run row35034Orientation.signs 8 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253a281a9715341403121809740a785a17585738273527380739143a78140818471))).map Grid.toRows)
private def box35034_10_gram26_run8 : Option (Grid 11) := box35034_10_gram26_run8Rows.map Grid.ofRows
private theorem box35034_10_gram26_run8_eq : (box35034_10_gram26_run0.bind (run row35034Orientation.signs 8 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253a281a9715341403121809740a785a17585738273527380739143a78140818471)) = box35034_10_gram26_run8 := by decide +kernel

private def box35034_10_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram26_run8.bind (run row35034Orientation.signs 8 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253a281a9715341403121809740a785a175))).map Grid.toRows)
private def box35034_10_gram26_run16 : Option (Grid 11) := box35034_10_gram26_run16Rows.map Grid.ofRows
private theorem box35034_10_gram26_run16_eq : (box35034_10_gram26_run8.bind (run row35034Orientation.signs 8 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253a281a9715341403121809740a785a175)) = box35034_10_gram26_run16 := by decide +kernel

private def box35034_10_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram26_run16.bind (run row35034Orientation.signs 8 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253))).map Grid.toRows)
private def box35034_10_gram26_run24 : Option (Grid 11) := box35034_10_gram26_run24Rows.map Grid.ofRows
private theorem box35034_10_gram26_run24_eq : (box35034_10_gram26_run16.bind (run row35034Orientation.signs 8 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253)) = box35034_10_gram26_run24 := by decide +kernel

private def box35034_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram26_run24.bind (run row35034Orientation.signs 8 0x52a8a296a9839873927382735273a352))).map Grid.toRows)
private def box35034_10_gram26_run32 : Option (Grid 11) := box35034_10_gram26_run32Rows.map Grid.ofRows
private theorem box35034_10_gram26_run32_eq : (box35034_10_gram26_run24.bind (run row35034Orientation.signs 8 0x52a8a296a9839873927382735273a352)) = box35034_10_gram26_run32 := by decide +kernel

private theorem box35034_10_gram26_run : box35034_10_gram24_right.bind (run row35034Orientation.signs 40 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253a281a9715341403121809740a785a17585738273527380739143a7814081847154715371437182717031435095403210) = box35034_10_gram26_run32 :=
  run_from_eq row35034Orientation.signs 8 32 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253a281a9715341403121809740a785a17585738273527380739143a7814081847154715371437182717031435095403210 box35034_10_gram26_run0_eq (run_from_eq row35034Orientation.signs 8 24 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253a281a9715341403121809740a785a17585738273527380739143a78140818471 box35034_10_gram26_run8_eq (run_from_eq row35034Orientation.signs 8 16 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253a281a9715341403121809740a785a175 box35034_10_gram26_run16_eq (run_from_eq row35034Orientation.signs 8 8 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253 box35034_10_gram26_run24_eq (box35034_10_gram26_run32_eq))))

def box35034_10_gram26 : Tree 11 := .close 40 0x52a8a296a9839873927382735273a35298409740321092a6a296857352739253a281a9715341403121809740a785a17585738273527380739143a7814081847154715371437182717031435095403210
private theorem box35034_10_gram26_checked : box35034_10_gram26.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram26_run (by decide +kernel)

def box35034_10_gram24 : Tree 11 := .split 9 0x213032102130957391738173807332717031 1 7 (-111268983051704) box35034_10_gram25 box35034_10_gram26
private theorem box35034_10_gram24_checked : box35034_10_gram24.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram24_run box35034_10_gram24_left_eq box35034_10_gram24_right_eq box35034_10_gram25_checked box35034_10_gram26_checked

def box35034_10_gram20 : Tree 11 := .split 2 0x85415471 3 7 (62372066922345) box35034_10_gram21 box35034_10_gram24
private theorem box35034_10_gram20_checked : box35034_10_gram20.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram20_run box35034_10_gram20_left_eq box35034_10_gram20_right_eq box35034_10_gram21_checked box35034_10_gram24_checked

def box35034_10_gram18 : Tree 11 := .split 0 0x0 1 7 (-123794306852361) box35034_10_gram19 box35034_10_gram20
private theorem box35034_10_gram18_checked : box35034_10_gram18.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram18_run box35034_10_gram18_left_eq box35034_10_gram18_right_eq box35034_10_gram19_checked box35034_10_gram20_checked

def box35034_10_gram8 : Tree 11 := .split 3 0x957454719741 3 7 (41095067563495) box35034_10_gram9 box35034_10_gram18
private theorem box35034_10_gram8_checked : box35034_10_gram8.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram8_run box35034_10_gram8_left_eq box35034_10_gram8_right_eq box35034_10_gram9_checked box35034_10_gram18_checked

def box35034_10_gram2 : Tree 11 := .split 0 0x0 1 7 (-148844954453674) box35034_10_gram3 box35034_10_gram8
private theorem box35034_10_gram2_checked : box35034_10_gram2.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram2_run box35034_10_gram2_left_eq box35034_10_gram2_right_eq box35034_10_gram3_checked box35034_10_gram8_checked

private def box35034_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram1_right.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a781327197417031732198402130321080737132703221303210a175327195417031732121303210547321737153a7813271))).map Grid.toRows)
private def box35034_10_gram27_run0 : Option (Grid 11) := box35034_10_gram27_run0Rows.map Grid.ofRows
private theorem box35034_10_gram27_run0_eq : (box35034_10_gram1_right.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a781327197417031732198402130321080737132703221303210a175327195417031732121303210547321737153a7813271)) = box35034_10_gram27_run0 := by decide +kernel

private def box35034_10_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run0.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a781327197417031732198402130321080737132703221303210a175327195417031))).map Grid.toRows)
private def box35034_10_gram27_run8 : Option (Grid 11) := box35034_10_gram27_run8Rows.map Grid.ofRows
private theorem box35034_10_gram27_run8_eq : (box35034_10_gram27_run0.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a781327197417031732198402130321080737132703221303210a175327195417031)) = box35034_10_gram27_run8 := by decide +kernel

private def box35034_10_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run8.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a78132719741703173219840213032108073))).map Grid.toRows)
private def box35034_10_gram27_run16 : Option (Grid 11) := box35034_10_gram27_run16Rows.map Grid.ofRows
private theorem box35034_10_gram27_run16_eq : (box35034_10_gram27_run8.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a78132719741703173219840213032108073)) = box35034_10_gram27_run16 := by decide +kernel

private def box35034_10_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run16.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a781))).map Grid.toRows)
private def box35034_10_gram27_run24 : Option (Grid 11) := box35034_10_gram27_run24Rows.map Grid.ofRows
private theorem box35034_10_gram27_run24_eq : (box35034_10_gram27_run16.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a781)) = box35034_10_gram27_run24 := by decide +kernel

private def box35034_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run24.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a2814081827132717031852173212130))).map Grid.toRows)
private def box35034_10_gram27_run32 : Option (Grid 11) := box35034_10_gram27_run32Rows.map Grid.ofRows
private theorem box35034_10_gram27_run32_eq : (box35034_10_gram27_run24.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a2814081827132717031852173212130)) = box35034_10_gram27_run32 := by decide +kernel

private def box35034_10_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run32.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781))).map Grid.toRows)
private def box35034_10_gram27_run40 : Option (Grid 11) := box35034_10_gram27_run40Rows.map Grid.ofRows
private theorem box35034_10_gram27_run40_eq : (box35034_10_gram27_run32.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781)) = box35034_10_gram27_run40 := by decide +kernel

private def box35034_10_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run40.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785))).map Grid.toRows)
private def box35034_10_gram27_run48 : Option (Grid 11) := box35034_10_gram27_run48Rows.map Grid.ofRows
private theorem box35034_10_gram27_run48_eq : (box35034_10_gram27_run40.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785)) = box35034_10_gram27_run48 := by decide +kernel

private def box35034_10_gram27_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run48.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a971))).map Grid.toRows)
private def box35034_10_gram27_run56 : Option (Grid 11) := box35034_10_gram27_run56Rows.map Grid.ofRows
private theorem box35034_10_gram27_run56_eq : (box35034_10_gram27_run48.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a971)) = box35034_10_gram27_run56 := by decide +kernel

private def box35034_10_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run56.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a175819392838273))).map Grid.toRows)
private def box35034_10_gram27_run64 : Option (Grid 11) := box35034_10_gram27_run64Rows.map Grid.ofRows
private theorem box35034_10_gram27_run64_eq : (box35034_10_gram27_run56.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a175819392838273)) = box35034_10_gram27_run64 := by decide +kernel

private def box35034_10_gram27_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run64.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a9719740))).map Grid.toRows)
private def box35034_10_gram27_run72 : Option (Grid 11) := box35034_10_gram27_run72Rows.map Grid.ofRows
private theorem box35034_10_gram27_run72_eq : (box35034_10_gram27_run64.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a9719740)) = box35034_10_gram27_run72 := by decide +kernel

private def box35034_10_gram27_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run72.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a921732153215021984021303210))).map Grid.toRows)
private def box35034_10_gram27_run80 : Option (Grid 11) := box35034_10_gram27_run80Rows.map Grid.ofRows
private theorem box35034_10_gram27_run80_eq : (box35034_10_gram27_run72.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a921732153215021984021303210)) = box35034_10_gram27_run80 := by decide +kernel

private def box35034_10_gram27_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run80.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a7813271))).map Grid.toRows)
private def box35034_10_gram27_run88 : Option (Grid 11) := box35034_10_gram27_run88Rows.map Grid.ofRows
private theorem box35034_10_gram27_run88_eq : (box35034_10_gram27_run80.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a7813271)) = box35034_10_gram27_run88 := by decide +kernel

private def box35034_10_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run88.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175))).map Grid.toRows)
private def box35034_10_gram27_run96 : Option (Grid 11) := box35034_10_gram27_run96Rows.map Grid.ofRows
private theorem box35034_10_gram27_run96_eq : (box35034_10_gram27_run88.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175)) = box35034_10_gram27_run96 := by decide +kernel

private def box35034_10_gram27_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run96.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152))).map Grid.toRows)
private def box35034_10_gram27_run104 : Option (Grid 11) := box35034_10_gram27_run104Rows.map Grid.ofRows
private theorem box35034_10_gram27_run104_eq : (box35034_10_gram27_run96.bind (run row35034Orientation.signs 8 0xa962a952a281954095a892a6a296a98392838273a962a352a152)) = box35034_10_gram27_run104 := by decide +kernel

private def box35034_10_gram27_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram27_run104.bind (run row35034Orientation.signs 5 0xa962a952a281954095a8))).map Grid.toRows)
private def box35034_10_gram27_run112 : Option (Grid 11) := box35034_10_gram27_run112Rows.map Grid.ofRows
private theorem box35034_10_gram27_run112_eq : (box35034_10_gram27_run104.bind (run row35034Orientation.signs 5 0xa962a952a281954095a8)) = box35034_10_gram27_run112 := by decide +kernel

private theorem box35034_10_gram27_run : box35034_10_gram1_right.bind (run row35034Orientation.signs 117 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a781327197417031732198402130321080737132703221303210a175327195417031732121303210547321737153a7813271) = box35034_10_gram27_run112 :=
  run_from_eq row35034Orientation.signs 8 109 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a781327197417031732198402130321080737132703221303210a175327195417031732121303210547321737153a7813271 box35034_10_gram27_run0_eq (run_from_eq row35034Orientation.signs 8 101 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a781327197417031732198402130321080737132703221303210a175327195417031 box35034_10_gram27_run8_eq (run_from_eq row35034Orientation.signs 8 93 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a78132719741703173219840213032108073 box35034_10_gram27_run16_eq (run_from_eq row35034Orientation.signs 8 85 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a781 box35034_10_gram27_run24_eq (run_from_eq row35034Orientation.signs 8 77 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a2814081827132717031852173212130 box35034_10_gram27_run32_eq (run_from_eq row35034Orientation.signs 8 69 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781 box35034_10_gram27_run40_eq (run_from_eq row35034Orientation.signs 8 61 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785 box35034_10_gram27_run48_eq (run_from_eq row35034Orientation.signs 8 53 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a971 box35034_10_gram27_run56_eq (run_from_eq row35034Orientation.signs 8 45 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a175819392838273 box35034_10_gram27_run64_eq (run_from_eq row35034Orientation.signs 8 37 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a9719740 box35034_10_gram27_run72_eq (run_from_eq row35034Orientation.signs 8 29 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a921732153215021984021303210 box35034_10_gram27_run80_eq (run_from_eq row35034Orientation.signs 8 21 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a7813271 box35034_10_gram27_run88_eq (run_from_eq row35034Orientation.signs 8 13 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175 box35034_10_gram27_run96_eq (run_from_eq row35034Orientation.signs 8 5 0xa962a952a281954095a892a6a296a98392838273a962a352a152 box35034_10_gram27_run104_eq (box35034_10_gram27_run112_eq))))))))))))))

def box35034_10_gram27 : Tree 11 := .close 117 0xa962a952a281954095a892a6a296a98392838273a962a352a152a281408154712130321092a6a296a175819392838273917380737132a78132717031a92173215321502198402130321092a6a296a1527132a2814081a971974021303210a296a785a17581939283827391738073a1527132a781a2814081a9713271703185217321974021303210a785a1758193827391738073a1527132a781a28140818271327170318521732121303210a17581938273917380737132a781327197417031732198402130321080737132703221303210a175327195417031732121303210547321737153a7813271
private theorem box35034_10_gram27_checked : box35034_10_gram27.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram27_run (by decide +kernel)

def box35034_10_gram1 : Tree 11 := .split 1 0x9174 3 7 (83649066281196) box35034_10_gram2 box35034_10_gram27
private theorem box35034_10_gram1_checked : box35034_10_gram1.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram1_run box35034_10_gram1_left_eq box35034_10_gram1_right_eq box35034_10_gram2_checked box35034_10_gram27_checked

private def box35034_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram0_right.bind (run row35034Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box35034_10_gram28_run0 : Option (Grid 11) := box35034_10_gram28_run0Rows.map Grid.ofRows
private theorem box35034_10_gram28_run0_eq : (box35034_10_gram0_right.bind (run row35034Orientation.signs 2 0x95415471)) = box35034_10_gram28_run0 := by decide +kernel

private theorem box35034_10_gram28_run : box35034_10_gram0_right.bind (run row35034Orientation.signs 2 0x95415471) = box35034_10_gram28_run0 :=
  box35034_10_gram28_run0_eq

private def box35034_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram28_run0 0 0 3 7 (98743659251047) false).map Grid.toRows)
private def box35034_10_gram28_left : Option (Grid 11) := box35034_10_gram28_leftRows.map Grid.ofRows
private theorem box35034_10_gram28_left_eq : splitChild? row35034Orientation.signs box35034_10_gram28_run0 0 0 3 7 (98743659251047) false = box35034_10_gram28_left := by decide +kernel

private def box35034_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram28_run0 0 0 3 7 (98743659251047) true).map Grid.toRows)
private def box35034_10_gram28_right : Option (Grid 11) := box35034_10_gram28_rightRows.map Grid.ofRows
private theorem box35034_10_gram28_right_eq : splitChild? row35034Orientation.signs box35034_10_gram28_run0 0 0 3 7 (98743659251047) true = box35034_10_gram28_right := by decide +kernel

private theorem box35034_10_gram29_run : box35034_10_gram28_left.bind (run row35034Orientation.signs 0 0x0) = box35034_10_gram28_left :=
  run_from_zero row35034Orientation.signs 0 box35034_10_gram28_left

private def box35034_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram28_left 0 0 1 7 (-48642364048421) false).map Grid.toRows)
private def box35034_10_gram29_left : Option (Grid 11) := box35034_10_gram29_leftRows.map Grid.ofRows
private theorem box35034_10_gram29_left_eq : splitChild? row35034Orientation.signs box35034_10_gram28_left 0 0 1 7 (-48642364048421) false = box35034_10_gram29_left := by decide +kernel

private def box35034_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram28_left 0 0 1 7 (-48642364048421) true).map Grid.toRows)
private def box35034_10_gram29_right : Option (Grid 11) := box35034_10_gram29_rightRows.map Grid.ofRows
private theorem box35034_10_gram29_right_eq : splitChild? row35034Orientation.signs box35034_10_gram28_left 0 0 1 7 (-48642364048421) true = box35034_10_gram29_right := by decide +kernel

private def box35034_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram29_left.bind (run row35034Orientation.signs 1 0x8541))).map Grid.toRows)
private def box35034_10_gram30_run0 : Option (Grid 11) := box35034_10_gram30_run0Rows.map Grid.ofRows
private theorem box35034_10_gram30_run0_eq : (box35034_10_gram29_left.bind (run row35034Orientation.signs 1 0x8541)) = box35034_10_gram30_run0 := by decide +kernel

private theorem box35034_10_gram30_run : box35034_10_gram29_left.bind (run row35034Orientation.signs 1 0x8541) = box35034_10_gram30_run0 :=
  box35034_10_gram30_run0_eq

private def box35034_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram30_run0 0 0 3 7 (48642364048420) false).map Grid.toRows)
private def box35034_10_gram30_left : Option (Grid 11) := box35034_10_gram30_leftRows.map Grid.ofRows
private theorem box35034_10_gram30_left_eq : splitChild? row35034Orientation.signs box35034_10_gram30_run0 0 0 3 7 (48642364048420) false = box35034_10_gram30_left := by decide +kernel

private def box35034_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram30_run0 0 0 3 7 (48642364048420) true).map Grid.toRows)
private def box35034_10_gram30_right : Option (Grid 11) := box35034_10_gram30_rightRows.map Grid.ofRows
private theorem box35034_10_gram30_right_eq : splitChild? row35034Orientation.signs box35034_10_gram30_run0 0 0 3 7 (48642364048420) true = box35034_10_gram30_right := by decide +kernel

private def box35034_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram30_left.bind (run row35034Orientation.signs 1 0x4375))).map Grid.toRows)
private def box35034_10_gram31_run0 : Option (Grid 11) := box35034_10_gram31_run0Rows.map Grid.ofRows
private theorem box35034_10_gram31_run0_eq : (box35034_10_gram30_left.bind (run row35034Orientation.signs 1 0x4375)) = box35034_10_gram31_run0 := by decide +kernel

private theorem box35034_10_gram31_run : box35034_10_gram30_left.bind (run row35034Orientation.signs 1 0x4375) = box35034_10_gram31_run0 :=
  box35034_10_gram31_run0_eq

private def box35034_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram31_run0 0 0 1 7 (-73693011649734) false).map Grid.toRows)
private def box35034_10_gram31_left : Option (Grid 11) := box35034_10_gram31_leftRows.map Grid.ofRows
private theorem box35034_10_gram31_left_eq : splitChild? row35034Orientation.signs box35034_10_gram31_run0 0 0 1 7 (-73693011649734) false = box35034_10_gram31_left := by decide +kernel

private def box35034_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram31_run0 0 0 1 7 (-73693011649734) true).map Grid.toRows)
private def box35034_10_gram31_right : Option (Grid 11) := box35034_10_gram31_rightRows.map Grid.ofRows
private theorem box35034_10_gram31_right_eq : splitChild? row35034Orientation.signs box35034_10_gram31_run0 0 0 1 7 (-73693011649734) true = box35034_10_gram31_right := by decide +kernel

private def box35034_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram31_left.bind (run row35034Orientation.signs 7 0x9741534150414031914354714371))).map Grid.toRows)
private def box35034_10_gram32_run0 : Option (Grid 11) := box35034_10_gram32_run0Rows.map Grid.ofRows
private theorem box35034_10_gram32_run0_eq : (box35034_10_gram31_left.bind (run row35034Orientation.signs 7 0x9741534150414031914354714371)) = box35034_10_gram32_run0 := by decide +kernel

private theorem box35034_10_gram32_run : box35034_10_gram31_left.bind (run row35034Orientation.signs 7 0x9741534150414031914354714371) = box35034_10_gram32_run0 :=
  box35034_10_gram32_run0_eq

private def box35034_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram32_run0 0 0 3 7 (23591716447107) false).map Grid.toRows)
private def box35034_10_gram32_left : Option (Grid 11) := box35034_10_gram32_leftRows.map Grid.ofRows
private theorem box35034_10_gram32_left_eq : splitChild? row35034Orientation.signs box35034_10_gram32_run0 0 0 3 7 (23591716447107) false = box35034_10_gram32_left := by decide +kernel

private def box35034_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram32_run0 0 0 3 7 (23591716447107) true).map Grid.toRows)
private def box35034_10_gram32_right : Option (Grid 11) := box35034_10_gram32_rightRows.map Grid.ofRows
private theorem box35034_10_gram32_right_eq : splitChild? row35034Orientation.signs box35034_10_gram32_run0 0 0 3 7 (23591716447107) true = box35034_10_gram32_right := by decide +kernel

private def box35034_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram32_left.bind (run row35034Orientation.signs 7 0x3250984050414031527343713250))).map Grid.toRows)
private def box35034_10_gram33_run0 : Option (Grid 11) := box35034_10_gram33_run0Rows.map Grid.ofRows
private theorem box35034_10_gram33_run0_eq : (box35034_10_gram32_left.bind (run row35034Orientation.signs 7 0x3250984050414031527343713250)) = box35034_10_gram33_run0 := by decide +kernel

private theorem box35034_10_gram33_run : box35034_10_gram32_left.bind (run row35034Orientation.signs 7 0x3250984050414031527343713250) = box35034_10_gram33_run0 :=
  box35034_10_gram33_run0_eq

private def box35034_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram33_run0 0 0 1 7 (-86218335450391) false).map Grid.toRows)
private def box35034_10_gram33_left : Option (Grid 11) := box35034_10_gram33_leftRows.map Grid.ofRows
private theorem box35034_10_gram33_left_eq : splitChild? row35034Orientation.signs box35034_10_gram33_run0 0 0 1 7 (-86218335450391) false = box35034_10_gram33_left := by decide +kernel

private def box35034_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram33_run0 0 0 1 7 (-86218335450391) true).map Grid.toRows)
private def box35034_10_gram33_right : Option (Grid 11) := box35034_10_gram33_rightRows.map Grid.ofRows
private theorem box35034_10_gram33_right_eq : splitChild? row35034Orientation.signs box35034_10_gram33_run0 0 0 1 7 (-86218335450391) true = box35034_10_gram33_right := by decide +kernel

private def box35034_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram33_left.bind (run row35034Orientation.signs 8 0x5096609565a260a26592a0529540a29692539053a971534150414031325097409540a785a17552739143a7818571547143717031))).map Grid.toRows)
private def box35034_10_gram34_run0 : Option (Grid 11) := box35034_10_gram34_run0Rows.map Grid.ofRows
private theorem box35034_10_gram34_run0_eq : (box35034_10_gram33_left.bind (run row35034Orientation.signs 8 0x5096609565a260a26592a0529540a29692539053a971534150414031325097409540a785a17552739143a7818571547143717031)) = box35034_10_gram34_run0 := by decide +kernel

private def box35034_10_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram34_run0.bind (run row35034Orientation.signs 8 0x5096609565a260a26592a0529540a29692539053a971534150414031325097409540a785))).map Grid.toRows)
private def box35034_10_gram34_run8 : Option (Grid 11) := box35034_10_gram34_run8Rows.map Grid.ofRows
private theorem box35034_10_gram34_run8_eq : (box35034_10_gram34_run0.bind (run row35034Orientation.signs 8 0x5096609565a260a26592a0529540a29692539053a971534150414031325097409540a785)) = box35034_10_gram34_run8 := by decide +kernel

private def box35034_10_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram34_run8.bind (run row35034Orientation.signs 8 0x5096609565a260a26592a0529540a29692539053))).map Grid.toRows)
private def box35034_10_gram34_run16 : Option (Grid 11) := box35034_10_gram34_run16Rows.map Grid.ofRows
private theorem box35034_10_gram34_run16_eq : (box35034_10_gram34_run8.bind (run row35034Orientation.signs 8 0x5096609565a260a26592a0529540a29692539053)) = box35034_10_gram34_run16 := by decide +kernel

private def box35034_10_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram34_run16.bind (run row35034Orientation.signs 2 0x50966095))).map Grid.toRows)
private def box35034_10_gram34_run24 : Option (Grid 11) := box35034_10_gram34_run24Rows.map Grid.ofRows
private theorem box35034_10_gram34_run24_eq : (box35034_10_gram34_run16.bind (run row35034Orientation.signs 2 0x50966095)) = box35034_10_gram34_run24 := by decide +kernel

private theorem box35034_10_gram34_run : box35034_10_gram33_left.bind (run row35034Orientation.signs 26 0x5096609565a260a26592a0529540a29692539053a971534150414031325097409540a785a17552739143a7818571547143717031) = box35034_10_gram34_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x5096609565a260a26592a0529540a29692539053a971534150414031325097409540a785a17552739143a7818571547143717031 box35034_10_gram34_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x5096609565a260a26592a0529540a29692539053a971534150414031325097409540a785 box35034_10_gram34_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x5096609565a260a26592a0529540a29692539053 box35034_10_gram34_run16_eq (box35034_10_gram34_run24_eq)))

def box35034_10_gram34 : Tree 11 := .close 26 0x5096609565a260a26592a0529540a29692539053a971534150414031325097409540a785a17552739143a7818571547143717031
private theorem box35034_10_gram34_checked : box35034_10_gram34.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram34_run (by decide +kernel)

private def box35034_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram33_right.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a296a983925390535341504140319540a387a785857154714371))).map Grid.toRows)
private def box35034_10_gram35_run0 : Option (Grid 11) := box35034_10_gram35_run0Rows.map Grid.ofRows
private theorem box35034_10_gram35_run0_eq : (box35034_10_gram33_right.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a296a983925390535341504140319540a387a785857154714371)) = box35034_10_gram35_run0 := by decide +kernel

private def box35034_10_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram35_run0.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a296a983925390535341))).map Grid.toRows)
private def box35034_10_gram35_run8 : Option (Grid 11) := box35034_10_gram35_run8Rows.map Grid.ofRows
private theorem box35034_10_gram35_run8_eq : (box35034_10_gram35_run0.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a296a983925390535341)) = box35034_10_gram35_run8 := by decide +kernel

private def box35034_10_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram35_run8.bind (run row35034Orientation.signs 5 0x92a6a296a9839253a352))).map Grid.toRows)
private def box35034_10_gram35_run16 : Option (Grid 11) := box35034_10_gram35_run16Rows.map Grid.ofRows
private theorem box35034_10_gram35_run16_eq : (box35034_10_gram35_run8.bind (run row35034Orientation.signs 5 0x92a6a296a9839253a352)) = box35034_10_gram35_run16 := by decide +kernel

private theorem box35034_10_gram35_run : box35034_10_gram33_right.bind (run row35034Orientation.signs 21 0x92a6a296a9839253a352325098409540a296a983925390535341504140319540a387a785857154714371) = box35034_10_gram35_run16 :=
  run_from_eq row35034Orientation.signs 8 13 0x92a6a296a9839253a352325098409540a296a983925390535341504140319540a387a785857154714371 box35034_10_gram35_run0_eq (run_from_eq row35034Orientation.signs 8 5 0x92a6a296a9839253a352325098409540a296a983925390535341 box35034_10_gram35_run8_eq (box35034_10_gram35_run16_eq))

def box35034_10_gram35 : Tree 11 := .close 21 0x92a6a296a9839253a352325098409540a296a983925390535341504140319540a387a785857154714371
private theorem box35034_10_gram35_checked : box35034_10_gram35.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram35_run (by decide +kernel)

def box35034_10_gram33 : Tree 11 := .split 7 0x3250984050414031527343713250 1 7 (-86218335450391) box35034_10_gram34 box35034_10_gram35
private theorem box35034_10_gram33_checked : box35034_10_gram33.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram33_run box35034_10_gram33_left_eq box35034_10_gram33_right_eq box35034_10_gram34_checked box35034_10_gram35_checked

private def box35034_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram32_right.bind (run row35034Orientation.signs 8 0xa175a781325052733250a785857352733250))).map Grid.toRows)
private def box35034_10_gram36_run0 : Option (Grid 11) := box35034_10_gram36_run0Rows.map Grid.ofRows
private theorem box35034_10_gram36_run0_eq : (box35034_10_gram32_right.bind (run row35034Orientation.signs 8 0xa175a781325052733250a785857352733250)) = box35034_10_gram36_run0 := by decide +kernel

private def box35034_10_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram36_run0.bind (run row35034Orientation.signs 1 0xa175))).map Grid.toRows)
private def box35034_10_gram36_run8 : Option (Grid 11) := box35034_10_gram36_run8Rows.map Grid.ofRows
private theorem box35034_10_gram36_run8_eq : (box35034_10_gram36_run0.bind (run row35034Orientation.signs 1 0xa175)) = box35034_10_gram36_run8 := by decide +kernel

private theorem box35034_10_gram36_run : box35034_10_gram32_right.bind (run row35034Orientation.signs 9 0xa175a781325052733250a785857352733250) = box35034_10_gram36_run8 :=
  run_from_eq row35034Orientation.signs 8 1 0xa175a781325052733250a785857352733250 box35034_10_gram36_run0_eq (box35034_10_gram36_run8_eq)

private def box35034_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram36_run8 0 0 1 7 (-86218335450391) false).map Grid.toRows)
private def box35034_10_gram36_left : Option (Grid 11) := box35034_10_gram36_leftRows.map Grid.ofRows
private theorem box35034_10_gram36_left_eq : splitChild? row35034Orientation.signs box35034_10_gram36_run8 0 0 1 7 (-86218335450391) false = box35034_10_gram36_left := by decide +kernel

private def box35034_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram36_run8 0 0 1 7 (-86218335450391) true).map Grid.toRows)
private def box35034_10_gram36_right : Option (Grid 11) := box35034_10_gram36_rightRows.map Grid.ofRows
private theorem box35034_10_gram36_right_eq : splitChild? row35034Orientation.signs box35034_10_gram36_run8 0 0 1 7 (-86218335450391) true = box35034_10_gram36_right := by decide +kernel

private def box35034_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram36_left.bind (run row35034Orientation.signs 8 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a28585738273527392539053a9718471534150414031327097409540a785a17585735273817380739143a7815471537143717031))).map Grid.toRows)
private def box35034_10_gram37_run0 : Option (Grid 11) := box35034_10_gram37_run0Rows.map Grid.ofRows
private theorem box35034_10_gram37_run0_eq : (box35034_10_gram36_left.bind (run row35034Orientation.signs 8 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a28585738273527392539053a9718471534150414031327097409540a785a17585735273817380739143a7815471537143717031)) = box35034_10_gram37_run0 := by decide +kernel

private def box35034_10_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram37_run0.bind (run row35034Orientation.signs 8 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a28585738273527392539053a9718471534150414031327097409540a785a17585735273))).map Grid.toRows)
private def box35034_10_gram37_run8 : Option (Grid 11) := box35034_10_gram37_run8Rows.map Grid.ofRows
private theorem box35034_10_gram37_run8_eq : (box35034_10_gram37_run0.bind (run row35034Orientation.signs 8 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a28585738273527392539053a9718471534150414031327097409540a785a17585735273)) = box35034_10_gram37_run8 := by decide +kernel

private def box35034_10_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram37_run8.bind (run row35034Orientation.signs 8 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a28585738273527392539053a971847153415041))).map Grid.toRows)
private def box35034_10_gram37_run16 : Option (Grid 11) := box35034_10_gram37_run16Rows.map Grid.ofRows
private theorem box35034_10_gram37_run16_eq : (box35034_10_gram37_run8.bind (run row35034Orientation.signs 8 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a28585738273527392539053a971847153415041)) = box35034_10_gram37_run16 := by decide +kernel

private def box35034_10_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram37_run16.bind (run row35034Orientation.signs 8 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a2858573))).map Grid.toRows)
private def box35034_10_gram37_run24 : Option (Grid 11) := box35034_10_gram37_run24Rows.map Grid.ofRows
private theorem box35034_10_gram37_run24_eq : (box35034_10_gram37_run16.bind (run row35034Orientation.signs 8 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a2858573)) = box35034_10_gram37_run24 := by decide +kernel

private def box35034_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram37_run24.bind (run row35034Orientation.signs 8 0x90a5a084a493a983a083905395a2a962a952))).map Grid.toRows)
private def box35034_10_gram37_run32 : Option (Grid 11) := box35034_10_gram37_run32Rows.map Grid.ofRows
private theorem box35034_10_gram37_run32_eq : (box35034_10_gram37_run24.bind (run row35034Orientation.signs 8 0x90a5a084a493a983a083905395a2a962a952)) = box35034_10_gram37_run32 := by decide +kernel

private def box35034_10_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram37_run32.bind (run row35034Orientation.signs 1 0x90a5))).map Grid.toRows)
private def box35034_10_gram37_run40 : Option (Grid 11) := box35034_10_gram37_run40Rows.map Grid.ofRows
private theorem box35034_10_gram37_run40_eq : (box35034_10_gram37_run32.bind (run row35034Orientation.signs 1 0x90a5)) = box35034_10_gram37_run40 := by decide +kernel

private theorem box35034_10_gram37_run : box35034_10_gram36_left.bind (run row35034Orientation.signs 41 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a28585738273527392539053a9718471534150414031327097409540a785a17585735273817380739143a7815471537143717031) = box35034_10_gram37_run40 :=
  run_from_eq row35034Orientation.signs 8 33 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a28585738273527392539053a9718471534150414031327097409540a785a17585735273817380739143a7815471537143717031 box35034_10_gram37_run0_eq (run_from_eq row35034Orientation.signs 8 25 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a28585738273527392539053a9718471534150414031327097409540a785a17585735273 box35034_10_gram37_run8_eq (run_from_eq row35034Orientation.signs 8 17 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a28585738273527392539053a971847153415041 box35034_10_gram37_run16_eq (run_from_eq row35034Orientation.signs 8 9 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a2858573 box35034_10_gram37_run24_eq (run_from_eq row35034Orientation.signs 8 1 0x90a5a084a493a983a083905395a2a962a952 box35034_10_gram37_run32_eq (box35034_10_gram37_run40_eq)))))

def box35034_10_gram37 : Tree 11 := .close 41 0x90a5a084a493a983a083905395a2a962a952a35232509840954092a6a296a28585738273527392539053a9718471534150414031327097409540a785a17585735273817380739143a7815471537143717031
private theorem box35034_10_gram37_checked : box35034_10_gram37.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram37_run (by decide +kernel)

private def box35034_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram36_right.bind (run row35034Orientation.signs 8 0x52a8a2968273527392533250a9409540a475a0848573a052a781534150414031a485a4758073547143717031))).map Grid.toRows)
private def box35034_10_gram38_run0 : Option (Grid 11) := box35034_10_gram38_run0Rows.map Grid.ofRows
private theorem box35034_10_gram38_run0_eq : (box35034_10_gram36_right.bind (run row35034Orientation.signs 8 0x52a8a2968273527392533250a9409540a475a0848573a052a781534150414031a485a4758073547143717031)) = box35034_10_gram38_run0 := by decide +kernel

private def box35034_10_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram38_run0.bind (run row35034Orientation.signs 8 0x52a8a2968273527392533250a9409540a475a0848573a052a7815341))).map Grid.toRows)
private def box35034_10_gram38_run8 : Option (Grid 11) := box35034_10_gram38_run8Rows.map Grid.ofRows
private theorem box35034_10_gram38_run8_eq : (box35034_10_gram38_run0.bind (run row35034Orientation.signs 8 0x52a8a2968273527392533250a9409540a475a0848573a052a7815341)) = box35034_10_gram38_run8 := by decide +kernel

private def box35034_10_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram38_run8.bind (run row35034Orientation.signs 6 0x52a8a2968273527392533250))).map Grid.toRows)
private def box35034_10_gram38_run16 : Option (Grid 11) := box35034_10_gram38_run16Rows.map Grid.ofRows
private theorem box35034_10_gram38_run16_eq : (box35034_10_gram38_run8.bind (run row35034Orientation.signs 6 0x52a8a2968273527392533250)) = box35034_10_gram38_run16 := by decide +kernel

private theorem box35034_10_gram38_run : box35034_10_gram36_right.bind (run row35034Orientation.signs 22 0x52a8a2968273527392533250a9409540a475a0848573a052a781534150414031a485a4758073547143717031) = box35034_10_gram38_run16 :=
  run_from_eq row35034Orientation.signs 8 14 0x52a8a2968273527392533250a9409540a475a0848573a052a781534150414031a485a4758073547143717031 box35034_10_gram38_run0_eq (run_from_eq row35034Orientation.signs 8 6 0x52a8a2968273527392533250a9409540a475a0848573a052a7815341 box35034_10_gram38_run8_eq (box35034_10_gram38_run16_eq))

def box35034_10_gram38 : Tree 11 := .close 22 0x52a8a2968273527392533250a9409540a475a0848573a052a781534150414031a485a4758073547143717031
private theorem box35034_10_gram38_checked : box35034_10_gram38.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram38_run (by decide +kernel)

def box35034_10_gram36 : Tree 11 := .split 9 0xa175a781325052733250a785857352733250 1 7 (-86218335450391) box35034_10_gram37 box35034_10_gram38
private theorem box35034_10_gram36_checked : box35034_10_gram36.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram36_run box35034_10_gram36_left_eq box35034_10_gram36_right_eq box35034_10_gram37_checked box35034_10_gram38_checked

def box35034_10_gram32 : Tree 11 := .split 7 0x9741534150414031914354714371 3 7 (23591716447107) box35034_10_gram33 box35034_10_gram36
private theorem box35034_10_gram32_checked : box35034_10_gram32.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram32_run box35034_10_gram32_left_eq box35034_10_gram32_right_eq box35034_10_gram33_checked box35034_10_gram36_checked

private def box35034_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram31_right.bind (run row35034Orientation.signs 8 0x21733250954021303210a4752173504140313210a7852173a78185715471437150717031))).map Grid.toRows)
private def box35034_10_gram39_run0 : Option (Grid 11) := box35034_10_gram39_run0Rows.map Grid.ofRows
private theorem box35034_10_gram39_run0_eq : (box35034_10_gram31_right.bind (run row35034Orientation.signs 8 0x21733250954021303210a4752173504140313210a7852173a78185715471437150717031)) = box35034_10_gram39_run0 := by decide +kernel

private def box35034_10_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram39_run0.bind (run row35034Orientation.signs 8 0x21733250954021303210a4752173504140313210))).map Grid.toRows)
private def box35034_10_gram39_run8 : Option (Grid 11) := box35034_10_gram39_run8Rows.map Grid.ofRows
private theorem box35034_10_gram39_run8_eq : (box35034_10_gram39_run0.bind (run row35034Orientation.signs 8 0x21733250954021303210a4752173504140313210)) = box35034_10_gram39_run8 := by decide +kernel

private def box35034_10_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram39_run8.bind (run row35034Orientation.signs 2 0x21733250))).map Grid.toRows)
private def box35034_10_gram39_run16 : Option (Grid 11) := box35034_10_gram39_run16Rows.map Grid.ofRows
private theorem box35034_10_gram39_run16_eq : (box35034_10_gram39_run8.bind (run row35034Orientation.signs 2 0x21733250)) = box35034_10_gram39_run16 := by decide +kernel

private theorem box35034_10_gram39_run : box35034_10_gram31_right.bind (run row35034Orientation.signs 18 0x21733250954021303210a4752173504140313210a7852173a78185715471437150717031) = box35034_10_gram39_run16 :=
  run_from_eq row35034Orientation.signs 8 10 0x21733250954021303210a4752173504140313210a7852173a78185715471437150717031 box35034_10_gram39_run0_eq (run_from_eq row35034Orientation.signs 8 2 0x21733250954021303210a4752173504140313210 box35034_10_gram39_run8_eq (box35034_10_gram39_run16_eq))

private def box35034_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram39_run16 0 0 3 7 (23591716447107) false).map Grid.toRows)
private def box35034_10_gram39_left : Option (Grid 11) := box35034_10_gram39_leftRows.map Grid.ofRows
private theorem box35034_10_gram39_left_eq : splitChild? row35034Orientation.signs box35034_10_gram39_run16 0 0 3 7 (23591716447107) false = box35034_10_gram39_left := by decide +kernel

private def box35034_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram39_run16 0 0 3 7 (23591716447107) true).map Grid.toRows)
private def box35034_10_gram39_right : Option (Grid 11) := box35034_10_gram39_rightRows.map Grid.ofRows
private theorem box35034_10_gram39_right_eq : splitChild? row35034Orientation.signs box35034_10_gram39_run16 0 0 3 7 (23591716447107) true = box35034_10_gram39_right := by decide +kernel

private def box35034_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram39_left.bind (run row35034Orientation.signs 8 0xa182a152827121303210a296a285827352732173925385718271a950a940954021303210a0848173217380735073a052703121303210))).map Grid.toRows)
private def box35034_10_gram40_run0 : Option (Grid 11) := box35034_10_gram40_run0Rows.map Grid.ofRows
private theorem box35034_10_gram40_run0_eq : (box35034_10_gram39_left.bind (run row35034Orientation.signs 8 0xa182a152827121303210a296a285827352732173925385718271a950a940954021303210a0848173217380735073a052703121303210)) = box35034_10_gram40_run0 := by decide +kernel

private def box35034_10_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram40_run0.bind (run row35034Orientation.signs 8 0xa182a152827121303210a296a285827352732173925385718271a950a940954021303210a084))).map Grid.toRows)
private def box35034_10_gram40_run8 : Option (Grid 11) := box35034_10_gram40_run8Rows.map Grid.ofRows
private theorem box35034_10_gram40_run8_eq : (box35034_10_gram40_run0.bind (run row35034Orientation.signs 8 0xa182a152827121303210a296a285827352732173925385718271a950a940954021303210a084)) = box35034_10_gram40_run8 := by decide +kernel

private def box35034_10_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram40_run8.bind (run row35034Orientation.signs 8 0xa182a152827121303210a296a2858273527321739253))).map Grid.toRows)
private def box35034_10_gram40_run16 : Option (Grid 11) := box35034_10_gram40_run16Rows.map Grid.ofRows
private theorem box35034_10_gram40_run16_eq : (box35034_10_gram40_run8.bind (run row35034Orientation.signs 8 0xa182a152827121303210a296a2858273527321739253)) = box35034_10_gram40_run16 := by decide +kernel

private def box35034_10_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram40_run16.bind (run row35034Orientation.signs 3 0xa182a1528271))).map Grid.toRows)
private def box35034_10_gram40_run24 : Option (Grid 11) := box35034_10_gram40_run24Rows.map Grid.ofRows
private theorem box35034_10_gram40_run24_eq : (box35034_10_gram40_run16.bind (run row35034Orientation.signs 3 0xa182a1528271)) = box35034_10_gram40_run24 := by decide +kernel

private theorem box35034_10_gram40_run : box35034_10_gram39_left.bind (run row35034Orientation.signs 27 0xa182a152827121303210a296a285827352732173925385718271a950a940954021303210a0848173217380735073a052703121303210) = box35034_10_gram40_run24 :=
  run_from_eq row35034Orientation.signs 8 19 0xa182a152827121303210a296a285827352732173925385718271a950a940954021303210a0848173217380735073a052703121303210 box35034_10_gram40_run0_eq (run_from_eq row35034Orientation.signs 8 11 0xa182a152827121303210a296a285827352732173925385718271a950a940954021303210a084 box35034_10_gram40_run8_eq (run_from_eq row35034Orientation.signs 8 3 0xa182a152827121303210a296a2858273527321739253 box35034_10_gram40_run16_eq (box35034_10_gram40_run24_eq)))

def box35034_10_gram40 : Tree 11 := .close 27 0xa182a152827121303210a296a285827352732173925385718271a950a940954021303210a0848173217380735073a052703121303210
private theorem box35034_10_gram40_checked : box35034_10_gram40.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram40_run (by decide +kernel)

private def box35034_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram39_right.bind (run row35034Orientation.signs 8 0x8273659232109253a052213032105273217321303210))).map Grid.toRows)
private def box35034_10_gram41_run0 : Option (Grid 11) := box35034_10_gram41_run0Rows.map Grid.ofRows
private theorem box35034_10_gram41_run0_eq : (box35034_10_gram39_right.bind (run row35034Orientation.signs 8 0x8273659232109253a052213032105273217321303210)) = box35034_10_gram41_run0 := by decide +kernel

private def box35034_10_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram41_run0.bind (run row35034Orientation.signs 3 0x827365923210))).map Grid.toRows)
private def box35034_10_gram41_run8 : Option (Grid 11) := box35034_10_gram41_run8Rows.map Grid.ofRows
private theorem box35034_10_gram41_run8_eq : (box35034_10_gram41_run0.bind (run row35034Orientation.signs 3 0x827365923210)) = box35034_10_gram41_run8 := by decide +kernel

private theorem box35034_10_gram41_run : box35034_10_gram39_right.bind (run row35034Orientation.signs 11 0x8273659232109253a052213032105273217321303210) = box35034_10_gram41_run8 :=
  run_from_eq row35034Orientation.signs 8 3 0x8273659232109253a052213032105273217321303210 box35034_10_gram41_run0_eq (box35034_10_gram41_run8_eq)

private def box35034_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram41_run8 0 0 1 7 (-61167687849078) false).map Grid.toRows)
private def box35034_10_gram41_left : Option (Grid 11) := box35034_10_gram41_leftRows.map Grid.ofRows
private theorem box35034_10_gram41_left_eq : splitChild? row35034Orientation.signs box35034_10_gram41_run8 0 0 1 7 (-61167687849078) false = box35034_10_gram41_left := by decide +kernel

private def box35034_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram41_run8 0 0 1 7 (-61167687849078) true).map Grid.toRows)
private def box35034_10_gram41_right : Option (Grid 11) := box35034_10_gram41_rightRows.map Grid.ofRows
private theorem box35034_10_gram41_right_eq : splitChild? row35034Orientation.signs box35034_10_gram41_run8 0 0 1 7 (-61167687849078) true = box35034_10_gram41_right := by decide +kernel

private def box35034_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram41_left.bind (run row35034Orientation.signs 8 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296a285a375a084527392539053534150414031a94098409540a785a475a084527380739053a78185715471537143717031))).map Grid.toRows)
private def box35034_10_gram42_run0 : Option (Grid 11) := box35034_10_gram42_run0Rows.map Grid.ofRows
private theorem box35034_10_gram42_run0_eq : (box35034_10_gram41_left.bind (run row35034Orientation.signs 8 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296a285a375a084527392539053534150414031a94098409540a785a475a084527380739053a78185715471537143717031)) = box35034_10_gram42_run0 := by decide +kernel

private def box35034_10_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram42_run0.bind (run row35034Orientation.signs 8 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296a285a375a084527392539053534150414031a94098409540a785a475a0845273))).map Grid.toRows)
private def box35034_10_gram42_run8 : Option (Grid 11) := box35034_10_gram42_run8Rows.map Grid.ofRows
private theorem box35034_10_gram42_run8_eq : (box35034_10_gram42_run0.bind (run row35034Orientation.signs 8 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296a285a375a084527392539053534150414031a94098409540a785a475a0845273)) = box35034_10_gram42_run8 := by decide +kernel

private def box35034_10_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram42_run8.bind (run row35034Orientation.signs 8 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296a285a375a08452739253905353415041))).map Grid.toRows)
private def box35034_10_gram42_run16 : Option (Grid 11) := box35034_10_gram42_run16Rows.map Grid.ofRows
private theorem box35034_10_gram42_run16_eq : (box35034_10_gram42_run8.bind (run row35034Orientation.signs 8 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296a285a375a08452739253905353415041)) = box35034_10_gram42_run16 := by decide +kernel

private def box35034_10_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram42_run16.bind (run row35034Orientation.signs 8 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296))).map Grid.toRows)
private def box35034_10_gram42_run24 : Option (Grid 11) := box35034_10_gram42_run24Rows.map Grid.ofRows
private theorem box35034_10_gram42_run24_eq : (box35034_10_gram42_run16.bind (run row35034Orientation.signs 8 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296)) = box35034_10_gram42_run24 := by decide +kernel

private def box35034_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram42_run24.bind (run row35034Orientation.signs 6 0xa095a084a493a983a0839053))).map Grid.toRows)
private def box35034_10_gram42_run32 : Option (Grid 11) := box35034_10_gram42_run32Rows.map Grid.ofRows
private theorem box35034_10_gram42_run32_eq : (box35034_10_gram42_run24.bind (run row35034Orientation.signs 6 0xa095a084a493a983a0839053)) = box35034_10_gram42_run32 := by decide +kernel

private theorem box35034_10_gram42_run : box35034_10_gram41_left.bind (run row35034Orientation.signs 38 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296a285a375a084527392539053534150414031a94098409540a785a475a084527380739053a78185715471537143717031) = box35034_10_gram42_run32 :=
  run_from_eq row35034Orientation.signs 8 30 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296a285a375a084527392539053534150414031a94098409540a785a475a084527380739053a78185715471537143717031 box35034_10_gram42_run0_eq (run_from_eq row35034Orientation.signs 8 22 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296a285a375a084527392539053534150414031a94098409540a785a475a0845273 box35034_10_gram42_run8_eq (run_from_eq row35034Orientation.signs 8 14 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296a285a375a08452739253905353415041 box35034_10_gram42_run16_eq (run_from_eq row35034Orientation.signs 8 6 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296 box35034_10_gram42_run24_eq (box35034_10_gram42_run32_eq))))

def box35034_10_gram42 : Tree 11 := .close 38 0xa095a084a493a983a083905395a2a962a352a950a45032509540a296a285a375a084527392539053534150414031a94098409540a785a475a084527380739053a78185715471537143717031
private theorem box35034_10_gram42_checked : box35034_10_gram42.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram42_run (by decide +kernel)

private def box35034_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram41_right.bind (run row35034Orientation.signs 8 0x52a6a2858271659095402130321090536072765253415041403195405273217385715471537143717031))).map Grid.toRows)
private def box35034_10_gram43_run0 : Option (Grid 11) := box35034_10_gram43_run0Rows.map Grid.ofRows
private theorem box35034_10_gram43_run0_eq : (box35034_10_gram41_right.bind (run row35034Orientation.signs 8 0x52a6a2858271659095402130321090536072765253415041403195405273217385715471537143717031)) = box35034_10_gram43_run0 := by decide +kernel

private def box35034_10_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram43_run0.bind (run row35034Orientation.signs 8 0x52a6a28582716590954021303210905360727652534150414031))).map Grid.toRows)
private def box35034_10_gram43_run8 : Option (Grid 11) := box35034_10_gram43_run8Rows.map Grid.ofRows
private theorem box35034_10_gram43_run8_eq : (box35034_10_gram43_run0.bind (run row35034Orientation.signs 8 0x52a6a28582716590954021303210905360727652534150414031)) = box35034_10_gram43_run8 := by decide +kernel

private def box35034_10_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram43_run8.bind (run row35034Orientation.signs 5 0x52a6a285827165909540))).map Grid.toRows)
private def box35034_10_gram43_run16 : Option (Grid 11) := box35034_10_gram43_run16Rows.map Grid.ofRows
private theorem box35034_10_gram43_run16_eq : (box35034_10_gram43_run8.bind (run row35034Orientation.signs 5 0x52a6a285827165909540)) = box35034_10_gram43_run16 := by decide +kernel

private theorem box35034_10_gram43_run : box35034_10_gram41_right.bind (run row35034Orientation.signs 21 0x52a6a2858271659095402130321090536072765253415041403195405273217385715471537143717031) = box35034_10_gram43_run16 :=
  run_from_eq row35034Orientation.signs 8 13 0x52a6a2858271659095402130321090536072765253415041403195405273217385715471537143717031 box35034_10_gram43_run0_eq (run_from_eq row35034Orientation.signs 8 5 0x52a6a28582716590954021303210905360727652534150414031 box35034_10_gram43_run8_eq (box35034_10_gram43_run16_eq))

def box35034_10_gram43 : Tree 11 := .close 21 0x52a6a2858271659095402130321090536072765253415041403195405273217385715471537143717031
private theorem box35034_10_gram43_checked : box35034_10_gram43.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram43_run (by decide +kernel)

def box35034_10_gram41 : Tree 11 := .split 11 0x8273659232109253a052213032105273217321303210 1 7 (-61167687849078) box35034_10_gram42 box35034_10_gram43
private theorem box35034_10_gram41_checked : box35034_10_gram41.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram41_run box35034_10_gram41_left_eq box35034_10_gram41_right_eq box35034_10_gram42_checked box35034_10_gram43_checked

def box35034_10_gram39 : Tree 11 := .split 18 0x21733250954021303210a4752173504140313210a7852173a78185715471437150717031 3 7 (23591716447107) box35034_10_gram40 box35034_10_gram41
private theorem box35034_10_gram39_checked : box35034_10_gram39.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram39_run box35034_10_gram39_left_eq box35034_10_gram39_right_eq box35034_10_gram40_checked box35034_10_gram41_checked

def box35034_10_gram31 : Tree 11 := .split 1 0x4375 1 7 (-73693011649734) box35034_10_gram32 box35034_10_gram39
private theorem box35034_10_gram31_checked : box35034_10_gram31.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram31_run box35034_10_gram31_left_eq box35034_10_gram31_right_eq box35034_10_gram32_checked box35034_10_gram39_checked

private theorem box35034_10_gram44_run : box35034_10_gram30_right.bind (run row35034Orientation.signs 0 0x0) = box35034_10_gram30_right :=
  run_from_zero row35034Orientation.signs 0 box35034_10_gram30_right

private def box35034_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram30_right 0 0 3 7 (73693011649733) false).map Grid.toRows)
private def box35034_10_gram44_left : Option (Grid 11) := box35034_10_gram44_leftRows.map Grid.ofRows
private theorem box35034_10_gram44_left_eq : splitChild? row35034Orientation.signs box35034_10_gram30_right 0 0 3 7 (73693011649733) false = box35034_10_gram44_left := by decide +kernel

private def box35034_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram30_right 0 0 3 7 (73693011649733) true).map Grid.toRows)
private def box35034_10_gram44_right : Option (Grid 11) := box35034_10_gram44_rightRows.map Grid.ofRows
private theorem box35034_10_gram44_right_eq : splitChild? row35034Orientation.signs box35034_10_gram30_right 0 0 3 7 (73693011649733) true = box35034_10_gram44_right := by decide +kernel

private def box35034_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram44_left.bind (run row35034Orientation.signs 1 0x4375))).map Grid.toRows)
private def box35034_10_gram45_run0 : Option (Grid 11) := box35034_10_gram45_run0Rows.map Grid.ofRows
private theorem box35034_10_gram45_run0_eq : (box35034_10_gram44_left.bind (run row35034Orientation.signs 1 0x4375)) = box35034_10_gram45_run0 := by decide +kernel

private theorem box35034_10_gram45_run : box35034_10_gram44_left.bind (run row35034Orientation.signs 1 0x4375) = box35034_10_gram45_run0 :=
  box35034_10_gram45_run0_eq

private def box35034_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram45_run0 0 0 1 7 (-73693011649734) false).map Grid.toRows)
private def box35034_10_gram45_left : Option (Grid 11) := box35034_10_gram45_leftRows.map Grid.ofRows
private theorem box35034_10_gram45_left_eq : splitChild? row35034Orientation.signs box35034_10_gram45_run0 0 0 1 7 (-73693011649734) false = box35034_10_gram45_left := by decide +kernel

private def box35034_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram45_run0 0 0 1 7 (-73693011649734) true).map Grid.toRows)
private def box35034_10_gram45_right : Option (Grid 11) := box35034_10_gram45_rightRows.map Grid.ofRows
private theorem box35034_10_gram45_right_eq : splitChild? row35034Orientation.signs box35034_10_gram45_run0 0 0 1 7 (-73693011649734) true = box35034_10_gram45_right := by decide +kernel

private def box35034_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram45_left.bind (run row35034Orientation.signs 8 0xa175a78585739753534132709540547143717031))).map Grid.toRows)
private def box35034_10_gram46_run0 : Option (Grid 11) := box35034_10_gram46_run0Rows.map Grid.ofRows
private theorem box35034_10_gram46_run0_eq : (box35034_10_gram45_left.bind (run row35034Orientation.signs 8 0xa175a78585739753534132709540547143717031)) = box35034_10_gram46_run0 := by decide +kernel

private def box35034_10_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram46_run0.bind (run row35034Orientation.signs 2 0xa175a785))).map Grid.toRows)
private def box35034_10_gram46_run8 : Option (Grid 11) := box35034_10_gram46_run8Rows.map Grid.ofRows
private theorem box35034_10_gram46_run8_eq : (box35034_10_gram46_run0.bind (run row35034Orientation.signs 2 0xa175a785)) = box35034_10_gram46_run8 := by decide +kernel

private theorem box35034_10_gram46_run : box35034_10_gram45_left.bind (run row35034Orientation.signs 10 0xa175a78585739753534132709540547143717031) = box35034_10_gram46_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0xa175a78585739753534132709540547143717031 box35034_10_gram46_run0_eq (box35034_10_gram46_run8_eq)

private def box35034_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram46_run8 0 0 1 7 (-86218335450391) false).map Grid.toRows)
private def box35034_10_gram46_left : Option (Grid 11) := box35034_10_gram46_leftRows.map Grid.ofRows
private theorem box35034_10_gram46_left_eq : splitChild? row35034Orientation.signs box35034_10_gram46_run8 0 0 1 7 (-86218335450391) false = box35034_10_gram46_left := by decide +kernel

private def box35034_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram46_run8 0 0 1 7 (-86218335450391) true).map Grid.toRows)
private def box35034_10_gram46_right : Option (Grid 11) := box35034_10_gram46_rightRows.map Grid.ofRows
private theorem box35034_10_gram46_right_eq : splitChild? row35034Orientation.signs box35034_10_gram46_run8 0 0 1 7 (-86218335450391) true = box35034_10_gram46_right := by decide +kernel

private def box35034_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram46_left.bind (run row35034Orientation.signs 8 0x52a8a2968573827352739253a971827153413270974095409140a17552739143a7815471437170314031))).map Grid.toRows)
private def box35034_10_gram47_run0 : Option (Grid 11) := box35034_10_gram47_run0Rows.map Grid.ofRows
private theorem box35034_10_gram47_run0_eq : (box35034_10_gram46_left.bind (run row35034Orientation.signs 8 0x52a8a2968573827352739253a971827153413270974095409140a17552739143a7815471437170314031)) = box35034_10_gram47_run0 := by decide +kernel

private def box35034_10_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram47_run0.bind (run row35034Orientation.signs 8 0x52a8a2968573827352739253a971827153413270974095409140))).map Grid.toRows)
private def box35034_10_gram47_run8 : Option (Grid 11) := box35034_10_gram47_run8Rows.map Grid.ofRows
private theorem box35034_10_gram47_run8_eq : (box35034_10_gram47_run0.bind (run row35034Orientation.signs 8 0x52a8a2968573827352739253a971827153413270974095409140)) = box35034_10_gram47_run8 := by decide +kernel

private def box35034_10_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram47_run8.bind (run row35034Orientation.signs 5 0x52a8a296857382735273))).map Grid.toRows)
private def box35034_10_gram47_run16 : Option (Grid 11) := box35034_10_gram47_run16Rows.map Grid.ofRows
private theorem box35034_10_gram47_run16_eq : (box35034_10_gram47_run8.bind (run row35034Orientation.signs 5 0x52a8a296857382735273)) = box35034_10_gram47_run16 := by decide +kernel

private theorem box35034_10_gram47_run : box35034_10_gram46_left.bind (run row35034Orientation.signs 21 0x52a8a2968573827352739253a971827153413270974095409140a17552739143a7815471437170314031) = box35034_10_gram47_run16 :=
  run_from_eq row35034Orientation.signs 8 13 0x52a8a2968573827352739253a971827153413270974095409140a17552739143a7815471437170314031 box35034_10_gram47_run0_eq (run_from_eq row35034Orientation.signs 8 5 0x52a8a2968573827352739253a971827153413270974095409140 box35034_10_gram47_run8_eq (box35034_10_gram47_run16_eq))

def box35034_10_gram47 : Tree 11 := .close 21 0x52a8a2968573827352739253a971827153413270974095409140a17552739143a7815471437170314031
private theorem box35034_10_gram47_checked : box35034_10_gram47.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram47_run (by decide +kernel)

private def box35034_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram46_right.bind (run row35034Orientation.signs 8 0xa962a952954092a6a296a2858573827352739253a9715341504140313270974095409140a175527350739143a7815471437170314031))).map Grid.toRows)
private def box35034_10_gram48_run0 : Option (Grid 11) := box35034_10_gram48_run0Rows.map Grid.ofRows
private theorem box35034_10_gram48_run0_eq : (box35034_10_gram46_right.bind (run row35034Orientation.signs 8 0xa962a952954092a6a296a2858573827352739253a9715341504140313270974095409140a175527350739143a7815471437170314031)) = box35034_10_gram48_run0 := by decide +kernel

private def box35034_10_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram48_run0.bind (run row35034Orientation.signs 8 0xa962a952954092a6a296a2858573827352739253a9715341504140313270974095409140a175))).map Grid.toRows)
private def box35034_10_gram48_run8 : Option (Grid 11) := box35034_10_gram48_run8Rows.map Grid.ofRows
private theorem box35034_10_gram48_run8_eq : (box35034_10_gram48_run0.bind (run row35034Orientation.signs 8 0xa962a952954092a6a296a2858573827352739253a9715341504140313270974095409140a175)) = box35034_10_gram48_run8 := by decide +kernel

private def box35034_10_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram48_run8.bind (run row35034Orientation.signs 8 0xa962a952954092a6a296a2858573827352739253a971))).map Grid.toRows)
private def box35034_10_gram48_run16 : Option (Grid 11) := box35034_10_gram48_run16Rows.map Grid.ofRows
private theorem box35034_10_gram48_run16_eq : (box35034_10_gram48_run8.bind (run row35034Orientation.signs 8 0xa962a952954092a6a296a2858573827352739253a971)) = box35034_10_gram48_run16 := by decide +kernel

private def box35034_10_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram48_run16.bind (run row35034Orientation.signs 3 0xa962a9529540))).map Grid.toRows)
private def box35034_10_gram48_run24 : Option (Grid 11) := box35034_10_gram48_run24Rows.map Grid.ofRows
private theorem box35034_10_gram48_run24_eq : (box35034_10_gram48_run16.bind (run row35034Orientation.signs 3 0xa962a9529540)) = box35034_10_gram48_run24 := by decide +kernel

private theorem box35034_10_gram48_run : box35034_10_gram46_right.bind (run row35034Orientation.signs 27 0xa962a952954092a6a296a2858573827352739253a9715341504140313270974095409140a175527350739143a7815471437170314031) = box35034_10_gram48_run24 :=
  run_from_eq row35034Orientation.signs 8 19 0xa962a952954092a6a296a2858573827352739253a9715341504140313270974095409140a175527350739143a7815471437170314031 box35034_10_gram48_run0_eq (run_from_eq row35034Orientation.signs 8 11 0xa962a952954092a6a296a2858573827352739253a9715341504140313270974095409140a175 box35034_10_gram48_run8_eq (run_from_eq row35034Orientation.signs 8 3 0xa962a952954092a6a296a2858573827352739253a971 box35034_10_gram48_run16_eq (box35034_10_gram48_run24_eq)))

def box35034_10_gram48 : Tree 11 := .close 27 0xa962a952954092a6a296a2858573827352739253a9715341504140313270974095409140a175527350739143a7815471437170314031
private theorem box35034_10_gram48_checked : box35034_10_gram48.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram48_run (by decide +kernel)

def box35034_10_gram46 : Tree 11 := .split 10 0xa175a78585739753534132709540547143717031 1 7 (-86218335450391) box35034_10_gram47 box35034_10_gram48
private theorem box35034_10_gram46_checked : box35034_10_gram46.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram46_run box35034_10_gram46_left_eq box35034_10_gram46_right_eq box35034_10_gram47_checked box35034_10_gram48_checked

private def box35034_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram45_right.bind (run row35034Orientation.signs 8 0xa940a052a084a475a781a17595402130a78585735273534140313270807350735471537143717031))).map Grid.toRows)
private def box35034_10_gram49_run0 : Option (Grid 11) := box35034_10_gram49_run0Rows.map Grid.ofRows
private theorem box35034_10_gram49_run0_eq : (box35034_10_gram45_right.bind (run row35034Orientation.signs 8 0xa940a052a084a475a781a17595402130a78585735273534140313270807350735471537143717031)) = box35034_10_gram49_run0 := by decide +kernel

private def box35034_10_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram49_run0.bind (run row35034Orientation.signs 8 0xa940a052a084a475a781a17595402130a785857352735341))).map Grid.toRows)
private def box35034_10_gram49_run8 : Option (Grid 11) := box35034_10_gram49_run8Rows.map Grid.ofRows
private theorem box35034_10_gram49_run8_eq : (box35034_10_gram49_run0.bind (run row35034Orientation.signs 8 0xa940a052a084a475a781a17595402130a785857352735341)) = box35034_10_gram49_run8 := by decide +kernel

private def box35034_10_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram49_run8.bind (run row35034Orientation.signs 4 0xa940a052a084a475))).map Grid.toRows)
private def box35034_10_gram49_run16 : Option (Grid 11) := box35034_10_gram49_run16Rows.map Grid.ofRows
private theorem box35034_10_gram49_run16_eq : (box35034_10_gram49_run8.bind (run row35034Orientation.signs 4 0xa940a052a084a475)) = box35034_10_gram49_run16 := by decide +kernel

private theorem box35034_10_gram49_run : box35034_10_gram45_right.bind (run row35034Orientation.signs 20 0xa940a052a084a475a781a17595402130a78585735273534140313270807350735471537143717031) = box35034_10_gram49_run16 :=
  run_from_eq row35034Orientation.signs 8 12 0xa940a052a084a475a781a17595402130a78585735273534140313270807350735471537143717031 box35034_10_gram49_run0_eq (run_from_eq row35034Orientation.signs 8 4 0xa940a052a084a475a781a17595402130a785857352735341 box35034_10_gram49_run8_eq (box35034_10_gram49_run16_eq))

private def box35034_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram49_run16 0 0 1 7 (-61167687849078) false).map Grid.toRows)
private def box35034_10_gram49_left : Option (Grid 11) := box35034_10_gram49_leftRows.map Grid.ofRows
private theorem box35034_10_gram49_left_eq : splitChild? row35034Orientation.signs box35034_10_gram49_run16 0 0 1 7 (-61167687849078) false = box35034_10_gram49_left := by decide +kernel

private def box35034_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram49_run16 0 0 1 7 (-61167687849078) true).map Grid.toRows)
private def box35034_10_gram49_right : Option (Grid 11) := box35034_10_gram49_rightRows.map Grid.ofRows
private theorem box35034_10_gram49_right_eq : splitChild? row35034Orientation.signs box35034_10_gram49_run16 0 0 1 7 (-61167687849078) true = box35034_10_gram49_right := by decide +kernel

private def box35034_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram49_left.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a285a98385738273527392539053a352534150414031327098409540a29652738073925354715371437150717031))).map Grid.toRows)
private def box35034_10_gram50_run0 : Option (Grid 11) := box35034_10_gram50_run0Rows.map Grid.ofRows
private theorem box35034_10_gram50_run0_eq : (box35034_10_gram49_left.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a285a98385738273527392539053a352534150414031327098409540a29652738073925354715371437150717031)) = box35034_10_gram50_run0 := by decide +kernel

private def box35034_10_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram50_run0.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a285a98385738273527392539053a352534150414031327098409540a296))).map Grid.toRows)
private def box35034_10_gram50_run8 : Option (Grid 11) := box35034_10_gram50_run8Rows.map Grid.ofRows
private theorem box35034_10_gram50_run8_eq : (box35034_10_gram50_run0.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a285a98385738273527392539053a352534150414031327098409540a296)) = box35034_10_gram50_run8 := by decide +kernel

private def box35034_10_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram50_run8.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a285a98385738273527392539053))).map Grid.toRows)
private def box35034_10_gram50_run16 : Option (Grid 11) := box35034_10_gram50_run16Rows.map Grid.ofRows
private theorem box35034_10_gram50_run16_eq : (box35034_10_gram50_run8.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a285a98385738273527392539053)) = box35034_10_gram50_run16 := by decide +kernel

private def box35034_10_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram50_run16.bind (run row35034Orientation.signs 5 0xa962a952954052a892a6))).map Grid.toRows)
private def box35034_10_gram50_run24 : Option (Grid 11) := box35034_10_gram50_run24Rows.map Grid.ofRows
private theorem box35034_10_gram50_run24_eq : (box35034_10_gram50_run16.bind (run row35034Orientation.signs 5 0xa962a952954052a892a6)) = box35034_10_gram50_run24 := by decide +kernel

private theorem box35034_10_gram50_run : box35034_10_gram49_left.bind (run row35034Orientation.signs 29 0xa962a952954052a892a6a296a285a98385738273527392539053a352534150414031327098409540a29652738073925354715371437150717031) = box35034_10_gram50_run24 :=
  run_from_eq row35034Orientation.signs 8 21 0xa962a952954052a892a6a296a285a98385738273527392539053a352534150414031327098409540a29652738073925354715371437150717031 box35034_10_gram50_run0_eq (run_from_eq row35034Orientation.signs 8 13 0xa962a952954052a892a6a296a285a98385738273527392539053a352534150414031327098409540a296 box35034_10_gram50_run8_eq (run_from_eq row35034Orientation.signs 8 5 0xa962a952954052a892a6a296a285a98385738273527392539053 box35034_10_gram50_run16_eq (box35034_10_gram50_run24_eq)))

def box35034_10_gram50 : Tree 11 := .close 29 0xa962a952954052a892a6a296a285a98385738273527392539053a352534150414031327098409540a29652738073925354715371437150717031
private theorem box35034_10_gram50_checked : box35034_10_gram50.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram50_run (by decide +kernel)

private def box35034_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram49_right.bind (run row35034Orientation.signs 8 0xa983a962a35232509840a296a285a37582735273925390538571534150414031a94095403210a785a475a0845273817321738073a781857154715371437150717031))).map Grid.toRows)
private def box35034_10_gram51_run0 : Option (Grid 11) := box35034_10_gram51_run0Rows.map Grid.ofRows
private theorem box35034_10_gram51_run0_eq : (box35034_10_gram49_right.bind (run row35034Orientation.signs 8 0xa983a962a35232509840a296a285a37582735273925390538571534150414031a94095403210a785a475a0845273817321738073a781857154715371437150717031)) = box35034_10_gram51_run0 := by decide +kernel

private def box35034_10_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram51_run0.bind (run row35034Orientation.signs 8 0xa983a962a35232509840a296a285a37582735273925390538571534150414031a94095403210a785a475a084527381732173))).map Grid.toRows)
private def box35034_10_gram51_run8 : Option (Grid 11) := box35034_10_gram51_run8Rows.map Grid.ofRows
private theorem box35034_10_gram51_run8_eq : (box35034_10_gram51_run0.bind (run row35034Orientation.signs 8 0xa983a962a35232509840a296a285a37582735273925390538571534150414031a94095403210a785a475a084527381732173)) = box35034_10_gram51_run8 := by decide +kernel

private def box35034_10_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram51_run8.bind (run row35034Orientation.signs 8 0xa983a962a35232509840a296a285a37582735273925390538571534150414031a940))).map Grid.toRows)
private def box35034_10_gram51_run16 : Option (Grid 11) := box35034_10_gram51_run16Rows.map Grid.ofRows
private theorem box35034_10_gram51_run16_eq : (box35034_10_gram51_run8.bind (run row35034Orientation.signs 8 0xa983a962a35232509840a296a285a37582735273925390538571534150414031a940)) = box35034_10_gram51_run16 := by decide +kernel

private def box35034_10_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram51_run16.bind (run row35034Orientation.signs 8 0xa983a962a35232509840a296a285a3758273))).map Grid.toRows)
private def box35034_10_gram51_run24 : Option (Grid 11) := box35034_10_gram51_run24Rows.map Grid.ofRows
private theorem box35034_10_gram51_run24_eq : (box35034_10_gram51_run16.bind (run row35034Orientation.signs 8 0xa983a962a35232509840a296a285a3758273)) = box35034_10_gram51_run24 := by decide +kernel

private def box35034_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram51_run24.bind (run row35034Orientation.signs 1 0xa983))).map Grid.toRows)
private def box35034_10_gram51_run32 : Option (Grid 11) := box35034_10_gram51_run32Rows.map Grid.ofRows
private theorem box35034_10_gram51_run32_eq : (box35034_10_gram51_run24.bind (run row35034Orientation.signs 1 0xa983)) = box35034_10_gram51_run32 := by decide +kernel

private theorem box35034_10_gram51_run : box35034_10_gram49_right.bind (run row35034Orientation.signs 33 0xa983a962a35232509840a296a285a37582735273925390538571534150414031a94095403210a785a475a0845273817321738073a781857154715371437150717031) = box35034_10_gram51_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0xa983a962a35232509840a296a285a37582735273925390538571534150414031a94095403210a785a475a0845273817321738073a781857154715371437150717031 box35034_10_gram51_run0_eq (run_from_eq row35034Orientation.signs 8 17 0xa983a962a35232509840a296a285a37582735273925390538571534150414031a94095403210a785a475a084527381732173 box35034_10_gram51_run8_eq (run_from_eq row35034Orientation.signs 8 9 0xa983a962a35232509840a296a285a37582735273925390538571534150414031a940 box35034_10_gram51_run16_eq (run_from_eq row35034Orientation.signs 8 1 0xa983a962a35232509840a296a285a3758273 box35034_10_gram51_run24_eq (box35034_10_gram51_run32_eq))))

def box35034_10_gram51 : Tree 11 := .close 33 0xa983a962a35232509840a296a285a37582735273925390538571534150414031a94095403210a785a475a0845273817321738073a781857154715371437150717031
private theorem box35034_10_gram51_checked : box35034_10_gram51.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram51_run (by decide +kernel)

def box35034_10_gram49 : Tree 11 := .split 20 0xa940a052a084a475a781a17595402130a78585735273534140313270807350735471537143717031 1 7 (-61167687849078) box35034_10_gram50 box35034_10_gram51
private theorem box35034_10_gram49_checked : box35034_10_gram49.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram49_run box35034_10_gram49_left_eq box35034_10_gram49_right_eq box35034_10_gram50_checked box35034_10_gram51_checked

def box35034_10_gram45 : Tree 11 := .split 1 0x4375 1 7 (-73693011649734) box35034_10_gram46 box35034_10_gram49
private theorem box35034_10_gram45_checked : box35034_10_gram45.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram45_run box35034_10_gram45_left_eq box35034_10_gram45_right_eq box35034_10_gram46_checked box35034_10_gram49_checked

private theorem box35034_10_gram52_run : box35034_10_gram44_right.bind (run row35034Orientation.signs 0 0x0) = box35034_10_gram44_right :=
  run_from_zero row35034Orientation.signs 0 box35034_10_gram44_right

private def box35034_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram44_right 0 0 1 7 (-73693011649734) false).map Grid.toRows)
private def box35034_10_gram52_left : Option (Grid 11) := box35034_10_gram52_leftRows.map Grid.ofRows
private theorem box35034_10_gram52_left_eq : splitChild? row35034Orientation.signs box35034_10_gram44_right 0 0 1 7 (-73693011649734) false = box35034_10_gram52_left := by decide +kernel

private def box35034_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram44_right 0 0 1 7 (-73693011649734) true).map Grid.toRows)
private def box35034_10_gram52_right : Option (Grid 11) := box35034_10_gram52_rightRows.map Grid.ofRows
private theorem box35034_10_gram52_right_eq : splitChild? row35034Orientation.signs box35034_10_gram44_right 0 0 1 7 (-73693011649734) true = box35034_10_gram52_right := by decide +kernel

private def box35034_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram52_left.bind (run row35034Orientation.signs 4 0x4375a78154715371))).map Grid.toRows)
private def box35034_10_gram53_run0 : Option (Grid 11) := box35034_10_gram53_run0Rows.map Grid.ofRows
private theorem box35034_10_gram53_run0_eq : (box35034_10_gram52_left.bind (run row35034Orientation.signs 4 0x4375a78154715371)) = box35034_10_gram53_run0 := by decide +kernel

private theorem box35034_10_gram53_run : box35034_10_gram52_left.bind (run row35034Orientation.signs 4 0x4375a78154715371) = box35034_10_gram53_run0 :=
  box35034_10_gram53_run0_eq

private def box35034_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram53_run0 0 0 3 7 (86218335450390) false).map Grid.toRows)
private def box35034_10_gram53_left : Option (Grid 11) := box35034_10_gram53_leftRows.map Grid.ofRows
private theorem box35034_10_gram53_left_eq : splitChild? row35034Orientation.signs box35034_10_gram53_run0 0 0 3 7 (86218335450390) false = box35034_10_gram53_left := by decide +kernel

private def box35034_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram53_run0 0 0 3 7 (86218335450390) true).map Grid.toRows)
private def box35034_10_gram53_right : Option (Grid 11) := box35034_10_gram53_rightRows.map Grid.ofRows
private theorem box35034_10_gram53_right_eq : splitChild? row35034Orientation.signs box35034_10_gram53_run0 0 0 3 7 (86218335450390) true = box35034_10_gram53_right := by decide +kernel

private def box35034_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram53_left.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781403197409540a087a785a285a4754375a17597838573827352735341403132709840a785957385738073537143717031))).map Grid.toRows)
private def box35034_10_gram54_run0 : Option (Grid 11) := box35034_10_gram54_run0Rows.map Grid.ofRows
private theorem box35034_10_gram54_run0_eq : (box35034_10_gram53_left.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781403197409540a087a785a285a4754375a17597838573827352735341403132709840a785957385738073537143717031)) = box35034_10_gram54_run0 := by decide +kernel

private def box35034_10_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram54_run0.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781403197409540a087a785a285a4754375a1759783857382735273534140313270))).map Grid.toRows)
private def box35034_10_gram54_run8 : Option (Grid 11) := box35034_10_gram54_run8Rows.map Grid.ofRows
private theorem box35034_10_gram54_run8_eq : (box35034_10_gram54_run0.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781403197409540a087a785a285a4754375a1759783857382735273534140313270)) = box35034_10_gram54_run8 := by decide +kernel

private def box35034_10_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram54_run8.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781403197409540a087a785a285a4754375))).map Grid.toRows)
private def box35034_10_gram54_run16 : Option (Grid 11) := box35034_10_gram54_run16Rows.map Grid.ofRows
private theorem box35034_10_gram54_run16_eq : (box35034_10_gram54_run8.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781403197409540a087a785a285a4754375)) = box35034_10_gram54_run16 := by decide +kernel

private def box35034_10_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram54_run16.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781))).map Grid.toRows)
private def box35034_10_gram54_run24 : Option (Grid 11) := box35034_10_gram54_run24Rows.map Grid.ofRows
private theorem box35034_10_gram54_run24_eq : (box35034_10_gram54_run16.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781)) = box35034_10_gram54_run24 := by decide +kernel

private def box35034_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram54_run24.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481))).map Grid.toRows)
private def box35034_10_gram54_run32 : Option (Grid 11) := box35034_10_gram54_run32Rows.map Grid.ofRows
private theorem box35034_10_gram54_run32_eq : (box35034_10_gram54_run24.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481)) = box35034_10_gram54_run32 := by decide +kernel

private def box35034_10_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram54_run32.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6))).map Grid.toRows)
private def box35034_10_gram54_run40 : Option (Grid 11) := box35034_10_gram54_run40Rows.map Grid.ofRows
private theorem box35034_10_gram54_run40_eq : (box35034_10_gram54_run32.bind (run row35034Orientation.signs 8 0x92a5926595749753925395a265a2a962a95292a6)) = box35034_10_gram54_run40 := by decide +kernel

private def box35034_10_gram54_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram54_run40.bind (run row35034Orientation.signs 2 0x92a59265))).map Grid.toRows)
private def box35034_10_gram54_run48 : Option (Grid 11) := box35034_10_gram54_run48Rows.map Grid.ofRows
private theorem box35034_10_gram54_run48_eq : (box35034_10_gram54_run40.bind (run row35034Orientation.signs 2 0x92a59265)) = box35034_10_gram54_run48 := by decide +kernel

private theorem box35034_10_gram54_run : box35034_10_gram53_left.bind (run row35034Orientation.signs 50 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781403197409540a087a785a285a4754375a17597838573827352735341403132709840a785957385738073537143717031) = box35034_10_gram54_run48 :=
  run_from_eq row35034Orientation.signs 8 42 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781403197409540a087a785a285a4754375a17597838573827352735341403132709840a785957385738073537143717031 box35034_10_gram54_run0_eq (run_from_eq row35034Orientation.signs 8 34 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781403197409540a087a785a285a4754375a1759783857382735273534140313270 box35034_10_gram54_run8_eq (run_from_eq row35034Orientation.signs 8 26 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781403197409540a087a785a285a4754375 box35034_10_gram54_run16_eq (run_from_eq row35034Orientation.signs 8 18 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781 box35034_10_gram54_run24_eq (run_from_eq row35034Orientation.signs 8 10 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481 box35034_10_gram54_run32_eq (run_from_eq row35034Orientation.signs 8 2 0x92a5926595749753925395a265a2a962a95292a6 box35034_10_gram54_run40_eq (box35034_10_gram54_run48_eq))))))

def box35034_10_gram54 : Tree 11 := .close 50 0x92a5926595749753925395a265a2a962a95292a6a296a973a352a940a296a475a781a481a9719740a375a175a08491739253a781403197409540a087a785a285a4754375a17597838573827352735341403132709840a785957385738073537143717031
private theorem box35034_10_gram54_checked : box35034_10_gram54.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram54_run (by decide +kernel)

private def box35034_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram53_right.bind (run row35034Orientation.signs 8 0x2180a785a1758573a75397538271534140312180a785957385738273917381738073437132717031))).map Grid.toRows)
private def box35034_10_gram55_run0 : Option (Grid 11) := box35034_10_gram55_run0Rows.map Grid.ofRows
private theorem box35034_10_gram55_run0_eq : (box35034_10_gram53_right.bind (run row35034Orientation.signs 8 0x2180a785a1758573a75397538271534140312180a785957385738273917381738073437132717031)) = box35034_10_gram55_run0 := by decide +kernel

private def box35034_10_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram55_run0.bind (run row35034Orientation.signs 8 0x2180a785a1758573a75397538271534140312180a7859573))).map Grid.toRows)
private def box35034_10_gram55_run8 : Option (Grid 11) := box35034_10_gram55_run8Rows.map Grid.ofRows
private theorem box35034_10_gram55_run8_eq : (box35034_10_gram55_run0.bind (run row35034Orientation.signs 8 0x2180a785a1758573a75397538271534140312180a7859573)) = box35034_10_gram55_run8 := by decide +kernel

private def box35034_10_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram55_run8.bind (run row35034Orientation.signs 4 0x2180a785a1758573))).map Grid.toRows)
private def box35034_10_gram55_run16 : Option (Grid 11) := box35034_10_gram55_run16Rows.map Grid.ofRows
private theorem box35034_10_gram55_run16_eq : (box35034_10_gram55_run8.bind (run row35034Orientation.signs 4 0x2180a785a1758573)) = box35034_10_gram55_run16 := by decide +kernel

private theorem box35034_10_gram55_run : box35034_10_gram53_right.bind (run row35034Orientation.signs 20 0x2180a785a1758573a75397538271534140312180a785957385738273917381738073437132717031) = box35034_10_gram55_run16 :=
  run_from_eq row35034Orientation.signs 8 12 0x2180a785a1758573a75397538271534140312180a785957385738273917381738073437132717031 box35034_10_gram55_run0_eq (run_from_eq row35034Orientation.signs 8 4 0x2180a785a1758573a75397538271534140312180a7859573 box35034_10_gram55_run8_eq (box35034_10_gram55_run16_eq))

private def box35034_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram55_run16 0 0 1 7 (-86218335450391) false).map Grid.toRows)
private def box35034_10_gram55_left : Option (Grid 11) := box35034_10_gram55_leftRows.map Grid.ofRows
private theorem box35034_10_gram55_left_eq : splitChild? row35034Orientation.signs box35034_10_gram55_run16 0 0 1 7 (-86218335450391) false = box35034_10_gram55_left := by decide +kernel

private def box35034_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram55_run16 0 0 1 7 (-86218335450391) true).map Grid.toRows)
private def box35034_10_gram55_right : Option (Grid 11) := box35034_10_gram55_rightRows.map Grid.ofRows
private theorem box35034_10_gram55_right_eq : splitChild? row35034Orientation.signs box35034_10_gram55_run16 0 0 1 7 (-86218335450391) true = box35034_10_gram55_right := by decide +kernel

private def box35034_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram55_left.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827152715341218097409540a1758273817380739143a78154714371327170313210))).map Grid.toRows)
private def box35034_10_gram56_run0 : Option (Grid 11) := box35034_10_gram56_run0Rows.map Grid.ofRows
private theorem box35034_10_gram56_run0_eq : (box35034_10_gram55_left.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827152715341218097409540a1758273817380739143a78154714371327170313210)) = box35034_10_gram56_run0 := by decide +kernel

private def box35034_10_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram56_run0.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827152715341218097409540a17582738173))).map Grid.toRows)
private def box35034_10_gram56_run8 : Option (Grid 11) := box35034_10_gram56_run8Rows.map Grid.ofRows
private theorem box35034_10_gram56_run8_eq : (box35034_10_gram56_run0.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827152715341218097409540a17582738173)) = box35034_10_gram56_run8 := by decide +kernel

private def box35034_10_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram56_run8.bind (run row35034Orientation.signs 7 0x52a8a296857352739253a9718271))).map Grid.toRows)
private def box35034_10_gram56_run16 : Option (Grid 11) := box35034_10_gram56_run16Rows.map Grid.ofRows
private theorem box35034_10_gram56_run16_eq : (box35034_10_gram56_run8.bind (run row35034Orientation.signs 7 0x52a8a296857352739253a9718271)) = box35034_10_gram56_run16 := by decide +kernel

private theorem box35034_10_gram56_run : box35034_10_gram55_left.bind (run row35034Orientation.signs 23 0x52a8a296857352739253a971827152715341218097409540a1758273817380739143a78154714371327170313210) = box35034_10_gram56_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0x52a8a296857352739253a971827152715341218097409540a1758273817380739143a78154714371327170313210 box35034_10_gram56_run0_eq (run_from_eq row35034Orientation.signs 8 7 0x52a8a296857352739253a971827152715341218097409540a17582738173 box35034_10_gram56_run8_eq (box35034_10_gram56_run16_eq))

def box35034_10_gram56 : Tree 11 := .close 23 0x52a8a296857352739253a971827152715341218097409540a1758273817380739143a78154714371327170313210
private theorem box35034_10_gram56_checked : box35034_10_gram56.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram56_run (by decide +kernel)

private def box35034_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram55_right.bind (run row35034Orientation.signs 8 0x21a821a7a296a785a175857392539543a781a971827153412180327097409540a785a17585738173807350739143547153714371827150717031))).map Grid.toRows)
private def box35034_10_gram57_run0 : Option (Grid 11) := box35034_10_gram57_run0Rows.map Grid.ofRows
private theorem box35034_10_gram57_run0_eq : (box35034_10_gram55_right.bind (run row35034Orientation.signs 8 0x21a821a7a296a785a175857392539543a781a971827153412180327097409540a785a17585738173807350739143547153714371827150717031)) = box35034_10_gram57_run0 := by decide +kernel

private def box35034_10_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram57_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a785a175857392539543a781a971827153412180327097409540a785a175857381738073))).map Grid.toRows)
private def box35034_10_gram57_run8 : Option (Grid 11) := box35034_10_gram57_run8Rows.map Grid.ofRows
private theorem box35034_10_gram57_run8_eq : (box35034_10_gram57_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a785a175857392539543a781a971827153412180327097409540a785a175857381738073)) = box35034_10_gram57_run8 := by decide +kernel

private def box35034_10_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram57_run8.bind (run row35034Orientation.signs 8 0x21a821a7a296a785a175857392539543a781a971827153412180))).map Grid.toRows)
private def box35034_10_gram57_run16 : Option (Grid 11) := box35034_10_gram57_run16Rows.map Grid.ofRows
private theorem box35034_10_gram57_run16_eq : (box35034_10_gram57_run8.bind (run row35034Orientation.signs 8 0x21a821a7a296a785a175857392539543a781a971827153412180)) = box35034_10_gram57_run16 := by decide +kernel

private def box35034_10_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram57_run16.bind (run row35034Orientation.signs 5 0x21a821a7a296a785a175))).map Grid.toRows)
private def box35034_10_gram57_run24 : Option (Grid 11) := box35034_10_gram57_run24Rows.map Grid.ofRows
private theorem box35034_10_gram57_run24_eq : (box35034_10_gram57_run16.bind (run row35034Orientation.signs 5 0x21a821a7a296a785a175)) = box35034_10_gram57_run24 := by decide +kernel

private theorem box35034_10_gram57_run : box35034_10_gram55_right.bind (run row35034Orientation.signs 29 0x21a821a7a296a785a175857392539543a781a971827153412180327097409540a785a17585738173807350739143547153714371827150717031) = box35034_10_gram57_run24 :=
  run_from_eq row35034Orientation.signs 8 21 0x21a821a7a296a785a175857392539543a781a971827153412180327097409540a785a17585738173807350739143547153714371827150717031 box35034_10_gram57_run0_eq (run_from_eq row35034Orientation.signs 8 13 0x21a821a7a296a785a175857392539543a781a971827153412180327097409540a785a175857381738073 box35034_10_gram57_run8_eq (run_from_eq row35034Orientation.signs 8 5 0x21a821a7a296a785a175857392539543a781a971827153412180 box35034_10_gram57_run16_eq (box35034_10_gram57_run24_eq)))

def box35034_10_gram57 : Tree 11 := .close 29 0x21a821a7a296a785a175857392539543a781a971827153412180327097409540a785a17585738173807350739143547153714371827150717031
private theorem box35034_10_gram57_checked : box35034_10_gram57.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram57_run (by decide +kernel)

def box35034_10_gram55 : Tree 11 := .split 20 0x2180a785a1758573a75397538271534140312180a785957385738273917381738073437132717031 1 7 (-86218335450391) box35034_10_gram56 box35034_10_gram57
private theorem box35034_10_gram55_checked : box35034_10_gram55.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram55_run box35034_10_gram55_left_eq box35034_10_gram55_right_eq box35034_10_gram56_checked box35034_10_gram57_checked

def box35034_10_gram53 : Tree 11 := .split 4 0x4375a78154715371 3 7 (86218335450390) box35034_10_gram54 box35034_10_gram55
private theorem box35034_10_gram53_checked : box35034_10_gram53.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram53_run box35034_10_gram53_left_eq box35034_10_gram53_right_eq box35034_10_gram54_checked box35034_10_gram55_checked

private def box35034_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram52_right.bind (run row35034Orientation.signs 8 0xa475a785a3758573a75353414031a78585714371437581735471))).map Grid.toRows)
private def box35034_10_gram58_run0 : Option (Grid 11) := box35034_10_gram58_run0Rows.map Grid.ofRows
private theorem box35034_10_gram58_run0_eq : (box35034_10_gram52_right.bind (run row35034Orientation.signs 8 0xa475a785a3758573a75353414031a78585714371437581735471)) = box35034_10_gram58_run0 := by decide +kernel

private def box35034_10_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram58_run0.bind (run row35034Orientation.signs 5 0xa475a785a3758573a753))).map Grid.toRows)
private def box35034_10_gram58_run8 : Option (Grid 11) := box35034_10_gram58_run8Rows.map Grid.ofRows
private theorem box35034_10_gram58_run8_eq : (box35034_10_gram58_run0.bind (run row35034Orientation.signs 5 0xa475a785a3758573a753)) = box35034_10_gram58_run8 := by decide +kernel

private theorem box35034_10_gram58_run : box35034_10_gram52_right.bind (run row35034Orientation.signs 13 0xa475a785a3758573a75353414031a78585714371437581735471) = box35034_10_gram58_run8 :=
  run_from_eq row35034Orientation.signs 8 5 0xa475a785a3758573a75353414031a78585714371437581735471 box35034_10_gram58_run0_eq (box35034_10_gram58_run8_eq)

private def box35034_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram58_run8 0 0 3 7 (86218335450390) false).map Grid.toRows)
private def box35034_10_gram58_left : Option (Grid 11) := box35034_10_gram58_leftRows.map Grid.ofRows
private theorem box35034_10_gram58_left_eq : splitChild? row35034Orientation.signs box35034_10_gram58_run8 0 0 3 7 (86218335450390) false = box35034_10_gram58_left := by decide +kernel

private def box35034_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram58_run8 0 0 3 7 (86218335450390) true).map Grid.toRows)
private def box35034_10_gram58_right : Option (Grid 11) := box35034_10_gram58_rightRows.map Grid.ofRows
private theorem box35034_10_gram58_right_eq : splitChild? row35034Orientation.signs box35034_10_gram58_run8 0 0 3 7 (86218335450390) true = box35034_10_gram58_right := by decide +kernel

private def box35034_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram58_left.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352984092a6a296a2858573827352739253534140313270a9409540a084a0838073507343717031))).map Grid.toRows)
private def box35034_10_gram59_run0 : Option (Grid 11) := box35034_10_gram59_run0Rows.map Grid.ofRows
private theorem box35034_10_gram59_run0_eq : (box35034_10_gram58_left.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352984092a6a296a2858573827352739253534140313270a9409540a084a0838073507343717031)) = box35034_10_gram59_run0 := by decide +kernel

private def box35034_10_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram59_run0.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352984092a6a296a2858573827352739253534140313270))).map Grid.toRows)
private def box35034_10_gram59_run8 : Option (Grid 11) := box35034_10_gram59_run8Rows.map Grid.ofRows
private theorem box35034_10_gram59_run8_eq : (box35034_10_gram59_run0.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352984092a6a296a2858573827352739253534140313270)) = box35034_10_gram59_run8 := by decide +kernel

private def box35034_10_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram59_run8.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352984092a6a296))).map Grid.toRows)
private def box35034_10_gram59_run16 : Option (Grid 11) := box35034_10_gram59_run16Rows.map Grid.ofRows
private theorem box35034_10_gram59_run16_eq : (box35034_10_gram59_run8.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352984092a6a296)) = box35034_10_gram59_run16 := by decide +kernel

private theorem box35034_10_gram59_run : box35034_10_gram58_left.bind (run row35034Orientation.signs 24 0xa296a9839253a962a352984092a6a296a2858573827352739253534140313270a9409540a084a0838073507343717031) = box35034_10_gram59_run16 :=
  run_from_eq row35034Orientation.signs 8 16 0xa296a9839253a962a352984092a6a296a2858573827352739253534140313270a9409540a084a0838073507343717031 box35034_10_gram59_run0_eq (run_from_eq row35034Orientation.signs 8 8 0xa296a9839253a962a352984092a6a296a2858573827352739253534140313270 box35034_10_gram59_run8_eq (box35034_10_gram59_run16_eq))

def box35034_10_gram59 : Tree 11 := .close 24 0xa296a9839253a962a352984092a6a296a2858573827352739253534140313270a9409540a084a0838073507343717031
private theorem box35034_10_gram59_checked : box35034_10_gram59.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram59_run (by decide +kernel)

private def box35034_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram58_right.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a352a1528271a2969253534121803270a94098409540a785a475a084a0838573827381738073a75343717031))).map Grid.toRows)
private def box35034_10_gram60_run0 : Option (Grid 11) := box35034_10_gram60_run0Rows.map Grid.ofRows
private theorem box35034_10_gram60_run0_eq : (box35034_10_gram58_right.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a352a1528271a2969253534121803270a94098409540a785a475a084a0838573827381738073a75343717031)) = box35034_10_gram60_run0 := by decide +kernel

private def box35034_10_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram60_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a352a1528271a2969253534121803270a94098409540a785a475a084))).map Grid.toRows)
private def box35034_10_gram60_run8 : Option (Grid 11) := box35034_10_gram60_run8Rows.map Grid.ofRows
private theorem box35034_10_gram60_run8_eq : (box35034_10_gram60_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a352a1528271a2969253534121803270a94098409540a785a475a084)) = box35034_10_gram60_run8 := by decide +kernel

private def box35034_10_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram60_run8.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a352a1528271a29692535341))).map Grid.toRows)
private def box35034_10_gram60_run16 : Option (Grid 11) := box35034_10_gram60_run16Rows.map Grid.ofRows
private theorem box35034_10_gram60_run16_eq : (box35034_10_gram60_run8.bind (run row35034Orientation.signs 8 0x21a821a7a296a175a983a352a1528271a29692535341)) = box35034_10_gram60_run16 := by decide +kernel

private def box35034_10_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram60_run16.bind (run row35034Orientation.signs 3 0x21a821a7a296))).map Grid.toRows)
private def box35034_10_gram60_run24 : Option (Grid 11) := box35034_10_gram60_run24Rows.map Grid.ofRows
private theorem box35034_10_gram60_run24_eq : (box35034_10_gram60_run16.bind (run row35034Orientation.signs 3 0x21a821a7a296)) = box35034_10_gram60_run24 := by decide +kernel

private theorem box35034_10_gram60_run : box35034_10_gram58_right.bind (run row35034Orientation.signs 27 0x21a821a7a296a175a983a352a1528271a2969253534121803270a94098409540a785a475a084a0838573827381738073a75343717031) = box35034_10_gram60_run24 :=
  run_from_eq row35034Orientation.signs 8 19 0x21a821a7a296a175a983a352a1528271a2969253534121803270a94098409540a785a475a084a0838573827381738073a75343717031 box35034_10_gram60_run0_eq (run_from_eq row35034Orientation.signs 8 11 0x21a821a7a296a175a983a352a1528271a2969253534121803270a94098409540a785a475a084 box35034_10_gram60_run8_eq (run_from_eq row35034Orientation.signs 8 3 0x21a821a7a296a175a983a352a1528271a29692535341 box35034_10_gram60_run16_eq (box35034_10_gram60_run24_eq)))

def box35034_10_gram60 : Tree 11 := .close 27 0x21a821a7a296a175a983a352a1528271a2969253534121803270a94098409540a785a475a084a0838573827381738073a75343717031
private theorem box35034_10_gram60_checked : box35034_10_gram60.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram60_run (by decide +kernel)

def box35034_10_gram58 : Tree 11 := .split 13 0xa475a785a3758573a75353414031a78585714371437581735471 3 7 (86218335450390) box35034_10_gram59 box35034_10_gram60
private theorem box35034_10_gram58_checked : box35034_10_gram58.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram58_run box35034_10_gram58_left_eq box35034_10_gram58_right_eq box35034_10_gram59_checked box35034_10_gram60_checked

def box35034_10_gram52 : Tree 11 := .split 0 0x0 1 7 (-73693011649734) box35034_10_gram53 box35034_10_gram58
private theorem box35034_10_gram52_checked : box35034_10_gram52.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram52_run box35034_10_gram52_left_eq box35034_10_gram52_right_eq box35034_10_gram53_checked box35034_10_gram58_checked

def box35034_10_gram44 : Tree 11 := .split 0 0x0 3 7 (73693011649733) box35034_10_gram45 box35034_10_gram52
private theorem box35034_10_gram44_checked : box35034_10_gram44.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram44_run box35034_10_gram44_left_eq box35034_10_gram44_right_eq box35034_10_gram45_checked box35034_10_gram52_checked

def box35034_10_gram30 : Tree 11 := .split 1 0x8541 3 7 (48642364048420) box35034_10_gram31 box35034_10_gram44
private theorem box35034_10_gram30_checked : box35034_10_gram30.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram30_run box35034_10_gram30_left_eq box35034_10_gram30_right_eq box35034_10_gram31_checked box35034_10_gram44_checked

private def box35034_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram29_right.bind (run row35034Orientation.signs 8 0xa4754375a1757154a781547150717031a785a1758571a785715485715471715454718541))).map Grid.toRows)
private def box35034_10_gram61_run0 : Option (Grid 11) := box35034_10_gram61_run0Rows.map Grid.ofRows
private theorem box35034_10_gram61_run0_eq : (box35034_10_gram29_right.bind (run row35034Orientation.signs 8 0xa4754375a1757154a781547150717031a785a1758571a785715485715471715454718541)) = box35034_10_gram61_run0 := by decide +kernel

private def box35034_10_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram61_run0.bind (run row35034Orientation.signs 8 0xa4754375a1757154a781547150717031a785a175))).map Grid.toRows)
private def box35034_10_gram61_run8 : Option (Grid 11) := box35034_10_gram61_run8Rows.map Grid.ofRows
private theorem box35034_10_gram61_run8_eq : (box35034_10_gram61_run0.bind (run row35034Orientation.signs 8 0xa4754375a1757154a781547150717031a785a175)) = box35034_10_gram61_run8 := by decide +kernel

private def box35034_10_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram61_run8.bind (run row35034Orientation.signs 2 0xa4754375))).map Grid.toRows)
private def box35034_10_gram61_run16 : Option (Grid 11) := box35034_10_gram61_run16Rows.map Grid.ofRows
private theorem box35034_10_gram61_run16_eq : (box35034_10_gram61_run8.bind (run row35034Orientation.signs 2 0xa4754375)) = box35034_10_gram61_run16 := by decide +kernel

private theorem box35034_10_gram61_run : box35034_10_gram29_right.bind (run row35034Orientation.signs 18 0xa4754375a1757154a781547150717031a785a1758571a785715485715471715454718541) = box35034_10_gram61_run16 :=
  run_from_eq row35034Orientation.signs 8 10 0xa4754375a1757154a781547150717031a785a1758571a785715485715471715454718541 box35034_10_gram61_run0_eq (run_from_eq row35034Orientation.signs 8 2 0xa4754375a1757154a781547150717031a785a175 box35034_10_gram61_run8_eq (box35034_10_gram61_run16_eq))

private def box35034_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram61_run16 0 0 3 7 (50835811831211) false).map Grid.toRows)
private def box35034_10_gram61_left : Option (Grid 11) := box35034_10_gram61_leftRows.map Grid.ofRows
private theorem box35034_10_gram61_left_eq : splitChild? row35034Orientation.signs box35034_10_gram61_run16 0 0 3 7 (50835811831211) false = box35034_10_gram61_left := by decide +kernel

private def box35034_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram61_run16 0 0 3 7 (50835811831211) true).map Grid.toRows)
private def box35034_10_gram61_right : Option (Grid 11) := box35034_10_gram61_rightRows.map Grid.ofRows
private theorem box35034_10_gram61_right_eq : splitChild? row35034Orientation.signs box35034_10_gram61_run16 0 0 3 7 (50835811831211) true = box35034_10_gram61_right := by decide +kernel

private def box35034_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram61_left.bind (run row35034Orientation.signs 8 0x92a6a285527392538271a9509540213032105087a08421738073a05170313250))).map Grid.toRows)
private def box35034_10_gram62_run0 : Option (Grid 11) := box35034_10_gram62_run0Rows.map Grid.ofRows
private theorem box35034_10_gram62_run0_eq : (box35034_10_gram61_left.bind (run row35034Orientation.signs 8 0x92a6a285527392538271a9509540213032105087a08421738073a05170313250)) = box35034_10_gram62_run0 := by decide +kernel

private def box35034_10_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram62_run0.bind (run row35034Orientation.signs 8 0x92a6a285527392538271a95095402130))).map Grid.toRows)
private def box35034_10_gram62_run8 : Option (Grid 11) := box35034_10_gram62_run8Rows.map Grid.ofRows
private theorem box35034_10_gram62_run8_eq : (box35034_10_gram62_run0.bind (run row35034Orientation.signs 8 0x92a6a285527392538271a95095402130)) = box35034_10_gram62_run8 := by decide +kernel

private theorem box35034_10_gram62_run : box35034_10_gram61_left.bind (run row35034Orientation.signs 16 0x92a6a285527392538271a9509540213032105087a08421738073a05170313250) = box35034_10_gram62_run8 :=
  run_from_eq row35034Orientation.signs 8 8 0x92a6a285527392538271a9509540213032105087a08421738073a05170313250 box35034_10_gram62_run0_eq (box35034_10_gram62_run8_eq)

def box35034_10_gram62 : Tree 11 := .close 16 0x92a6a285527392538271a9509540213032105087a08421738073a05170313250
private theorem box35034_10_gram62_checked : box35034_10_gram62.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram62_run (by decide +kernel)

private def box35034_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram61_right.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983a352827198402130a29692539053534140313250a9409540a475a0848073a78143715071a0517031))).map Grid.toRows)
private def box35034_10_gram63_run0 : Option (Grid 11) := box35034_10_gram63_run0Rows.map Grid.ofRows
private theorem box35034_10_gram63_run0_eq : (box35034_10_gram61_right.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983a352827198402130a29692539053534140313250a9409540a475a0848073a78143715071a0517031)) = box35034_10_gram63_run0 := by decide +kernel

private def box35034_10_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram63_run0.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983a352827198402130a29692539053534140313250a9409540))).map Grid.toRows)
private def box35034_10_gram63_run8 : Option (Grid 11) := box35034_10_gram63_run8Rows.map Grid.ofRows
private theorem box35034_10_gram63_run8_eq : (box35034_10_gram63_run0.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983a352827198402130a29692539053534140313250a9409540)) = box35034_10_gram63_run8 := by decide +kernel

private def box35034_10_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram63_run8.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983a352827198402130))).map Grid.toRows)
private def box35034_10_gram63_run16 : Option (Grid 11) := box35034_10_gram63_run16Rows.map Grid.ofRows
private theorem box35034_10_gram63_run16_eq : (box35034_10_gram63_run8.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983a352827198402130)) = box35034_10_gram63_run16 := by decide +kernel

private theorem box35034_10_gram63_run : box35034_10_gram61_right.bind (run row35034Orientation.signs 24 0x52a8a29682a5a983a352827198402130a29692539053534140313250a9409540a475a0848073a78143715071a0517031) = box35034_10_gram63_run16 :=
  run_from_eq row35034Orientation.signs 8 16 0x52a8a29682a5a983a352827198402130a29692539053534140313250a9409540a475a0848073a78143715071a0517031 box35034_10_gram63_run0_eq (run_from_eq row35034Orientation.signs 8 8 0x52a8a29682a5a983a352827198402130a29692539053534140313250a9409540 box35034_10_gram63_run8_eq (box35034_10_gram63_run16_eq))

def box35034_10_gram63 : Tree 11 := .close 24 0x52a8a29682a5a983a352827198402130a29692539053534140313250a9409540a475a0848073a78143715071a0517031
private theorem box35034_10_gram63_checked : box35034_10_gram63.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram63_run (by decide +kernel)

def box35034_10_gram61 : Tree 11 := .split 18 0xa4754375a1757154a781547150717031a785a1758571a785715485715471715454718541 3 7 (50835811831211) box35034_10_gram62 box35034_10_gram63
private theorem box35034_10_gram61_checked : box35034_10_gram61.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram61_run box35034_10_gram61_left_eq box35034_10_gram61_right_eq box35034_10_gram62_checked box35034_10_gram63_checked

def box35034_10_gram29 : Tree 11 := .split 0 0x0 1 7 (-48642364048421) box35034_10_gram30 box35034_10_gram61
private theorem box35034_10_gram29_checked : box35034_10_gram29.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram29_run box35034_10_gram29_left_eq box35034_10_gram29_right_eq box35034_10_gram30_checked box35034_10_gram61_checked

private theorem box35034_10_gram64_run : box35034_10_gram28_right.bind (run row35034Orientation.signs 0 0x0) = box35034_10_gram28_right :=
  run_from_zero row35034Orientation.signs 0 box35034_10_gram28_right

private def box35034_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram28_right 0 0 1 7 (-48642364048421) false).map Grid.toRows)
private def box35034_10_gram64_left : Option (Grid 11) := box35034_10_gram64_leftRows.map Grid.ofRows
private theorem box35034_10_gram64_left_eq : splitChild? row35034Orientation.signs box35034_10_gram28_right 0 0 1 7 (-48642364048421) false = box35034_10_gram64_left := by decide +kernel

private def box35034_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram28_right 0 0 1 7 (-48642364048421) true).map Grid.toRows)
private def box35034_10_gram64_right : Option (Grid 11) := box35034_10_gram64_rightRows.map Grid.ofRows
private theorem box35034_10_gram64_right_eq : splitChild? row35034Orientation.signs box35034_10_gram28_right 0 0 1 7 (-48642364048421) true = box35034_10_gram64_right := by decide +kernel

private def box35034_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram64_left.bind (run row35034Orientation.signs 1 0x8541))).map Grid.toRows)
private def box35034_10_gram65_run0 : Option (Grid 11) := box35034_10_gram65_run0Rows.map Grid.ofRows
private theorem box35034_10_gram65_run0_eq : (box35034_10_gram64_left.bind (run row35034Orientation.signs 1 0x8541)) = box35034_10_gram65_run0 := by decide +kernel

private theorem box35034_10_gram65_run : box35034_10_gram64_left.bind (run row35034Orientation.signs 1 0x8541) = box35034_10_gram65_run0 :=
  box35034_10_gram65_run0_eq

private def box35034_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram65_run0 0 0 3 7 (148844954453673) false).map Grid.toRows)
private def box35034_10_gram65_left : Option (Grid 11) := box35034_10_gram65_leftRows.map Grid.ofRows
private theorem box35034_10_gram65_left_eq : splitChild? row35034Orientation.signs box35034_10_gram65_run0 0 0 3 7 (148844954453673) false = box35034_10_gram65_left := by decide +kernel

private def box35034_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram65_run0 0 0 3 7 (148844954453673) true).map Grid.toRows)
private def box35034_10_gram65_right : Option (Grid 11) := box35034_10_gram65_rightRows.map Grid.ofRows
private theorem box35034_10_gram65_right_eq : splitChild? row35034Orientation.signs box35034_10_gram65_run0 0 0 3 7 (148844954453673) true = box35034_10_gram65_right := by decide +kernel

private theorem box35034_10_gram66_run : box35034_10_gram65_left.bind (run row35034Orientation.signs 0 0x0) = box35034_10_gram65_left :=
  run_from_zero row35034Orientation.signs 0 box35034_10_gram65_left

private def box35034_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram65_left 0 0 1 7 (-73693011649734) false).map Grid.toRows)
private def box35034_10_gram66_left : Option (Grid 11) := box35034_10_gram66_leftRows.map Grid.ofRows
private theorem box35034_10_gram66_left_eq : splitChild? row35034Orientation.signs box35034_10_gram65_left 0 0 1 7 (-73693011649734) false = box35034_10_gram66_left := by decide +kernel

private def box35034_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram65_left 0 0 1 7 (-73693011649734) true).map Grid.toRows)
private def box35034_10_gram66_right : Option (Grid 11) := box35034_10_gram66_rightRows.map Grid.ofRows
private theorem box35034_10_gram66_right_eq : splitChild? row35034Orientation.signs box35034_10_gram65_left 0 0 1 7 (-73693011649734) true = box35034_10_gram66_right := by decide +kernel

private def box35034_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram66_left.bind (run row35034Orientation.signs 8 0x9840954032108073703282712130321021303210a78585412130547132717031))).map Grid.toRows)
private def box35034_10_gram67_run0 : Option (Grid 11) := box35034_10_gram67_run0Rows.map Grid.ofRows
private theorem box35034_10_gram67_run0_eq : (box35034_10_gram66_left.bind (run row35034Orientation.signs 8 0x9840954032108073703282712130321021303210a78585412130547132717031)) = box35034_10_gram67_run0 := by decide +kernel

private def box35034_10_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram67_run0.bind (run row35034Orientation.signs 8 0x98409540321080737032827121303210))).map Grid.toRows)
private def box35034_10_gram67_run8 : Option (Grid 11) := box35034_10_gram67_run8Rows.map Grid.ofRows
private theorem box35034_10_gram67_run8_eq : (box35034_10_gram67_run0.bind (run row35034Orientation.signs 8 0x98409540321080737032827121303210)) = box35034_10_gram67_run8 := by decide +kernel

private theorem box35034_10_gram67_run : box35034_10_gram66_left.bind (run row35034Orientation.signs 16 0x9840954032108073703282712130321021303210a78585412130547132717031) = box35034_10_gram67_run8 :=
  run_from_eq row35034Orientation.signs 8 8 0x9840954032108073703282712130321021303210a78585412130547132717031 box35034_10_gram67_run0_eq (box35034_10_gram67_run8_eq)

private def box35034_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram67_run8 0 0 3 7 (123794306852360) false).map Grid.toRows)
private def box35034_10_gram67_left : Option (Grid 11) := box35034_10_gram67_leftRows.map Grid.ofRows
private theorem box35034_10_gram67_left_eq : splitChild? row35034Orientation.signs box35034_10_gram67_run8 0 0 3 7 (123794306852360) false = box35034_10_gram67_left := by decide +kernel

private def box35034_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram67_run8 0 0 3 7 (123794306852360) true).map Grid.toRows)
private def box35034_10_gram67_right : Option (Grid 11) := box35034_10_gram67_rightRows.map Grid.ofRows
private theorem box35034_10_gram67_right_eq : splitChild? row35034Orientation.signs box35034_10_gram67_run8 0 0 3 7 (123794306852360) true = box35034_10_gram67_right := by decide +kernel

private def box35034_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram67_left.bind (run row35034Orientation.signs 4 0xa753408180737031))).map Grid.toRows)
private def box35034_10_gram68_run0 : Option (Grid 11) := box35034_10_gram68_run0Rows.map Grid.ofRows
private theorem box35034_10_gram68_run0_eq : (box35034_10_gram67_left.bind (run row35034Orientation.signs 4 0xa753408180737031)) = box35034_10_gram68_run0 := by decide +kernel

private theorem box35034_10_gram68_run : box35034_10_gram67_left.bind (run row35034Orientation.signs 4 0xa753408180737031) = box35034_10_gram68_run0 :=
  box35034_10_gram68_run0_eq

private def box35034_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram68_run0 0 0 1 7 (-86218335450391) false).map Grid.toRows)
private def box35034_10_gram68_left : Option (Grid 11) := box35034_10_gram68_leftRows.map Grid.ofRows
private theorem box35034_10_gram68_left_eq : splitChild? row35034Orientation.signs box35034_10_gram68_run0 0 0 1 7 (-86218335450391) false = box35034_10_gram68_left := by decide +kernel

private def box35034_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram68_run0 0 0 1 7 (-86218335450391) true).map Grid.toRows)
private def box35034_10_gram68_right : Option (Grid 11) := box35034_10_gram68_rightRows.map Grid.ofRows
private theorem box35034_10_gram68_right_eq : splitChild? row35034Orientation.signs box35034_10_gram68_run0 0 0 1 7 (-86218335450391) true = box35034_10_gram68_right := by decide +kernel

private def box35034_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram68_left.bind (run row35034Orientation.signs 8 0xa296a98392838273a962a352a28152715321984021303210a296928380738132a971827152717051405197402130a785a175917482739173504385715471437132717031))).map Grid.toRows)
private def box35034_10_gram69_run0 : Option (Grid 11) := box35034_10_gram69_run0Rows.map Grid.ofRows
private theorem box35034_10_gram69_run0_eq : (box35034_10_gram68_left.bind (run row35034Orientation.signs 8 0xa296a98392838273a962a352a28152715321984021303210a296928380738132a971827152717051405197402130a785a175917482739173504385715471437132717031)) = box35034_10_gram69_run0 := by decide +kernel

private def box35034_10_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram69_run0.bind (run row35034Orientation.signs 8 0xa296a98392838273a962a352a28152715321984021303210a296928380738132a971827152717051405197402130a785a1759174))).map Grid.toRows)
private def box35034_10_gram69_run8 : Option (Grid 11) := box35034_10_gram69_run8Rows.map Grid.ofRows
private theorem box35034_10_gram69_run8_eq : (box35034_10_gram69_run0.bind (run row35034Orientation.signs 8 0xa296a98392838273a962a352a28152715321984021303210a296928380738132a971827152717051405197402130a785a1759174)) = box35034_10_gram69_run8 := by decide +kernel

private def box35034_10_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram69_run8.bind (run row35034Orientation.signs 8 0xa296a98392838273a962a352a28152715321984021303210a296928380738132a9718271))).map Grid.toRows)
private def box35034_10_gram69_run16 : Option (Grid 11) := box35034_10_gram69_run16Rows.map Grid.ofRows
private theorem box35034_10_gram69_run16_eq : (box35034_10_gram69_run8.bind (run row35034Orientation.signs 8 0xa296a98392838273a962a352a28152715321984021303210a296928380738132a9718271)) = box35034_10_gram69_run16 := by decide +kernel

private def box35034_10_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram69_run16.bind (run row35034Orientation.signs 8 0xa296a98392838273a962a352a281527153219840))).map Grid.toRows)
private def box35034_10_gram69_run24 : Option (Grid 11) := box35034_10_gram69_run24Rows.map Grid.ofRows
private theorem box35034_10_gram69_run24_eq : (box35034_10_gram69_run16.bind (run row35034Orientation.signs 8 0xa296a98392838273a962a352a281527153219840)) = box35034_10_gram69_run24 := by decide +kernel

private def box35034_10_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram69_run24.bind (run row35034Orientation.signs 2 0xa296a983))).map Grid.toRows)
private def box35034_10_gram69_run32 : Option (Grid 11) := box35034_10_gram69_run32Rows.map Grid.ofRows
private theorem box35034_10_gram69_run32_eq : (box35034_10_gram69_run24.bind (run row35034Orientation.signs 2 0xa296a983)) = box35034_10_gram69_run32 := by decide +kernel

private theorem box35034_10_gram69_run : box35034_10_gram68_left.bind (run row35034Orientation.signs 34 0xa296a98392838273a962a352a28152715321984021303210a296928380738132a971827152717051405197402130a785a175917482739173504385715471437132717031) = box35034_10_gram69_run32 :=
  run_from_eq row35034Orientation.signs 8 26 0xa296a98392838273a962a352a28152715321984021303210a296928380738132a971827152717051405197402130a785a175917482739173504385715471437132717031 box35034_10_gram69_run0_eq (run_from_eq row35034Orientation.signs 8 18 0xa296a98392838273a962a352a28152715321984021303210a296928380738132a971827152717051405197402130a785a1759174 box35034_10_gram69_run8_eq (run_from_eq row35034Orientation.signs 8 10 0xa296a98392838273a962a352a28152715321984021303210a296928380738132a9718271 box35034_10_gram69_run16_eq (run_from_eq row35034Orientation.signs 8 2 0xa296a98392838273a962a352a281527153219840 box35034_10_gram69_run24_eq (box35034_10_gram69_run32_eq))))

def box35034_10_gram69 : Tree 11 := .close 34 0xa296a98392838273a962a352a28152715321984021303210a296928380738132a971827152717051405197402130a785a175917482739173504385715471437132717031
private theorem box35034_10_gram69_checked : box35034_10_gram69.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram69_run (by decide +kernel)

private def box35034_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram68_right.bind (run row35034Orientation.signs 8 0x3210a38740512130a7855043857154714371))).map Grid.toRows)
private def box35034_10_gram70_run0 : Option (Grid 11) := box35034_10_gram70_run0Rows.map Grid.ofRows
private theorem box35034_10_gram70_run0_eq : (box35034_10_gram68_right.bind (run row35034Orientation.signs 8 0x3210a38740512130a7855043857154714371)) = box35034_10_gram70_run0 := by decide +kernel

private def box35034_10_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram70_run0.bind (run row35034Orientation.signs 1 0x3210))).map Grid.toRows)
private def box35034_10_gram70_run8 : Option (Grid 11) := box35034_10_gram70_run8Rows.map Grid.ofRows
private theorem box35034_10_gram70_run8_eq : (box35034_10_gram70_run0.bind (run row35034Orientation.signs 1 0x3210)) = box35034_10_gram70_run8 := by decide +kernel

private theorem box35034_10_gram70_run : box35034_10_gram68_right.bind (run row35034Orientation.signs 9 0x3210a38740512130a7855043857154714371) = box35034_10_gram70_run8 :=
  run_from_eq row35034Orientation.signs 8 1 0x3210a38740512130a7855043857154714371 box35034_10_gram70_run0_eq (box35034_10_gram70_run8_eq)

private def box35034_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram70_run8 0 0 3 7 (111268983051703) false).map Grid.toRows)
private def box35034_10_gram70_left : Option (Grid 11) := box35034_10_gram70_leftRows.map Grid.ofRows
private theorem box35034_10_gram70_left_eq : splitChild? row35034Orientation.signs box35034_10_gram70_run8 0 0 3 7 (111268983051703) false = box35034_10_gram70_left := by decide +kernel

private def box35034_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram70_run8 0 0 3 7 (111268983051703) true).map Grid.toRows)
private def box35034_10_gram70_right : Option (Grid 11) := box35034_10_gram70_rightRows.map Grid.ofRows
private theorem box35034_10_gram70_right_eq : splitChild? row35034Orientation.signs box35034_10_gram70_run8 0 0 3 7 (111268983051703) true = box35034_10_gram70_right := by decide +kernel

private def box35034_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram70_left.bind (run row35034Orientation.signs 8 0xa962a952a28182715271218052a892a6a296a285a1758573a7539253a971827152719541534121809740a387a785a175957385738273917381738073a75397539143537143717031))).map Grid.toRows)
private def box35034_10_gram71_run0 : Option (Grid 11) := box35034_10_gram71_run0Rows.map Grid.ofRows
private theorem box35034_10_gram71_run0_eq : (box35034_10_gram70_left.bind (run row35034Orientation.signs 8 0xa962a952a28182715271218052a892a6a296a285a1758573a7539253a971827152719541534121809740a387a785a175957385738273917381738073a75397539143537143717031)) = box35034_10_gram71_run0 := by decide +kernel

private def box35034_10_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram71_run0.bind (run row35034Orientation.signs 8 0xa962a952a28182715271218052a892a6a296a285a1758573a7539253a971827152719541534121809740a387a785a1759573857382739173))).map Grid.toRows)
private def box35034_10_gram71_run8 : Option (Grid 11) := box35034_10_gram71_run8Rows.map Grid.ofRows
private theorem box35034_10_gram71_run8_eq : (box35034_10_gram71_run0.bind (run row35034Orientation.signs 8 0xa962a952a28182715271218052a892a6a296a285a1758573a7539253a971827152719541534121809740a387a785a1759573857382739173)) = box35034_10_gram71_run8 := by decide +kernel

private def box35034_10_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram71_run8.bind (run row35034Orientation.signs 8 0xa962a952a28182715271218052a892a6a296a285a1758573a7539253a97182715271954153412180))).map Grid.toRows)
private def box35034_10_gram71_run16 : Option (Grid 11) := box35034_10_gram71_run16Rows.map Grid.ofRows
private theorem box35034_10_gram71_run16_eq : (box35034_10_gram71_run8.bind (run row35034Orientation.signs 8 0xa962a952a28182715271218052a892a6a296a285a1758573a7539253a97182715271954153412180)) = box35034_10_gram71_run16 := by decide +kernel

private def box35034_10_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram71_run16.bind (run row35034Orientation.signs 8 0xa962a952a28182715271218052a892a6a296a285a1758573))).map Grid.toRows)
private def box35034_10_gram71_run24 : Option (Grid 11) := box35034_10_gram71_run24Rows.map Grid.ofRows
private theorem box35034_10_gram71_run24_eq : (box35034_10_gram71_run16.bind (run row35034Orientation.signs 8 0xa962a952a28182715271218052a892a6a296a285a1758573)) = box35034_10_gram71_run24 := by decide +kernel

private def box35034_10_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram71_run24.bind (run row35034Orientation.signs 4 0xa962a952a2818271))).map Grid.toRows)
private def box35034_10_gram71_run32 : Option (Grid 11) := box35034_10_gram71_run32Rows.map Grid.ofRows
private theorem box35034_10_gram71_run32_eq : (box35034_10_gram71_run24.bind (run row35034Orientation.signs 4 0xa962a952a2818271)) = box35034_10_gram71_run32 := by decide +kernel

private theorem box35034_10_gram71_run : box35034_10_gram70_left.bind (run row35034Orientation.signs 36 0xa962a952a28182715271218052a892a6a296a285a1758573a7539253a971827152719541534121809740a387a785a175957385738273917381738073a75397539143537143717031) = box35034_10_gram71_run32 :=
  run_from_eq row35034Orientation.signs 8 28 0xa962a952a28182715271218052a892a6a296a285a1758573a7539253a971827152719541534121809740a387a785a175957385738273917381738073a75397539143537143717031 box35034_10_gram71_run0_eq (run_from_eq row35034Orientation.signs 8 20 0xa962a952a28182715271218052a892a6a296a285a1758573a7539253a971827152719541534121809740a387a785a1759573857382739173 box35034_10_gram71_run8_eq (run_from_eq row35034Orientation.signs 8 12 0xa962a952a28182715271218052a892a6a296a285a1758573a7539253a97182715271954153412180 box35034_10_gram71_run16_eq (run_from_eq row35034Orientation.signs 8 4 0xa962a952a28182715271218052a892a6a296a285a1758573 box35034_10_gram71_run24_eq (box35034_10_gram71_run32_eq))))

def box35034_10_gram71 : Tree 11 := .close 36 0xa962a952a28182715271218052a892a6a296a285a1758573a7539253a971827152719541534121809740a387a785a175957385738273917381738073a75397539143537143717031
private theorem box35034_10_gram71_checked : box35034_10_gram71.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram70_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram71_run (by decide +kernel)

private def box35034_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram70_right.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a75392538132a281a97182715271405153215021218098409740a387a17595738273917381738073a7535043437132717031))).map Grid.toRows)
private def box35034_10_gram72_run0 : Option (Grid 11) := box35034_10_gram72_run0Rows.map Grid.ofRows
private theorem box35034_10_gram72_run0_eq : (box35034_10_gram70_right.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a75392538132a281a97182715271405153215021218098409740a387a17595738273917381738073a7535043437132717031)) = box35034_10_gram72_run0 := by decide +kernel

private def box35034_10_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram72_run0.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a75392538132a281a97182715271405153215021218098409740a387a17595738273))).map Grid.toRows)
private def box35034_10_gram72_run8 : Option (Grid 11) := box35034_10_gram72_run8Rows.map Grid.ofRows
private theorem box35034_10_gram72_run8_eq : (box35034_10_gram72_run0.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a75392538132a281a97182715271405153215021218098409740a387a17595738273)) = box35034_10_gram72_run8 := by decide +kernel

private def box35034_10_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram72_run8.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a75392538132a281a9718271527140515321))).map Grid.toRows)
private def box35034_10_gram72_run16 : Option (Grid 11) := box35034_10_gram72_run16Rows.map Grid.ofRows
private theorem box35034_10_gram72_run16_eq : (box35034_10_gram72_run8.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a75392538132a281a9718271527140515321)) = box35034_10_gram72_run16 := by decide +kernel

private def box35034_10_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram72_run16.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a753))).map Grid.toRows)
private def box35034_10_gram72_run24 : Option (Grid 11) := box35034_10_gram72_run24Rows.map Grid.ofRows
private theorem box35034_10_gram72_run24_eq : (box35034_10_gram72_run16.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a753)) = box35034_10_gram72_run24 := by decide +kernel

private def box35034_10_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram72_run24.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271))).map Grid.toRows)
private def box35034_10_gram72_run32 : Option (Grid 11) := box35034_10_gram72_run32Rows.map Grid.ofRows
private theorem box35034_10_gram72_run32_eq : (box35034_10_gram72_run24.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271)) = box35034_10_gram72_run32 := by decide +kernel

private def box35034_10_gram72_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram72_run32.bind (run row35034Orientation.signs 2 0x92a5a295))).map Grid.toRows)
private def box35034_10_gram72_run40 : Option (Grid 11) := box35034_10_gram72_run40Rows.map Grid.ofRows
private theorem box35034_10_gram72_run40_eq : (box35034_10_gram72_run32.bind (run row35034Orientation.signs 2 0x92a5a295)) = box35034_10_gram72_run40 := by decide +kernel

private theorem box35034_10_gram72_run : box35034_10_gram70_right.bind (run row35034Orientation.signs 42 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a75392538132a281a97182715271405153215021218098409740a387a17595738273917381738073a7535043437132717031) = box35034_10_gram72_run40 :=
  run_from_eq row35034Orientation.signs 8 34 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a75392538132a281a97182715271405153215021218098409740a387a17595738273917381738073a7535043437132717031 box35034_10_gram72_run0_eq (run_from_eq row35034Orientation.signs 8 26 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a75392538132a281a97182715271405153215021218098409740a387a17595738273 box35034_10_gram72_run8_eq (run_from_eq row35034Orientation.signs 8 18 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a75392538132a281a9718271527140515321 box35034_10_gram72_run16_eq (run_from_eq row35034Orientation.signs 8 10 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a753 box35034_10_gram72_run24_eq (run_from_eq row35034Orientation.signs 8 2 0x92a5a2959265a983925365a2a962a352a2815271 box35034_10_gram72_run32_eq (box35034_10_gram72_run40_eq)))))

def box35034_10_gram72 : Tree 11 := .close 42 0x92a5a2959265a983925365a2a962a352a2815271532195402130321092a6a296a175a75392538132a281a97182715271405153215021218098409740a387a17595738273917381738073a7535043437132717031
private theorem box35034_10_gram72_checked : box35034_10_gram72.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram72_run (by decide +kernel)

def box35034_10_gram70 : Tree 11 := .split 9 0x3210a38740512130a7855043857154714371 3 7 (111268983051703) box35034_10_gram71 box35034_10_gram72
private theorem box35034_10_gram70_checked : box35034_10_gram70.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram68_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram70_run box35034_10_gram70_left_eq box35034_10_gram70_right_eq box35034_10_gram71_checked box35034_10_gram72_checked

def box35034_10_gram68 : Tree 11 := .split 4 0xa753408180737031 1 7 (-86218335450391) box35034_10_gram69 box35034_10_gram70
private theorem box35034_10_gram68_checked : box35034_10_gram68.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram67_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram68_run box35034_10_gram68_left_eq box35034_10_gram68_right_eq box35034_10_gram69_checked box35034_10_gram70_checked

private def box35034_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram67_right.bind (run row35034Orientation.signs 8 0x7251213052a8a296a975928395738273a75397533271))).map Grid.toRows)
private def box35034_10_gram73_run0 : Option (Grid 11) := box35034_10_gram73_run0Rows.map Grid.ofRows
private theorem box35034_10_gram73_run0_eq : (box35034_10_gram67_right.bind (run row35034Orientation.signs 8 0x7251213052a8a296a975928395738273a75397533271)) = box35034_10_gram73_run0 := by decide +kernel

private def box35034_10_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram73_run0.bind (run row35034Orientation.signs 3 0x7251213052a8))).map Grid.toRows)
private def box35034_10_gram73_run8 : Option (Grid 11) := box35034_10_gram73_run8Rows.map Grid.ofRows
private theorem box35034_10_gram73_run8_eq : (box35034_10_gram73_run0.bind (run row35034Orientation.signs 3 0x7251213052a8)) = box35034_10_gram73_run8 := by decide +kernel

private theorem box35034_10_gram73_run : box35034_10_gram67_right.bind (run row35034Orientation.signs 11 0x7251213052a8a296a975928395738273a75397533271) = box35034_10_gram73_run8 :=
  run_from_eq row35034Orientation.signs 8 3 0x7251213052a8a296a975928395738273a75397533271 box35034_10_gram73_run0_eq (box35034_10_gram73_run8_eq)

def box35034_10_gram73 : Tree 11 := .close 11 0x7251213052a8a296a975928395738273a75397533271
private theorem box35034_10_gram73_checked : box35034_10_gram73.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram73_run (by decide +kernel)

def box35034_10_gram67 : Tree 11 := .split 16 0x9840954032108073703282712130321021303210a78585412130547132717031 3 7 (123794306852360) box35034_10_gram68 box35034_10_gram73
private theorem box35034_10_gram67_checked : box35034_10_gram67.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram66_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram67_run box35034_10_gram67_left_eq box35034_10_gram67_right_eq box35034_10_gram68_checked box35034_10_gram73_checked

private def box35034_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram66_right.bind (run row35034Orientation.signs 1 0x5471))).map Grid.toRows)
private def box35034_10_gram74_run0 : Option (Grid 11) := box35034_10_gram74_run0Rows.map Grid.ofRows
private theorem box35034_10_gram74_run0_eq : (box35034_10_gram66_right.bind (run row35034Orientation.signs 1 0x5471)) = box35034_10_gram74_run0 := by decide +kernel

private theorem box35034_10_gram74_run : box35034_10_gram66_right.bind (run row35034Orientation.signs 1 0x5471) = box35034_10_gram74_run0 :=
  box35034_10_gram74_run0_eq

private def box35034_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram74_run0 0 0 3 7 (123794306852360) false).map Grid.toRows)
private def box35034_10_gram74_left : Option (Grid 11) := box35034_10_gram74_leftRows.map Grid.ofRows
private theorem box35034_10_gram74_left_eq : splitChild? row35034Orientation.signs box35034_10_gram74_run0 0 0 3 7 (123794306852360) false = box35034_10_gram74_left := by decide +kernel

private def box35034_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram74_run0 0 0 3 7 (123794306852360) true).map Grid.toRows)
private def box35034_10_gram74_right : Option (Grid 11) := box35034_10_gram74_rightRows.map Grid.ofRows
private theorem box35034_10_gram74_right_eq : splitChild? row35034Orientation.signs box35034_10_gram74_run0 0 0 3 7 (123794306852360) true = box35034_10_gram74_right := by decide +kernel

private def box35034_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram74_left.bind (run row35034Orientation.signs 7 0x82712180827182738073a7537031))).map Grid.toRows)
private def box35034_10_gram75_run0 : Option (Grid 11) := box35034_10_gram75_run0Rows.map Grid.ofRows
private theorem box35034_10_gram75_run0_eq : (box35034_10_gram74_left.bind (run row35034Orientation.signs 7 0x82712180827182738073a7537031)) = box35034_10_gram75_run0 := by decide +kernel

private theorem box35034_10_gram75_run : box35034_10_gram74_left.bind (run row35034Orientation.signs 7 0x82712180827182738073a7537031) = box35034_10_gram75_run0 :=
  box35034_10_gram75_run0_eq

private def box35034_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram75_run0 0 0 1 7 (-61167687849078) false).map Grid.toRows)
private def box35034_10_gram75_left : Option (Grid 11) := box35034_10_gram75_leftRows.map Grid.ofRows
private theorem box35034_10_gram75_left_eq : splitChild? row35034Orientation.signs box35034_10_gram75_run0 0 0 1 7 (-61167687849078) false = box35034_10_gram75_left := by decide +kernel

private def box35034_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram75_run0 0 0 1 7 (-61167687849078) true).map Grid.toRows)
private def box35034_10_gram75_right : Option (Grid 11) := box35034_10_gram75_rightRows.map Grid.ofRows
private theorem box35034_10_gram75_right_eq : splitChild? row35034Orientation.signs box35034_10_gram75_run0 0 0 1 7 (-61167687849078) true = box35034_10_gram75_right := by decide +kernel

private def box35034_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram75_left.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341403150212180a387a785a75350438571437182712180a387a087a785a475437581738073857154715371827170312180))).map Grid.toRows)
private def box35034_10_gram76_run0 : Option (Grid 11) := box35034_10_gram76_run0Rows.map Grid.ofRows
private theorem box35034_10_gram76_run0_eq : (box35034_10_gram75_left.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341403150212180a387a785a75350438571437182712180a387a087a785a475437581738073857154715371827170312180)) = box35034_10_gram76_run0 := by decide +kernel

private def box35034_10_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram76_run0.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341403150212180a387a785a75350438571437182712180a387a087a785a4754375))).map Grid.toRows)
private def box35034_10_gram76_run8 : Option (Grid 11) := box35034_10_gram76_run8Rows.map Grid.ofRows
private theorem box35034_10_gram76_run8_eq : (box35034_10_gram76_run0.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341403150212180a387a785a75350438571437182712180a387a087a785a4754375)) = box35034_10_gram76_run8 := by decide +kernel

private def box35034_10_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram76_run8.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341403150212180a387a785a75350438571))).map Grid.toRows)
private def box35034_10_gram76_run16 : Option (Grid 11) := box35034_10_gram76_run16Rows.map Grid.ofRows
private theorem box35034_10_gram76_run16_eq : (box35034_10_gram76_run8.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341403150212180a387a785a75350438571)) = box35034_10_gram76_run16 := by decide +kernel

private def box35034_10_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram76_run16.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341))).map Grid.toRows)
private def box35034_10_gram76_run24 : Option (Grid 11) := box35034_10_gram76_run24Rows.map Grid.ofRows
private theorem box35034_10_gram76_run24_eq : (box35034_10_gram76_run16.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341)) = box35034_10_gram76_run24 := by decide +kernel

private def box35034_10_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram76_run24.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940))).map Grid.toRows)
private def box35034_10_gram76_run32 : Option (Grid 11) := box35034_10_gram76_run32Rows.map Grid.ofRows
private theorem box35034_10_gram76_run32_eq : (box35034_10_gram76_run24.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940)) = box35034_10_gram76_run32 := by decide +kernel

private def box35034_10_gram76_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram76_run32.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a1528271))).map Grid.toRows)
private def box35034_10_gram76_run40 : Option (Grid 11) := box35034_10_gram76_run40Rows.map Grid.ofRows
private theorem box35034_10_gram76_run40_eq : (box35034_10_gram76_run32.bind (run row35034Orientation.signs 8 0x875385a282a1a28182712180a296a9839253a352a1528271)) = box35034_10_gram76_run40 := by decide +kernel

private def box35034_10_gram76_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram76_run40.bind (run row35034Orientation.signs 4 0x875385a282a1a281))).map Grid.toRows)
private def box35034_10_gram76_run48 : Option (Grid 11) := box35034_10_gram76_run48Rows.map Grid.ofRows
private theorem box35034_10_gram76_run48_eq : (box35034_10_gram76_run40.bind (run row35034Orientation.signs 4 0x875385a282a1a281)) = box35034_10_gram76_run48 := by decide +kernel

private theorem box35034_10_gram76_run : box35034_10_gram75_left.bind (run row35034Orientation.signs 52 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341403150212180a387a785a75350438571437182712180a387a087a785a475437581738073857154715371827170312180) = box35034_10_gram76_run48 :=
  run_from_eq row35034Orientation.signs 8 44 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341403150212180a387a785a75350438571437182712180a387a087a785a475437581738073857154715371827170312180 box35034_10_gram76_run0_eq (run_from_eq row35034Orientation.signs 8 36 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341403150212180a387a785a75350438571437182712180a387a087a785a4754375 box35034_10_gram76_run8_eq (run_from_eq row35034Orientation.signs 8 28 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341403150212180a387a785a75350438571 box35034_10_gram76_run16_eq (run_from_eq row35034Orientation.signs 8 20 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341 box35034_10_gram76_run24_eq (run_from_eq row35034Orientation.signs 8 12 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940 box35034_10_gram76_run32_eq (run_from_eq row35034Orientation.signs 8 4 0x875385a282a1a28182712180a296a9839253a352a1528271 box35034_10_gram76_run40_eq (box35034_10_gram76_run48_eq))))))

def box35034_10_gram76 : Tree 11 := .close 52 0x875385a282a1a28182712180a296a9839253a352a152827121803210a296a175925382712180a940984095403210a475a084a75382715341403150212180a387a785a75350438571437182712180a387a087a785a475437581738073857154715371827170312180
private theorem box35034_10_gram76_checked : box35034_10_gram76.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram75_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram76_run (by decide +kernel)

private def box35034_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram75_right.bind (run row35034Orientation.signs 8 0x21a821a7a296a983a352a152a296a9409840a785a475a175a08492538571827153414031218032709540a087a785a47581738073857154714371827150717031))).map Grid.toRows)
private def box35034_10_gram77_run0 : Option (Grid 11) := box35034_10_gram77_run0Rows.map Grid.ofRows
private theorem box35034_10_gram77_run0_eq : (box35034_10_gram75_right.bind (run row35034Orientation.signs 8 0x21a821a7a296a983a352a152a296a9409840a785a475a175a08492538571827153414031218032709540a087a785a47581738073857154714371827150717031)) = box35034_10_gram77_run0 := by decide +kernel

private def box35034_10_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram77_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a983a352a152a296a9409840a785a475a175a08492538571827153414031218032709540a087a785a475))).map Grid.toRows)
private def box35034_10_gram77_run8 : Option (Grid 11) := box35034_10_gram77_run8Rows.map Grid.ofRows
private theorem box35034_10_gram77_run8_eq : (box35034_10_gram77_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a983a352a152a296a9409840a785a475a175a08492538571827153414031218032709540a087a785a475)) = box35034_10_gram77_run8 := by decide +kernel

private def box35034_10_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram77_run8.bind (run row35034Orientation.signs 8 0x21a821a7a296a983a352a152a296a9409840a785a475a175a084925385718271))).map Grid.toRows)
private def box35034_10_gram77_run16 : Option (Grid 11) := box35034_10_gram77_run16Rows.map Grid.ofRows
private theorem box35034_10_gram77_run16_eq : (box35034_10_gram77_run8.bind (run row35034Orientation.signs 8 0x21a821a7a296a983a352a152a296a9409840a785a475a175a084925385718271)) = box35034_10_gram77_run16 := by decide +kernel

private def box35034_10_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram77_run16.bind (run row35034Orientation.signs 8 0x21a821a7a296a983a352a152a296a940))).map Grid.toRows)
private def box35034_10_gram77_run24 : Option (Grid 11) := box35034_10_gram77_run24Rows.map Grid.ofRows
private theorem box35034_10_gram77_run24_eq : (box35034_10_gram77_run16.bind (run row35034Orientation.signs 8 0x21a821a7a296a983a352a152a296a940)) = box35034_10_gram77_run24 := by decide +kernel

private theorem box35034_10_gram77_run : box35034_10_gram75_right.bind (run row35034Orientation.signs 32 0x21a821a7a296a983a352a152a296a9409840a785a475a175a08492538571827153414031218032709540a087a785a47581738073857154714371827150717031) = box35034_10_gram77_run24 :=
  run_from_eq row35034Orientation.signs 8 24 0x21a821a7a296a983a352a152a296a9409840a785a475a175a08492538571827153414031218032709540a087a785a47581738073857154714371827150717031 box35034_10_gram77_run0_eq (run_from_eq row35034Orientation.signs 8 16 0x21a821a7a296a983a352a152a296a9409840a785a475a175a08492538571827153414031218032709540a087a785a475 box35034_10_gram77_run8_eq (run_from_eq row35034Orientation.signs 8 8 0x21a821a7a296a983a352a152a296a9409840a785a475a175a084925385718271 box35034_10_gram77_run16_eq (box35034_10_gram77_run24_eq)))

def box35034_10_gram77 : Tree 11 := .close 32 0x21a821a7a296a983a352a152a296a9409840a785a475a175a08492538571827153414031218032709540a087a785a47581738073857154714371827150717031
private theorem box35034_10_gram77_checked : box35034_10_gram77.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram77_run (by decide +kernel)

def box35034_10_gram75 : Tree 11 := .split 7 0x82712180827182738073a7537031 1 7 (-61167687849078) box35034_10_gram76 box35034_10_gram77
private theorem box35034_10_gram75_checked : box35034_10_gram75.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram74_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram75_run box35034_10_gram75_left_eq box35034_10_gram75_right_eq box35034_10_gram76_checked box35034_10_gram77_checked

private def box35034_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram74_right.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387a7854081827185215021218080737032827121303210a0838073a75321303210a387a475957391732173a75332717031))).map Grid.toRows)
private def box35034_10_gram78_run0 : Option (Grid 11) := box35034_10_gram78_run0Rows.map Grid.ofRows
private theorem box35034_10_gram78_run0_eq : (box35034_10_gram74_right.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387a7854081827185215021218080737032827121303210a0838073a75321303210a387a475957391732173a75332717031)) = box35034_10_gram78_run0 := by decide +kernel

private def box35034_10_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram78_run0.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387a7854081827185215021218080737032827121303210a0838073a75321303210))).map Grid.toRows)
private def box35034_10_gram78_run8 : Option (Grid 11) := box35034_10_gram78_run8Rows.map Grid.ofRows
private theorem box35034_10_gram78_run8_eq : (box35034_10_gram78_run0.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387a7854081827185215021218080737032827121303210a0838073a75321303210)) = box35034_10_gram78_run8 := by decide +kernel

private def box35034_10_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram78_run8.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387a7854081827185215021218080737032))).map Grid.toRows)
private def box35034_10_gram78_run16 : Option (Grid 11) := box35034_10_gram78_run16Rows.map Grid.ofRows
private theorem box35034_10_gram78_run16_eq : (box35034_10_gram78_run8.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387a7854081827185215021218080737032)) = box35034_10_gram78_run16 := by decide +kernel

private def box35034_10_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram78_run16.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387))).map Grid.toRows)
private def box35034_10_gram78_run24 : Option (Grid 11) := box35034_10_gram78_run24Rows.map Grid.ofRows
private theorem box35034_10_gram78_run24_eq : (box35034_10_gram78_run16.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387)) = box35034_10_gram78_run24 := by decide +kernel

private def box35034_10_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram78_run24.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475))).map Grid.toRows)
private def box35034_10_gram78_run32 : Option (Grid 11) := box35034_10_gram78_run32Rows.map Grid.ofRows
private theorem box35034_10_gram78_run32_eq : (box35034_10_gram78_run24.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475)) = box35034_10_gram78_run32 := by decide +kernel

private def box35034_10_gram78_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram78_run32.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a753925382715321))).map Grid.toRows)
private def box35034_10_gram78_run40 : Option (Grid 11) := box35034_10_gram78_run40Rows.map Grid.ofRows
private theorem box35034_10_gram78_run40_eq : (box35034_10_gram78_run32.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a753925382715321)) = box35034_10_gram78_run40 := by decide +kernel

private def box35034_10_gram78_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram78_run40.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a940))).map Grid.toRows)
private def box35034_10_gram78_run48 : Option (Grid 11) := box35034_10_gram78_run48Rows.map Grid.ofRows
private theorem box35034_10_gram78_run48_eq : (box35034_10_gram78_run40.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a940)) = box35034_10_gram78_run48 := by decide +kernel

private def box35034_10_gram78_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram78_run48.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a78153212180))).map Grid.toRows)
private def box35034_10_gram78_run56 : Option (Grid 11) := box35034_10_gram78_run56Rows.map Grid.ofRows
private theorem box35034_10_gram78_run56_eq : (box35034_10_gram78_run48.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a78153212180)) = box35034_10_gram78_run56 := by decide +kernel

private def box35034_10_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram78_run56.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281))).map Grid.toRows)
private def box35034_10_gram78_run64 : Option (Grid 11) := box35034_10_gram78_run64Rows.map Grid.ofRows
private theorem box35034_10_gram78_run64_eq : (box35034_10_gram78_run56.bind (run row35034Orientation.signs 8 0x825385a282a1a296a983a352a152a281)) = box35034_10_gram78_run64 := by decide +kernel

private theorem box35034_10_gram78_run : box35034_10_gram74_right.bind (run row35034Orientation.signs 72 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387a7854081827185215021218080737032827121303210a0838073a75321303210a387a475957391732173a75332717031) = box35034_10_gram78_run64 :=
  run_from_eq row35034Orientation.signs 8 64 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387a7854081827185215021218080737032827121303210a0838073a75321303210a387a475957391732173a75332717031 box35034_10_gram78_run0_eq (run_from_eq row35034Orientation.signs 8 56 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387a7854081827185215021218080737032827121303210a0838073a75321303210 box35034_10_gram78_run8_eq (run_from_eq row35034Orientation.signs 8 48 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387a7854081827185215021218080737032 box35034_10_gram78_run16_eq (run_from_eq row35034Orientation.signs 8 40 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387 box35034_10_gram78_run24_eq (run_from_eq row35034Orientation.signs 8 32 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475 box35034_10_gram78_run32_eq (run_from_eq row35034Orientation.signs 8 24 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a753925382715321 box35034_10_gram78_run40_eq (run_from_eq row35034Orientation.signs 8 16 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a940 box35034_10_gram78_run48_eq (run_from_eq row35034Orientation.signs 8 8 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a78153212180 box35034_10_gram78_run56_eq (box35034_10_gram78_run64_eq))))))))

def box35034_10_gram78 : Tree 11 := .close 72 0x825385a282a1a296a983a352a152a281a296a971a1759253a152a781532121803210a2969253a152827153212180a94095403210a296a475a75392538271532150212180a94095403210a387a785a475a0849783a7538271852121809840a387a7854081827185215021218080737032827121303210a0838073a75321303210a387a475957391732173a75332717031
private theorem box35034_10_gram78_checked : box35034_10_gram78.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram74_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram78_run (by decide +kernel)

def box35034_10_gram74 : Tree 11 := .split 1 0x5471 3 7 (123794306852360) box35034_10_gram75 box35034_10_gram78
private theorem box35034_10_gram74_checked : box35034_10_gram74.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram66_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram74_run box35034_10_gram74_left_eq box35034_10_gram74_right_eq box35034_10_gram75_checked box35034_10_gram78_checked

def box35034_10_gram66 : Tree 11 := .split 0 0x0 1 7 (-73693011649734) box35034_10_gram67 box35034_10_gram74
private theorem box35034_10_gram66_checked : box35034_10_gram66.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram66_run box35034_10_gram66_left_eq box35034_10_gram66_right_eq box35034_10_gram67_checked box35034_10_gram74_checked

private def box35034_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram65_right.bind (run row35034Orientation.signs 8 0x52a8529792a6a296a9759573a7539753a281827195419231852173215321713021303210a387a1757093827391732173a75332717031))).map Grid.toRows)
private def box35034_10_gram79_run0 : Option (Grid 11) := box35034_10_gram79_run0Rows.map Grid.ofRows
private theorem box35034_10_gram79_run0_eq : (box35034_10_gram65_right.bind (run row35034Orientation.signs 8 0x52a8529792a6a296a9759573a7539753a281827195419231852173215321713021303210a387a1757093827391732173a75332717031)) = box35034_10_gram79_run0 := by decide +kernel

private def box35034_10_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram79_run0.bind (run row35034Orientation.signs 8 0x52a8529792a6a296a9759573a7539753a281827195419231852173215321713021303210a387))).map Grid.toRows)
private def box35034_10_gram79_run8 : Option (Grid 11) := box35034_10_gram79_run8Rows.map Grid.ofRows
private theorem box35034_10_gram79_run8_eq : (box35034_10_gram79_run0.bind (run row35034Orientation.signs 8 0x52a8529792a6a296a9759573a7539753a281827195419231852173215321713021303210a387)) = box35034_10_gram79_run8 := by decide +kernel

private def box35034_10_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram79_run8.bind (run row35034Orientation.signs 8 0x52a8529792a6a296a9759573a7539753a28182719541))).map Grid.toRows)
private def box35034_10_gram79_run16 : Option (Grid 11) := box35034_10_gram79_run16Rows.map Grid.ofRows
private theorem box35034_10_gram79_run16_eq : (box35034_10_gram79_run8.bind (run row35034Orientation.signs 8 0x52a8529792a6a296a9759573a7539753a28182719541)) = box35034_10_gram79_run16 := by decide +kernel

private def box35034_10_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram79_run16.bind (run row35034Orientation.signs 3 0x52a8529792a6))).map Grid.toRows)
private def box35034_10_gram79_run24 : Option (Grid 11) := box35034_10_gram79_run24Rows.map Grid.ofRows
private theorem box35034_10_gram79_run24_eq : (box35034_10_gram79_run16.bind (run row35034Orientation.signs 3 0x52a8529792a6)) = box35034_10_gram79_run24 := by decide +kernel

private theorem box35034_10_gram79_run : box35034_10_gram65_right.bind (run row35034Orientation.signs 27 0x52a8529792a6a296a9759573a7539753a281827195419231852173215321713021303210a387a1757093827391732173a75332717031) = box35034_10_gram79_run24 :=
  run_from_eq row35034Orientation.signs 8 19 0x52a8529792a6a296a9759573a7539753a281827195419231852173215321713021303210a387a1757093827391732173a75332717031 box35034_10_gram79_run0_eq (run_from_eq row35034Orientation.signs 8 11 0x52a8529792a6a296a9759573a7539753a281827195419231852173215321713021303210a387 box35034_10_gram79_run8_eq (run_from_eq row35034Orientation.signs 8 3 0x52a8529792a6a296a9759573a7539753a28182719541 box35034_10_gram79_run16_eq (box35034_10_gram79_run24_eq)))

def box35034_10_gram79 : Tree 11 := .close 27 0x52a8529792a6a296a9759573a7539753a281827195419231852173215321713021303210a387a1757093827391732173a75332717031
private theorem box35034_10_gram79_checked : box35034_10_gram79.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram79_run (by decide +kernel)

def box35034_10_gram65 : Tree 11 := .split 1 0x8541 3 7 (148844954453673) box35034_10_gram66 box35034_10_gram79
private theorem box35034_10_gram65_checked : box35034_10_gram65.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram65_run box35034_10_gram65_left_eq box35034_10_gram65_right_eq box35034_10_gram66_checked box35034_10_gram79_checked

private def box35034_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram64_right.bind (run row35034Orientation.signs 8 0xa4757154a753a0525471a785715450438571847154714371854171545471))).map Grid.toRows)
private def box35034_10_gram80_run0 : Option (Grid 11) := box35034_10_gram80_run0Rows.map Grid.ofRows
private theorem box35034_10_gram80_run0_eq : (box35034_10_gram64_right.bind (run row35034Orientation.signs 8 0xa4757154a753a0525471a785715450438571847154714371854171545471)) = box35034_10_gram80_run0 := by decide +kernel

private def box35034_10_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram80_run0.bind (run row35034Orientation.signs 7 0xa4757154a753a0525471a7857154))).map Grid.toRows)
private def box35034_10_gram80_run8 : Option (Grid 11) := box35034_10_gram80_run8Rows.map Grid.ofRows
private theorem box35034_10_gram80_run8_eq : (box35034_10_gram80_run0.bind (run row35034Orientation.signs 7 0xa4757154a753a0525471a7857154)) = box35034_10_gram80_run8 := by decide +kernel

private theorem box35034_10_gram80_run : box35034_10_gram64_right.bind (run row35034Orientation.signs 15 0xa4757154a753a0525471a785715450438571847154714371854171545471) = box35034_10_gram80_run8 :=
  run_from_eq row35034Orientation.signs 8 7 0xa4757154a753a0525471a785715450438571847154714371854171545471 box35034_10_gram80_run0_eq (box35034_10_gram80_run8_eq)

private def box35034_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram80_run8 0 0 3 7 (148426811186850) false).map Grid.toRows)
private def box35034_10_gram80_left : Option (Grid 11) := box35034_10_gram80_leftRows.map Grid.ofRows
private theorem box35034_10_gram80_left_eq : splitChild? row35034Orientation.signs box35034_10_gram80_run8 0 0 3 7 (148426811186850) false = box35034_10_gram80_left := by decide +kernel

private def box35034_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram80_run8 0 0 3 7 (148426811186850) true).map Grid.toRows)
private def box35034_10_gram80_right : Option (Grid 11) := box35034_10_gram80_rightRows.map Grid.ofRows
private theorem box35034_10_gram80_right_eq : splitChild? row35034Orientation.signs box35034_10_gram80_run8 0 0 3 7 (148426811186850) true = box35034_10_gram80_right := by decide +kernel

private def box35034_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram80_left.bind (run row35034Orientation.signs 8 0x321092a6a2858271218082712180a940a475a375a08480438271a785a4758073a75385714371))).map Grid.toRows)
private def box35034_10_gram81_run0 : Option (Grid 11) := box35034_10_gram81_run0Rows.map Grid.ofRows
private theorem box35034_10_gram81_run0_eq : (box35034_10_gram80_left.bind (run row35034Orientation.signs 8 0x321092a6a2858271218082712180a940a475a375a08480438271a785a4758073a75385714371)) = box35034_10_gram81_run0 := by decide +kernel

private def box35034_10_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram81_run0.bind (run row35034Orientation.signs 8 0x321092a6a2858271218082712180a940a475a375a084))).map Grid.toRows)
private def box35034_10_gram81_run8 : Option (Grid 11) := box35034_10_gram81_run8Rows.map Grid.ofRows
private theorem box35034_10_gram81_run8_eq : (box35034_10_gram81_run0.bind (run row35034Orientation.signs 8 0x321092a6a2858271218082712180a940a475a375a084)) = box35034_10_gram81_run8 := by decide +kernel

private def box35034_10_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram81_run8.bind (run row35034Orientation.signs 3 0x321092a6a285))).map Grid.toRows)
private def box35034_10_gram81_run16 : Option (Grid 11) := box35034_10_gram81_run16Rows.map Grid.ofRows
private theorem box35034_10_gram81_run16_eq : (box35034_10_gram81_run8.bind (run row35034Orientation.signs 3 0x321092a6a285)) = box35034_10_gram81_run16 := by decide +kernel

private theorem box35034_10_gram81_run : box35034_10_gram80_left.bind (run row35034Orientation.signs 19 0x321092a6a2858271218082712180a940a475a375a08480438271a785a4758073a75385714371) = box35034_10_gram81_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0x321092a6a2858271218082712180a940a475a375a08480438271a785a4758073a75385714371 box35034_10_gram81_run0_eq (run_from_eq row35034Orientation.signs 8 3 0x321092a6a2858271218082712180a940a475a375a084 box35034_10_gram81_run8_eq (box35034_10_gram81_run16_eq))

private def box35034_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram81_run16 0 0 3 7 (123585235218948) false).map Grid.toRows)
private def box35034_10_gram81_left : Option (Grid 11) := box35034_10_gram81_leftRows.map Grid.ofRows
private theorem box35034_10_gram81_left_eq : splitChild? row35034Orientation.signs box35034_10_gram81_run16 0 0 3 7 (123585235218948) false = box35034_10_gram81_left := by decide +kernel

private def box35034_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_10_gram81_run16 0 0 3 7 (123585235218948) true).map Grid.toRows)
private def box35034_10_gram81_right : Option (Grid 11) := box35034_10_gram81_rightRows.map Grid.ofRows
private theorem box35034_10_gram81_right_eq : splitChild? row35034Orientation.signs box35034_10_gram81_run16 0 0 3 7 (123585235218948) true = box35034_10_gram81_right := by decide +kernel

private def box35034_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram81_left.bind (run row35034Orientation.signs 8 0xa296a285a9839253a35285718271534132509840a29681739253954353714371327150717031))).map Grid.toRows)
private def box35034_10_gram82_run0 : Option (Grid 11) := box35034_10_gram82_run0Rows.map Grid.ofRows
private theorem box35034_10_gram82_run0_eq : (box35034_10_gram81_left.bind (run row35034Orientation.signs 8 0xa296a285a9839253a35285718271534132509840a29681739253954353714371327150717031)) = box35034_10_gram82_run0 := by decide +kernel

private def box35034_10_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram82_run0.bind (run row35034Orientation.signs 8 0xa296a285a9839253a35285718271534132509840a296))).map Grid.toRows)
private def box35034_10_gram82_run8 : Option (Grid 11) := box35034_10_gram82_run8Rows.map Grid.ofRows
private theorem box35034_10_gram82_run8_eq : (box35034_10_gram82_run0.bind (run row35034Orientation.signs 8 0xa296a285a9839253a35285718271534132509840a296)) = box35034_10_gram82_run8 := by decide +kernel

private def box35034_10_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram82_run8.bind (run row35034Orientation.signs 3 0xa296a285a983))).map Grid.toRows)
private def box35034_10_gram82_run16 : Option (Grid 11) := box35034_10_gram82_run16Rows.map Grid.ofRows
private theorem box35034_10_gram82_run16_eq : (box35034_10_gram82_run8.bind (run row35034Orientation.signs 3 0xa296a285a983)) = box35034_10_gram82_run16 := by decide +kernel

private theorem box35034_10_gram82_run : box35034_10_gram81_left.bind (run row35034Orientation.signs 19 0xa296a285a9839253a35285718271534132509840a29681739253954353714371327150717031) = box35034_10_gram82_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0xa296a285a9839253a35285718271534132509840a29681739253954353714371327150717031 box35034_10_gram82_run0_eq (run_from_eq row35034Orientation.signs 8 3 0xa296a285a9839253a35285718271534132509840a296 box35034_10_gram82_run8_eq (box35034_10_gram82_run16_eq))

def box35034_10_gram82 : Tree 11 := .close 19 0xa296a285a9839253a35285718271534132509840a29681739253954353714371327150717031
private theorem box35034_10_gram82_checked : box35034_10_gram82.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram81_left = true :=
  Tree.checkToFrom_close_eq box35034_10_gram82_run (by decide +kernel)

private def box35034_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram81_right.bind (run row35034Orientation.signs 8 0x21a8219792a6a2969783a953a2539253a1528271218098409540a296a3849253954380435371437150717031))).map Grid.toRows)
private def box35034_10_gram83_run0 : Option (Grid 11) := box35034_10_gram83_run0Rows.map Grid.ofRows
private theorem box35034_10_gram83_run0_eq : (box35034_10_gram81_right.bind (run row35034Orientation.signs 8 0x21a8219792a6a2969783a953a2539253a1528271218098409540a296a3849253954380435371437150717031)) = box35034_10_gram83_run0 := by decide +kernel

private def box35034_10_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram83_run0.bind (run row35034Orientation.signs 8 0x21a8219792a6a2969783a953a2539253a1528271218098409540a296))).map Grid.toRows)
private def box35034_10_gram83_run8 : Option (Grid 11) := box35034_10_gram83_run8Rows.map Grid.ofRows
private theorem box35034_10_gram83_run8_eq : (box35034_10_gram83_run0.bind (run row35034Orientation.signs 8 0x21a8219792a6a2969783a953a2539253a1528271218098409540a296)) = box35034_10_gram83_run8 := by decide +kernel

private def box35034_10_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram83_run8.bind (run row35034Orientation.signs 6 0x21a8219792a6a2969783a953))).map Grid.toRows)
private def box35034_10_gram83_run16 : Option (Grid 11) := box35034_10_gram83_run16Rows.map Grid.ofRows
private theorem box35034_10_gram83_run16_eq : (box35034_10_gram83_run8.bind (run row35034Orientation.signs 6 0x21a8219792a6a2969783a953)) = box35034_10_gram83_run16 := by decide +kernel

private theorem box35034_10_gram83_run : box35034_10_gram81_right.bind (run row35034Orientation.signs 22 0x21a8219792a6a2969783a953a2539253a1528271218098409540a296a3849253954380435371437150717031) = box35034_10_gram83_run16 :=
  run_from_eq row35034Orientation.signs 8 14 0x21a8219792a6a2969783a953a2539253a1528271218098409540a296a3849253954380435371437150717031 box35034_10_gram83_run0_eq (run_from_eq row35034Orientation.signs 8 6 0x21a8219792a6a2969783a953a2539253a1528271218098409540a296 box35034_10_gram83_run8_eq (box35034_10_gram83_run16_eq))

def box35034_10_gram83 : Tree 11 := .close 22 0x21a8219792a6a2969783a953a2539253a1528271218098409540a296a3849253954380435371437150717031
private theorem box35034_10_gram83_checked : box35034_10_gram83.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram81_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram83_run (by decide +kernel)

def box35034_10_gram81 : Tree 11 := .split 19 0x321092a6a2858271218082712180a940a475a375a08480438271a785a4758073a75385714371 3 7 (123585235218948) box35034_10_gram82 box35034_10_gram83
private theorem box35034_10_gram81_checked : box35034_10_gram81.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram80_left = true :=
  Tree.checkToFrom_split_eq box35034_10_gram81_run box35034_10_gram81_left_eq box35034_10_gram81_right_eq box35034_10_gram82_checked box35034_10_gram83_checked

private def box35034_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram80_right.bind (run row35034Orientation.signs 8 0xa296a284a953a45392718271954121305387a3849143437132719731))).map Grid.toRows)
private def box35034_10_gram84_run0 : Option (Grid 11) := box35034_10_gram84_run0Rows.map Grid.ofRows
private theorem box35034_10_gram84_run0_eq : (box35034_10_gram80_right.bind (run row35034Orientation.signs 8 0xa296a284a953a45392718271954121305387a3849143437132719731)) = box35034_10_gram84_run0 := by decide +kernel

private def box35034_10_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_10_gram84_run0.bind (run row35034Orientation.signs 6 0xa296a284a953a45392718271))).map Grid.toRows)
private def box35034_10_gram84_run8 : Option (Grid 11) := box35034_10_gram84_run8Rows.map Grid.ofRows
private theorem box35034_10_gram84_run8_eq : (box35034_10_gram84_run0.bind (run row35034Orientation.signs 6 0xa296a284a953a45392718271)) = box35034_10_gram84_run8 := by decide +kernel

private theorem box35034_10_gram84_run : box35034_10_gram80_right.bind (run row35034Orientation.signs 14 0xa296a284a953a45392718271954121305387a3849143437132719731) = box35034_10_gram84_run8 :=
  run_from_eq row35034Orientation.signs 8 6 0xa296a284a953a45392718271954121305387a3849143437132719731 box35034_10_gram84_run0_eq (box35034_10_gram84_run8_eq)

def box35034_10_gram84 : Tree 11 := .close 14 0xa296a284a953a45392718271954121305387a3849143437132719731
private theorem box35034_10_gram84_checked : box35034_10_gram84.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram80_right = true :=
  Tree.checkToFrom_close_eq box35034_10_gram84_run (by decide +kernel)

def box35034_10_gram80 : Tree 11 := .split 15 0xa4757154a753a0525471a785715450438571847154714371854171545471 3 7 (148426811186850) box35034_10_gram81 box35034_10_gram84
private theorem box35034_10_gram80_checked : box35034_10_gram80.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram64_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram80_run box35034_10_gram80_left_eq box35034_10_gram80_right_eq box35034_10_gram81_checked box35034_10_gram84_checked

def box35034_10_gram64 : Tree 11 := .split 0 0x0 1 7 (-48642364048421) box35034_10_gram65 box35034_10_gram80
private theorem box35034_10_gram64_checked : box35034_10_gram64.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram64_run box35034_10_gram64_left_eq box35034_10_gram64_right_eq box35034_10_gram65_checked box35034_10_gram80_checked

def box35034_10_gram28 : Tree 11 := .split 2 0x95415471 3 7 (98743659251047) box35034_10_gram29 box35034_10_gram64
private theorem box35034_10_gram28_checked : box35034_10_gram28.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box35034_10_gram28_run box35034_10_gram28_left_eq box35034_10_gram28_right_eq box35034_10_gram29_checked box35034_10_gram64_checked

def box35034_10_gram0 : Tree 11 := .split 5 0x50213210439021509140 1 7 (-98743659251047) box35034_10_gram1 box35034_10_gram28
private theorem box35034_10_gram0_checked : box35034_10_gram0.checkToFrom row35034Orientation.signs (fun _ => false) box35034_10_start = true :=
  Tree.checkToFrom_split_eq box35034_10_gram0_run box35034_10_gram0_left_eq box35034_10_gram0_right_eq box35034_10_gram1_checked box35034_10_gram28_checked

def box35034_10 : CoherenceTree 11 := .box box35034_10_gram0

theorem box35034_10_checked : box35034_10.withAngles row35034Pattern row35034Orientation.signs row35034Cuts
    (fun _ _ => false) (198516384590305, 198946249656300) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35034Pattern) (s := row35034Orientation.signs) (cuts := row35034Cuts)
    (finish := (fun _ _ => false)) (b := (198516384590305, 198946249656300)) (t := box35034_10_gram0)
    box35034_10_start_eq box35034_10_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
