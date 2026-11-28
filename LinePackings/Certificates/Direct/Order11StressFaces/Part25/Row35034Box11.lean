module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35034Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35034Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35034 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35034_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35034Pattern row35034Cuts (198946249656300, 199376114722296)))).map Grid.toRows)
private def box35034_11_start : Option (Grid 11) := box35034_11_startRows.map Grid.ofRows
private theorem box35034_11_start_eq : (some (angleStart row35034Pattern row35034Cuts (198946249656300, 199376114722296))) = box35034_11_start := by decide +kernel

private def box35034_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_start.bind (run row35034Orientation.signs 5 0x50213210439021509140))).map Grid.toRows)
private def box35034_11_gram0_run0 : Option (Grid 11) := box35034_11_gram0_run0Rows.map Grid.ofRows
private theorem box35034_11_gram0_run0_eq : (box35034_11_start.bind (run row35034Orientation.signs 5 0x50213210439021509140)) = box35034_11_gram0_run0 := by decide +kernel

private theorem box35034_11_gram0_run : box35034_11_start.bind (run row35034Orientation.signs 5 0x50213210439021509140) = box35034_11_gram0_run0 :=
  box35034_11_gram0_run0_eq

private def box35034_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram0_run0 0 0 1 7 (-99565591750783) false).map Grid.toRows)
private def box35034_11_gram0_left : Option (Grid 11) := box35034_11_gram0_leftRows.map Grid.ofRows
private theorem box35034_11_gram0_left_eq : splitChild? row35034Orientation.signs box35034_11_gram0_run0 0 0 1 7 (-99565591750783) false = box35034_11_gram0_left := by decide +kernel

private def box35034_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram0_run0 0 0 1 7 (-99565591750783) true).map Grid.toRows)
private def box35034_11_gram0_right : Option (Grid 11) := box35034_11_gram0_rightRows.map Grid.ofRows
private theorem box35034_11_gram0_right_eq : splitChild? row35034Orientation.signs box35034_11_gram0_run0 0 0 1 7 (-99565591750783) true = box35034_11_gram0_right := by decide +kernel

private def box35034_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram0_left.bind (run row35034Orientation.signs 2 0x91747351))).map Grid.toRows)
private def box35034_11_gram1_run0 : Option (Grid 11) := box35034_11_gram1_run0Rows.map Grid.ofRows
private theorem box35034_11_gram1_run0_eq : (box35034_11_gram0_left.bind (run row35034Orientation.signs 2 0x91747351)) = box35034_11_gram1_run0 := by decide +kernel

private theorem box35034_11_gram1_run : box35034_11_gram0_left.bind (run row35034Orientation.signs 2 0x91747351) = box35034_11_gram1_run0 :=
  box35034_11_gram1_run0_eq

private def box35034_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram1_run0 0 0 3 7 (83566429394037) false).map Grid.toRows)
private def box35034_11_gram1_left : Option (Grid 11) := box35034_11_gram1_leftRows.map Grid.ofRows
private theorem box35034_11_gram1_left_eq : splitChild? row35034Orientation.signs box35034_11_gram1_run0 0 0 3 7 (83566429394037) false = box35034_11_gram1_left := by decide +kernel

private def box35034_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram1_run0 0 0 3 7 (83566429394037) true).map Grid.toRows)
private def box35034_11_gram1_right : Option (Grid 11) := box35034_11_gram1_rightRows.map Grid.ofRows
private theorem box35034_11_gram1_right_eq : splitChild? row35034Orientation.signs box35034_11_gram1_run0 0 0 3 7 (83566429394037) true = box35034_11_gram1_right := by decide +kernel

private theorem box35034_11_gram2_run : box35034_11_gram1_left.bind (run row35034Orientation.signs 0 0x0) = box35034_11_gram1_left :=
  run_from_zero row35034Orientation.signs 0 box35034_11_gram1_left

private def box35034_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram1_left 0 0 1 7 (-149470853236540) false).map Grid.toRows)
private def box35034_11_gram2_left : Option (Grid 11) := box35034_11_gram2_leftRows.map Grid.ofRows
private theorem box35034_11_gram2_left_eq : splitChild? row35034Orientation.signs box35034_11_gram1_left 0 0 1 7 (-149470853236540) false = box35034_11_gram2_left := by decide +kernel

private def box35034_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram1_left 0 0 1 7 (-149470853236540) true).map Grid.toRows)
private def box35034_11_gram2_right : Option (Grid 11) := box35034_11_gram2_rightRows.map Grid.ofRows
private theorem box35034_11_gram2_right_eq : splitChild? row35034Orientation.signs box35034_11_gram1_left 0 0 1 7 (-149470853236540) true = box35034_11_gram2_right := by decide +kernel

private def box35034_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram2_left.bind (run row35034Orientation.signs 8 0x3210a451954121303210a1752175a781547182713271))).map Grid.toRows)
private def box35034_11_gram3_run0 : Option (Grid 11) := box35034_11_gram3_run0Rows.map Grid.ofRows
private theorem box35034_11_gram3_run0_eq : (box35034_11_gram2_left.bind (run row35034Orientation.signs 8 0x3210a451954121303210a1752175a781547182713271)) = box35034_11_gram3_run0 := by decide +kernel

private def box35034_11_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram3_run0.bind (run row35034Orientation.signs 3 0x3210a4519541))).map Grid.toRows)
private def box35034_11_gram3_run8 : Option (Grid 11) := box35034_11_gram3_run8Rows.map Grid.ofRows
private theorem box35034_11_gram3_run8_eq : (box35034_11_gram3_run0.bind (run row35034Orientation.signs 3 0x3210a4519541)) = box35034_11_gram3_run8 := by decide +kernel

private theorem box35034_11_gram3_run : box35034_11_gram2_left.bind (run row35034Orientation.signs 11 0x3210a451954121303210a1752175a781547182713271) = box35034_11_gram3_run8 :=
  run_from_eq row35034Orientation.signs 8 3 0x3210a451954121303210a1752175a781547182713271 box35034_11_gram3_run0_eq (box35034_11_gram3_run8_eq)

private def box35034_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram3_run8 0 0 3 7 (41660749086653) false).map Grid.toRows)
private def box35034_11_gram3_left : Option (Grid 11) := box35034_11_gram3_leftRows.map Grid.ofRows
private theorem box35034_11_gram3_left_eq : splitChild? row35034Orientation.signs box35034_11_gram3_run8 0 0 3 7 (41660749086653) false = box35034_11_gram3_left := by decide +kernel

private def box35034_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram3_run8 0 0 3 7 (41660749086653) true).map Grid.toRows)
private def box35034_11_gram3_right : Option (Grid 11) := box35034_11_gram3_rightRows.map Grid.ofRows
private theorem box35034_11_gram3_right_eq : splitChild? row35034Orientation.signs box35034_11_gram3_run8 0 0 3 7 (41660749086653) true = box35034_11_gram3_right := by decide +kernel

private def box35034_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram3_left.bind (run row35034Orientation.signs 8 0x649776929740917492739073a481862198409740a17595735273a7517031))).map Grid.toRows)
private def box35034_11_gram4_run0 : Option (Grid 11) := box35034_11_gram4_run0Rows.map Grid.ofRows
private theorem box35034_11_gram4_run0_eq : (box35034_11_gram3_left.bind (run row35034Orientation.signs 8 0x649776929740917492739073a481862198409740a17595735273a7517031)) = box35034_11_gram4_run0 := by decide +kernel

private def box35034_11_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram4_run0.bind (run row35034Orientation.signs 7 0x649776929740917492739073a481))).map Grid.toRows)
private def box35034_11_gram4_run8 : Option (Grid 11) := box35034_11_gram4_run8Rows.map Grid.ofRows
private theorem box35034_11_gram4_run8_eq : (box35034_11_gram4_run0.bind (run row35034Orientation.signs 7 0x649776929740917492739073a481)) = box35034_11_gram4_run8 := by decide +kernel

private theorem box35034_11_gram4_run : box35034_11_gram3_left.bind (run row35034Orientation.signs 15 0x649776929740917492739073a481862198409740a17595735273a7517031) = box35034_11_gram4_run8 :=
  run_from_eq row35034Orientation.signs 8 7 0x649776929740917492739073a481862198409740a17595735273a7517031 box35034_11_gram4_run0_eq (box35034_11_gram4_run8_eq)

private def box35034_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram4_run8 0 0 1 7 (-174423483979418) false).map Grid.toRows)
private def box35034_11_gram4_left : Option (Grid 11) := box35034_11_gram4_leftRows.map Grid.ofRows
private theorem box35034_11_gram4_left_eq : splitChild? row35034Orientation.signs box35034_11_gram4_run8 0 0 1 7 (-174423483979418) false = box35034_11_gram4_left := by decide +kernel

private def box35034_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram4_run8 0 0 1 7 (-174423483979418) true).map Grid.toRows)
private def box35034_11_gram4_right : Option (Grid 11) := box35034_11_gram4_rightRows.map Grid.ofRows
private theorem box35034_11_gram4_right_eq : splitChild? row35034Orientation.signs box35034_11_gram4_run8 0 0 1 7 (-174423483979418) true = box35034_11_gram4_right := by decide +kernel

private def box35034_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram4_left.bind (run row35034Orientation.signs 8 0x731070a5a075a094a983a08390735073a452a352a0528032a781a281547182713271a7517031))).map Grid.toRows)
private def box35034_11_gram5_run0 : Option (Grid 11) := box35034_11_gram5_run0Rows.map Grid.ofRows
private theorem box35034_11_gram5_run0_eq : (box35034_11_gram4_left.bind (run row35034Orientation.signs 8 0x731070a5a075a094a983a08390735073a452a352a0528032a781a281547182713271a7517031)) = box35034_11_gram5_run0 := by decide +kernel

private def box35034_11_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram5_run0.bind (run row35034Orientation.signs 8 0x731070a5a075a094a983a08390735073a452a352a052))).map Grid.toRows)
private def box35034_11_gram5_run8 : Option (Grid 11) := box35034_11_gram5_run8Rows.map Grid.ofRows
private theorem box35034_11_gram5_run8_eq : (box35034_11_gram5_run0.bind (run row35034Orientation.signs 8 0x731070a5a075a094a983a08390735073a452a352a052)) = box35034_11_gram5_run8 := by decide +kernel

private def box35034_11_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram5_run8.bind (run row35034Orientation.signs 3 0x731070a5a075))).map Grid.toRows)
private def box35034_11_gram5_run16 : Option (Grid 11) := box35034_11_gram5_run16Rows.map Grid.ofRows
private theorem box35034_11_gram5_run16_eq : (box35034_11_gram5_run8.bind (run row35034Orientation.signs 3 0x731070a5a075)) = box35034_11_gram5_run16 := by decide +kernel

private theorem box35034_11_gram5_run : box35034_11_gram4_left.bind (run row35034Orientation.signs 19 0x731070a5a075a094a983a08390735073a452a352a0528032a781a281547182713271a7517031) = box35034_11_gram5_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0x731070a5a075a094a983a08390735073a452a352a0528032a781a281547182713271a7517031 box35034_11_gram5_run0_eq (run_from_eq row35034Orientation.signs 8 3 0x731070a5a075a094a983a08390735073a452a352a052 box35034_11_gram5_run8_eq (box35034_11_gram5_run16_eq))

def box35034_11_gram5 : Tree 11 := .close 19 0x731070a5a075a094a983a08390735073a452a352a0528032a781a281547182713271a7517031
private theorem box35034_11_gram5_checked : box35034_11_gram5.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram5_run (by decide +kernel)

private def box35034_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram4_right.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a1756184917492739073a05286a1a981a481a971a751a0514051854150415021984097402130a1756194917361739073a7815471a7517031))).map Grid.toRows)
private def box35034_11_gram6_run0 : Option (Grid 11) := box35034_11_gram6_run0Rows.map Grid.ofRows
private theorem box35034_11_gram6_run0_eq : (box35034_11_gram4_right.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a1756184917492739073a05286a1a981a481a971a751a0514051854150415021984097402130a1756194917361739073a7815471a7517031)) = box35034_11_gram6_run0 := by decide +kernel

private def box35034_11_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram6_run0.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a1756184917492739073a05286a1a981a481a971a751a0514051854150415021984097402130a175))).map Grid.toRows)
private def box35034_11_gram6_run8 : Option (Grid 11) := box35034_11_gram6_run8Rows.map Grid.ofRows
private theorem box35034_11_gram6_run8_eq : (box35034_11_gram6_run0.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a1756184917492739073a05286a1a981a481a971a751a0514051854150415021984097402130a175)) = box35034_11_gram6_run8 := by decide +kernel

private def box35034_11_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram6_run8.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a1756184917492739073a05286a1a981a481a971a751a051))).map Grid.toRows)
private def box35034_11_gram6_run16 : Option (Grid 11) := box35034_11_gram6_run16Rows.map Grid.ofRows
private theorem box35034_11_gram6_run16_eq : (box35034_11_gram6_run8.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a1756184917492739073a05286a1a981a481a971a751a051)) = box35034_11_gram6_run16 := by decide +kernel

private def box35034_11_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram6_run16.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a175618491749273))).map Grid.toRows)
private def box35034_11_gram6_run24 : Option (Grid 11) := box35034_11_gram6_run24Rows.map Grid.ofRows
private theorem box35034_11_gram6_run24_eq : (box35034_11_gram6_run16.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a175618491749273)) = box35034_11_gram6_run24 := by decide +kernel

private def box35034_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram6_run24.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740))).map Grid.toRows)
private def box35034_11_gram6_run32 : Option (Grid 11) := box35034_11_gram6_run32Rows.map Grid.ofRows
private theorem box35034_11_gram6_run32_eq : (box35034_11_gram6_run24.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740)) = box35034_11_gram6_run32 := by decide +kernel

private def box35034_11_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram6_run32.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253))).map Grid.toRows)
private def box35034_11_gram6_run40 : Option (Grid 11) := box35034_11_gram6_run40Rows.map Grid.ofRows
private theorem box35034_11_gram6_run40_eq : (box35034_11_gram6_run32.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253)) = box35034_11_gram6_run40 := by decide +kernel

private def box35034_11_gram6_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram6_run40.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a94095403210))).map Grid.toRows)
private def box35034_11_gram6_run48 : Option (Grid 11) := box35034_11_gram6_run48Rows.map Grid.ofRows
private theorem box35034_11_gram6_run48_eq : (box35034_11_gram6_run40.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a94095403210)) = box35034_11_gram6_run48 := by decide +kernel

private def box35034_11_gram6_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram6_run48.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a565845273))).map Grid.toRows)
private def box35034_11_gram6_run56 : Option (Grid 11) := box35034_11_gram6_run56Rows.map Grid.ofRows
private theorem box35034_11_gram6_run56_eq : (box35034_11_gram6_run48.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a565845273)) = box35034_11_gram6_run56 := by decide +kernel

private def box35034_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram6_run56.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a95253213210))).map Grid.toRows)
private def box35034_11_gram6_run64 : Option (Grid 11) := box35034_11_gram6_run64Rows.map Grid.ofRows
private theorem box35034_11_gram6_run64_eq : (box35034_11_gram6_run56.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a95253213210)) = box35034_11_gram6_run64 := by decide +kernel

private def box35034_11_gram6_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram6_run64.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a5))).map Grid.toRows)
private def box35034_11_gram6_run72 : Option (Grid 11) := box35034_11_gram6_run72Rows.map Grid.ofRows
private theorem box35034_11_gram6_run72_eq : (box35034_11_gram6_run64.bind (run row35034Orientation.signs 8 0xa962a9529540509795a692a6a2965296927692a5)) = box35034_11_gram6_run72 := by decide +kernel

private def box35034_11_gram6_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram6_run72.bind (run row35034Orientation.signs 2 0xa962a952))).map Grid.toRows)
private def box35034_11_gram6_run80 : Option (Grid 11) := box35034_11_gram6_run80Rows.map Grid.ofRows
private theorem box35034_11_gram6_run80_eq : (box35034_11_gram6_run72.bind (run row35034Orientation.signs 2 0xa962a952)) = box35034_11_gram6_run80 := by decide +kernel

private theorem box35034_11_gram6_run : box35034_11_gram4_right.bind (run row35034Orientation.signs 82 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a1756184917492739073a05286a1a981a481a971a751a0514051854150415021984097402130a1756194917361739073a7815471a7517031) = box35034_11_gram6_run80 :=
  run_from_eq row35034Orientation.signs 8 74 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a1756184917492739073a05286a1a981a481a971a751a0514051854150415021984097402130a1756194917361739073a7815471a7517031 box35034_11_gram6_run0_eq (run_from_eq row35034Orientation.signs 8 66 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a1756184917492739073a05286a1a981a481a971a751a0514051854150415021984097402130a175 box35034_11_gram6_run8_eq (run_from_eq row35034Orientation.signs 8 58 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a1756184917492739073a05286a1a981a481a971a751a051 box35034_11_gram6_run16_eq (run_from_eq row35034Orientation.signs 8 50 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a175618491749273 box35034_11_gram6_run24_eq (run_from_eq row35034Orientation.signs 8 42 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740 box35034_11_gram6_run32_eq (run_from_eq row35034Orientation.signs 8 34 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253 box35034_11_gram6_run40_eq (run_from_eq row35034Orientation.signs 8 26 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a94095403210 box35034_11_gram6_run48_eq (run_from_eq row35034Orientation.signs 8 18 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a565845273 box35034_11_gram6_run56_eq (run_from_eq row35034Orientation.signs 8 10 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a95253213210 box35034_11_gram6_run64_eq (run_from_eq row35034Orientation.signs 8 2 0xa962a9529540509795a692a6a2965296927692a5 box35034_11_gram6_run72_eq (box35034_11_gram6_run80_eq))))))))))

def box35034_11_gram6 : Tree 11 := .close 82 0xa962a9529540509795a692a6a2965296927692a565735273765365a27692a952532132106397219795a692a6a29692a56584527365a2769286a192a16390a9409540321021976097a296a1756184527390739253769286a192a1a481a751a051a9409740954021303210a296a1756184917492739073a05286a1a981a481a971a751a0514051854150415021984097402130a1756194917361739073a7815471a7517031
private theorem box35034_11_gram6_checked : box35034_11_gram6.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram6_run (by decide +kernel)

def box35034_11_gram4 : Tree 11 := .split 15 0x649776929740917492739073a481862198409740a17595735273a7517031 1 7 (-174423483979418) box35034_11_gram5 box35034_11_gram6
private theorem box35034_11_gram4_checked : box35034_11_gram4.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram4_run box35034_11_gram4_left_eq box35034_11_gram4_right_eq box35034_11_gram5_checked box35034_11_gram6_checked

private def box35034_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram3_right.bind (run row35034Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box35034_11_gram7_run0 : Option (Grid 11) := box35034_11_gram7_run0Rows.map Grid.ofRows
private theorem box35034_11_gram7_run0_eq : (box35034_11_gram3_right.bind (run row35034Orientation.signs 2 0x31203271)) = box35034_11_gram7_run0 := by decide +kernel

private theorem box35034_11_gram7_run : box35034_11_gram3_right.bind (run row35034Orientation.signs 2 0x31203271) = box35034_11_gram7_run0 :=
  box35034_11_gram7_run0_eq

def box35034_11_gram7 : Tree 11 := .close 2 0x31203271
private theorem box35034_11_gram7_checked : box35034_11_gram7.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram7_run (by decide +kernel)

def box35034_11_gram3 : Tree 11 := .split 11 0x3210a451954121303210a1752175a781547182713271 3 7 (41660749086653) box35034_11_gram4 box35034_11_gram7
private theorem box35034_11_gram3_checked : box35034_11_gram3.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram3_run box35034_11_gram3_left_eq box35034_11_gram3_right_eq box35034_11_gram4_checked box35034_11_gram7_checked

private def box35034_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741))).map Grid.toRows)
private def box35034_11_gram8_run0 : Option (Grid 11) := box35034_11_gram8_run0Rows.map Grid.ofRows
private theorem box35034_11_gram8_run0_eq : (box35034_11_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741)) = box35034_11_gram8_run0 := by decide +kernel

private theorem box35034_11_gram8_run : box35034_11_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741) = box35034_11_gram8_run0 :=
  box35034_11_gram8_run0_eq

private def box35034_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram8_run0 0 0 3 7 (41660749086653) false).map Grid.toRows)
private def box35034_11_gram8_left : Option (Grid 11) := box35034_11_gram8_leftRows.map Grid.ofRows
private theorem box35034_11_gram8_left_eq : splitChild? row35034Orientation.signs box35034_11_gram8_run0 0 0 3 7 (41660749086653) false = box35034_11_gram8_left := by decide +kernel

private def box35034_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram8_run0 0 0 3 7 (41660749086653) true).map Grid.toRows)
private def box35034_11_gram8_right : Option (Grid 11) := box35034_11_gram8_rightRows.map Grid.ofRows
private theorem box35034_11_gram8_right_eq : splitChild? row35034Orientation.signs box35034_11_gram8_run0 0 0 3 7 (41660749086653) true = box35034_11_gram8_right := by decide +kernel

private def box35034_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram8_left.bind (run row35034Orientation.signs 1 0x4375))).map Grid.toRows)
private def box35034_11_gram9_run0 : Option (Grid 11) := box35034_11_gram9_run0Rows.map Grid.ofRows
private theorem box35034_11_gram9_run0_eq : (box35034_11_gram8_left.bind (run row35034Orientation.signs 1 0x4375)) = box35034_11_gram9_run0 := by decide +kernel

private theorem box35034_11_gram9_run : box35034_11_gram8_left.bind (run row35034Orientation.signs 1 0x4375) = box35034_11_gram9_run0 :=
  box35034_11_gram9_run0_eq

private def box35034_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram9_run0 0 0 1 7 (-124518222493662) false).map Grid.toRows)
private def box35034_11_gram9_left : Option (Grid 11) := box35034_11_gram9_leftRows.map Grid.ofRows
private theorem box35034_11_gram9_left_eq : splitChild? row35034Orientation.signs box35034_11_gram9_run0 0 0 1 7 (-124518222493662) false = box35034_11_gram9_left := by decide +kernel

private def box35034_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram9_run0 0 0 1 7 (-124518222493662) true).map Grid.toRows)
private def box35034_11_gram9_right : Option (Grid 11) := box35034_11_gram9_rightRows.map Grid.ofRows
private theorem box35034_11_gram9_right_eq : splitChild? row35034Orientation.signs box35034_11_gram9_run0 0 0 1 7 (-124518222493662) true = box35034_11_gram9_right := by decide +kernel

private def box35034_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram9_left.bind (run row35034Orientation.signs 8 0xa481a9719740a475a1759174a78154717031))).map Grid.toRows)
private def box35034_11_gram10_run0 : Option (Grid 11) := box35034_11_gram10_run0Rows.map Grid.ofRows
private theorem box35034_11_gram10_run0_eq : (box35034_11_gram9_left.bind (run row35034Orientation.signs 8 0xa481a9719740a475a1759174a78154717031)) = box35034_11_gram10_run0 := by decide +kernel

private def box35034_11_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram10_run0.bind (run row35034Orientation.signs 1 0xa481))).map Grid.toRows)
private def box35034_11_gram10_run8 : Option (Grid 11) := box35034_11_gram10_run8Rows.map Grid.ofRows
private theorem box35034_11_gram10_run8_eq : (box35034_11_gram10_run0.bind (run row35034Orientation.signs 1 0xa481)) = box35034_11_gram10_run8 := by decide +kernel

private theorem box35034_11_gram10_run : box35034_11_gram9_left.bind (run row35034Orientation.signs 9 0xa481a9719740a475a1759174a78154717031) = box35034_11_gram10_run8 :=
  run_from_eq row35034Orientation.signs 8 1 0xa481a9719740a475a1759174a78154717031 box35034_11_gram10_run0_eq (box35034_11_gram10_run8_eq)

private def box35034_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram10_run8 0 0 3 7 (20707908932961) false).map Grid.toRows)
private def box35034_11_gram10_left : Option (Grid 11) := box35034_11_gram10_leftRows.map Grid.ofRows
private theorem box35034_11_gram10_left_eq : splitChild? row35034Orientation.signs box35034_11_gram10_run8 0 0 3 7 (20707908932961) false = box35034_11_gram10_left := by decide +kernel

private def box35034_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram10_run8 0 0 3 7 (20707908932961) true).map Grid.toRows)
private def box35034_11_gram10_right : Option (Grid 11) := box35034_11_gram10_rightRows.map Grid.ofRows
private theorem box35034_11_gram10_right_eq : splitChild? row35034Orientation.signs box35034_11_gram10_run8 0 0 3 7 (20707908932961) true = box35034_11_gram10_right := by decide +kernel

private def box35034_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram10_left.bind (run row35034Orientation.signs 8 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140a175957392739173a791a940984097405273917321739073a05253414031327097409540a08498739073807343717031))).map Grid.toRows)
private def box35034_11_gram11_run0 : Option (Grid 11) := box35034_11_gram11_run0Rows.map Grid.ofRows
private theorem box35034_11_gram11_run0_eq : (box35034_11_gram10_left.bind (run row35034Orientation.signs 8 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140a175957392739173a791a940984097405273917321739073a05253414031327097409540a08498739073807343717031)) = box35034_11_gram11_run0 := by decide +kernel

private def box35034_11_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram11_run0.bind (run row35034Orientation.signs 8 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140a175957392739173a791a940984097405273917321739073a052534140313270))).map Grid.toRows)
private def box35034_11_gram11_run8 : Option (Grid 11) := box35034_11_gram11_run8Rows.map Grid.ofRows
private theorem box35034_11_gram11_run8_eq : (box35034_11_gram11_run0.bind (run row35034Orientation.signs 8 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140a175957392739173a791a940984097405273917321739073a052534140313270)) = box35034_11_gram11_run8 := by decide +kernel

private def box35034_11_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram11_run8.bind (run row35034Orientation.signs 8 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140a175957392739173a791a94098409740))).map Grid.toRows)
private def box35034_11_gram11_run16 : Option (Grid 11) := box35034_11_gram11_run16Rows.map Grid.ofRows
private theorem box35034_11_gram11_run16_eq : (box35034_11_gram11_run8.bind (run row35034Orientation.signs 8 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140a175957392739173a791a94098409740)) = box35034_11_gram11_run16 := by decide +kernel

private def box35034_11_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram11_run16.bind (run row35034Orientation.signs 8 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140))).map Grid.toRows)
private def box35034_11_gram11_run24 : Option (Grid 11) := box35034_11_gram11_run24Rows.map Grid.ofRows
private theorem box35034_11_gram11_run24_eq : (box35034_11_gram11_run16.bind (run row35034Orientation.signs 8 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140)) = box35034_11_gram11_run24 := by decide +kernel

private def box35034_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram11_run24.bind (run row35034Orientation.signs 8 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1))).map Grid.toRows)
private def box35034_11_gram11_run32 : Option (Grid 11) := box35034_11_gram11_run32Rows.map Grid.ofRows
private theorem box35034_11_gram11_run32_eq : (box35034_11_gram11_run24.bind (run row35034Orientation.signs 8 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1)) = box35034_11_gram11_run32 := by decide +kernel

private def box35034_11_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram11_run32.bind (run row35034Orientation.signs 6 0x91759174975395a29562a952))).map Grid.toRows)
private def box35034_11_gram11_run40 : Option (Grid 11) := box35034_11_gram11_run40Rows.map Grid.ofRows
private theorem box35034_11_gram11_run40_eq : (box35034_11_gram11_run32.bind (run row35034Orientation.signs 6 0x91759174975395a29562a952)) = box35034_11_gram11_run40 := by decide +kernel

private theorem box35034_11_gram11_run : box35034_11_gram10_left.bind (run row35034Orientation.signs 46 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140a175957392739173a791a940984097405273917321739073a05253414031327097409540a08498739073807343717031) = box35034_11_gram11_run40 :=
  run_from_eq row35034Orientation.signs 8 38 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140a175957392739173a791a940984097405273917321739073a05253414031327097409540a08498739073807343717031 box35034_11_gram11_run0_eq (run_from_eq row35034Orientation.signs 8 30 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140a175957392739173a791a940984097405273917321739073a052534140313270 box35034_11_gram11_run8_eq (run_from_eq row35034Orientation.signs 8 22 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140a175957392739173a791a94098409740 box35034_11_gram11_run16_eq (run_from_eq row35034Orientation.signs 8 14 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140 box35034_11_gram11_run24_eq (run_from_eq row35034Orientation.signs 8 6 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1 box35034_11_gram11_run32_eq (box35034_11_gram11_run40_eq)))))

def box35034_11_gram11 : Tree 11 := .close 46 0x91759174975395a29562a95292a6a29692a565a2a95292a6a29692a1a981a296a175a791a981a175a7919140a175957392739173a791a940984097405273917321739073a05253414031327097409540a08498739073807343717031
private theorem box35034_11_gram11_checked : box35034_11_gram11.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram11_run (by decide +kernel)

private def box35034_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram10_right.bind (run row35034Orientation.signs 8 0xa398a983987398409740a38495739073807343717031))).map Grid.toRows)
private def box35034_11_gram12_run0 : Option (Grid 11) := box35034_11_gram12_run0Rows.map Grid.ofRows
private theorem box35034_11_gram12_run0_eq : (box35034_11_gram10_right.bind (run row35034Orientation.signs 8 0xa398a983987398409740a38495739073807343717031)) = box35034_11_gram12_run0 := by decide +kernel

private def box35034_11_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram12_run0.bind (run row35034Orientation.signs 3 0xa398a9839873))).map Grid.toRows)
private def box35034_11_gram12_run8 : Option (Grid 11) := box35034_11_gram12_run8Rows.map Grid.ofRows
private theorem box35034_11_gram12_run8_eq : (box35034_11_gram12_run0.bind (run row35034Orientation.signs 3 0xa398a9839873)) = box35034_11_gram12_run8 := by decide +kernel

private theorem box35034_11_gram12_run : box35034_11_gram10_right.bind (run row35034Orientation.signs 11 0xa398a983987398409740a38495739073807343717031) = box35034_11_gram12_run8 :=
  run_from_eq row35034Orientation.signs 8 3 0xa398a983987398409740a38495739073807343717031 box35034_11_gram12_run0_eq (box35034_11_gram12_run8_eq)

private def box35034_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram12_run8 0 0 1 7 (-136994537865101) false).map Grid.toRows)
private def box35034_11_gram12_left : Option (Grid 11) := box35034_11_gram12_leftRows.map Grid.ofRows
private theorem box35034_11_gram12_left_eq : splitChild? row35034Orientation.signs box35034_11_gram12_run8 0 0 1 7 (-136994537865101) false = box35034_11_gram12_left := by decide +kernel

private def box35034_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram12_run8 0 0 1 7 (-136994537865101) true).map Grid.toRows)
private def box35034_11_gram12_right : Option (Grid 11) := box35034_11_gram12_rightRows.map Grid.ofRows
private theorem box35034_11_gram12_right_eq : splitChild? row35034Orientation.signs box35034_11_gram12_run8 0 0 1 7 (-136994537865101) true = box35034_11_gram12_right := by decide +kernel

private def box35034_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram12_left.bind (run row35034Orientation.signs 8 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a79385739073a981a971a751a0518541534150414031974095408540a375a1759174a08390738073a7815471537143717031))).map Grid.toRows)
private def box35034_11_gram13_run0 : Option (Grid 11) := box35034_11_gram13_run0Rows.map Grid.ofRows
private theorem box35034_11_gram13_run0_eq : (box35034_11_gram12_left.bind (run row35034Orientation.signs 8 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a79385739073a981a971a751a0518541534150414031974095408540a375a1759174a08390738073a7815471537143717031)) = box35034_11_gram13_run0 := by decide +kernel

private def box35034_11_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram13_run0.bind (run row35034Orientation.signs 8 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a79385739073a981a971a751a0518541534150414031974095408540a375a1759174))).map Grid.toRows)
private def box35034_11_gram13_run8 : Option (Grid 11) := box35034_11_gram13_run8Rows.map Grid.ofRows
private theorem box35034_11_gram13_run8_eq : (box35034_11_gram13_run0.bind (run row35034Orientation.signs 8 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a79385739073a981a971a751a0518541534150414031974095408540a375a1759174)) = box35034_11_gram13_run8 := by decide +kernel

private def box35034_11_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram13_run8.bind (run row35034Orientation.signs 8 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a79385739073a981a971a751a05185415341))).map Grid.toRows)
private def box35034_11_gram13_run16 : Option (Grid 11) := box35034_11_gram13_run16Rows.map Grid.ofRows
private theorem box35034_11_gram13_run16_eq : (box35034_11_gram13_run8.bind (run row35034Orientation.signs 8 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a79385739073a981a971a751a05185415341)) = box35034_11_gram13_run16 := by decide +kernel

private def box35034_11_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram13_run16.bind (run row35034Orientation.signs 8 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a793))).map Grid.toRows)
private def box35034_11_gram13_run24 : Option (Grid 11) := box35034_11_gram13_run24Rows.map Grid.ofRows
private theorem box35034_11_gram13_run24_eq : (box35034_11_gram13_run16.bind (run row35034Orientation.signs 8 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a793)) = box35034_11_gram13_run24 := by decide +kernel

private def box35034_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram13_run24.bind (run row35034Orientation.signs 6 0xa973a753a341a490a9509740))).map Grid.toRows)
private def box35034_11_gram13_run32 : Option (Grid 11) := box35034_11_gram13_run32Rows.map Grid.ofRows
private theorem box35034_11_gram13_run32_eq : (box35034_11_gram13_run24.bind (run row35034Orientation.signs 6 0xa973a753a341a490a9509740)) = box35034_11_gram13_run32 := by decide +kernel

private theorem box35034_11_gram13_run : box35034_11_gram12_left.bind (run row35034Orientation.signs 38 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a79385739073a981a971a751a0518541534150414031974095408540a375a1759174a08390738073a7815471537143717031) = box35034_11_gram13_run32 :=
  run_from_eq row35034Orientation.signs 8 30 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a79385739073a981a971a751a0518541534150414031974095408540a375a1759174a08390738073a7815471537143717031 box35034_11_gram13_run0_eq (run_from_eq row35034Orientation.signs 8 22 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a79385739073a981a971a751a0518541534150414031974095408540a375a1759174 box35034_11_gram13_run8_eq (run_from_eq row35034Orientation.signs 8 14 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a79385739073a981a971a751a05185415341 box35034_11_gram13_run16_eq (run_from_eq row35034Orientation.signs 8 6 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a793 box35034_11_gram13_run24_eq (box35034_11_gram13_run32_eq))))

def box35034_11_gram13 : Tree 11 := .close 38 0xa973a753a341a490a9509740954095a8a398a09798a5a785a175a79385739073a981a971a751a0518541534150414031974095408540a375a1759174a08390738073a7815471537143717031
private theorem box35034_11_gram13_checked : box35034_11_gram13.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram13_run (by decide +kernel)

private def box35034_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram12_right.bind (run row35034Orientation.signs 8 0xa9839873975395a2a352a2819740954092a6a2969273827352732173a981a97153414031327091738173547143717031))).map Grid.toRows)
private def box35034_11_gram14_run0 : Option (Grid 11) := box35034_11_gram14_run0Rows.map Grid.ofRows
private theorem box35034_11_gram14_run0_eq : (box35034_11_gram12_right.bind (run row35034Orientation.signs 8 0xa9839873975395a2a352a2819740954092a6a2969273827352732173a981a97153414031327091738173547143717031)) = box35034_11_gram14_run0 := by decide +kernel

private def box35034_11_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram14_run0.bind (run row35034Orientation.signs 8 0xa9839873975395a2a352a2819740954092a6a2969273827352732173a981a971))).map Grid.toRows)
private def box35034_11_gram14_run8 : Option (Grid 11) := box35034_11_gram14_run8Rows.map Grid.ofRows
private theorem box35034_11_gram14_run8_eq : (box35034_11_gram14_run0.bind (run row35034Orientation.signs 8 0xa9839873975395a2a352a2819740954092a6a2969273827352732173a981a971)) = box35034_11_gram14_run8 := by decide +kernel

private def box35034_11_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram14_run8.bind (run row35034Orientation.signs 8 0xa9839873975395a2a352a28197409540))).map Grid.toRows)
private def box35034_11_gram14_run16 : Option (Grid 11) := box35034_11_gram14_run16Rows.map Grid.ofRows
private theorem box35034_11_gram14_run16_eq : (box35034_11_gram14_run8.bind (run row35034Orientation.signs 8 0xa9839873975395a2a352a28197409540)) = box35034_11_gram14_run16 := by decide +kernel

private theorem box35034_11_gram14_run : box35034_11_gram12_right.bind (run row35034Orientation.signs 24 0xa9839873975395a2a352a2819740954092a6a2969273827352732173a981a97153414031327091738173547143717031) = box35034_11_gram14_run16 :=
  run_from_eq row35034Orientation.signs 8 16 0xa9839873975395a2a352a2819740954092a6a2969273827352732173a981a97153414031327091738173547143717031 box35034_11_gram14_run0_eq (run_from_eq row35034Orientation.signs 8 8 0xa9839873975395a2a352a2819740954092a6a2969273827352732173a981a971 box35034_11_gram14_run8_eq (box35034_11_gram14_run16_eq))

def box35034_11_gram14 : Tree 11 := .close 24 0xa9839873975395a2a352a2819740954092a6a2969273827352732173a981a97153414031327091738173547143717031
private theorem box35034_11_gram14_checked : box35034_11_gram14.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram14_run (by decide +kernel)

def box35034_11_gram12 : Tree 11 := .split 11 0xa398a983987398409740a38495739073807343717031 1 7 (-136994537865101) box35034_11_gram13 box35034_11_gram14
private theorem box35034_11_gram12_checked : box35034_11_gram12.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram12_run box35034_11_gram12_left_eq box35034_11_gram12_right_eq box35034_11_gram13_checked box35034_11_gram14_checked

def box35034_11_gram10 : Tree 11 := .split 9 0xa481a9719740a475a1759174a78154717031 3 7 (20707908932961) box35034_11_gram11 box35034_11_gram12
private theorem box35034_11_gram10_checked : box35034_11_gram10.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram10_run box35034_11_gram10_left_eq box35034_11_gram10_right_eq box35034_11_gram11_checked box35034_11_gram12_checked

private def box35034_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram9_right.bind (run row35034Orientation.signs 5 0x85415341a78154714371))).map Grid.toRows)
private def box35034_11_gram15_run0 : Option (Grid 11) := box35034_11_gram15_run0Rows.map Grid.ofRows
private theorem box35034_11_gram15_run0_eq : (box35034_11_gram9_right.bind (run row35034Orientation.signs 5 0x85415341a78154714371)) = box35034_11_gram15_run0 := by decide +kernel

private theorem box35034_11_gram15_run : box35034_11_gram9_right.bind (run row35034Orientation.signs 5 0x85415341a78154714371) = box35034_11_gram15_run0 :=
  box35034_11_gram15_run0_eq

private def box35034_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram15_run0 0 0 3 7 (20707908932961) false).map Grid.toRows)
private def box35034_11_gram15_left : Option (Grid 11) := box35034_11_gram15_leftRows.map Grid.ofRows
private theorem box35034_11_gram15_left_eq : splitChild? row35034Orientation.signs box35034_11_gram15_run0 0 0 3 7 (20707908932961) false = box35034_11_gram15_left := by decide +kernel

private def box35034_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram15_run0 0 0 3 7 (20707908932961) true).map Grid.toRows)
private def box35034_11_gram15_right : Option (Grid 11) := box35034_11_gram15_rightRows.map Grid.ofRows
private theorem box35034_11_gram15_right_eq : splitChild? row35034Orientation.signs box35034_11_gram15_run0 0 0 3 7 (20707908932961) true = box35034_11_gram15_right := by decide +kernel

private def box35034_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram15_left.bind (run row35034Orientation.signs 8 0x52734031327097408573914343717031))).map Grid.toRows)
private def box35034_11_gram16_run0 : Option (Grid 11) := box35034_11_gram16_run0Rows.map Grid.ofRows
private theorem box35034_11_gram16_run0_eq : (box35034_11_gram15_left.bind (run row35034Orientation.signs 8 0x52734031327097408573914343717031)) = box35034_11_gram16_run0 := by decide +kernel

private theorem box35034_11_gram16_run : box35034_11_gram15_left.bind (run row35034Orientation.signs 8 0x52734031327097408573914343717031) = box35034_11_gram16_run0 :=
  box35034_11_gram16_run0_eq

private def box35034_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram16_run0 0 0 1 7 (-112041907122223) false).map Grid.toRows)
private def box35034_11_gram16_left : Option (Grid 11) := box35034_11_gram16_leftRows.map Grid.ofRows
private theorem box35034_11_gram16_left_eq : splitChild? row35034Orientation.signs box35034_11_gram16_run0 0 0 1 7 (-112041907122223) false = box35034_11_gram16_left := by decide +kernel

private def box35034_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram16_run0 0 0 1 7 (-112041907122223) true).map Grid.toRows)
private def box35034_11_gram16_right : Option (Grid 11) := box35034_11_gram16_rightRows.map Grid.ofRows
private theorem box35034_11_gram16_right_eq : splitChild? row35034Orientation.signs box35034_11_gram16_run0 0 0 1 7 (-112041907122223) true = box35034_11_gram16_right := by decide +kernel

private def box35034_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram16_left.bind (run row35034Orientation.signs 8 0x92a6a29692a5a983a35298409540a296527390739253a9715341504140313270974095409140a785a17590735073a7818571547143717031))).map Grid.toRows)
private def box35034_11_gram17_run0 : Option (Grid 11) := box35034_11_gram17_run0Rows.map Grid.ofRows
private theorem box35034_11_gram17_run0_eq : (box35034_11_gram16_left.bind (run row35034Orientation.signs 8 0x92a6a29692a5a983a35298409540a296527390739253a9715341504140313270974095409140a785a17590735073a7818571547143717031)) = box35034_11_gram17_run0 := by decide +kernel

private def box35034_11_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram17_run0.bind (run row35034Orientation.signs 8 0x92a6a29692a5a983a35298409540a296527390739253a9715341504140313270974095409140a785))).map Grid.toRows)
private def box35034_11_gram17_run8 : Option (Grid 11) := box35034_11_gram17_run8Rows.map Grid.ofRows
private theorem box35034_11_gram17_run8_eq : (box35034_11_gram17_run0.bind (run row35034Orientation.signs 8 0x92a6a29692a5a983a35298409540a296527390739253a9715341504140313270974095409140a785)) = box35034_11_gram17_run8 := by decide +kernel

private def box35034_11_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram17_run8.bind (run row35034Orientation.signs 8 0x92a6a29692a5a983a35298409540a296527390739253a971))).map Grid.toRows)
private def box35034_11_gram17_run16 : Option (Grid 11) := box35034_11_gram17_run16Rows.map Grid.ofRows
private theorem box35034_11_gram17_run16_eq : (box35034_11_gram17_run8.bind (run row35034Orientation.signs 8 0x92a6a29692a5a983a35298409540a296527390739253a971)) = box35034_11_gram17_run16 := by decide +kernel

private def box35034_11_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram17_run16.bind (run row35034Orientation.signs 4 0x92a6a29692a5a983))).map Grid.toRows)
private def box35034_11_gram17_run24 : Option (Grid 11) := box35034_11_gram17_run24Rows.map Grid.ofRows
private theorem box35034_11_gram17_run24_eq : (box35034_11_gram17_run16.bind (run row35034Orientation.signs 4 0x92a6a29692a5a983)) = box35034_11_gram17_run24 := by decide +kernel

private theorem box35034_11_gram17_run : box35034_11_gram16_left.bind (run row35034Orientation.signs 28 0x92a6a29692a5a983a35298409540a296527390739253a9715341504140313270974095409140a785a17590735073a7818571547143717031) = box35034_11_gram17_run24 :=
  run_from_eq row35034Orientation.signs 8 20 0x92a6a29692a5a983a35298409540a296527390739253a9715341504140313270974095409140a785a17590735073a7818571547143717031 box35034_11_gram17_run0_eq (run_from_eq row35034Orientation.signs 8 12 0x92a6a29692a5a983a35298409540a296527390739253a9715341504140313270974095409140a785 box35034_11_gram17_run8_eq (run_from_eq row35034Orientation.signs 8 4 0x92a6a29692a5a983a35298409540a296527390739253a971 box35034_11_gram17_run16_eq (box35034_11_gram17_run24_eq)))

def box35034_11_gram17 : Tree 11 := .close 28 0x92a6a29692a5a983a35298409540a296527390739253a9715341504140313270974095409140a785a17590735073a7818571547143717031
private theorem box35034_11_gram17_checked : box35034_11_gram17.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram17_run (by decide +kernel)

private def box35034_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram16_right.bind (run row35034Orientation.signs 8 0x92a692655273925365a2a95232509540a29652739253a971534150414031327097409540a785a175917350738571547143717031))).map Grid.toRows)
private def box35034_11_gram18_run0 : Option (Grid 11) := box35034_11_gram18_run0Rows.map Grid.ofRows
private theorem box35034_11_gram18_run0_eq : (box35034_11_gram16_right.bind (run row35034Orientation.signs 8 0x92a692655273925365a2a95232509540a29652739253a971534150414031327097409540a785a175917350738571547143717031)) = box35034_11_gram18_run0 := by decide +kernel

private def box35034_11_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram18_run0.bind (run row35034Orientation.signs 8 0x92a692655273925365a2a95232509540a29652739253a971534150414031327097409540))).map Grid.toRows)
private def box35034_11_gram18_run8 : Option (Grid 11) := box35034_11_gram18_run8Rows.map Grid.ofRows
private theorem box35034_11_gram18_run8_eq : (box35034_11_gram18_run0.bind (run row35034Orientation.signs 8 0x92a692655273925365a2a95232509540a29652739253a971534150414031327097409540)) = box35034_11_gram18_run8 := by decide +kernel

private def box35034_11_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram18_run8.bind (run row35034Orientation.signs 8 0x92a692655273925365a2a95232509540a2965273))).map Grid.toRows)
private def box35034_11_gram18_run16 : Option (Grid 11) := box35034_11_gram18_run16Rows.map Grid.ofRows
private theorem box35034_11_gram18_run16_eq : (box35034_11_gram18_run8.bind (run row35034Orientation.signs 8 0x92a692655273925365a2a95232509540a2965273)) = box35034_11_gram18_run16 := by decide +kernel

private def box35034_11_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram18_run16.bind (run row35034Orientation.signs 2 0x92a69265))).map Grid.toRows)
private def box35034_11_gram18_run24 : Option (Grid 11) := box35034_11_gram18_run24Rows.map Grid.ofRows
private theorem box35034_11_gram18_run24_eq : (box35034_11_gram18_run16.bind (run row35034Orientation.signs 2 0x92a69265)) = box35034_11_gram18_run24 := by decide +kernel

private theorem box35034_11_gram18_run : box35034_11_gram16_right.bind (run row35034Orientation.signs 26 0x92a692655273925365a2a95232509540a29652739253a971534150414031327097409540a785a175917350738571547143717031) = box35034_11_gram18_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x92a692655273925365a2a95232509540a29652739253a971534150414031327097409540a785a175917350738571547143717031 box35034_11_gram18_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x92a692655273925365a2a95232509540a29652739253a971534150414031327097409540 box35034_11_gram18_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x92a692655273925365a2a95232509540a2965273 box35034_11_gram18_run16_eq (box35034_11_gram18_run24_eq)))

def box35034_11_gram18 : Tree 11 := .close 26 0x92a692655273925365a2a95232509540a29652739253a971534150414031327097409540a785a175917350738571547143717031
private theorem box35034_11_gram18_checked : box35034_11_gram18.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram18_run (by decide +kernel)

def box35034_11_gram16 : Tree 11 := .split 8 0x52734031327097408573914343717031 1 7 (-112041907122223) box35034_11_gram17 box35034_11_gram18
private theorem box35034_11_gram16_checked : box35034_11_gram16.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram16_run box35034_11_gram16_left_eq box35034_11_gram16_right_eq box35034_11_gram17_checked box35034_11_gram18_checked

private def box35034_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram15_right.bind (run row35034Orientation.signs 8 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6a296a983a352a296a983a352a296a971a17592738273527391735341327098409740a785437595738573817380737031))).map Grid.toRows)
private def box35034_11_gram19_run0 : Option (Grid 11) := box35034_11_gram19_run0Rows.map Grid.ofRows
private theorem box35034_11_gram19_run0_eq : (box35034_11_gram15_right.bind (run row35034Orientation.signs 8 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6a296a983a352a296a983a352a296a971a17592738273527391735341327098409740a785437595738573817380737031)) = box35034_11_gram19_run0 := by decide +kernel

private def box35034_11_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram19_run0.bind (run row35034Orientation.signs 8 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6a296a983a352a296a983a352a296a971a1759273827352739173534132709840))).map Grid.toRows)
private def box35034_11_gram19_run8 : Option (Grid 11) := box35034_11_gram19_run8Rows.map Grid.ofRows
private theorem box35034_11_gram19_run8_eq : (box35034_11_gram19_run0.bind (run row35034Orientation.signs 8 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6a296a983a352a296a983a352a296a971a1759273827352739173534132709840)) = box35034_11_gram19_run8 := by decide +kernel

private def box35034_11_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram19_run8.bind (run row35034Orientation.signs 8 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6a296a983a352a296a983a352a296a971))).map Grid.toRows)
private def box35034_11_gram19_run16 : Option (Grid 11) := box35034_11_gram19_run16Rows.map Grid.ofRows
private theorem box35034_11_gram19_run16_eq : (box35034_11_gram19_run8.bind (run row35034Orientation.signs 8 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6a296a983a352a296a983a352a296a971)) = box35034_11_gram19_run16 := by decide +kernel

private def box35034_11_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram19_run16.bind (run row35034Orientation.signs 8 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6))).map Grid.toRows)
private def box35034_11_gram19_run24 : Option (Grid 11) := box35034_11_gram19_run24Rows.map Grid.ofRows
private theorem box35034_11_gram19_run24_eq : (box35034_11_gram19_run16.bind (run row35034Orientation.signs 8 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6)) = box35034_11_gram19_run24 := by decide +kernel

private def box35034_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram19_run24.bind (run row35034Orientation.signs 6 0x21a8a296925395a2a1529540))).map Grid.toRows)
private def box35034_11_gram19_run32 : Option (Grid 11) := box35034_11_gram19_run32Rows.map Grid.ofRows
private theorem box35034_11_gram19_run32_eq : (box35034_11_gram19_run24.bind (run row35034Orientation.signs 6 0x21a8a296925395a2a1529540)) = box35034_11_gram19_run32 := by decide +kernel

private theorem box35034_11_gram19_run : box35034_11_gram15_right.bind (run row35034Orientation.signs 38 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6a296a983a352a296a983a352a296a971a17592738273527391735341327098409740a785437595738573817380737031) = box35034_11_gram19_run32 :=
  run_from_eq row35034Orientation.signs 8 30 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6a296a983a352a296a983a352a296a971a17592738273527391735341327098409740a785437595738573817380737031 box35034_11_gram19_run0_eq (run_from_eq row35034Orientation.signs 8 22 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6a296a983a352a296a983a352a296a971a1759273827352739173534132709840 box35034_11_gram19_run8_eq (run_from_eq row35034Orientation.signs 8 14 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6a296a983a352a296a983a352a296a971 box35034_11_gram19_run16_eq (run_from_eq row35034Orientation.signs 8 6 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6 box35034_11_gram19_run24_eq (box35034_11_gram19_run32_eq))))

def box35034_11_gram19 : Tree 11 := .close 38 0x21a8a296925395a2a15295402130328792a6a29682a5a983a35292a6a296a983a352a296a983a352a296a971a17592738273527391735341327098409740a785437595738573817380737031
private theorem box35034_11_gram19_checked : box35034_11_gram19.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram19_run (by decide +kernel)

def box35034_11_gram15 : Tree 11 := .split 5 0x85415341a78154714371 3 7 (20707908932961) box35034_11_gram16 box35034_11_gram19
private theorem box35034_11_gram15_checked : box35034_11_gram15.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram15_run box35034_11_gram15_left_eq box35034_11_gram15_right_eq box35034_11_gram16_checked box35034_11_gram19_checked

def box35034_11_gram9 : Tree 11 := .split 1 0x4375 1 7 (-124518222493662) box35034_11_gram10 box35034_11_gram15
private theorem box35034_11_gram9_checked : box35034_11_gram9.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram9_run box35034_11_gram9_left_eq box35034_11_gram9_right_eq box35034_11_gram10_checked box35034_11_gram15_checked

private def box35034_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram8_right.bind (run row35034Orientation.signs 1 0x9573))).map Grid.toRows)
private def box35034_11_gram20_run0 : Option (Grid 11) := box35034_11_gram20_run0Rows.map Grid.ofRows
private theorem box35034_11_gram20_run0_eq : (box35034_11_gram8_right.bind (run row35034Orientation.signs 1 0x9573)) = box35034_11_gram20_run0 := by decide +kernel

private theorem box35034_11_gram20_run : box35034_11_gram8_right.bind (run row35034Orientation.signs 1 0x9573) = box35034_11_gram20_run0 :=
  box35034_11_gram20_run0_eq

private def box35034_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram20_run0 0 0 1 7 (-124518222493662) false).map Grid.toRows)
private def box35034_11_gram20_left : Option (Grid 11) := box35034_11_gram20_leftRows.map Grid.ofRows
private theorem box35034_11_gram20_left_eq : splitChild? row35034Orientation.signs box35034_11_gram20_run0 0 0 1 7 (-124518222493662) false = box35034_11_gram20_left := by decide +kernel

private def box35034_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram20_run0 0 0 1 7 (-124518222493662) true).map Grid.toRows)
private def box35034_11_gram20_right : Option (Grid 11) := box35034_11_gram20_rightRows.map Grid.ofRows
private theorem box35034_11_gram20_right_eq : splitChild? row35034Orientation.signs box35034_11_gram20_run0 0 0 1 7 (-124518222493662) true = box35034_11_gram20_right := by decide +kernel

private def box35034_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram20_left.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210a785a17585739273827353212130321052878573827397408540213032109174917321738073a7815471827132717031))).map Grid.toRows)
private def box35034_11_gram21_run0 : Option (Grid 11) := box35034_11_gram21_run0Rows.map Grid.ofRows
private theorem box35034_11_gram21_run0_eq : (box35034_11_gram20_left.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210a785a17585739273827353212130321052878573827397408540213032109174917321738073a7815471827132717031)) = box35034_11_gram21_run0 := by decide +kernel

private def box35034_11_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram21_run0.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210a785a17585739273827353212130321052878573827397408540213032109174))).map Grid.toRows)
private def box35034_11_gram21_run8 : Option (Grid 11) := box35034_11_gram21_run8Rows.map Grid.ofRows
private theorem box35034_11_gram21_run8_eq : (box35034_11_gram21_run0.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210a785a17585739273827353212130321052878573827397408540213032109174)) = box35034_11_gram21_run8 := by decide +kernel

private def box35034_11_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram21_run8.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210a785a175857392738273532121303210))).map Grid.toRows)
private def box35034_11_gram21_run16 : Option (Grid 11) := box35034_11_gram21_run16Rows.map Grid.ofRows
private theorem box35034_11_gram21_run16_eq : (box35034_11_gram21_run8.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210a785a175857392738273532121303210)) = box35034_11_gram21_run16 := by decide +kernel

private def box35034_11_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram21_run16.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210))).map Grid.toRows)
private def box35034_11_gram21_run24 : Option (Grid 11) := box35034_11_gram21_run24Rows.map Grid.ofRows
private theorem box35034_11_gram21_run24_eq : (box35034_11_gram21_run16.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210)) = box35034_11_gram21_run24 := by decide +kernel

private def box35034_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram21_run24.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210))).map Grid.toRows)
private def box35034_11_gram21_run32 : Option (Grid 11) := box35034_11_gram21_run32Rows.map Grid.ofRows
private theorem box35034_11_gram21_run32_eq : (box35034_11_gram21_run24.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210)) = box35034_11_gram21_run32 := by decide +kernel

private def box35034_11_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram21_run32.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273))).map Grid.toRows)
private def box35034_11_gram21_run40 : Option (Grid 11) := box35034_11_gram21_run40Rows.map Grid.ofRows
private theorem box35034_11_gram21_run40_eq : (box35034_11_gram21_run32.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273)) = box35034_11_gram21_run40 := by decide +kernel

private def box35034_11_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram21_run40.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a921532195402130))).map Grid.toRows)
private def box35034_11_gram21_run48 : Option (Grid 11) := box35034_11_gram21_run48Rows.map Grid.ofRows
private theorem box35034_11_gram21_run48_eq : (box35034_11_gram21_run40.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a921532195402130)) = box35034_11_gram21_run48 := by decide +kernel

private def box35034_11_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram21_run48.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a17585739273))).map Grid.toRows)
private def box35034_11_gram21_run56 : Option (Grid 11) := box35034_11_gram21_run56Rows.map Grid.ofRows
private theorem box35034_11_gram21_run56_eq : (box35034_11_gram21_run48.bind (run row35034Orientation.signs 8 0xa192a962a952a1529132a281213032103297528792a6a296a17585739273)) = box35034_11_gram21_run56 := by decide +kernel

private def box35034_11_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram21_run56.bind (run row35034Orientation.signs 7 0xa192a962a952a1529132a2812130))).map Grid.toRows)
private def box35034_11_gram21_run64 : Option (Grid 11) := box35034_11_gram21_run64Rows.map Grid.ofRows
private theorem box35034_11_gram21_run64_eq : (box35034_11_gram21_run56.bind (run row35034Orientation.signs 7 0xa192a962a952a1529132a2812130)) = box35034_11_gram21_run64 := by decide +kernel

private theorem box35034_11_gram21_run : box35034_11_gram20_left.bind (run row35034Orientation.signs 71 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210a785a17585739273827353212130321052878573827397408540213032109174917321738073a7815471827132717031) = box35034_11_gram21_run64 :=
  run_from_eq row35034Orientation.signs 8 63 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210a785a17585739273827353212130321052878573827397408540213032109174917321738073a7815471827132717031 box35034_11_gram21_run0_eq (run_from_eq row35034Orientation.signs 8 55 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210a785a17585739273827353212130321052878573827397408540213032109174 box35034_11_gram21_run8_eq (run_from_eq row35034Orientation.signs 8 47 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210a785a175857392738273532121303210 box35034_11_gram21_run16_eq (run_from_eq row35034Orientation.signs 8 39 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210 box35034_11_gram21_run24_eq (run_from_eq row35034Orientation.signs 8 31 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210 box35034_11_gram21_run32_eq (run_from_eq row35034Orientation.signs 8 23 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273 box35034_11_gram21_run40_eq (run_from_eq row35034Orientation.signs 8 15 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a921532195402130 box35034_11_gram21_run48_eq (run_from_eq row35034Orientation.signs 8 7 0xa192a962a952a1529132a281213032103297528792a6a296a17585739273 box35034_11_gram21_run56_eq (box35034_11_gram21_run64_eq))))))))

def box35034_11_gram21 : Tree 11 := .close 71 0xa192a962a952a1529132a281213032103297528792a6a296a175857392738273a952a781a281a9215321954021303210528792a6a296a175857392738273a152a7818271a9215321502121303210528792a6a296a152a281a97121303210a785a17585739273827353212130321052878573827397408540213032109174917321738073a7815471827132717031
private theorem box35034_11_gram21_checked : box35034_11_gram21.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram21_run (by decide +kernel)

private def box35034_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram20_right.bind (run row35034Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box35034_11_gram22_run0 : Option (Grid 11) := box35034_11_gram22_run0Rows.map Grid.ofRows
private theorem box35034_11_gram22_run0_eq : (box35034_11_gram20_right.bind (run row35034Orientation.signs 2 0x85415471)) = box35034_11_gram22_run0 := by decide +kernel

private theorem box35034_11_gram22_run : box35034_11_gram20_right.bind (run row35034Orientation.signs 2 0x85415471) = box35034_11_gram22_run0 :=
  box35034_11_gram22_run0_eq

private def box35034_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram22_run0 0 0 3 7 (62613589240345) false).map Grid.toRows)
private def box35034_11_gram22_left : Option (Grid 11) := box35034_11_gram22_leftRows.map Grid.ofRows
private theorem box35034_11_gram22_left_eq : splitChild? row35034Orientation.signs box35034_11_gram22_run0 0 0 3 7 (62613589240345) false = box35034_11_gram22_left := by decide +kernel

private def box35034_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram22_run0 0 0 3 7 (62613589240345) true).map Grid.toRows)
private def box35034_11_gram22_right : Option (Grid 11) := box35034_11_gram22_rightRows.map Grid.ofRows
private theorem box35034_11_gram22_right_eq : splitChild? row35034Orientation.signs box35034_11_gram22_run0 0 0 3 7 (62613589240345) true = box35034_11_gram22_right := by decide +kernel

private def box35034_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram22_left.bind (run row35034Orientation.signs 8 0x40319740a785437585735273534140314371327043757031))).map Grid.toRows)
private def box35034_11_gram23_run0 : Option (Grid 11) := box35034_11_gram23_run0Rows.map Grid.ofRows
private theorem box35034_11_gram23_run0_eq : (box35034_11_gram22_left.bind (run row35034Orientation.signs 8 0x40319740a785437585735273534140314371327043757031)) = box35034_11_gram23_run0 := by decide +kernel

private def box35034_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram23_run0.bind (run row35034Orientation.signs 4 0x40319740a7854375))).map Grid.toRows)
private def box35034_11_gram23_run8 : Option (Grid 11) := box35034_11_gram23_run8Rows.map Grid.ofRows
private theorem box35034_11_gram23_run8_eq : (box35034_11_gram23_run0.bind (run row35034Orientation.signs 4 0x40319740a7854375)) = box35034_11_gram23_run8 := by decide +kernel

private theorem box35034_11_gram23_run : box35034_11_gram22_left.bind (run row35034Orientation.signs 12 0x40319740a785437585735273534140314371327043757031) = box35034_11_gram23_run8 :=
  run_from_eq row35034Orientation.signs 8 4 0x40319740a785437585735273534140314371327043757031 box35034_11_gram23_run0_eq (box35034_11_gram23_run8_eq)

private def box35034_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram23_run8 0 0 1 7 (-112041907122223) false).map Grid.toRows)
private def box35034_11_gram23_left : Option (Grid 11) := box35034_11_gram23_leftRows.map Grid.ofRows
private theorem box35034_11_gram23_left_eq : splitChild? row35034Orientation.signs box35034_11_gram23_run8 0 0 1 7 (-112041907122223) false = box35034_11_gram23_left := by decide +kernel

private def box35034_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram23_run8 0 0 1 7 (-112041907122223) true).map Grid.toRows)
private def box35034_11_gram23_right : Option (Grid 11) := box35034_11_gram23_rightRows.map Grid.ofRows
private theorem box35034_11_gram23_right_eq : splitChild? row35034Orientation.signs box35034_11_gram23_run8 0 0 1 7 (-112041907122223) true = box35034_11_gram23_right := by decide +kernel

private def box35034_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram23_left.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a6a296a175927382735273217390739253a781a281a9715341504140312180327097409540a175827391738173907380739143a78154714371827132717031))).map Grid.toRows)
private def box35034_11_gram24_run0 : Option (Grid 11) := box35034_11_gram24_run0Rows.map Grid.ofRows
private theorem box35034_11_gram24_run0_eq : (box35034_11_gram23_left.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a6a296a175927382735273217390739253a781a281a9715341504140312180327097409540a175827391738173907380739143a78154714371827132717031)) = box35034_11_gram24_run0 := by decide +kernel

private def box35034_11_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram24_run0.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a6a296a175927382735273217390739253a781a281a9715341504140312180327097409540a1758273917381739073))).map Grid.toRows)
private def box35034_11_gram24_run8 : Option (Grid 11) := box35034_11_gram24_run8Rows.map Grid.ofRows
private theorem box35034_11_gram24_run8_eq : (box35034_11_gram24_run0.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a6a296a175927382735273217390739253a781a281a9715341504140312180327097409540a1758273917381739073)) = box35034_11_gram24_run8 := by decide +kernel

private def box35034_11_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram24_run8.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a6a296a175927382735273217390739253a781a281a9715341504140312180))).map Grid.toRows)
private def box35034_11_gram24_run16 : Option (Grid 11) := box35034_11_gram24_run16Rows.map Grid.ofRows
private theorem box35034_11_gram24_run16_eq : (box35034_11_gram24_run8.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a6a296a175927382735273217390739253a781a281a9715341504140312180)) = box35034_11_gram24_run16 := by decide +kernel

private def box35034_11_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram24_run16.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a6a296a17592738273527321739073))).map Grid.toRows)
private def box35034_11_gram24_run24 : Option (Grid 11) := box35034_11_gram24_run24Rows.map Grid.ofRows
private theorem box35034_11_gram24_run24_eq : (box35034_11_gram24_run16.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a6a296a17592738273527321739073)) = box35034_11_gram24_run24 := by decide +kernel

private def box35034_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram24_run24.bind (run row35034Orientation.signs 5 0x95a2a962a952a2819540))).map Grid.toRows)
private def box35034_11_gram24_run32 : Option (Grid 11) := box35034_11_gram24_run32Rows.map Grid.ofRows
private theorem box35034_11_gram24_run32_eq : (box35034_11_gram24_run24.bind (run row35034Orientation.signs 5 0x95a2a962a952a2819540)) = box35034_11_gram24_run32 := by decide +kernel

private theorem box35034_11_gram24_run : box35034_11_gram23_left.bind (run row35034Orientation.signs 37 0x95a2a962a952a281954092a6a296a175927382735273217390739253a781a281a9715341504140312180327097409540a175827391738173907380739143a78154714371827132717031) = box35034_11_gram24_run32 :=
  run_from_eq row35034Orientation.signs 8 29 0x95a2a962a952a281954092a6a296a175927382735273217390739253a781a281a9715341504140312180327097409540a175827391738173907380739143a78154714371827132717031 box35034_11_gram24_run0_eq (run_from_eq row35034Orientation.signs 8 21 0x95a2a962a952a281954092a6a296a175927382735273217390739253a781a281a9715341504140312180327097409540a1758273917381739073 box35034_11_gram24_run8_eq (run_from_eq row35034Orientation.signs 8 13 0x95a2a962a952a281954092a6a296a175927382735273217390739253a781a281a9715341504140312180 box35034_11_gram24_run16_eq (run_from_eq row35034Orientation.signs 8 5 0x95a2a962a952a281954092a6a296a17592738273527321739073 box35034_11_gram24_run24_eq (box35034_11_gram24_run32_eq))))

def box35034_11_gram24 : Tree 11 := .close 37 0x95a2a962a952a281954092a6a296a175927382735273217390739253a781a281a9715341504140312180327097409540a175827391738173907380739143a78154714371827132717031
private theorem box35034_11_gram24_checked : box35034_11_gram24.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram24_run (by decide +kernel)

private def box35034_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram23_right.bind (run row35034Orientation.signs 8 0x52a8a2968573827352739253a971827153413270974095409140a1759143a781547143717031))).map Grid.toRows)
private def box35034_11_gram25_run0 : Option (Grid 11) := box35034_11_gram25_run0Rows.map Grid.ofRows
private theorem box35034_11_gram25_run0_eq : (box35034_11_gram23_right.bind (run row35034Orientation.signs 8 0x52a8a2968573827352739253a971827153413270974095409140a1759143a781547143717031)) = box35034_11_gram25_run0 := by decide +kernel

private def box35034_11_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram25_run0.bind (run row35034Orientation.signs 8 0x52a8a2968573827352739253a9718271534132709740))).map Grid.toRows)
private def box35034_11_gram25_run8 : Option (Grid 11) := box35034_11_gram25_run8Rows.map Grid.ofRows
private theorem box35034_11_gram25_run8_eq : (box35034_11_gram25_run0.bind (run row35034Orientation.signs 8 0x52a8a2968573827352739253a9718271534132709740)) = box35034_11_gram25_run8 := by decide +kernel

private def box35034_11_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram25_run8.bind (run row35034Orientation.signs 3 0x52a8a2968573))).map Grid.toRows)
private def box35034_11_gram25_run16 : Option (Grid 11) := box35034_11_gram25_run16Rows.map Grid.ofRows
private theorem box35034_11_gram25_run16_eq : (box35034_11_gram25_run8.bind (run row35034Orientation.signs 3 0x52a8a2968573)) = box35034_11_gram25_run16 := by decide +kernel

private theorem box35034_11_gram25_run : box35034_11_gram23_right.bind (run row35034Orientation.signs 19 0x52a8a2968573827352739253a971827153413270974095409140a1759143a781547143717031) = box35034_11_gram25_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0x52a8a2968573827352739253a971827153413270974095409140a1759143a781547143717031 box35034_11_gram25_run0_eq (run_from_eq row35034Orientation.signs 8 3 0x52a8a2968573827352739253a9718271534132709740 box35034_11_gram25_run8_eq (box35034_11_gram25_run16_eq))

def box35034_11_gram25 : Tree 11 := .close 19 0x52a8a2968573827352739253a971827153413270974095409140a1759143a781547143717031
private theorem box35034_11_gram25_checked : box35034_11_gram25.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram25_run (by decide +kernel)

def box35034_11_gram23 : Tree 11 := .split 12 0x40319740a785437585735273534140314371327043757031 1 7 (-112041907122223) box35034_11_gram24 box35034_11_gram25
private theorem box35034_11_gram23_checked : box35034_11_gram23.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram23_run box35034_11_gram23_left_eq box35034_11_gram23_right_eq box35034_11_gram24_checked box35034_11_gram25_checked

private def box35034_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram22_right.bind (run row35034Orientation.signs 8 0x32108073213032104350213095739173817332717031))).map Grid.toRows)
private def box35034_11_gram26_run0 : Option (Grid 11) := box35034_11_gram26_run0Rows.map Grid.ofRows
private theorem box35034_11_gram26_run0_eq : (box35034_11_gram22_right.bind (run row35034Orientation.signs 8 0x32108073213032104350213095739173817332717031)) = box35034_11_gram26_run0 := by decide +kernel

private def box35034_11_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram26_run0.bind (run row35034Orientation.signs 3 0x321080732130))).map Grid.toRows)
private def box35034_11_gram26_run8 : Option (Grid 11) := box35034_11_gram26_run8Rows.map Grid.ofRows
private theorem box35034_11_gram26_run8_eq : (box35034_11_gram26_run0.bind (run row35034Orientation.signs 3 0x321080732130)) = box35034_11_gram26_run8 := by decide +kernel

private theorem box35034_11_gram26_run : box35034_11_gram22_right.bind (run row35034Orientation.signs 11 0x32108073213032104350213095739173817332717031) = box35034_11_gram26_run8 :=
  run_from_eq row35034Orientation.signs 8 3 0x32108073213032104350213095739173817332717031 box35034_11_gram26_run0_eq (box35034_11_gram26_run8_eq)

private def box35034_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram26_run8 0 0 1 7 (-112041907122223) false).map Grid.toRows)
private def box35034_11_gram26_left : Option (Grid 11) := box35034_11_gram26_leftRows.map Grid.ofRows
private theorem box35034_11_gram26_left_eq : splitChild? row35034Orientation.signs box35034_11_gram26_run8 0 0 1 7 (-112041907122223) false = box35034_11_gram26_left := by decide +kernel

private def box35034_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram26_run8 0 0 1 7 (-112041907122223) true).map Grid.toRows)
private def box35034_11_gram26_right : Option (Grid 11) := box35034_11_gram26_rightRows.map Grid.ofRows
private theorem box35034_11_gram26_right_eq : splitChild? row35034Orientation.signs box35034_11_gram26_run8 0 0 1 7 (-112041907122223) true = box35034_11_gram26_right := by decide +kernel

private def box35034_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram26_left.bind (run row35034Orientation.signs 8 0xa962a95295325271954021303210329792a6a2969273a281a971974021303210a785a175917485738273917381732173a78132717031))).map Grid.toRows)
private def box35034_11_gram27_run0 : Option (Grid 11) := box35034_11_gram27_run0Rows.map Grid.ofRows
private theorem box35034_11_gram27_run0_eq : (box35034_11_gram26_left.bind (run row35034Orientation.signs 8 0xa962a95295325271954021303210329792a6a2969273a281a971974021303210a785a175917485738273917381732173a78132717031)) = box35034_11_gram27_run0 := by decide +kernel

private def box35034_11_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram27_run0.bind (run row35034Orientation.signs 8 0xa962a95295325271954021303210329792a6a2969273a281a971974021303210a785a1759174))).map Grid.toRows)
private def box35034_11_gram27_run8 : Option (Grid 11) := box35034_11_gram27_run8Rows.map Grid.ofRows
private theorem box35034_11_gram27_run8_eq : (box35034_11_gram27_run0.bind (run row35034Orientation.signs 8 0xa962a95295325271954021303210329792a6a2969273a281a971974021303210a785a1759174)) = box35034_11_gram27_run8 := by decide +kernel

private def box35034_11_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram27_run8.bind (run row35034Orientation.signs 8 0xa962a95295325271954021303210329792a6a2969273))).map Grid.toRows)
private def box35034_11_gram27_run16 : Option (Grid 11) := box35034_11_gram27_run16Rows.map Grid.ofRows
private theorem box35034_11_gram27_run16_eq : (box35034_11_gram27_run8.bind (run row35034Orientation.signs 8 0xa962a95295325271954021303210329792a6a2969273)) = box35034_11_gram27_run16 := by decide +kernel

private def box35034_11_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram27_run16.bind (run row35034Orientation.signs 3 0xa962a9529532))).map Grid.toRows)
private def box35034_11_gram27_run24 : Option (Grid 11) := box35034_11_gram27_run24Rows.map Grid.ofRows
private theorem box35034_11_gram27_run24_eq : (box35034_11_gram27_run16.bind (run row35034Orientation.signs 3 0xa962a9529532)) = box35034_11_gram27_run24 := by decide +kernel

private theorem box35034_11_gram27_run : box35034_11_gram26_left.bind (run row35034Orientation.signs 27 0xa962a95295325271954021303210329792a6a2969273a281a971974021303210a785a175917485738273917381732173a78132717031) = box35034_11_gram27_run24 :=
  run_from_eq row35034Orientation.signs 8 19 0xa962a95295325271954021303210329792a6a2969273a281a971974021303210a785a175917485738273917381732173a78132717031 box35034_11_gram27_run0_eq (run_from_eq row35034Orientation.signs 8 11 0xa962a95295325271954021303210329792a6a2969273a281a971974021303210a785a1759174 box35034_11_gram27_run8_eq (run_from_eq row35034Orientation.signs 8 3 0xa962a95295325271954021303210329792a6a2969273 box35034_11_gram27_run16_eq (box35034_11_gram27_run24_eq)))

def box35034_11_gram27 : Tree 11 := .close 27 0xa962a95295325271954021303210329792a6a2969273a281a971974021303210a785a175917485738273917381732173a78132717031
private theorem box35034_11_gram27_checked : box35034_11_gram27.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram27_run (by decide +kernel)

private def box35034_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram26_right.bind (run row35034Orientation.signs 8 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253a281a971534140312180984097409540a785a175857382735273817380739143a7814081847154715371437182717031))).map Grid.toRows)
private def box35034_11_gram28_run0 : Option (Grid 11) := box35034_11_gram28_run0Rows.map Grid.ofRows
private theorem box35034_11_gram28_run0_eq : (box35034_11_gram26_right.bind (run row35034Orientation.signs 8 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253a281a971534140312180984097409540a785a175857382735273817380739143a7814081847154715371437182717031)) = box35034_11_gram28_run0 := by decide +kernel

private def box35034_11_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram28_run0.bind (run row35034Orientation.signs 8 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253a281a971534140312180984097409540a785a175857382735273817380739143))).map Grid.toRows)
private def box35034_11_gram28_run8 : Option (Grid 11) := box35034_11_gram28_run8Rows.map Grid.ofRows
private theorem box35034_11_gram28_run8_eq : (box35034_11_gram28_run0.bind (run row35034Orientation.signs 8 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253a281a971534140312180984097409540a785a175857382735273817380739143)) = box35034_11_gram28_run8 := by decide +kernel

private def box35034_11_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram28_run8.bind (run row35034Orientation.signs 8 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253a281a971534140312180984097409540))).map Grid.toRows)
private def box35034_11_gram28_run16 : Option (Grid 11) := box35034_11_gram28_run16Rows.map Grid.ofRows
private theorem box35034_11_gram28_run16_eq : (box35034_11_gram28_run8.bind (run row35034Orientation.signs 8 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253a281a971534140312180984097409540)) = box35034_11_gram28_run16 := by decide +kernel

private def box35034_11_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram28_run16.bind (run row35034Orientation.signs 8 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253))).map Grid.toRows)
private def box35034_11_gram28_run24 : Option (Grid 11) := box35034_11_gram28_run24Rows.map Grid.ofRows
private theorem box35034_11_gram28_run24_eq : (box35034_11_gram28_run16.bind (run row35034Orientation.signs 8 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253)) = box35034_11_gram28_run24 := by decide +kernel

private def box35034_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram28_run24.bind (run row35034Orientation.signs 8 0x71525271213052a8329792a6a296a98398739273))).map Grid.toRows)
private def box35034_11_gram28_run32 : Option (Grid 11) := box35034_11_gram28_run32Rows.map Grid.ofRows
private theorem box35034_11_gram28_run32_eq : (box35034_11_gram28_run24.bind (run row35034Orientation.signs 8 0x71525271213052a8329792a6a296a98398739273)) = box35034_11_gram28_run32 := by decide +kernel

private def box35034_11_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram28_run32.bind (run row35034Orientation.signs 2 0x71525271))).map Grid.toRows)
private def box35034_11_gram28_run40 : Option (Grid 11) := box35034_11_gram28_run40Rows.map Grid.ofRows
private theorem box35034_11_gram28_run40_eq : (box35034_11_gram28_run32.bind (run row35034Orientation.signs 2 0x71525271)) = box35034_11_gram28_run40 := by decide +kernel

private theorem box35034_11_gram28_run : box35034_11_gram26_right.bind (run row35034Orientation.signs 42 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253a281a971534140312180984097409540a785a175857382735273817380739143a7814081847154715371437182717031) = box35034_11_gram28_run40 :=
  run_from_eq row35034Orientation.signs 8 34 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253a281a971534140312180984097409540a785a175857382735273817380739143a7814081847154715371437182717031 box35034_11_gram28_run0_eq (run_from_eq row35034Orientation.signs 8 26 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253a281a971534140312180984097409540a785a175857382735273817380739143 box35034_11_gram28_run8_eq (run_from_eq row35034Orientation.signs 8 18 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253a281a971534140312180984097409540 box35034_11_gram28_run16_eq (run_from_eq row35034Orientation.signs 8 10 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253 box35034_11_gram28_run24_eq (run_from_eq row35034Orientation.signs 8 2 0x71525271213052a8329792a6a296a98398739273 box35034_11_gram28_run32_eq (box35034_11_gram28_run40_eq)))))

def box35034_11_gram28 : Tree 11 := .close 42 0x71525271213052a8329792a6a296a983987392738273a35297403210a296857352739253a281a971534140312180984097409540a785a175857382735273817380739143a7814081847154715371437182717031
private theorem box35034_11_gram28_checked : box35034_11_gram28.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram28_run (by decide +kernel)

def box35034_11_gram26 : Tree 11 := .split 11 0x32108073213032104350213095739173817332717031 1 7 (-112041907122223) box35034_11_gram27 box35034_11_gram28
private theorem box35034_11_gram26_checked : box35034_11_gram26.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram26_run box35034_11_gram26_left_eq box35034_11_gram26_right_eq box35034_11_gram27_checked box35034_11_gram28_checked

def box35034_11_gram22 : Tree 11 := .split 2 0x85415471 3 7 (62613589240345) box35034_11_gram23 box35034_11_gram26
private theorem box35034_11_gram22_checked : box35034_11_gram22.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram22_run box35034_11_gram22_left_eq box35034_11_gram22_right_eq box35034_11_gram23_checked box35034_11_gram26_checked

def box35034_11_gram20 : Tree 11 := .split 1 0x9573 1 7 (-124518222493662) box35034_11_gram21 box35034_11_gram22
private theorem box35034_11_gram20_checked : box35034_11_gram20.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram20_run box35034_11_gram20_left_eq box35034_11_gram20_right_eq box35034_11_gram21_checked box35034_11_gram22_checked

def box35034_11_gram8 : Tree 11 := .split 3 0x957454719741 3 7 (41660749086653) box35034_11_gram9 box35034_11_gram20
private theorem box35034_11_gram8_checked : box35034_11_gram8.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram8_run box35034_11_gram8_left_eq box35034_11_gram8_right_eq box35034_11_gram9_checked box35034_11_gram20_checked

def box35034_11_gram2 : Tree 11 := .split 0 0x0 1 7 (-149470853236540) box35034_11_gram3 box35034_11_gram8
private theorem box35034_11_gram2_checked : box35034_11_gram2.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram2_run box35034_11_gram2_left_eq box35034_11_gram2_right_eq box35034_11_gram3_checked box35034_11_gram8_checked

private def box35034_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram1_right.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a175819382739173807371327032a7813271703173215021984021303210807371539541703173215321213032105473217371533271))).map Grid.toRows)
private def box35034_11_gram29_run0 : Option (Grid 11) := box35034_11_gram29_run0Rows.map Grid.ofRows
private theorem box35034_11_gram29_run0_eq : (box35034_11_gram1_right.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a175819382739173807371327032a7813271703173215021984021303210807371539541703173215321213032105473217371533271)) = box35034_11_gram29_run0 := by decide +kernel

private def box35034_11_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram29_run0.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a175819382739173807371327032a78132717031732150219840213032108073715395417031))).map Grid.toRows)
private def box35034_11_gram29_run8 : Option (Grid 11) := box35034_11_gram29_run8Rows.map Grid.ofRows
private theorem box35034_11_gram29_run8_eq : (box35034_11_gram29_run0.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a175819382739173807371327032a78132717031732150219840213032108073715395417031)) = box35034_11_gram29_run8 := by decide +kernel

private def box35034_11_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram29_run8.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a175819382739173807371327032a781327170317321))).map Grid.toRows)
private def box35034_11_gram29_run16 : Option (Grid 11) := box35034_11_gram29_run16Rows.map Grid.ofRows
private theorem box35034_11_gram29_run16_eq : (box35034_11_gram29_run8.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a175819382739173807371327032a781327170317321)) = box35034_11_gram29_run16 := by decide +kernel

private def box35034_11_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram29_run16.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a17581938273))).map Grid.toRows)
private def box35034_11_gram29_run24 : Option (Grid 11) := box35034_11_gram29_run24Rows.map Grid.ofRows
private theorem box35034_11_gram29_run24_eq : (box35034_11_gram29_run16.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a17581938273)) = box35034_11_gram29_run24 := by decide +kernel

private def box35034_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram29_run24.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a28140819741))).map Grid.toRows)
private def box35034_11_gram29_run32 : Option (Grid 11) := box35034_11_gram29_run32Rows.map Grid.ofRows
private theorem box35034_11_gram29_run32_eq : (box35034_11_gram29_run24.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a28140819741)) = box35034_11_gram29_run32 := by decide +kernel

private def box35034_11_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram29_run32.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a1758193))).map Grid.toRows)
private def box35034_11_gram29_run40 : Option (Grid 11) := box35034_11_gram29_run40Rows.map Grid.ofRows
private theorem box35034_11_gram29_run40_eq : (box35034_11_gram29_run32.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a1758193)) = box35034_11_gram29_run40 := by decide +kernel

private def box35034_11_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram29_run40.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a97182713271))).map Grid.toRows)
private def box35034_11_gram29_run48 : Option (Grid 11) := box35034_11_gram29_run48Rows.map Grid.ofRows
private theorem box35034_11_gram29_run48_eq : (box35034_11_gram29_run40.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a97182713271)) = box35034_11_gram29_run48 := by decide +kernel

private def box35034_11_gram29_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram29_run48.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073))).map Grid.toRows)
private def box35034_11_gram29_run56 : Option (Grid 11) := box35034_11_gram29_run56Rows.map Grid.ofRows
private theorem box35034_11_gram29_run56_eq : (box35034_11_gram29_run48.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073)) = box35034_11_gram29_run56 := by decide +kernel

private def box35034_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram29_run56.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a9217321))).map Grid.toRows)
private def box35034_11_gram29_run64 : Option (Grid 11) := box35034_11_gram29_run64Rows.map Grid.ofRows
private theorem box35034_11_gram29_run64_eq : (box35034_11_gram29_run56.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a9217321)) = box35034_11_gram29_run64 := by decide +kernel

private def box35034_11_gram29_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram29_run64.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a17592839573))).map Grid.toRows)
private def box35034_11_gram29_run72 : Option (Grid 11) := box35034_11_gram29_run72Rows.map Grid.ofRows
private theorem box35034_11_gram29_run72_eq : (box35034_11_gram29_run64.bind (run row35034Orientation.signs 8 0x95a2a962a952a281a921954092a6a296a17592839573)) = box35034_11_gram29_run72 := by decide +kernel

private def box35034_11_gram29_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram29_run72.bind (run row35034Orientation.signs 3 0x95a2a962a952))).map Grid.toRows)
private def box35034_11_gram29_run80 : Option (Grid 11) := box35034_11_gram29_run80Rows.map Grid.ofRows
private theorem box35034_11_gram29_run80_eq : (box35034_11_gram29_run72.bind (run row35034Orientation.signs 3 0x95a2a962a952)) = box35034_11_gram29_run80 := by decide +kernel

private theorem box35034_11_gram29_run : box35034_11_gram1_right.bind (run row35034Orientation.signs 83 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a175819382739173807371327032a7813271703173215021984021303210807371539541703173215321213032105473217371533271) = box35034_11_gram29_run80 :=
  run_from_eq row35034Orientation.signs 8 75 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a175819382739173807371327032a7813271703173215021984021303210807371539541703173215321213032105473217371533271 box35034_11_gram29_run0_eq (run_from_eq row35034Orientation.signs 8 67 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a175819382739173807371327032a78132717031732150219840213032108073715395417031 box35034_11_gram29_run8_eq (run_from_eq row35034Orientation.signs 8 59 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a175819382739173807371327032a781327170317321 box35034_11_gram29_run16_eq (run_from_eq row35034Orientation.signs 8 51 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a17581938273 box35034_11_gram29_run24_eq (run_from_eq row35034Orientation.signs 8 43 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a28140819741 box35034_11_gram29_run32_eq (run_from_eq row35034Orientation.signs 8 35 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a1758193 box35034_11_gram29_run40_eq (run_from_eq row35034Orientation.signs 8 27 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a97182713271 box35034_11_gram29_run48_eq (run_from_eq row35034Orientation.signs 8 19 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073 box35034_11_gram29_run56_eq (run_from_eq row35034Orientation.signs 8 11 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a9217321 box35034_11_gram29_run64_eq (run_from_eq row35034Orientation.signs 8 3 0x95a2a962a952a281a921954092a6a296a17592839573 box35034_11_gram29_run72_eq (box35034_11_gram29_run80_eq))))))))))

def box35034_11_gram29 : Tree 11 := .close 83 0x95a2a962a952a281a921954092a6a296a1759283957382738132a781a28140815471a92173212130321092a6a296a175928382738073a15281327132a781a281a9718271327170317321974021303210a785a175819382739173a1527132a781a2814081974170318521732121303210a175819382739173807371327032a7813271703173215021984021303210807371539541703173215321213032105473217371533271
private theorem box35034_11_gram29_checked : box35034_11_gram29.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram29_run (by decide +kernel)

def box35034_11_gram1 : Tree 11 := .split 2 0x91747351 3 7 (83566429394037) box35034_11_gram2 box35034_11_gram29
private theorem box35034_11_gram1_checked : box35034_11_gram1.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram1_run box35034_11_gram1_left_eq box35034_11_gram1_right_eq box35034_11_gram2_checked box35034_11_gram29_checked

private def box35034_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram0_right.bind (run row35034Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box35034_11_gram30_run0 : Option (Grid 11) := box35034_11_gram30_run0Rows.map Grid.ofRows
private theorem box35034_11_gram30_run0_eq : (box35034_11_gram0_right.bind (run row35034Orientation.signs 2 0x95415471)) = box35034_11_gram30_run0 := by decide +kernel

private theorem box35034_11_gram30_run : box35034_11_gram0_right.bind (run row35034Orientation.signs 2 0x95415471) = box35034_11_gram30_run0 :=
  box35034_11_gram30_run0_eq

private def box35034_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram30_run0 0 0 3 7 (99565591750783) false).map Grid.toRows)
private def box35034_11_gram30_left : Option (Grid 11) := box35034_11_gram30_leftRows.map Grid.ofRows
private theorem box35034_11_gram30_left_eq : splitChild? row35034Orientation.signs box35034_11_gram30_run0 0 0 3 7 (99565591750783) false = box35034_11_gram30_left := by decide +kernel

private def box35034_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram30_run0 0 0 3 7 (99565591750783) true).map Grid.toRows)
private def box35034_11_gram30_right : Option (Grid 11) := box35034_11_gram30_rightRows.map Grid.ofRows
private theorem box35034_11_gram30_right_eq : splitChild? row35034Orientation.signs box35034_11_gram30_run0 0 0 3 7 (99565591750783) true = box35034_11_gram30_right := by decide +kernel

private theorem box35034_11_gram31_run : box35034_11_gram30_left.bind (run row35034Orientation.signs 0 0x0) = box35034_11_gram30_left :=
  run_from_zero row35034Orientation.signs 0 box35034_11_gram30_left

private def box35034_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram30_left 0 0 1 7 (-49660330265027) false).map Grid.toRows)
private def box35034_11_gram31_left : Option (Grid 11) := box35034_11_gram31_leftRows.map Grid.ofRows
private theorem box35034_11_gram31_left_eq : splitChild? row35034Orientation.signs box35034_11_gram30_left 0 0 1 7 (-49660330265027) false = box35034_11_gram31_left := by decide +kernel

private def box35034_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram30_left 0 0 1 7 (-49660330265027) true).map Grid.toRows)
private def box35034_11_gram31_right : Option (Grid 11) := box35034_11_gram31_rightRows.map Grid.ofRows
private theorem box35034_11_gram31_right_eq : splitChild? row35034Orientation.signs box35034_11_gram30_left 0 0 1 7 (-49660330265027) true = box35034_11_gram31_right := by decide +kernel

private def box35034_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram31_left.bind (run row35034Orientation.signs 1 0x8541))).map Grid.toRows)
private def box35034_11_gram32_run0 : Option (Grid 11) := box35034_11_gram32_run0Rows.map Grid.ofRows
private theorem box35034_11_gram32_run0_eq : (box35034_11_gram31_left.bind (run row35034Orientation.signs 1 0x8541)) = box35034_11_gram32_run0 := by decide +kernel

private theorem box35034_11_gram32_run : box35034_11_gram31_left.bind (run row35034Orientation.signs 1 0x8541) = box35034_11_gram32_run0 :=
  box35034_11_gram32_run0_eq

private def box35034_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram32_run0 0 0 3 7 (49660330265026) false).map Grid.toRows)
private def box35034_11_gram32_left : Option (Grid 11) := box35034_11_gram32_leftRows.map Grid.ofRows
private theorem box35034_11_gram32_left_eq : splitChild? row35034Orientation.signs box35034_11_gram32_run0 0 0 3 7 (49660330265026) false = box35034_11_gram32_left := by decide +kernel

private def box35034_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram32_run0 0 0 3 7 (49660330265026) true).map Grid.toRows)
private def box35034_11_gram32_right : Option (Grid 11) := box35034_11_gram32_rightRows.map Grid.ofRows
private theorem box35034_11_gram32_right_eq : splitChild? row35034Orientation.signs box35034_11_gram32_run0 0 0 3 7 (49660330265026) true = box35034_11_gram32_right := by decide +kernel

private def box35034_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram32_left.bind (run row35034Orientation.signs 1 0x4375))).map Grid.toRows)
private def box35034_11_gram33_run0 : Option (Grid 11) := box35034_11_gram33_run0Rows.map Grid.ofRows
private theorem box35034_11_gram33_run0_eq : (box35034_11_gram32_left.bind (run row35034Orientation.signs 1 0x4375)) = box35034_11_gram33_run0 := by decide +kernel

private theorem box35034_11_gram33_run : box35034_11_gram32_left.bind (run row35034Orientation.signs 1 0x4375) = box35034_11_gram33_run0 :=
  box35034_11_gram33_run0_eq

private def box35034_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram33_run0 0 0 1 7 (-74612961007905) false).map Grid.toRows)
private def box35034_11_gram33_left : Option (Grid 11) := box35034_11_gram33_leftRows.map Grid.ofRows
private theorem box35034_11_gram33_left_eq : splitChild? row35034Orientation.signs box35034_11_gram33_run0 0 0 1 7 (-74612961007905) false = box35034_11_gram33_left := by decide +kernel

private def box35034_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram33_run0 0 0 1 7 (-74612961007905) true).map Grid.toRows)
private def box35034_11_gram33_right : Option (Grid 11) := box35034_11_gram33_rightRows.map Grid.ofRows
private theorem box35034_11_gram33_right_eq : splitChild? row35034Orientation.signs box35034_11_gram33_run0 0 0 1 7 (-74612961007905) true = box35034_11_gram33_right := by decide +kernel

private def box35034_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram33_left.bind (run row35034Orientation.signs 3 0x534195405471))).map Grid.toRows)
private def box35034_11_gram34_run0 : Option (Grid 11) := box35034_11_gram34_run0Rows.map Grid.ofRows
private theorem box35034_11_gram34_run0_eq : (box35034_11_gram33_left.bind (run row35034Orientation.signs 3 0x534195405471)) = box35034_11_gram34_run0 := by decide +kernel

private theorem box35034_11_gram34_run : box35034_11_gram33_left.bind (run row35034Orientation.signs 3 0x534195405471) = box35034_11_gram34_run0 :=
  box35034_11_gram34_run0_eq

private def box35034_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram34_run0 0 0 3 7 (24707699522148) false).map Grid.toRows)
private def box35034_11_gram34_left : Option (Grid 11) := box35034_11_gram34_leftRows.map Grid.ofRows
private theorem box35034_11_gram34_left_eq : splitChild? row35034Orientation.signs box35034_11_gram34_run0 0 0 3 7 (24707699522148) false = box35034_11_gram34_left := by decide +kernel

private def box35034_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram34_run0 0 0 3 7 (24707699522148) true).map Grid.toRows)
private def box35034_11_gram34_right : Option (Grid 11) := box35034_11_gram34_rightRows.map Grid.ofRows
private theorem box35034_11_gram34_right_eq : splitChild? row35034Orientation.signs box35034_11_gram34_run0 0 0 3 7 (24707699522148) true = box35034_11_gram34_right := by decide +kernel

private def box35034_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram34_left.bind (run row35034Orientation.signs 8 0xa0523250a4755273a78140313250507343717031))).map Grid.toRows)
private def box35034_11_gram35_run0 : Option (Grid 11) := box35034_11_gram35_run0Rows.map Grid.ofRows
private theorem box35034_11_gram35_run0_eq : (box35034_11_gram34_left.bind (run row35034Orientation.signs 8 0xa0523250a4755273a78140313250507343717031)) = box35034_11_gram35_run0 := by decide +kernel

private def box35034_11_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram35_run0.bind (run row35034Orientation.signs 2 0xa0523250))).map Grid.toRows)
private def box35034_11_gram35_run8 : Option (Grid 11) := box35034_11_gram35_run8Rows.map Grid.ofRows
private theorem box35034_11_gram35_run8_eq : (box35034_11_gram35_run0.bind (run row35034Orientation.signs 2 0xa0523250)) = box35034_11_gram35_run8 := by decide +kernel

private theorem box35034_11_gram35_run : box35034_11_gram34_left.bind (run row35034Orientation.signs 10 0xa0523250a4755273a78140313250507343717031) = box35034_11_gram35_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0xa0523250a4755273a78140313250507343717031 box35034_11_gram35_run0_eq (box35034_11_gram35_run8_eq)

private def box35034_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram35_run8 0 0 1 7 (-87089276379344) false).map Grid.toRows)
private def box35034_11_gram35_left : Option (Grid 11) := box35034_11_gram35_leftRows.map Grid.ofRows
private theorem box35034_11_gram35_left_eq : splitChild? row35034Orientation.signs box35034_11_gram35_run8 0 0 1 7 (-87089276379344) false = box35034_11_gram35_left := by decide +kernel

private def box35034_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram35_run8 0 0 1 7 (-87089276379344) true).map Grid.toRows)
private def box35034_11_gram35_right : Option (Grid 11) := box35034_11_gram35_rightRows.map Grid.ofRows
private theorem box35034_11_gram35_right_eq : splitChild? row35034Orientation.signs box35034_11_gram35_run8 0 0 1 7 (-87089276379344) true = box35034_11_gram35_right := by decide +kernel

private def box35034_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram35_left.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a296527392539053a9718471534150414031325097409540a785a175527381739143a78185715471437197417031))).map Grid.toRows)
private def box35034_11_gram36_run0 : Option (Grid 11) := box35034_11_gram36_run0Rows.map Grid.ofRows
private theorem box35034_11_gram36_run0_eq : (box35034_11_gram35_left.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a296527392539053a9718471534150414031325097409540a785a175527381739143a78185715471437197417031)) = box35034_11_gram36_run0 := by decide +kernel

private def box35034_11_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram36_run0.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a296527392539053a9718471534150414031325097409540a785a1755273))).map Grid.toRows)
private def box35034_11_gram36_run8 : Option (Grid 11) := box35034_11_gram36_run8Rows.map Grid.ofRows
private theorem box35034_11_gram36_run8_eq : (box35034_11_gram36_run0.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a296527392539053a9718471534150414031325097409540a785a1755273)) = box35034_11_gram36_run8 := by decide +kernel

private def box35034_11_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram36_run8.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a296527392539053a97184715341))).map Grid.toRows)
private def box35034_11_gram36_run16 : Option (Grid 11) := box35034_11_gram36_run16Rows.map Grid.ofRows
private theorem box35034_11_gram36_run16_eq : (box35034_11_gram36_run8.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a296527392539053a97184715341)) = box35034_11_gram36_run16 := by decide +kernel

private def box35034_11_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram36_run16.bind (run row35034Orientation.signs 7 0x92a6a296a9839253a35232509840))).map Grid.toRows)
private def box35034_11_gram36_run24 : Option (Grid 11) := box35034_11_gram36_run24Rows.map Grid.ofRows
private theorem box35034_11_gram36_run24_eq : (box35034_11_gram36_run16.bind (run row35034Orientation.signs 7 0x92a6a296a9839253a35232509840)) = box35034_11_gram36_run24 := by decide +kernel

private theorem box35034_11_gram36_run : box35034_11_gram35_left.bind (run row35034Orientation.signs 31 0x92a6a296a9839253a352325098409540a296527392539053a9718471534150414031325097409540a785a175527381739143a78185715471437197417031) = box35034_11_gram36_run24 :=
  run_from_eq row35034Orientation.signs 8 23 0x92a6a296a9839253a352325098409540a296527392539053a9718471534150414031325097409540a785a175527381739143a78185715471437197417031 box35034_11_gram36_run0_eq (run_from_eq row35034Orientation.signs 8 15 0x92a6a296a9839253a352325098409540a296527392539053a9718471534150414031325097409540a785a1755273 box35034_11_gram36_run8_eq (run_from_eq row35034Orientation.signs 8 7 0x92a6a296a9839253a352325098409540a296527392539053a97184715341 box35034_11_gram36_run16_eq (box35034_11_gram36_run24_eq)))

def box35034_11_gram36 : Tree 11 := .close 31 0x92a6a296a9839253a352325098409540a296527392539053a9718471534150414031325097409540a785a175527381739143a78185715471437197417031
private theorem box35034_11_gram36_checked : box35034_11_gram36.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram36_run (by decide +kernel)

private def box35034_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram35_right.bind (run row35034Orientation.signs 8 0x92a6a9839253a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031))).map Grid.toRows)
private def box35034_11_gram37_run0 : Option (Grid 11) := box35034_11_gram37_run0Rows.map Grid.ofRows
private theorem box35034_11_gram37_run0_eq : (box35034_11_gram35_right.bind (run row35034Orientation.signs 8 0x92a6a9839253a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031)) = box35034_11_gram37_run0 := by decide +kernel

private def box35034_11_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram37_run0.bind (run row35034Orientation.signs 8 0x92a6a9839253a352325098409540a2965273925390538471534150414031a94095403210))).map Grid.toRows)
private def box35034_11_gram37_run8 : Option (Grid 11) := box35034_11_gram37_run8Rows.map Grid.ofRows
private theorem box35034_11_gram37_run8_eq : (box35034_11_gram37_run0.bind (run row35034Orientation.signs 8 0x92a6a9839253a352325098409540a2965273925390538471534150414031a94095403210)) = box35034_11_gram37_run8 := by decide +kernel

private def box35034_11_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram37_run8.bind (run row35034Orientation.signs 8 0x92a6a9839253a352325098409540a29652739253))).map Grid.toRows)
private def box35034_11_gram37_run16 : Option (Grid 11) := box35034_11_gram37_run16Rows.map Grid.ofRows
private theorem box35034_11_gram37_run16_eq : (box35034_11_gram37_run8.bind (run row35034Orientation.signs 8 0x92a6a9839253a352325098409540a29652739253)) = box35034_11_gram37_run16 := by decide +kernel

private def box35034_11_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram37_run16.bind (run row35034Orientation.signs 2 0x92a6a983))).map Grid.toRows)
private def box35034_11_gram37_run24 : Option (Grid 11) := box35034_11_gram37_run24Rows.map Grid.ofRows
private theorem box35034_11_gram37_run24_eq : (box35034_11_gram37_run16.bind (run row35034Orientation.signs 2 0x92a6a983)) = box35034_11_gram37_run24 := by decide +kernel

private theorem box35034_11_gram37_run : box35034_11_gram35_right.bind (run row35034Orientation.signs 26 0x92a6a9839253a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031) = box35034_11_gram37_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x92a6a9839253a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031 box35034_11_gram37_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x92a6a9839253a352325098409540a2965273925390538471534150414031a94095403210 box35034_11_gram37_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x92a6a9839253a352325098409540a29652739253 box35034_11_gram37_run16_eq (box35034_11_gram37_run24_eq)))

def box35034_11_gram37 : Tree 11 := .close 26 0x92a6a9839253a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031
private theorem box35034_11_gram37_checked : box35034_11_gram37.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram37_run (by decide +kernel)

def box35034_11_gram35 : Tree 11 := .split 10 0xa0523250a4755273a78140313250507343717031 1 7 (-87089276379344) box35034_11_gram36 box35034_11_gram37
private theorem box35034_11_gram35_checked : box35034_11_gram35.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram35_run box35034_11_gram35_left_eq box35034_11_gram35_right_eq box35034_11_gram36_checked box35034_11_gram37_checked

private def box35034_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram34_right.bind (run row35034Orientation.signs 2 0xa7858573))).map Grid.toRows)
private def box35034_11_gram38_run0 : Option (Grid 11) := box35034_11_gram38_run0Rows.map Grid.ofRows
private theorem box35034_11_gram38_run0_eq : (box35034_11_gram34_right.bind (run row35034Orientation.signs 2 0xa7858573)) = box35034_11_gram38_run0 := by decide +kernel

private theorem box35034_11_gram38_run : box35034_11_gram34_right.bind (run row35034Orientation.signs 2 0xa7858573) = box35034_11_gram38_run0 :=
  box35034_11_gram38_run0_eq

private def box35034_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram38_run0 0 0 1 7 (-87089276379344) false).map Grid.toRows)
private def box35034_11_gram38_left : Option (Grid 11) := box35034_11_gram38_leftRows.map Grid.ofRows
private theorem box35034_11_gram38_left_eq : splitChild? row35034Orientation.signs box35034_11_gram38_run0 0 0 1 7 (-87089276379344) false = box35034_11_gram38_left := by decide +kernel

private def box35034_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram38_run0 0 0 1 7 (-87089276379344) true).map Grid.toRows)
private def box35034_11_gram38_right : Option (Grid 11) := box35034_11_gram38_rightRows.map Grid.ofRows
private theorem box35034_11_gram38_right_eq : splitChild? row35034Orientation.signs box35034_11_gram38_run0 0 0 1 7 (-87089276379344) true = box35034_11_gram38_right := by decide +kernel

private def box35034_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram38_left.bind (run row35034Orientation.signs 8 0x92a6a285a98382739253a3523250a296857352739253a9715341504140313270984097409540a175807397539143a781547143717031))).map Grid.toRows)
private def box35034_11_gram39_run0 : Option (Grid 11) := box35034_11_gram39_run0Rows.map Grid.ofRows
private theorem box35034_11_gram39_run0_eq : (box35034_11_gram38_left.bind (run row35034Orientation.signs 8 0x92a6a285a98382739253a3523250a296857352739253a9715341504140313270984097409540a175807397539143a781547143717031)) = box35034_11_gram39_run0 := by decide +kernel

private def box35034_11_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram39_run0.bind (run row35034Orientation.signs 8 0x92a6a285a98382739253a3523250a296857352739253a9715341504140313270984097409540))).map Grid.toRows)
private def box35034_11_gram39_run8 : Option (Grid 11) := box35034_11_gram39_run8Rows.map Grid.ofRows
private theorem box35034_11_gram39_run8_eq : (box35034_11_gram39_run0.bind (run row35034Orientation.signs 8 0x92a6a285a98382739253a3523250a296857352739253a9715341504140313270984097409540)) = box35034_11_gram39_run8 := by decide +kernel

private def box35034_11_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram39_run8.bind (run row35034Orientation.signs 8 0x92a6a285a98382739253a3523250a296857352739253))).map Grid.toRows)
private def box35034_11_gram39_run16 : Option (Grid 11) := box35034_11_gram39_run16Rows.map Grid.ofRows
private theorem box35034_11_gram39_run16_eq : (box35034_11_gram39_run8.bind (run row35034Orientation.signs 8 0x92a6a285a98382739253a3523250a296857352739253)) = box35034_11_gram39_run16 := by decide +kernel

private def box35034_11_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram39_run16.bind (run row35034Orientation.signs 3 0x92a6a285a983))).map Grid.toRows)
private def box35034_11_gram39_run24 : Option (Grid 11) := box35034_11_gram39_run24Rows.map Grid.ofRows
private theorem box35034_11_gram39_run24_eq : (box35034_11_gram39_run16.bind (run row35034Orientation.signs 3 0x92a6a285a983)) = box35034_11_gram39_run24 := by decide +kernel

private theorem box35034_11_gram39_run : box35034_11_gram38_left.bind (run row35034Orientation.signs 27 0x92a6a285a98382739253a3523250a296857352739253a9715341504140313270984097409540a175807397539143a781547143717031) = box35034_11_gram39_run24 :=
  run_from_eq row35034Orientation.signs 8 19 0x92a6a285a98382739253a3523250a296857352739253a9715341504140313270984097409540a175807397539143a781547143717031 box35034_11_gram39_run0_eq (run_from_eq row35034Orientation.signs 8 11 0x92a6a285a98382739253a3523250a296857352739253a9715341504140313270984097409540 box35034_11_gram39_run8_eq (run_from_eq row35034Orientation.signs 8 3 0x92a6a285a98382739253a3523250a296857352739253 box35034_11_gram39_run16_eq (box35034_11_gram39_run24_eq)))

def box35034_11_gram39 : Tree 11 := .close 27 0x92a6a285a98382739253a3523250a296857352739253a9715341504140313270984097409540a175807397539143a781547143717031
private theorem box35034_11_gram39_checked : box35034_11_gram39.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram39_run (by decide +kernel)

private def box35034_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram38_right.bind (run row35034Orientation.signs 8 0x52a8a2968273527392533250a940a485a084857352739053a05253415041403132709540a4758073a7815471437150717031))).map Grid.toRows)
private def box35034_11_gram40_run0 : Option (Grid 11) := box35034_11_gram40_run0Rows.map Grid.ofRows
private theorem box35034_11_gram40_run0_eq : (box35034_11_gram38_right.bind (run row35034Orientation.signs 8 0x52a8a2968273527392533250a940a485a084857352739053a05253415041403132709540a4758073a7815471437150717031)) = box35034_11_gram40_run0 := by decide +kernel

private def box35034_11_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram40_run0.bind (run row35034Orientation.signs 8 0x52a8a2968273527392533250a940a485a084857352739053a0525341504140313270))).map Grid.toRows)
private def box35034_11_gram40_run8 : Option (Grid 11) := box35034_11_gram40_run8Rows.map Grid.ofRows
private theorem box35034_11_gram40_run8_eq : (box35034_11_gram40_run0.bind (run row35034Orientation.signs 8 0x52a8a2968273527392533250a940a485a084857352739053a0525341504140313270)) = box35034_11_gram40_run8 := by decide +kernel

private def box35034_11_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram40_run8.bind (run row35034Orientation.signs 8 0x52a8a2968273527392533250a940a485a084))).map Grid.toRows)
private def box35034_11_gram40_run16 : Option (Grid 11) := box35034_11_gram40_run16Rows.map Grid.ofRows
private theorem box35034_11_gram40_run16_eq : (box35034_11_gram40_run8.bind (run row35034Orientation.signs 8 0x52a8a2968273527392533250a940a485a084)) = box35034_11_gram40_run16 := by decide +kernel

private def box35034_11_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram40_run16.bind (run row35034Orientation.signs 1 0x52a8))).map Grid.toRows)
private def box35034_11_gram40_run24 : Option (Grid 11) := box35034_11_gram40_run24Rows.map Grid.ofRows
private theorem box35034_11_gram40_run24_eq : (box35034_11_gram40_run16.bind (run row35034Orientation.signs 1 0x52a8)) = box35034_11_gram40_run24 := by decide +kernel

private theorem box35034_11_gram40_run : box35034_11_gram38_right.bind (run row35034Orientation.signs 25 0x52a8a2968273527392533250a940a485a084857352739053a05253415041403132709540a4758073a7815471437150717031) = box35034_11_gram40_run24 :=
  run_from_eq row35034Orientation.signs 8 17 0x52a8a2968273527392533250a940a485a084857352739053a05253415041403132709540a4758073a7815471437150717031 box35034_11_gram40_run0_eq (run_from_eq row35034Orientation.signs 8 9 0x52a8a2968273527392533250a940a485a084857352739053a0525341504140313270 box35034_11_gram40_run8_eq (run_from_eq row35034Orientation.signs 8 1 0x52a8a2968273527392533250a940a485a084 box35034_11_gram40_run16_eq (box35034_11_gram40_run24_eq)))

def box35034_11_gram40 : Tree 11 := .close 25 0x52a8a2968273527392533250a940a485a084857352739053a05253415041403132709540a4758073a7815471437150717031
private theorem box35034_11_gram40_checked : box35034_11_gram40.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram40_run (by decide +kernel)

def box35034_11_gram38 : Tree 11 := .split 2 0xa7858573 1 7 (-87089276379344) box35034_11_gram39 box35034_11_gram40
private theorem box35034_11_gram38_checked : box35034_11_gram38.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram38_run box35034_11_gram38_left_eq box35034_11_gram38_right_eq box35034_11_gram39_checked box35034_11_gram40_checked

def box35034_11_gram34 : Tree 11 := .split 3 0x534195405471 3 7 (24707699522148) box35034_11_gram35 box35034_11_gram38
private theorem box35034_11_gram34_checked : box35034_11_gram34.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram34_run box35034_11_gram34_left_eq box35034_11_gram34_right_eq box35034_11_gram35_checked box35034_11_gram38_checked

private def box35034_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram33_right.bind (run row35034Orientation.signs 8 0x3250954050414031a785a475a78185715471437150717031))).map Grid.toRows)
private def box35034_11_gram41_run0 : Option (Grid 11) := box35034_11_gram41_run0Rows.map Grid.ofRows
private theorem box35034_11_gram41_run0_eq : (box35034_11_gram33_right.bind (run row35034Orientation.signs 8 0x3250954050414031a785a475a78185715471437150717031)) = box35034_11_gram41_run0 := by decide +kernel

private def box35034_11_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram41_run0.bind (run row35034Orientation.signs 4 0x3250954050414031))).map Grid.toRows)
private def box35034_11_gram41_run8 : Option (Grid 11) := box35034_11_gram41_run8Rows.map Grid.ofRows
private theorem box35034_11_gram41_run8_eq : (box35034_11_gram41_run0.bind (run row35034Orientation.signs 4 0x3250954050414031)) = box35034_11_gram41_run8 := by decide +kernel

private theorem box35034_11_gram41_run : box35034_11_gram33_right.bind (run row35034Orientation.signs 12 0x3250954050414031a785a475a78185715471437150717031) = box35034_11_gram41_run8 :=
  run_from_eq row35034Orientation.signs 8 4 0x3250954050414031a785a475a78185715471437150717031 box35034_11_gram41_run0_eq (box35034_11_gram41_run8_eq)

private def box35034_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram41_run8 0 0 3 7 (24707699522148) false).map Grid.toRows)
private def box35034_11_gram41_left : Option (Grid 11) := box35034_11_gram41_leftRows.map Grid.ofRows
private theorem box35034_11_gram41_left_eq : splitChild? row35034Orientation.signs box35034_11_gram41_run8 0 0 3 7 (24707699522148) false = box35034_11_gram41_left := by decide +kernel

private def box35034_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram41_run8 0 0 3 7 (24707699522148) true).map Grid.toRows)
private def box35034_11_gram41_right : Option (Grid 11) := box35034_11_gram41_rightRows.map Grid.ofRows
private theorem box35034_11_gram41_right_eq : splitChild? row35034Orientation.signs box35034_11_gram41_run8 0 0 3 7 (24707699522148) true = box35034_11_gram41_right := by decide +kernel

private def box35034_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram41_left.bind (run row35034Orientation.signs 8 0x92a6a983a2839253a3528271984021303210a296a950a940954021303210a475a08452732173807350739253a05270312130))).map Grid.toRows)
private def box35034_11_gram42_run0 : Option (Grid 11) := box35034_11_gram42_run0Rows.map Grid.ofRows
private theorem box35034_11_gram42_run0_eq : (box35034_11_gram41_left.bind (run row35034Orientation.signs 8 0x92a6a983a2839253a3528271984021303210a296a950a940954021303210a475a08452732173807350739253a05270312130)) = box35034_11_gram42_run0 := by decide +kernel

private def box35034_11_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram42_run0.bind (run row35034Orientation.signs 8 0x92a6a983a2839253a3528271984021303210a296a950a940954021303210a475a084))).map Grid.toRows)
private def box35034_11_gram42_run8 : Option (Grid 11) := box35034_11_gram42_run8Rows.map Grid.ofRows
private theorem box35034_11_gram42_run8_eq : (box35034_11_gram42_run0.bind (run row35034Orientation.signs 8 0x92a6a983a2839253a3528271984021303210a296a950a940954021303210a475a084)) = box35034_11_gram42_run8 := by decide +kernel

private def box35034_11_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram42_run8.bind (run row35034Orientation.signs 8 0x92a6a983a2839253a3528271984021303210))).map Grid.toRows)
private def box35034_11_gram42_run16 : Option (Grid 11) := box35034_11_gram42_run16Rows.map Grid.ofRows
private theorem box35034_11_gram42_run16_eq : (box35034_11_gram42_run8.bind (run row35034Orientation.signs 8 0x92a6a983a2839253a3528271984021303210)) = box35034_11_gram42_run16 := by decide +kernel

private def box35034_11_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram42_run16.bind (run row35034Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box35034_11_gram42_run24 : Option (Grid 11) := box35034_11_gram42_run24Rows.map Grid.ofRows
private theorem box35034_11_gram42_run24_eq : (box35034_11_gram42_run16.bind (run row35034Orientation.signs 1 0x92a6)) = box35034_11_gram42_run24 := by decide +kernel

private theorem box35034_11_gram42_run : box35034_11_gram41_left.bind (run row35034Orientation.signs 25 0x92a6a983a2839253a3528271984021303210a296a950a940954021303210a475a08452732173807350739253a05270312130) = box35034_11_gram42_run24 :=
  run_from_eq row35034Orientation.signs 8 17 0x92a6a983a2839253a3528271984021303210a296a950a940954021303210a475a08452732173807350739253a05270312130 box35034_11_gram42_run0_eq (run_from_eq row35034Orientation.signs 8 9 0x92a6a983a2839253a3528271984021303210a296a950a940954021303210a475a084 box35034_11_gram42_run8_eq (run_from_eq row35034Orientation.signs 8 1 0x92a6a983a2839253a3528271984021303210 box35034_11_gram42_run16_eq (box35034_11_gram42_run24_eq)))

def box35034_11_gram42 : Tree 11 := .close 25 0x92a6a983a2839253a3528271984021303210a296a950a940954021303210a475a08452732173807350739253a05270312130
private theorem box35034_11_gram42_checked : box35034_11_gram42.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram42_run (by decide +kernel)

private def box35034_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram41_right.bind (run row35034Orientation.signs 5 0x3210a052213052732173))).map Grid.toRows)
private def box35034_11_gram43_run0 : Option (Grid 11) := box35034_11_gram43_run0Rows.map Grid.ofRows
private theorem box35034_11_gram43_run0_eq : (box35034_11_gram41_right.bind (run row35034Orientation.signs 5 0x3210a052213052732173)) = box35034_11_gram43_run0 := by decide +kernel

private theorem box35034_11_gram43_run : box35034_11_gram41_right.bind (run row35034Orientation.signs 5 0x3210a052213052732173) = box35034_11_gram43_run0 :=
  box35034_11_gram43_run0_eq

private def box35034_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram43_run0 0 0 1 7 (-62136645636466) false).map Grid.toRows)
private def box35034_11_gram43_left : Option (Grid 11) := box35034_11_gram43_leftRows.map Grid.ofRows
private theorem box35034_11_gram43_left_eq : splitChild? row35034Orientation.signs box35034_11_gram43_run0 0 0 1 7 (-62136645636466) false = box35034_11_gram43_left := by decide +kernel

private def box35034_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram43_run0 0 0 1 7 (-62136645636466) true).map Grid.toRows)
private def box35034_11_gram43_right : Option (Grid 11) := box35034_11_gram43_rightRows.map Grid.ofRows
private theorem box35034_11_gram43_right_eq : splitChild? row35034Orientation.signs box35034_11_gram43_run0 0 0 1 7 (-62136645636466) true = box35034_11_gram43_right := by decide +kernel

private def box35034_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram43_left.bind (run row35034Orientation.signs 8 0x52a6a2838273a352659032509540a296a375527390536592534150414031a9409540a785a475a08452738073925390536072a78185715471537143717031))).map Grid.toRows)
private def box35034_11_gram44_run0 : Option (Grid 11) := box35034_11_gram44_run0Rows.map Grid.ofRows
private theorem box35034_11_gram44_run0_eq : (box35034_11_gram43_left.bind (run row35034Orientation.signs 8 0x52a6a2838273a352659032509540a296a375527390536592534150414031a9409540a785a475a08452738073925390536072a78185715471537143717031)) = box35034_11_gram44_run0 := by decide +kernel

private def box35034_11_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram44_run0.bind (run row35034Orientation.signs 8 0x52a6a2838273a352659032509540a296a375527390536592534150414031a9409540a785a475a084527380739253))).map Grid.toRows)
private def box35034_11_gram44_run8 : Option (Grid 11) := box35034_11_gram44_run8Rows.map Grid.ofRows
private theorem box35034_11_gram44_run8_eq : (box35034_11_gram44_run0.bind (run row35034Orientation.signs 8 0x52a6a2838273a352659032509540a296a375527390536592534150414031a9409540a785a475a084527380739253)) = box35034_11_gram44_run8 := by decide +kernel

private def box35034_11_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram44_run8.bind (run row35034Orientation.signs 8 0x52a6a2838273a352659032509540a296a375527390536592534150414031))).map Grid.toRows)
private def box35034_11_gram44_run16 : Option (Grid 11) := box35034_11_gram44_run16Rows.map Grid.ofRows
private theorem box35034_11_gram44_run16_eq : (box35034_11_gram44_run8.bind (run row35034Orientation.signs 8 0x52a6a2838273a352659032509540a296a375527390536592534150414031)) = box35034_11_gram44_run16 := by decide +kernel

private def box35034_11_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram44_run16.bind (run row35034Orientation.signs 7 0x52a6a2838273a352659032509540))).map Grid.toRows)
private def box35034_11_gram44_run24 : Option (Grid 11) := box35034_11_gram44_run24Rows.map Grid.ofRows
private theorem box35034_11_gram44_run24_eq : (box35034_11_gram44_run16.bind (run row35034Orientation.signs 7 0x52a6a2838273a352659032509540)) = box35034_11_gram44_run24 := by decide +kernel

private theorem box35034_11_gram44_run : box35034_11_gram43_left.bind (run row35034Orientation.signs 31 0x52a6a2838273a352659032509540a296a375527390536592534150414031a9409540a785a475a08452738073925390536072a78185715471537143717031) = box35034_11_gram44_run24 :=
  run_from_eq row35034Orientation.signs 8 23 0x52a6a2838273a352659032509540a296a375527390536592534150414031a9409540a785a475a08452738073925390536072a78185715471537143717031 box35034_11_gram44_run0_eq (run_from_eq row35034Orientation.signs 8 15 0x52a6a2838273a352659032509540a296a375527390536592534150414031a9409540a785a475a084527380739253 box35034_11_gram44_run8_eq (run_from_eq row35034Orientation.signs 8 7 0x52a6a2838273a352659032509540a296a375527390536592534150414031 box35034_11_gram44_run16_eq (box35034_11_gram44_run24_eq)))

def box35034_11_gram44 : Tree 11 := .close 31 0x52a6a2838273a352659032509540a296a375527390536592534150414031a9409540a785a475a08452738073925390536072a78185715471537143717031
private theorem box35034_11_gram44_checked : box35034_11_gram44.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram44_run (by decide +kernel)

private def box35034_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram43_right.bind (run row35034Orientation.signs 8 0x92a6a28582739253a95095403210a084527350414031a475217380738571547153714371))).map Grid.toRows)
private def box35034_11_gram45_run0 : Option (Grid 11) := box35034_11_gram45_run0Rows.map Grid.ofRows
private theorem box35034_11_gram45_run0_eq : (box35034_11_gram43_right.bind (run row35034Orientation.signs 8 0x92a6a28582739253a95095403210a084527350414031a475217380738571547153714371)) = box35034_11_gram45_run0 := by decide +kernel

private def box35034_11_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram45_run0.bind (run row35034Orientation.signs 8 0x92a6a28582739253a95095403210a08452735041))).map Grid.toRows)
private def box35034_11_gram45_run8 : Option (Grid 11) := box35034_11_gram45_run8Rows.map Grid.ofRows
private theorem box35034_11_gram45_run8_eq : (box35034_11_gram45_run0.bind (run row35034Orientation.signs 8 0x92a6a28582739253a95095403210a08452735041)) = box35034_11_gram45_run8 := by decide +kernel

private def box35034_11_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram45_run8.bind (run row35034Orientation.signs 2 0x92a6a285))).map Grid.toRows)
private def box35034_11_gram45_run16 : Option (Grid 11) := box35034_11_gram45_run16Rows.map Grid.ofRows
private theorem box35034_11_gram45_run16_eq : (box35034_11_gram45_run8.bind (run row35034Orientation.signs 2 0x92a6a285)) = box35034_11_gram45_run16 := by decide +kernel

private theorem box35034_11_gram45_run : box35034_11_gram43_right.bind (run row35034Orientation.signs 18 0x92a6a28582739253a95095403210a084527350414031a475217380738571547153714371) = box35034_11_gram45_run16 :=
  run_from_eq row35034Orientation.signs 8 10 0x92a6a28582739253a95095403210a084527350414031a475217380738571547153714371 box35034_11_gram45_run0_eq (run_from_eq row35034Orientation.signs 8 2 0x92a6a28582739253a95095403210a08452735041 box35034_11_gram45_run8_eq (box35034_11_gram45_run16_eq))

def box35034_11_gram45 : Tree 11 := .close 18 0x92a6a28582739253a95095403210a084527350414031a475217380738571547153714371
private theorem box35034_11_gram45_checked : box35034_11_gram45.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram45_run (by decide +kernel)

def box35034_11_gram43 : Tree 11 := .split 5 0x3210a052213052732173 1 7 (-62136645636466) box35034_11_gram44 box35034_11_gram45
private theorem box35034_11_gram43_checked : box35034_11_gram43.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram43_run box35034_11_gram43_left_eq box35034_11_gram43_right_eq box35034_11_gram44_checked box35034_11_gram45_checked

def box35034_11_gram41 : Tree 11 := .split 12 0x3250954050414031a785a475a78185715471437150717031 3 7 (24707699522148) box35034_11_gram42 box35034_11_gram43
private theorem box35034_11_gram41_checked : box35034_11_gram41.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram41_run box35034_11_gram41_left_eq box35034_11_gram41_right_eq box35034_11_gram42_checked box35034_11_gram43_checked

def box35034_11_gram33 : Tree 11 := .split 1 0x4375 1 7 (-74612961007905) box35034_11_gram34 box35034_11_gram41
private theorem box35034_11_gram33_checked : box35034_11_gram33.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram33_run box35034_11_gram33_left_eq box35034_11_gram33_right_eq box35034_11_gram34_checked box35034_11_gram41_checked

private theorem box35034_11_gram46_run : box35034_11_gram32_right.bind (run row35034Orientation.signs 0 0x0) = box35034_11_gram32_right :=
  run_from_zero row35034Orientation.signs 0 box35034_11_gram32_right

private def box35034_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram32_right 0 0 3 7 (74612961007904) false).map Grid.toRows)
private def box35034_11_gram46_left : Option (Grid 11) := box35034_11_gram46_leftRows.map Grid.ofRows
private theorem box35034_11_gram46_left_eq : splitChild? row35034Orientation.signs box35034_11_gram32_right 0 0 3 7 (74612961007904) false = box35034_11_gram46_left := by decide +kernel

private def box35034_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram32_right 0 0 3 7 (74612961007904) true).map Grid.toRows)
private def box35034_11_gram46_right : Option (Grid 11) := box35034_11_gram46_rightRows.map Grid.ofRows
private theorem box35034_11_gram46_right_eq : splitChild? row35034Orientation.signs box35034_11_gram32_right 0 0 3 7 (74612961007904) true = box35034_11_gram46_right := by decide +kernel

private def box35034_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram46_left.bind (run row35034Orientation.signs 1 0x4375))).map Grid.toRows)
private def box35034_11_gram47_run0 : Option (Grid 11) := box35034_11_gram47_run0Rows.map Grid.ofRows
private theorem box35034_11_gram47_run0_eq : (box35034_11_gram46_left.bind (run row35034Orientation.signs 1 0x4375)) = box35034_11_gram47_run0 := by decide +kernel

private theorem box35034_11_gram47_run : box35034_11_gram46_left.bind (run row35034Orientation.signs 1 0x4375) = box35034_11_gram47_run0 :=
  box35034_11_gram47_run0_eq

private def box35034_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram47_run0 0 0 1 7 (-74612961007905) false).map Grid.toRows)
private def box35034_11_gram47_left : Option (Grid 11) := box35034_11_gram47_leftRows.map Grid.ofRows
private theorem box35034_11_gram47_left_eq : splitChild? row35034Orientation.signs box35034_11_gram47_run0 0 0 1 7 (-74612961007905) false = box35034_11_gram47_left := by decide +kernel

private def box35034_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram47_run0 0 0 1 7 (-74612961007905) true).map Grid.toRows)
private def box35034_11_gram47_right : Option (Grid 11) := box35034_11_gram47_rightRows.map Grid.ofRows
private theorem box35034_11_gram47_right_eq : splitChild? row35034Orientation.signs box35034_11_gram47_run0 0 0 1 7 (-74612961007905) true = box35034_11_gram47_right := by decide +kernel

private def box35034_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram47_left.bind (run row35034Orientation.signs 8 0x4375a175a78585739753534132709540547143717031))).map Grid.toRows)
private def box35034_11_gram48_run0 : Option (Grid 11) := box35034_11_gram48_run0Rows.map Grid.ofRows
private theorem box35034_11_gram48_run0_eq : (box35034_11_gram47_left.bind (run row35034Orientation.signs 8 0x4375a175a78585739753534132709540547143717031)) = box35034_11_gram48_run0 := by decide +kernel

private def box35034_11_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram48_run0.bind (run row35034Orientation.signs 3 0x4375a175a785))).map Grid.toRows)
private def box35034_11_gram48_run8 : Option (Grid 11) := box35034_11_gram48_run8Rows.map Grid.ofRows
private theorem box35034_11_gram48_run8_eq : (box35034_11_gram48_run0.bind (run row35034Orientation.signs 3 0x4375a175a785)) = box35034_11_gram48_run8 := by decide +kernel

private theorem box35034_11_gram48_run : box35034_11_gram47_left.bind (run row35034Orientation.signs 11 0x4375a175a78585739753534132709540547143717031) = box35034_11_gram48_run8 :=
  run_from_eq row35034Orientation.signs 8 3 0x4375a175a78585739753534132709540547143717031 box35034_11_gram48_run0_eq (box35034_11_gram48_run8_eq)

private def box35034_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram48_run8 0 0 1 7 (-87089276379344) false).map Grid.toRows)
private def box35034_11_gram48_left : Option (Grid 11) := box35034_11_gram48_leftRows.map Grid.ofRows
private theorem box35034_11_gram48_left_eq : splitChild? row35034Orientation.signs box35034_11_gram48_run8 0 0 1 7 (-87089276379344) false = box35034_11_gram48_left := by decide +kernel

private def box35034_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram48_run8 0 0 1 7 (-87089276379344) true).map Grid.toRows)
private def box35034_11_gram48_right : Option (Grid 11) := box35034_11_gram48_rightRows.map Grid.ofRows
private theorem box35034_11_gram48_right_eq : splitChild? row35034Orientation.signs box35034_11_gram48_run8 0 0 1 7 (-87089276379344) true = box35034_11_gram48_right := by decide +kernel

private def box35034_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram48_left.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a28585738273527350739253a9715341504140313270974095409140a785a175857352739143a7815471437182715071534170314031))).map Grid.toRows)
private def box35034_11_gram49_run0 : Option (Grid 11) := box35034_11_gram49_run0Rows.map Grid.ofRows
private theorem box35034_11_gram49_run0_eq : (box35034_11_gram48_left.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a28585738273527350739253a9715341504140313270974095409140a785a175857352739143a7815471437182715071534170314031)) = box35034_11_gram49_run0 := by decide +kernel

private def box35034_11_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram49_run0.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a28585738273527350739253a9715341504140313270974095409140a785a175857352739143))).map Grid.toRows)
private def box35034_11_gram49_run8 : Option (Grid 11) := box35034_11_gram49_run8Rows.map Grid.ofRows
private theorem box35034_11_gram49_run8_eq : (box35034_11_gram49_run0.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a28585738273527350739253a9715341504140313270974095409140a785a175857352739143)) = box35034_11_gram49_run8 := by decide +kernel

private def box35034_11_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram49_run8.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a28585738273527350739253a9715341504140313270))).map Grid.toRows)
private def box35034_11_gram49_run16 : Option (Grid 11) := box35034_11_gram49_run16Rows.map Grid.ofRows
private theorem box35034_11_gram49_run16_eq : (box35034_11_gram49_run8.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a28585738273527350739253a9715341504140313270)) = box35034_11_gram49_run16 := by decide +kernel

private def box35034_11_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram49_run16.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a28585738273))).map Grid.toRows)
private def box35034_11_gram49_run24 : Option (Grid 11) := box35034_11_gram49_run24Rows.map Grid.ofRows
private theorem box35034_11_gram49_run24_eq : (box35034_11_gram49_run16.bind (run row35034Orientation.signs 8 0xa962a952954052a892a6a296a28585738273)) = box35034_11_gram49_run24 := by decide +kernel

private def box35034_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram49_run24.bind (run row35034Orientation.signs 1 0xa962))).map Grid.toRows)
private def box35034_11_gram49_run32 : Option (Grid 11) := box35034_11_gram49_run32Rows.map Grid.ofRows
private theorem box35034_11_gram49_run32_eq : (box35034_11_gram49_run24.bind (run row35034Orientation.signs 1 0xa962)) = box35034_11_gram49_run32 := by decide +kernel

private theorem box35034_11_gram49_run : box35034_11_gram48_left.bind (run row35034Orientation.signs 33 0xa962a952954052a892a6a296a28585738273527350739253a9715341504140313270974095409140a785a175857352739143a7815471437182715071534170314031) = box35034_11_gram49_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0xa962a952954052a892a6a296a28585738273527350739253a9715341504140313270974095409140a785a175857352739143a7815471437182715071534170314031 box35034_11_gram49_run0_eq (run_from_eq row35034Orientation.signs 8 17 0xa962a952954052a892a6a296a28585738273527350739253a9715341504140313270974095409140a785a175857352739143 box35034_11_gram49_run8_eq (run_from_eq row35034Orientation.signs 8 9 0xa962a952954052a892a6a296a28585738273527350739253a9715341504140313270 box35034_11_gram49_run16_eq (run_from_eq row35034Orientation.signs 8 1 0xa962a952954052a892a6a296a28585738273 box35034_11_gram49_run24_eq (box35034_11_gram49_run32_eq))))

def box35034_11_gram49 : Tree 11 := .close 33 0xa962a952954052a892a6a296a28585738273527350739253a9715341504140313270974095409140a785a175857352739143a7815471437182715071534170314031
private theorem box35034_11_gram49_checked : box35034_11_gram49.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram49_run (by decide +kernel)

private def box35034_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram48_right.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3529840974092a6a296a285a3758573827352739253a971534140313270974095409140a1759143a7815471437170314031))).map Grid.toRows)
private def box35034_11_gram50_run0 : Option (Grid 11) := box35034_11_gram50_run0Rows.map Grid.ofRows
private theorem box35034_11_gram50_run0_eq : (box35034_11_gram48_right.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3529840974092a6a296a285a3758573827352739253a971534140313270974095409140a1759143a7815471437170314031)) = box35034_11_gram50_run0 := by decide +kernel

private def box35034_11_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram50_run0.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3529840974092a6a296a285a3758573827352739253a97153414031327097409540))).map Grid.toRows)
private def box35034_11_gram50_run8 : Option (Grid 11) := box35034_11_gram50_run8Rows.map Grid.ofRows
private theorem box35034_11_gram50_run8_eq : (box35034_11_gram50_run0.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3529840974092a6a296a285a3758573827352739253a97153414031327097409540)) = box35034_11_gram50_run8 := by decide +kernel

private def box35034_11_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram50_run8.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3529840974092a6a296a285a37585738273))).map Grid.toRows)
private def box35034_11_gram50_run16 : Option (Grid 11) := box35034_11_gram50_run16Rows.map Grid.ofRows
private theorem box35034_11_gram50_run16_eq : (box35034_11_gram50_run8.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3529840974092a6a296a285a37585738273)) = box35034_11_gram50_run16 := by decide +kernel

private def box35034_11_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram50_run16.bind (run row35034Orientation.signs 7 0xa9839873975395a2a962a952a352))).map Grid.toRows)
private def box35034_11_gram50_run24 : Option (Grid 11) := box35034_11_gram50_run24Rows.map Grid.ofRows
private theorem box35034_11_gram50_run24_eq : (box35034_11_gram50_run16.bind (run row35034Orientation.signs 7 0xa9839873975395a2a962a952a352)) = box35034_11_gram50_run24 := by decide +kernel

private theorem box35034_11_gram50_run : box35034_11_gram48_right.bind (run row35034Orientation.signs 31 0xa9839873975395a2a962a952a3529840974092a6a296a285a3758573827352739253a971534140313270974095409140a1759143a7815471437170314031) = box35034_11_gram50_run24 :=
  run_from_eq row35034Orientation.signs 8 23 0xa9839873975395a2a962a952a3529840974092a6a296a285a3758573827352739253a971534140313270974095409140a1759143a7815471437170314031 box35034_11_gram50_run0_eq (run_from_eq row35034Orientation.signs 8 15 0xa9839873975395a2a962a952a3529840974092a6a296a285a3758573827352739253a97153414031327097409540 box35034_11_gram50_run8_eq (run_from_eq row35034Orientation.signs 8 7 0xa9839873975395a2a962a952a3529840974092a6a296a285a37585738273 box35034_11_gram50_run16_eq (box35034_11_gram50_run24_eq)))

def box35034_11_gram50 : Tree 11 := .close 31 0xa9839873975395a2a962a952a3529840974092a6a296a285a3758573827352739253a971534140313270974095409140a1759143a7815471437170314031
private theorem box35034_11_gram50_checked : box35034_11_gram50.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram50_run (by decide +kernel)

def box35034_11_gram48 : Tree 11 := .split 11 0x4375a175a78585739753534132709540547143717031 1 7 (-87089276379344) box35034_11_gram49 box35034_11_gram50
private theorem box35034_11_gram48_checked : box35034_11_gram48.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram48_run box35034_11_gram48_left_eq box35034_11_gram48_right_eq box35034_11_gram49_checked box35034_11_gram50_checked

private def box35034_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram47_right.bind (run row35034Orientation.signs 8 0xa475a175a052a781a785a1758573534140313270a7858573537143717031))).map Grid.toRows)
private def box35034_11_gram51_run0 : Option (Grid 11) := box35034_11_gram51_run0Rows.map Grid.ofRows
private theorem box35034_11_gram51_run0_eq : (box35034_11_gram47_right.bind (run row35034Orientation.signs 8 0xa475a175a052a781a785a1758573534140313270a7858573537143717031)) = box35034_11_gram51_run0 := by decide +kernel

private def box35034_11_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram51_run0.bind (run row35034Orientation.signs 7 0xa475a175a052a781a785a1758573))).map Grid.toRows)
private def box35034_11_gram51_run8 : Option (Grid 11) := box35034_11_gram51_run8Rows.map Grid.ofRows
private theorem box35034_11_gram51_run8_eq : (box35034_11_gram51_run0.bind (run row35034Orientation.signs 7 0xa475a175a052a781a785a1758573)) = box35034_11_gram51_run8 := by decide +kernel

private theorem box35034_11_gram51_run : box35034_11_gram47_right.bind (run row35034Orientation.signs 15 0xa475a175a052a781a785a1758573534140313270a7858573537143717031) = box35034_11_gram51_run8 :=
  run_from_eq row35034Orientation.signs 8 7 0xa475a175a052a781a785a1758573534140313270a7858573537143717031 box35034_11_gram51_run0_eq (box35034_11_gram51_run8_eq)

private def box35034_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram51_run8 0 0 1 7 (-62136645636466) false).map Grid.toRows)
private def box35034_11_gram51_left : Option (Grid 11) := box35034_11_gram51_leftRows.map Grid.ofRows
private theorem box35034_11_gram51_left_eq : splitChild? row35034Orientation.signs box35034_11_gram51_run8 0 0 1 7 (-62136645636466) false = box35034_11_gram51_left := by decide +kernel

private def box35034_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram51_run8 0 0 1 7 (-62136645636466) true).map Grid.toRows)
private def box35034_11_gram51_right : Option (Grid 11) := box35034_11_gram51_rightRows.map Grid.ofRows
private theorem box35034_11_gram51_right_eq : splitChild? row35034Orientation.signs box35034_11_gram51_run8 0 0 1 7 (-62136645636466) true = box35034_11_gram51_right := by decide +kernel

private def box35034_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram51_left.bind (run row35034Orientation.signs 8 0x90a5a095a084a493a9839053a962a352a05250319840954092a6a296a285857382735273925390535341504140313270a9409540a475a375a08452738073a78154715371437150717031))).map Grid.toRows)
private def box35034_11_gram52_run0 : Option (Grid 11) := box35034_11_gram52_run0Rows.map Grid.ofRows
private theorem box35034_11_gram52_run0_eq : (box35034_11_gram51_left.bind (run row35034Orientation.signs 8 0x90a5a095a084a493a9839053a962a352a05250319840954092a6a296a285857382735273925390535341504140313270a9409540a475a375a08452738073a78154715371437150717031)) = box35034_11_gram52_run0 := by decide +kernel

private def box35034_11_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram52_run0.bind (run row35034Orientation.signs 8 0x90a5a095a084a493a9839053a962a352a05250319840954092a6a296a285857382735273925390535341504140313270a9409540a475a375a084))).map Grid.toRows)
private def box35034_11_gram52_run8 : Option (Grid 11) := box35034_11_gram52_run8Rows.map Grid.ofRows
private theorem box35034_11_gram52_run8_eq : (box35034_11_gram52_run0.bind (run row35034Orientation.signs 8 0x90a5a095a084a493a9839053a962a352a05250319840954092a6a296a285857382735273925390535341504140313270a9409540a475a375a084)) = box35034_11_gram52_run8 := by decide +kernel

private def box35034_11_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram52_run8.bind (run row35034Orientation.signs 8 0x90a5a095a084a493a9839053a962a352a05250319840954092a6a296a285857382735273925390535341))).map Grid.toRows)
private def box35034_11_gram52_run16 : Option (Grid 11) := box35034_11_gram52_run16Rows.map Grid.ofRows
private theorem box35034_11_gram52_run16_eq : (box35034_11_gram52_run8.bind (run row35034Orientation.signs 8 0x90a5a095a084a493a9839053a962a352a05250319840954092a6a296a285857382735273925390535341)) = box35034_11_gram52_run16 := by decide +kernel

private def box35034_11_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram52_run16.bind (run row35034Orientation.signs 8 0x90a5a095a084a493a9839053a962a352a05250319840954092a6))).map Grid.toRows)
private def box35034_11_gram52_run24 : Option (Grid 11) := box35034_11_gram52_run24Rows.map Grid.ofRows
private theorem box35034_11_gram52_run24_eq : (box35034_11_gram52_run16.bind (run row35034Orientation.signs 8 0x90a5a095a084a493a9839053a962a352a05250319840954092a6)) = box35034_11_gram52_run24 := by decide +kernel

private def box35034_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram52_run24.bind (run row35034Orientation.signs 5 0x90a5a095a084a493a983))).map Grid.toRows)
private def box35034_11_gram52_run32 : Option (Grid 11) := box35034_11_gram52_run32Rows.map Grid.ofRows
private theorem box35034_11_gram52_run32_eq : (box35034_11_gram52_run24.bind (run row35034Orientation.signs 5 0x90a5a095a084a493a983)) = box35034_11_gram52_run32 := by decide +kernel

private theorem box35034_11_gram52_run : box35034_11_gram51_left.bind (run row35034Orientation.signs 37 0x90a5a095a084a493a9839053a962a352a05250319840954092a6a296a285857382735273925390535341504140313270a9409540a475a375a08452738073a78154715371437150717031) = box35034_11_gram52_run32 :=
  run_from_eq row35034Orientation.signs 8 29 0x90a5a095a084a493a9839053a962a352a05250319840954092a6a296a285857382735273925390535341504140313270a9409540a475a375a08452738073a78154715371437150717031 box35034_11_gram52_run0_eq (run_from_eq row35034Orientation.signs 8 21 0x90a5a095a084a493a9839053a962a352a05250319840954092a6a296a285857382735273925390535341504140313270a9409540a475a375a084 box35034_11_gram52_run8_eq (run_from_eq row35034Orientation.signs 8 13 0x90a5a095a084a493a9839053a962a352a05250319840954092a6a296a285857382735273925390535341 box35034_11_gram52_run16_eq (run_from_eq row35034Orientation.signs 8 5 0x90a5a095a084a493a9839053a962a352a05250319840954092a6 box35034_11_gram52_run24_eq (box35034_11_gram52_run32_eq))))

def box35034_11_gram52 : Tree 11 := .close 37 0x90a5a095a084a493a9839053a962a352a05250319840954092a6a296a285857382735273925390535341504140313270a9409540a475a375a08452738073a78154715371437150717031
private theorem box35034_11_gram52_checked : box35034_11_gram52.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram52_run (by decide +kernel)

private def box35034_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram51_right.bind (run row35034Orientation.signs 8 0xa296a983a2838273a962a35232509840a296a285a37582735273925385715341504140313270a9409540a475a08481738073a7815471437150717031))).map Grid.toRows)
private def box35034_11_gram53_run0 : Option (Grid 11) := box35034_11_gram53_run0Rows.map Grid.ofRows
private theorem box35034_11_gram53_run0_eq : (box35034_11_gram51_right.bind (run row35034Orientation.signs 8 0xa296a983a2838273a962a35232509840a296a285a37582735273925385715341504140313270a9409540a475a08481738073a7815471437150717031)) = box35034_11_gram53_run0 := by decide +kernel

private def box35034_11_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram53_run0.bind (run row35034Orientation.signs 8 0xa296a983a2838273a962a35232509840a296a285a37582735273925385715341504140313270a9409540a475))).map Grid.toRows)
private def box35034_11_gram53_run8 : Option (Grid 11) := box35034_11_gram53_run8Rows.map Grid.ofRows
private theorem box35034_11_gram53_run8_eq : (box35034_11_gram53_run0.bind (run row35034Orientation.signs 8 0xa296a983a2838273a962a35232509840a296a285a37582735273925385715341504140313270a9409540a475)) = box35034_11_gram53_run8 := by decide +kernel

private def box35034_11_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram53_run8.bind (run row35034Orientation.signs 8 0xa296a983a2838273a962a35232509840a296a285a375827352739253))).map Grid.toRows)
private def box35034_11_gram53_run16 : Option (Grid 11) := box35034_11_gram53_run16Rows.map Grid.ofRows
private theorem box35034_11_gram53_run16_eq : (box35034_11_gram53_run8.bind (run row35034Orientation.signs 8 0xa296a983a2838273a962a35232509840a296a285a375827352739253)) = box35034_11_gram53_run16 := by decide +kernel

private def box35034_11_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram53_run16.bind (run row35034Orientation.signs 6 0xa296a983a2838273a962a352))).map Grid.toRows)
private def box35034_11_gram53_run24 : Option (Grid 11) := box35034_11_gram53_run24Rows.map Grid.ofRows
private theorem box35034_11_gram53_run24_eq : (box35034_11_gram53_run16.bind (run row35034Orientation.signs 6 0xa296a983a2838273a962a352)) = box35034_11_gram53_run24 := by decide +kernel

private theorem box35034_11_gram53_run : box35034_11_gram51_right.bind (run row35034Orientation.signs 30 0xa296a983a2838273a962a35232509840a296a285a37582735273925385715341504140313270a9409540a475a08481738073a7815471437150717031) = box35034_11_gram53_run24 :=
  run_from_eq row35034Orientation.signs 8 22 0xa296a983a2838273a962a35232509840a296a285a37582735273925385715341504140313270a9409540a475a08481738073a7815471437150717031 box35034_11_gram53_run0_eq (run_from_eq row35034Orientation.signs 8 14 0xa296a983a2838273a962a35232509840a296a285a37582735273925385715341504140313270a9409540a475 box35034_11_gram53_run8_eq (run_from_eq row35034Orientation.signs 8 6 0xa296a983a2838273a962a35232509840a296a285a375827352739253 box35034_11_gram53_run16_eq (box35034_11_gram53_run24_eq)))

def box35034_11_gram53 : Tree 11 := .close 30 0xa296a983a2838273a962a35232509840a296a285a37582735273925385715341504140313270a9409540a475a08481738073a7815471437150717031
private theorem box35034_11_gram53_checked : box35034_11_gram53.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram53_run (by decide +kernel)

def box35034_11_gram51 : Tree 11 := .split 15 0xa475a175a052a781a785a1758573534140313270a7858573537143717031 1 7 (-62136645636466) box35034_11_gram52 box35034_11_gram53
private theorem box35034_11_gram51_checked : box35034_11_gram51.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram51_run box35034_11_gram51_left_eq box35034_11_gram51_right_eq box35034_11_gram52_checked box35034_11_gram53_checked

def box35034_11_gram47 : Tree 11 := .split 1 0x4375 1 7 (-74612961007905) box35034_11_gram48 box35034_11_gram51
private theorem box35034_11_gram47_checked : box35034_11_gram47.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram47_run box35034_11_gram47_left_eq box35034_11_gram47_right_eq box35034_11_gram48_checked box35034_11_gram51_checked

private theorem box35034_11_gram54_run : box35034_11_gram46_right.bind (run row35034Orientation.signs 0 0x0) = box35034_11_gram46_right :=
  run_from_zero row35034Orientation.signs 0 box35034_11_gram46_right

private def box35034_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram46_right 0 0 1 7 (-74612961007905) false).map Grid.toRows)
private def box35034_11_gram54_left : Option (Grid 11) := box35034_11_gram54_leftRows.map Grid.ofRows
private theorem box35034_11_gram54_left_eq : splitChild? row35034Orientation.signs box35034_11_gram46_right 0 0 1 7 (-74612961007905) false = box35034_11_gram54_left := by decide +kernel

private def box35034_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram46_right 0 0 1 7 (-74612961007905) true).map Grid.toRows)
private def box35034_11_gram54_right : Option (Grid 11) := box35034_11_gram54_rightRows.map Grid.ofRows
private theorem box35034_11_gram54_right_eq : splitChild? row35034Orientation.signs box35034_11_gram46_right 0 0 1 7 (-74612961007905) true = box35034_11_gram54_right := by decide +kernel

private def box35034_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram54_left.bind (run row35034Orientation.signs 2 0xa7815471))).map Grid.toRows)
private def box35034_11_gram55_run0 : Option (Grid 11) := box35034_11_gram55_run0Rows.map Grid.ofRows
private theorem box35034_11_gram55_run0_eq : (box35034_11_gram54_left.bind (run row35034Orientation.signs 2 0xa7815471)) = box35034_11_gram55_run0 := by decide +kernel

private theorem box35034_11_gram55_run : box35034_11_gram54_left.bind (run row35034Orientation.signs 2 0xa7815471) = box35034_11_gram55_run0 :=
  box35034_11_gram55_run0_eq

private def box35034_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram55_run0 0 0 3 7 (87089276379343) false).map Grid.toRows)
private def box35034_11_gram55_left : Option (Grid 11) := box35034_11_gram55_leftRows.map Grid.ofRows
private theorem box35034_11_gram55_left_eq : splitChild? row35034Orientation.signs box35034_11_gram55_run0 0 0 3 7 (87089276379343) false = box35034_11_gram55_left := by decide +kernel

private def box35034_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram55_run0 0 0 3 7 (87089276379343) true).map Grid.toRows)
private def box35034_11_gram55_right : Option (Grid 11) := box35034_11_gram55_rightRows.map Grid.ofRows
private theorem box35034_11_gram55_right_eq : splitChild? row35034Orientation.signs box35034_11_gram55_run0 0 0 3 7 (87089276379343) true = box35034_11_gram55_right := by decide +kernel

private def box35034_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram55_left.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180a475a375a17582735273a7819840a785a175857382715341403143713270a087a7854375957385738173807353717031))).map Grid.toRows)
private def box35034_11_gram56_run0 : Option (Grid 11) := box35034_11_gram56_run0Rows.map Grid.ofRows
private theorem box35034_11_gram56_run0_eq : (box35034_11_gram55_left.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180a475a375a17582735273a7819840a785a175857382715341403143713270a087a7854375957385738173807353717031)) = box35034_11_gram56_run0 := by decide +kernel

private def box35034_11_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram56_run0.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180a475a375a17582735273a7819840a785a175857382715341403143713270a087))).map Grid.toRows)
private def box35034_11_gram56_run8 : Option (Grid 11) := box35034_11_gram56_run8Rows.map Grid.ofRows
private theorem box35034_11_gram56_run8_eq : (box35034_11_gram56_run0.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180a475a375a17582735273a7819840a785a175857382715341403143713270a087)) = box35034_11_gram56_run8 := by decide +kernel

private def box35034_11_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram56_run8.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180a475a375a17582735273a7819840a785))).map Grid.toRows)
private def box35034_11_gram56_run16 : Option (Grid 11) := box35034_11_gram56_run16Rows.map Grid.ofRows
private theorem box35034_11_gram56_run16_eq : (box35034_11_gram56_run8.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180a475a375a17582735273a7819840a785)) = box35034_11_gram56_run16 := by decide +kernel

private def box35034_11_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram56_run16.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180))).map Grid.toRows)
private def box35034_11_gram56_run24 : Option (Grid 11) := box35034_11_gram56_run24Rows.map Grid.ofRows
private theorem box35034_11_gram56_run24_eq : (box35034_11_gram56_run16.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180)) = box35034_11_gram56_run24 := by decide +kernel

private def box35034_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram56_run24.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a940))).map Grid.toRows)
private def box35034_11_gram56_run32 : Option (Grid 11) := box35034_11_gram56_run32Rows.map Grid.ofRows
private theorem box35034_11_gram56_run32_eq : (box35034_11_gram56_run24.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a940)) = box35034_11_gram56_run32 := by decide +kernel

private def box35034_11_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram56_run32.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6))).map Grid.toRows)
private def box35034_11_gram56_run40 : Option (Grid 11) := box35034_11_gram56_run40Rows.map Grid.ofRows
private theorem box35034_11_gram56_run40_eq : (box35034_11_gram56_run32.bind (run row35034Orientation.signs 8 0xa962a952a28182712130321032a721a792a6)) = box35034_11_gram56_run40 := by decide +kernel

private def box35034_11_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram56_run40.bind (run row35034Orientation.signs 1 0xa962))).map Grid.toRows)
private def box35034_11_gram56_run48 : Option (Grid 11) := box35034_11_gram56_run48Rows.map Grid.ofRows
private theorem box35034_11_gram56_run48_eq : (box35034_11_gram56_run40.bind (run row35034Orientation.signs 1 0xa962)) = box35034_11_gram56_run48 := by decide +kernel

private theorem box35034_11_gram56_run : box35034_11_gram55_left.bind (run row35034Orientation.signs 49 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180a475a375a17582735273a7819840a785a175857382715341403143713270a087a7854375957385738173807353717031) = box35034_11_gram56_run48 :=
  run_from_eq row35034Orientation.signs 8 41 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180a475a375a17582735273a7819840a785a175857382715341403143713270a087a7854375957385738173807353717031 box35034_11_gram56_run0_eq (run_from_eq row35034Orientation.signs 8 33 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180a475a375a17582735273a7819840a785a175857382715341403143713270a087 box35034_11_gram56_run8_eq (run_from_eq row35034Orientation.signs 8 25 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180a475a375a17582735273a7819840a785 box35034_11_gram56_run16_eq (run_from_eq row35034Orientation.signs 8 17 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180 box35034_11_gram56_run24_eq (run_from_eq row35034Orientation.signs 8 9 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a940 box35034_11_gram56_run32_eq (run_from_eq row35034Orientation.signs 8 1 0xa962a952a28182712130321032a721a792a6 box35034_11_gram56_run40_eq (box35034_11_gram56_run48_eq))))))

def box35034_11_gram56 : Tree 11 := .close 49 0xa962a952a28182712130321032a721a792a6a296a983a753a352a152a2969253a94095403210a285a475a084a781a4812180a475a375a17582735273a7819840a785a175857382715341403143713270a087a7854375957385738173807353717031
private theorem box35034_11_gram56_checked : box35034_11_gram56.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram56_run (by decide +kernel)

private def box35034_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram55_right.bind (run row35034Orientation.signs 8 0x218082733210218082733210a1752180a78585738273a75353413210437182712180437595738273817380739753537132717031))).map Grid.toRows)
private def box35034_11_gram57_run0 : Option (Grid 11) := box35034_11_gram57_run0Rows.map Grid.ofRows
private theorem box35034_11_gram57_run0_eq : (box35034_11_gram55_right.bind (run row35034Orientation.signs 8 0x218082733210218082733210a1752180a78585738273a75353413210437182712180437595738273817380739753537132717031)) = box35034_11_gram57_run0 := by decide +kernel

private def box35034_11_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram57_run0.bind (run row35034Orientation.signs 8 0x218082733210218082733210a1752180a78585738273a753534132104371827121804375))).map Grid.toRows)
private def box35034_11_gram57_run8 : Option (Grid 11) := box35034_11_gram57_run8Rows.map Grid.ofRows
private theorem box35034_11_gram57_run8_eq : (box35034_11_gram57_run0.bind (run row35034Orientation.signs 8 0x218082733210218082733210a1752180a78585738273a753534132104371827121804375)) = box35034_11_gram57_run8 := by decide +kernel

private def box35034_11_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram57_run8.bind (run row35034Orientation.signs 8 0x218082733210218082733210a1752180a7858573))).map Grid.toRows)
private def box35034_11_gram57_run16 : Option (Grid 11) := box35034_11_gram57_run16Rows.map Grid.ofRows
private theorem box35034_11_gram57_run16_eq : (box35034_11_gram57_run8.bind (run row35034Orientation.signs 8 0x218082733210218082733210a1752180a7858573)) = box35034_11_gram57_run16 := by decide +kernel

private def box35034_11_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram57_run16.bind (run row35034Orientation.signs 2 0x21808273))).map Grid.toRows)
private def box35034_11_gram57_run24 : Option (Grid 11) := box35034_11_gram57_run24Rows.map Grid.ofRows
private theorem box35034_11_gram57_run24_eq : (box35034_11_gram57_run16.bind (run row35034Orientation.signs 2 0x21808273)) = box35034_11_gram57_run24 := by decide +kernel

private theorem box35034_11_gram57_run : box35034_11_gram55_right.bind (run row35034Orientation.signs 26 0x218082733210218082733210a1752180a78585738273a75353413210437182712180437595738273817380739753537132717031) = box35034_11_gram57_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x218082733210218082733210a1752180a78585738273a75353413210437182712180437595738273817380739753537132717031 box35034_11_gram57_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x218082733210218082733210a1752180a78585738273a753534132104371827121804375 box35034_11_gram57_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x218082733210218082733210a1752180a7858573 box35034_11_gram57_run16_eq (box35034_11_gram57_run24_eq)))

private def box35034_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram57_run24 0 0 1 7 (-87089276379344) false).map Grid.toRows)
private def box35034_11_gram57_left : Option (Grid 11) := box35034_11_gram57_leftRows.map Grid.ofRows
private theorem box35034_11_gram57_left_eq : splitChild? row35034Orientation.signs box35034_11_gram57_run24 0 0 1 7 (-87089276379344) false = box35034_11_gram57_left := by decide +kernel

private def box35034_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram57_run24 0 0 1 7 (-87089276379344) true).map Grid.toRows)
private def box35034_11_gram57_right : Option (Grid 11) := box35034_11_gram57_rightRows.map Grid.ofRows
private theorem box35034_11_gram57_right_eq : splitChild? row35034Orientation.signs box35034_11_gram57_run24 0 0 1 7 (-87089276379344) true = box35034_11_gram57_right := by decide +kernel

private def box35034_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram57_left.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827152715341218097409540a785a175857382739173817380739143a781408184715471537143718271327170313210))).map Grid.toRows)
private def box35034_11_gram58_run0 : Option (Grid 11) := box35034_11_gram58_run0Rows.map Grid.ofRows
private theorem box35034_11_gram58_run0_eq : (box35034_11_gram57_left.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827152715341218097409540a785a175857382739173817380739143a781408184715471537143718271327170313210)) = box35034_11_gram58_run0 := by decide +kernel

private def box35034_11_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram58_run0.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827152715341218097409540a785a175857382739173817380739143a7814081))).map Grid.toRows)
private def box35034_11_gram58_run8 : Option (Grid 11) := box35034_11_gram58_run8Rows.map Grid.ofRows
private theorem box35034_11_gram58_run8_eq : (box35034_11_gram58_run0.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827152715341218097409540a785a175857382739173817380739143a7814081)) = box35034_11_gram58_run8 := by decide +kernel

private def box35034_11_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram58_run8.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827152715341218097409540a785a175))).map Grid.toRows)
private def box35034_11_gram58_run16 : Option (Grid 11) := box35034_11_gram58_run16Rows.map Grid.ofRows
private theorem box35034_11_gram58_run16_eq : (box35034_11_gram58_run8.bind (run row35034Orientation.signs 8 0x52a8a296857352739253a971827152715341218097409540a785a175)) = box35034_11_gram58_run16 := by decide +kernel

private def box35034_11_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram58_run16.bind (run row35034Orientation.signs 6 0x52a8a296857352739253a971))).map Grid.toRows)
private def box35034_11_gram58_run24 : Option (Grid 11) := box35034_11_gram58_run24Rows.map Grid.ofRows
private theorem box35034_11_gram58_run24_eq : (box35034_11_gram58_run16.bind (run row35034Orientation.signs 6 0x52a8a296857352739253a971)) = box35034_11_gram58_run24 := by decide +kernel

private theorem box35034_11_gram58_run : box35034_11_gram57_left.bind (run row35034Orientation.signs 30 0x52a8a296857352739253a971827152715341218097409540a785a175857382739173817380739143a781408184715471537143718271327170313210) = box35034_11_gram58_run24 :=
  run_from_eq row35034Orientation.signs 8 22 0x52a8a296857352739253a971827152715341218097409540a785a175857382739173817380739143a781408184715471537143718271327170313210 box35034_11_gram58_run0_eq (run_from_eq row35034Orientation.signs 8 14 0x52a8a296857352739253a971827152715341218097409540a785a175857382739173817380739143a7814081 box35034_11_gram58_run8_eq (run_from_eq row35034Orientation.signs 8 6 0x52a8a296857352739253a971827152715341218097409540a785a175 box35034_11_gram58_run16_eq (box35034_11_gram58_run24_eq)))

def box35034_11_gram58 : Tree 11 := .close 30 0x52a8a296857352739253a971827152715341218097409540a785a175857382739173817380739143a781408184715471537143718271327170313210
private theorem box35034_11_gram58_checked : box35034_11_gram58.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram58_run (by decide +kernel)

private def box35034_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram57_right.bind (run row35034Orientation.signs 8 0x52a8a2968573527392539543a97182715341218032709740a785a175857391434081847154715371437182717031))).map Grid.toRows)
private def box35034_11_gram59_run0 : Option (Grid 11) := box35034_11_gram59_run0Rows.map Grid.ofRows
private theorem box35034_11_gram59_run0_eq : (box35034_11_gram57_right.bind (run row35034Orientation.signs 8 0x52a8a2968573527392539543a97182715341218032709740a785a175857391434081847154715371437182717031)) = box35034_11_gram59_run0 := by decide +kernel

private def box35034_11_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram59_run0.bind (run row35034Orientation.signs 8 0x52a8a2968573527392539543a97182715341218032709740a785a1758573))).map Grid.toRows)
private def box35034_11_gram59_run8 : Option (Grid 11) := box35034_11_gram59_run8Rows.map Grid.ofRows
private theorem box35034_11_gram59_run8_eq : (box35034_11_gram59_run0.bind (run row35034Orientation.signs 8 0x52a8a2968573527392539543a97182715341218032709740a785a1758573)) = box35034_11_gram59_run8 := by decide +kernel

private def box35034_11_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram59_run8.bind (run row35034Orientation.signs 7 0x52a8a2968573527392539543a971))).map Grid.toRows)
private def box35034_11_gram59_run16 : Option (Grid 11) := box35034_11_gram59_run16Rows.map Grid.ofRows
private theorem box35034_11_gram59_run16_eq : (box35034_11_gram59_run8.bind (run row35034Orientation.signs 7 0x52a8a2968573527392539543a971)) = box35034_11_gram59_run16 := by decide +kernel

private theorem box35034_11_gram59_run : box35034_11_gram57_right.bind (run row35034Orientation.signs 23 0x52a8a2968573527392539543a97182715341218032709740a785a175857391434081847154715371437182717031) = box35034_11_gram59_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0x52a8a2968573527392539543a97182715341218032709740a785a175857391434081847154715371437182717031 box35034_11_gram59_run0_eq (run_from_eq row35034Orientation.signs 8 7 0x52a8a2968573527392539543a97182715341218032709740a785a1758573 box35034_11_gram59_run8_eq (box35034_11_gram59_run16_eq))

def box35034_11_gram59 : Tree 11 := .close 23 0x52a8a2968573527392539543a97182715341218032709740a785a175857391434081847154715371437182717031
private theorem box35034_11_gram59_checked : box35034_11_gram59.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram59_run (by decide +kernel)

def box35034_11_gram57 : Tree 11 := .split 26 0x218082733210218082733210a1752180a78585738273a75353413210437182712180437595738273817380739753537132717031 1 7 (-87089276379344) box35034_11_gram58 box35034_11_gram59
private theorem box35034_11_gram57_checked : box35034_11_gram57.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram57_run box35034_11_gram57_left_eq box35034_11_gram57_right_eq box35034_11_gram58_checked box35034_11_gram59_checked

def box35034_11_gram55 : Tree 11 := .split 2 0xa7815471 3 7 (87089276379343) box35034_11_gram56 box35034_11_gram57
private theorem box35034_11_gram55_checked : box35034_11_gram55.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram55_run box35034_11_gram55_left_eq box35034_11_gram55_right_eq box35034_11_gram56_checked box35034_11_gram57_checked

private def box35034_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram54_right.bind (run row35034Orientation.signs 8 0xa475a753a375a785857353414031437143755471))).map Grid.toRows)
private def box35034_11_gram60_run0 : Option (Grid 11) := box35034_11_gram60_run0Rows.map Grid.ofRows
private theorem box35034_11_gram60_run0_eq : (box35034_11_gram54_right.bind (run row35034Orientation.signs 8 0xa475a753a375a785857353414031437143755471)) = box35034_11_gram60_run0 := by decide +kernel

private def box35034_11_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram60_run0.bind (run row35034Orientation.signs 2 0xa475a753))).map Grid.toRows)
private def box35034_11_gram60_run8 : Option (Grid 11) := box35034_11_gram60_run8Rows.map Grid.ofRows
private theorem box35034_11_gram60_run8_eq : (box35034_11_gram60_run0.bind (run row35034Orientation.signs 2 0xa475a753)) = box35034_11_gram60_run8 := by decide +kernel

private theorem box35034_11_gram60_run : box35034_11_gram54_right.bind (run row35034Orientation.signs 10 0xa475a753a375a785857353414031437143755471) = box35034_11_gram60_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0xa475a753a375a785857353414031437143755471 box35034_11_gram60_run0_eq (box35034_11_gram60_run8_eq)

private def box35034_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram60_run8 0 0 3 7 (87089276379343) false).map Grid.toRows)
private def box35034_11_gram60_left : Option (Grid 11) := box35034_11_gram60_leftRows.map Grid.ofRows
private theorem box35034_11_gram60_left_eq : splitChild? row35034Orientation.signs box35034_11_gram60_run8 0 0 3 7 (87089276379343) false = box35034_11_gram60_left := by decide +kernel

private def box35034_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram60_run8 0 0 3 7 (87089276379343) true).map Grid.toRows)
private def box35034_11_gram60_right : Option (Grid 11) := box35034_11_gram60_rightRows.map Grid.ofRows
private theorem box35034_11_gram60_right_eq : splitChild? row35034Orientation.signs box35034_11_gram60_run8 0 0 3 7 (87089276379343) true = box35034_11_gram60_right := by decide +kernel

private def box35034_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram60_left.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352954092a6a296a2858573827352735073925353413270a94098409540a084a0838073507343717031))).map Grid.toRows)
private def box35034_11_gram61_run0 : Option (Grid 11) := box35034_11_gram61_run0Rows.map Grid.ofRows
private theorem box35034_11_gram61_run0_eq : (box35034_11_gram60_left.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352954092a6a296a2858573827352735073925353413270a94098409540a084a0838073507343717031)) = box35034_11_gram61_run0 := by decide +kernel

private def box35034_11_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram61_run0.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352954092a6a296a2858573827352735073925353413270a940))).map Grid.toRows)
private def box35034_11_gram61_run8 : Option (Grid 11) := box35034_11_gram61_run8Rows.map Grid.ofRows
private theorem box35034_11_gram61_run8_eq : (box35034_11_gram61_run0.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352954092a6a296a2858573827352735073925353413270a940)) = box35034_11_gram61_run8 := by decide +kernel

private def box35034_11_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram61_run8.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352954092a6a296a285))).map Grid.toRows)
private def box35034_11_gram61_run16 : Option (Grid 11) := box35034_11_gram61_run16Rows.map Grid.ofRows
private theorem box35034_11_gram61_run16_eq : (box35034_11_gram61_run8.bind (run row35034Orientation.signs 8 0xa296a9839253a962a352954092a6a296a285)) = box35034_11_gram61_run16 := by decide +kernel

private def box35034_11_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram61_run16.bind (run row35034Orientation.signs 1 0xa296))).map Grid.toRows)
private def box35034_11_gram61_run24 : Option (Grid 11) := box35034_11_gram61_run24Rows.map Grid.ofRows
private theorem box35034_11_gram61_run24_eq : (box35034_11_gram61_run16.bind (run row35034Orientation.signs 1 0xa296)) = box35034_11_gram61_run24 := by decide +kernel

private theorem box35034_11_gram61_run : box35034_11_gram60_left.bind (run row35034Orientation.signs 25 0xa296a9839253a962a352954092a6a296a2858573827352735073925353413270a94098409540a084a0838073507343717031) = box35034_11_gram61_run24 :=
  run_from_eq row35034Orientation.signs 8 17 0xa296a9839253a962a352954092a6a296a2858573827352735073925353413270a94098409540a084a0838073507343717031 box35034_11_gram61_run0_eq (run_from_eq row35034Orientation.signs 8 9 0xa296a9839253a962a352954092a6a296a2858573827352735073925353413270a940 box35034_11_gram61_run8_eq (run_from_eq row35034Orientation.signs 8 1 0xa296a9839253a962a352954092a6a296a285 box35034_11_gram61_run16_eq (box35034_11_gram61_run24_eq)))

def box35034_11_gram61 : Tree 11 := .close 25 0xa296a9839253a962a352954092a6a296a2858573827352735073925353413270a94098409540a084a0838073507343717031
private theorem box35034_11_gram61_checked : box35034_11_gram61.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram61_run (by decide +kernel)

private def box35034_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram60_right.bind (run row35034Orientation.signs 8 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a3528271218098409540a296a78585735073925382715341403121803270a9409540a475a084a0838273817380735073a75343717031))).map Grid.toRows)
private def box35034_11_gram62_run0 : Option (Grid 11) := box35034_11_gram62_run0Rows.map Grid.ofRows
private theorem box35034_11_gram62_run0_eq : (box35034_11_gram60_right.bind (run row35034Orientation.signs 8 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a3528271218098409540a296a78585735073925382715341403121803270a9409540a475a084a0838273817380735073a75343717031)) = box35034_11_gram62_run0 := by decide +kernel

private def box35034_11_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram62_run0.bind (run row35034Orientation.signs 8 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a3528271218098409540a296a78585735073925382715341403121803270a9409540a475a084))).map Grid.toRows)
private def box35034_11_gram62_run8 : Option (Grid 11) := box35034_11_gram62_run8Rows.map Grid.ofRows
private theorem box35034_11_gram62_run8_eq : (box35034_11_gram62_run0.bind (run row35034Orientation.signs 8 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a3528271218098409540a296a78585735073925382715341403121803270a9409540a475a084)) = box35034_11_gram62_run8 := by decide +kernel

private def box35034_11_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram62_run8.bind (run row35034Orientation.signs 8 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a3528271218098409540a296a7858573507392538271))).map Grid.toRows)
private def box35034_11_gram62_run16 : Option (Grid 11) := box35034_11_gram62_run16Rows.map Grid.ofRows
private theorem box35034_11_gram62_run16_eq : (box35034_11_gram62_run8.bind (run row35034Orientation.signs 8 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a3528271218098409540a296a7858573507392538271)) = box35034_11_gram62_run16 := by decide +kernel

private def box35034_11_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram62_run16.bind (run row35034Orientation.signs 8 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a35282712180))).map Grid.toRows)
private def box35034_11_gram62_run24 : Option (Grid 11) := box35034_11_gram62_run24Rows.map Grid.ofRows
private theorem box35034_11_gram62_run24_eq : (box35034_11_gram62_run16.bind (run row35034Orientation.signs 8 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a35282712180)) = box35034_11_gram62_run24 := by decide +kernel

private def box35034_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram62_run24.bind (run row35034Orientation.signs 8 0xa287a29682a5a983a783a753a962a352a38792a6))).map Grid.toRows)
private def box35034_11_gram62_run32 : Option (Grid 11) := box35034_11_gram62_run32Rows.map Grid.ofRows
private theorem box35034_11_gram62_run32_eq : (box35034_11_gram62_run24.bind (run row35034Orientation.signs 8 0xa287a29682a5a983a783a753a962a352a38792a6)) = box35034_11_gram62_run32 := by decide +kernel

private def box35034_11_gram62_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram62_run32.bind (run row35034Orientation.signs 2 0xa287a296))).map Grid.toRows)
private def box35034_11_gram62_run40 : Option (Grid 11) := box35034_11_gram62_run40Rows.map Grid.ofRows
private theorem box35034_11_gram62_run40_eq : (box35034_11_gram62_run32.bind (run row35034Orientation.signs 2 0xa287a296)) = box35034_11_gram62_run40 := by decide +kernel

private theorem box35034_11_gram62_run : box35034_11_gram60_right.bind (run row35034Orientation.signs 42 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a3528271218098409540a296a78585735073925382715341403121803270a9409540a475a084a0838273817380735073a75343717031) = box35034_11_gram62_run40 :=
  run_from_eq row35034Orientation.signs 8 34 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a3528271218098409540a296a78585735073925382715341403121803270a9409540a475a084a0838273817380735073a75343717031 box35034_11_gram62_run0_eq (run_from_eq row35034Orientation.signs 8 26 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a3528271218098409540a296a78585735073925382715341403121803270a9409540a475a084 box35034_11_gram62_run8_eq (run_from_eq row35034Orientation.signs 8 18 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a3528271218098409540a296a7858573507392538271 box35034_11_gram62_run16_eq (run_from_eq row35034Orientation.signs 8 10 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a35282712180 box35034_11_gram62_run24_eq (run_from_eq row35034Orientation.signs 8 2 0xa287a29682a5a983a783a753a962a352a38792a6 box35034_11_gram62_run32_eq (box35034_11_gram62_run40_eq)))))

def box35034_11_gram62 : Tree 11 := .close 42 0xa287a29682a5a983a783a753a962a352a38792a6a296a285a983a7539253a3528271218098409540a296a78585735073925382715341403121803270a9409540a475a084a0838273817380735073a75343717031
private theorem box35034_11_gram62_checked : box35034_11_gram62.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram62_run (by decide +kernel)

def box35034_11_gram60 : Tree 11 := .split 10 0xa475a753a375a785857353414031437143755471 3 7 (87089276379343) box35034_11_gram61 box35034_11_gram62
private theorem box35034_11_gram60_checked : box35034_11_gram60.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram60_run box35034_11_gram60_left_eq box35034_11_gram60_right_eq box35034_11_gram61_checked box35034_11_gram62_checked

def box35034_11_gram54 : Tree 11 := .split 0 0x0 1 7 (-74612961007905) box35034_11_gram55 box35034_11_gram60
private theorem box35034_11_gram54_checked : box35034_11_gram54.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram54_run box35034_11_gram54_left_eq box35034_11_gram54_right_eq box35034_11_gram55_checked box35034_11_gram60_checked

def box35034_11_gram46 : Tree 11 := .split 0 0x0 3 7 (74612961007904) box35034_11_gram47 box35034_11_gram54
private theorem box35034_11_gram46_checked : box35034_11_gram46.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram46_run box35034_11_gram46_left_eq box35034_11_gram46_right_eq box35034_11_gram47_checked box35034_11_gram54_checked

def box35034_11_gram32 : Tree 11 := .split 1 0x8541 3 7 (49660330265026) box35034_11_gram33 box35034_11_gram46
private theorem box35034_11_gram32_checked : box35034_11_gram32.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram32_run box35034_11_gram32_left_eq box35034_11_gram32_right_eq box35034_11_gram33_checked box35034_11_gram46_checked

private def box35034_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram31_right.bind (run row35034Orientation.signs 8 0xa785a4754375a1757154a7817381857154715071a785a175715485715471a7857154857154718541703171545471))).map Grid.toRows)
private def box35034_11_gram63_run0 : Option (Grid 11) := box35034_11_gram63_run0Rows.map Grid.ofRows
private theorem box35034_11_gram63_run0_eq : (box35034_11_gram31_right.bind (run row35034Orientation.signs 8 0xa785a4754375a1757154a7817381857154715071a785a175715485715471a7857154857154718541703171545471)) = box35034_11_gram63_run0 := by decide +kernel

private def box35034_11_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram63_run0.bind (run row35034Orientation.signs 8 0xa785a4754375a1757154a7817381857154715071a785a175715485715471))).map Grid.toRows)
private def box35034_11_gram63_run8 : Option (Grid 11) := box35034_11_gram63_run8Rows.map Grid.ofRows
private theorem box35034_11_gram63_run8_eq : (box35034_11_gram63_run0.bind (run row35034Orientation.signs 8 0xa785a4754375a1757154a7817381857154715071a785a175715485715471)) = box35034_11_gram63_run8 := by decide +kernel

private def box35034_11_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram63_run8.bind (run row35034Orientation.signs 7 0xa785a4754375a1757154a7817381))).map Grid.toRows)
private def box35034_11_gram63_run16 : Option (Grid 11) := box35034_11_gram63_run16Rows.map Grid.ofRows
private theorem box35034_11_gram63_run16_eq : (box35034_11_gram63_run8.bind (run row35034Orientation.signs 7 0xa785a4754375a1757154a7817381)) = box35034_11_gram63_run16 := by decide +kernel

private theorem box35034_11_gram63_run : box35034_11_gram31_right.bind (run row35034Orientation.signs 23 0xa785a4754375a1757154a7817381857154715071a785a175715485715471a7857154857154718541703171545471) = box35034_11_gram63_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0xa785a4754375a1757154a7817381857154715071a785a175715485715471a7857154857154718541703171545471 box35034_11_gram63_run0_eq (run_from_eq row35034Orientation.signs 8 7 0xa785a4754375a1757154a7817381857154715071a785a175715485715471 box35034_11_gram63_run8_eq (box35034_11_gram63_run16_eq))

private def box35034_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram63_run16 0 0 3 7 (51093660301075) false).map Grid.toRows)
private def box35034_11_gram63_left : Option (Grid 11) := box35034_11_gram63_leftRows.map Grid.ofRows
private theorem box35034_11_gram63_left_eq : splitChild? row35034Orientation.signs box35034_11_gram63_run16 0 0 3 7 (51093660301075) false = box35034_11_gram63_left := by decide +kernel

private def box35034_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram63_run16 0 0 3 7 (51093660301075) true).map Grid.toRows)
private def box35034_11_gram63_right : Option (Grid 11) := box35034_11_gram63_rightRows.map Grid.ofRows
private theorem box35034_11_gram63_right_eq : splitChild? row35034Orientation.signs box35034_11_gram63_run16 0 0 3 7 (51093660301075) true = box35034_11_gram63_right := by decide +kernel

private def box35034_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram63_left.bind (run row35034Orientation.signs 8 0x92a6a285527392538271a9509540213032105087a08421738073905353715071a051703132509540))).map Grid.toRows)
private def box35034_11_gram64_run0 : Option (Grid 11) := box35034_11_gram64_run0Rows.map Grid.ofRows
private theorem box35034_11_gram64_run0_eq : (box35034_11_gram63_left.bind (run row35034Orientation.signs 8 0x92a6a285527392538271a9509540213032105087a08421738073905353715071a051703132509540)) = box35034_11_gram64_run0 := by decide +kernel

private def box35034_11_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram64_run0.bind (run row35034Orientation.signs 8 0x92a6a285527392538271a9509540213032105087a0842173))).map Grid.toRows)
private def box35034_11_gram64_run8 : Option (Grid 11) := box35034_11_gram64_run8Rows.map Grid.ofRows
private theorem box35034_11_gram64_run8_eq : (box35034_11_gram64_run0.bind (run row35034Orientation.signs 8 0x92a6a285527392538271a9509540213032105087a0842173)) = box35034_11_gram64_run8 := by decide +kernel

private def box35034_11_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram64_run8.bind (run row35034Orientation.signs 4 0x92a6a28552739253))).map Grid.toRows)
private def box35034_11_gram64_run16 : Option (Grid 11) := box35034_11_gram64_run16Rows.map Grid.ofRows
private theorem box35034_11_gram64_run16_eq : (box35034_11_gram64_run8.bind (run row35034Orientation.signs 4 0x92a6a28552739253)) = box35034_11_gram64_run16 := by decide +kernel

private theorem box35034_11_gram64_run : box35034_11_gram63_left.bind (run row35034Orientation.signs 20 0x92a6a285527392538271a9509540213032105087a08421738073905353715071a051703132509540) = box35034_11_gram64_run16 :=
  run_from_eq row35034Orientation.signs 8 12 0x92a6a285527392538271a9509540213032105087a08421738073905353715071a051703132509540 box35034_11_gram64_run0_eq (run_from_eq row35034Orientation.signs 8 4 0x92a6a285527392538271a9509540213032105087a0842173 box35034_11_gram64_run8_eq (box35034_11_gram64_run16_eq))

def box35034_11_gram64 : Tree 11 := .close 20 0x92a6a285527392538271a9509540213032105087a08421738073905353715071a051703132509540
private theorem box35034_11_gram64_checked : box35034_11_gram64.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram64_run (by decide +kernel)

private def box35034_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram63_right.bind (run row35034Orientation.signs 8 0x85a2a296a983a352827198402130a29692539053534140313250a9409540a475a0848073a781847143715071a0517031))).map Grid.toRows)
private def box35034_11_gram65_run0 : Option (Grid 11) := box35034_11_gram65_run0Rows.map Grid.ofRows
private theorem box35034_11_gram65_run0_eq : (box35034_11_gram63_right.bind (run row35034Orientation.signs 8 0x85a2a296a983a352827198402130a29692539053534140313250a9409540a475a0848073a781847143715071a0517031)) = box35034_11_gram65_run0 := by decide +kernel

private def box35034_11_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram65_run0.bind (run row35034Orientation.signs 8 0x85a2a296a983a352827198402130a29692539053534140313250a9409540a475))).map Grid.toRows)
private def box35034_11_gram65_run8 : Option (Grid 11) := box35034_11_gram65_run8Rows.map Grid.ofRows
private theorem box35034_11_gram65_run8_eq : (box35034_11_gram65_run0.bind (run row35034Orientation.signs 8 0x85a2a296a983a352827198402130a29692539053534140313250a9409540a475)) = box35034_11_gram65_run8 := by decide +kernel

private def box35034_11_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram65_run8.bind (run row35034Orientation.signs 8 0x85a2a296a983a352827198402130a296))).map Grid.toRows)
private def box35034_11_gram65_run16 : Option (Grid 11) := box35034_11_gram65_run16Rows.map Grid.ofRows
private theorem box35034_11_gram65_run16_eq : (box35034_11_gram65_run8.bind (run row35034Orientation.signs 8 0x85a2a296a983a352827198402130a296)) = box35034_11_gram65_run16 := by decide +kernel

private theorem box35034_11_gram65_run : box35034_11_gram63_right.bind (run row35034Orientation.signs 24 0x85a2a296a983a352827198402130a29692539053534140313250a9409540a475a0848073a781847143715071a0517031) = box35034_11_gram65_run16 :=
  run_from_eq row35034Orientation.signs 8 16 0x85a2a296a983a352827198402130a29692539053534140313250a9409540a475a0848073a781847143715071a0517031 box35034_11_gram65_run0_eq (run_from_eq row35034Orientation.signs 8 8 0x85a2a296a983a352827198402130a29692539053534140313250a9409540a475 box35034_11_gram65_run8_eq (box35034_11_gram65_run16_eq))

def box35034_11_gram65 : Tree 11 := .close 24 0x85a2a296a983a352827198402130a29692539053534140313250a9409540a475a0848073a781847143715071a0517031
private theorem box35034_11_gram65_checked : box35034_11_gram65.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram65_run (by decide +kernel)

def box35034_11_gram63 : Tree 11 := .split 23 0xa785a4754375a1757154a7817381857154715071a785a175715485715471a7857154857154718541703171545471 3 7 (51093660301075) box35034_11_gram64 box35034_11_gram65
private theorem box35034_11_gram63_checked : box35034_11_gram63.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram63_run box35034_11_gram63_left_eq box35034_11_gram63_right_eq box35034_11_gram64_checked box35034_11_gram65_checked

def box35034_11_gram31 : Tree 11 := .split 0 0x0 1 7 (-49660330265027) box35034_11_gram32 box35034_11_gram63
private theorem box35034_11_gram31_checked : box35034_11_gram31.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram31_run box35034_11_gram31_left_eq box35034_11_gram31_right_eq box35034_11_gram32_checked box35034_11_gram63_checked

private theorem box35034_11_gram66_run : box35034_11_gram30_right.bind (run row35034Orientation.signs 0 0x0) = box35034_11_gram30_right :=
  run_from_zero row35034Orientation.signs 0 box35034_11_gram30_right

private def box35034_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram30_right 0 0 1 7 (-49660330265027) false).map Grid.toRows)
private def box35034_11_gram66_left : Option (Grid 11) := box35034_11_gram66_leftRows.map Grid.ofRows
private theorem box35034_11_gram66_left_eq : splitChild? row35034Orientation.signs box35034_11_gram30_right 0 0 1 7 (-49660330265027) false = box35034_11_gram66_left := by decide +kernel

private def box35034_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram30_right 0 0 1 7 (-49660330265027) true).map Grid.toRows)
private def box35034_11_gram66_right : Option (Grid 11) := box35034_11_gram66_rightRows.map Grid.ofRows
private theorem box35034_11_gram66_right_eq : splitChild? row35034Orientation.signs box35034_11_gram30_right 0 0 1 7 (-49660330265027) true = box35034_11_gram66_right := by decide +kernel

private def box35034_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram66_left.bind (run row35034Orientation.signs 1 0x8541))).map Grid.toRows)
private def box35034_11_gram67_run0 : Option (Grid 11) := box35034_11_gram67_run0Rows.map Grid.ofRows
private theorem box35034_11_gram67_run0_eq : (box35034_11_gram66_left.bind (run row35034Orientation.signs 1 0x8541)) = box35034_11_gram67_run0 := by decide +kernel

private theorem box35034_11_gram67_run : box35034_11_gram66_left.bind (run row35034Orientation.signs 1 0x8541) = box35034_11_gram67_run0 :=
  box35034_11_gram67_run0_eq

private def box35034_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram67_run0 0 0 3 7 (149470853236539) false).map Grid.toRows)
private def box35034_11_gram67_left : Option (Grid 11) := box35034_11_gram67_leftRows.map Grid.ofRows
private theorem box35034_11_gram67_left_eq : splitChild? row35034Orientation.signs box35034_11_gram67_run0 0 0 3 7 (149470853236539) false = box35034_11_gram67_left := by decide +kernel

private def box35034_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram67_run0 0 0 3 7 (149470853236539) true).map Grid.toRows)
private def box35034_11_gram67_right : Option (Grid 11) := box35034_11_gram67_rightRows.map Grid.ofRows
private theorem box35034_11_gram67_right_eq : splitChild? row35034Orientation.signs box35034_11_gram67_run0 0 0 3 7 (149470853236539) true = box35034_11_gram67_right := by decide +kernel

private theorem box35034_11_gram68_run : box35034_11_gram67_left.bind (run row35034Orientation.signs 0 0x0) = box35034_11_gram67_left :=
  run_from_zero row35034Orientation.signs 0 box35034_11_gram67_left

private def box35034_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram67_left 0 0 1 7 (-74612961007905) false).map Grid.toRows)
private def box35034_11_gram68_left : Option (Grid 11) := box35034_11_gram68_leftRows.map Grid.ofRows
private theorem box35034_11_gram68_left_eq : splitChild? row35034Orientation.signs box35034_11_gram67_left 0 0 1 7 (-74612961007905) false = box35034_11_gram68_left := by decide +kernel

private def box35034_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram67_left 0 0 1 7 (-74612961007905) true).map Grid.toRows)
private def box35034_11_gram68_right : Option (Grid 11) := box35034_11_gram68_rightRows.map Grid.ofRows
private theorem box35034_11_gram68_right_eq : splitChild? row35034Orientation.signs box35034_11_gram67_left 0 0 1 7 (-74612961007905) true = box35034_11_gram68_right := by decide +kernel

private def box35034_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram68_left.bind (run row35034Orientation.signs 8 0x32107032984095402130321080732130a78585715471827132717031))).map Grid.toRows)
private def box35034_11_gram69_run0 : Option (Grid 11) := box35034_11_gram69_run0Rows.map Grid.ofRows
private theorem box35034_11_gram69_run0_eq : (box35034_11_gram68_left.bind (run row35034Orientation.signs 8 0x32107032984095402130321080732130a78585715471827132717031)) = box35034_11_gram69_run0 := by decide +kernel

private def box35034_11_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram69_run0.bind (run row35034Orientation.signs 6 0x321070329840954021303210))).map Grid.toRows)
private def box35034_11_gram69_run8 : Option (Grid 11) := box35034_11_gram69_run8Rows.map Grid.ofRows
private theorem box35034_11_gram69_run8_eq : (box35034_11_gram69_run0.bind (run row35034Orientation.signs 6 0x321070329840954021303210)) = box35034_11_gram69_run8 := by decide +kernel

private theorem box35034_11_gram69_run : box35034_11_gram68_left.bind (run row35034Orientation.signs 14 0x32107032984095402130321080732130a78585715471827132717031) = box35034_11_gram69_run8 :=
  run_from_eq row35034Orientation.signs 8 6 0x32107032984095402130321080732130a78585715471827132717031 box35034_11_gram69_run0_eq (box35034_11_gram69_run8_eq)

private def box35034_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram69_run8 0 0 3 7 (124518222493661) false).map Grid.toRows)
private def box35034_11_gram69_left : Option (Grid 11) := box35034_11_gram69_leftRows.map Grid.ofRows
private theorem box35034_11_gram69_left_eq : splitChild? row35034Orientation.signs box35034_11_gram69_run8 0 0 3 7 (124518222493661) false = box35034_11_gram69_left := by decide +kernel

private def box35034_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram69_run8 0 0 3 7 (124518222493661) true).map Grid.toRows)
private def box35034_11_gram69_right : Option (Grid 11) := box35034_11_gram69_rightRows.map Grid.ofRows
private theorem box35034_11_gram69_right_eq : splitChild? row35034Orientation.signs box35034_11_gram69_run8 0 0 3 7 (124518222493661) true = box35034_11_gram69_right := by decide +kernel

private def box35034_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram69_left.bind (run row35034Orientation.signs 5 0x408195738073a7537031))).map Grid.toRows)
private def box35034_11_gram70_run0 : Option (Grid 11) := box35034_11_gram70_run0Rows.map Grid.ofRows
private theorem box35034_11_gram70_run0_eq : (box35034_11_gram69_left.bind (run row35034Orientation.signs 5 0x408195738073a7537031)) = box35034_11_gram70_run0 := by decide +kernel

private theorem box35034_11_gram70_run : box35034_11_gram69_left.bind (run row35034Orientation.signs 5 0x408195738073a7537031) = box35034_11_gram70_run0 :=
  box35034_11_gram70_run0_eq

private def box35034_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram70_run0 0 0 1 7 (-87089276379344) false).map Grid.toRows)
private def box35034_11_gram70_left : Option (Grid 11) := box35034_11_gram70_leftRows.map Grid.ofRows
private theorem box35034_11_gram70_left_eq : splitChild? row35034Orientation.signs box35034_11_gram70_run0 0 0 1 7 (-87089276379344) false = box35034_11_gram70_left := by decide +kernel

private def box35034_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram70_run0 0 0 1 7 (-87089276379344) true).map Grid.toRows)
private def box35034_11_gram70_right : Option (Grid 11) := box35034_11_gram70_rightRows.map Grid.ofRows
private theorem box35034_11_gram70_right_eq : splitChild? row35034Orientation.signs box35034_11_gram70_run0 0 0 1 7 (-87089276379344) true = box35034_11_gram70_right := by decide +kernel

private def box35034_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram70_left.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a281527153219840954021303210a296928392538132a971827140515321974095402130a785a175917482739173504385715471437132717031))).map Grid.toRows)
private def box35034_11_gram71_run0 : Option (Grid 11) := box35034_11_gram71_run0Rows.map Grid.ofRows
private theorem box35034_11_gram71_run0_eq : (box35034_11_gram70_left.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a281527153219840954021303210a296928392538132a971827140515321974095402130a785a175917482739173504385715471437132717031)) = box35034_11_gram71_run0 := by decide +kernel

private def box35034_11_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram71_run0.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a281527153219840954021303210a296928392538132a971827140515321974095402130a785a1759174))).map Grid.toRows)
private def box35034_11_gram71_run8 : Option (Grid 11) := box35034_11_gram71_run8Rows.map Grid.ofRows
private theorem box35034_11_gram71_run8_eq : (box35034_11_gram71_run0.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a281527153219840954021303210a296928392538132a971827140515321974095402130a785a1759174)) = box35034_11_gram71_run8 := by decide +kernel

private def box35034_11_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram71_run8.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a281527153219840954021303210a296928392538132a9718271))).map Grid.toRows)
private def box35034_11_gram71_run16 : Option (Grid 11) := box35034_11_gram71_run16Rows.map Grid.ofRows
private theorem box35034_11_gram71_run16_eq : (box35034_11_gram71_run8.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a281527153219840954021303210a296928392538132a9718271)) = box35034_11_gram71_run16 := by decide +kernel

private def box35034_11_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram71_run16.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271532198409540))).map Grid.toRows)
private def box35034_11_gram71_run24 : Option (Grid 11) := box35034_11_gram71_run24Rows.map Grid.ofRows
private theorem box35034_11_gram71_run24_eq : (box35034_11_gram71_run16.bind (run row35034Orientation.signs 8 0x92a5a2959265a983925365a2a962a352a2815271532198409540)) = box35034_11_gram71_run24 := by decide +kernel

private def box35034_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram71_run24.bind (run row35034Orientation.signs 5 0x92a5a2959265a9839253))).map Grid.toRows)
private def box35034_11_gram71_run32 : Option (Grid 11) := box35034_11_gram71_run32Rows.map Grid.ofRows
private theorem box35034_11_gram71_run32_eq : (box35034_11_gram71_run24.bind (run row35034Orientation.signs 5 0x92a5a2959265a9839253)) = box35034_11_gram71_run32 := by decide +kernel

private theorem box35034_11_gram71_run : box35034_11_gram70_left.bind (run row35034Orientation.signs 37 0x92a5a2959265a983925365a2a962a352a281527153219840954021303210a296928392538132a971827140515321974095402130a785a175917482739173504385715471437132717031) = box35034_11_gram71_run32 :=
  run_from_eq row35034Orientation.signs 8 29 0x92a5a2959265a983925365a2a962a352a281527153219840954021303210a296928392538132a971827140515321974095402130a785a175917482739173504385715471437132717031 box35034_11_gram71_run0_eq (run_from_eq row35034Orientation.signs 8 21 0x92a5a2959265a983925365a2a962a352a281527153219840954021303210a296928392538132a971827140515321974095402130a785a1759174 box35034_11_gram71_run8_eq (run_from_eq row35034Orientation.signs 8 13 0x92a5a2959265a983925365a2a962a352a281527153219840954021303210a296928392538132a9718271 box35034_11_gram71_run16_eq (run_from_eq row35034Orientation.signs 8 5 0x92a5a2959265a983925365a2a962a352a2815271532198409540 box35034_11_gram71_run24_eq (box35034_11_gram71_run32_eq))))

def box35034_11_gram71 : Tree 11 := .close 37 0x92a5a2959265a983925365a2a962a352a281527153219840954021303210a296928392538132a971827140515321974095402130a785a175917482739173504385715471437132717031
private theorem box35034_11_gram71_checked : box35034_11_gram71.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram70_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram71_run (by decide +kernel)

private def box35034_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram70_right.bind (run row35034Orientation.signs 8 0x32104051532195402130504354714371))).map Grid.toRows)
private def box35034_11_gram72_run0 : Option (Grid 11) := box35034_11_gram72_run0Rows.map Grid.ofRows
private theorem box35034_11_gram72_run0_eq : (box35034_11_gram70_right.bind (run row35034Orientation.signs 8 0x32104051532195402130504354714371)) = box35034_11_gram72_run0 := by decide +kernel

private theorem box35034_11_gram72_run : box35034_11_gram70_right.bind (run row35034Orientation.signs 8 0x32104051532195402130504354714371) = box35034_11_gram72_run0 :=
  box35034_11_gram72_run0_eq

private def box35034_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram72_run0 0 0 3 7 (112041907122222) false).map Grid.toRows)
private def box35034_11_gram72_left : Option (Grid 11) := box35034_11_gram72_leftRows.map Grid.ofRows
private theorem box35034_11_gram72_left_eq : splitChild? row35034Orientation.signs box35034_11_gram72_run0 0 0 3 7 (112041907122222) false = box35034_11_gram72_left := by decide +kernel

private def box35034_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram72_run0 0 0 3 7 (112041907122222) true).map Grid.toRows)
private def box35034_11_gram72_right : Option (Grid 11) := box35034_11_gram72_rightRows.map Grid.ofRows
private theorem box35034_11_gram72_right_eq : splitChild? row35034Orientation.signs box35034_11_gram72_run0 0 0 3 7 (112041907122222) true = box35034_11_gram72_right := by decide +kernel

private def box35034_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram72_left.bind (run row35034Orientation.signs 8 0x85a25271218052a8a29685739253a281a97182715271534121809740a785a1759573857382739173817380739143537143717031))).map Grid.toRows)
private def box35034_11_gram73_run0 : Option (Grid 11) := box35034_11_gram73_run0Rows.map Grid.ofRows
private theorem box35034_11_gram73_run0_eq : (box35034_11_gram72_left.bind (run row35034Orientation.signs 8 0x85a25271218052a8a29685739253a281a97182715271534121809740a785a1759573857382739173817380739143537143717031)) = box35034_11_gram73_run0 := by decide +kernel

private def box35034_11_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram73_run0.bind (run row35034Orientation.signs 8 0x85a25271218052a8a29685739253a281a97182715271534121809740a785a17595738573))).map Grid.toRows)
private def box35034_11_gram73_run8 : Option (Grid 11) := box35034_11_gram73_run8Rows.map Grid.ofRows
private theorem box35034_11_gram73_run8_eq : (box35034_11_gram73_run0.bind (run row35034Orientation.signs 8 0x85a25271218052a8a29685739253a281a97182715271534121809740a785a17595738573)) = box35034_11_gram73_run8 := by decide +kernel

private def box35034_11_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram73_run8.bind (run row35034Orientation.signs 8 0x85a25271218052a8a29685739253a281a9718271))).map Grid.toRows)
private def box35034_11_gram73_run16 : Option (Grid 11) := box35034_11_gram73_run16Rows.map Grid.ofRows
private theorem box35034_11_gram73_run16_eq : (box35034_11_gram73_run8.bind (run row35034Orientation.signs 8 0x85a25271218052a8a29685739253a281a9718271)) = box35034_11_gram73_run16 := by decide +kernel

private def box35034_11_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram73_run16.bind (run row35034Orientation.signs 2 0x85a25271))).map Grid.toRows)
private def box35034_11_gram73_run24 : Option (Grid 11) := box35034_11_gram73_run24Rows.map Grid.ofRows
private theorem box35034_11_gram73_run24_eq : (box35034_11_gram73_run16.bind (run row35034Orientation.signs 2 0x85a25271)) = box35034_11_gram73_run24 := by decide +kernel

private theorem box35034_11_gram73_run : box35034_11_gram72_left.bind (run row35034Orientation.signs 26 0x85a25271218052a8a29685739253a281a97182715271534121809740a785a1759573857382739173817380739143537143717031) = box35034_11_gram73_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x85a25271218052a8a29685739253a281a97182715271534121809740a785a1759573857382739173817380739143537143717031 box35034_11_gram73_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x85a25271218052a8a29685739253a281a97182715271534121809740a785a17595738573 box35034_11_gram73_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x85a25271218052a8a29685739253a281a9718271 box35034_11_gram73_run16_eq (box35034_11_gram73_run24_eq)))

def box35034_11_gram73 : Tree 11 := .close 26 0x85a25271218052a8a29685739253a281a97182715271534121809740a785a1759573857382739173817380739143537143717031
private theorem box35034_11_gram73_checked : box35034_11_gram73.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram73_run (by decide +kernel)

private def box35034_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram72_right.bind (run row35034Orientation.signs 8 0x52a8a296a975a971527197402130a785a17592839573857382739173a75332717031))).map Grid.toRows)
private def box35034_11_gram74_run0 : Option (Grid 11) := box35034_11_gram74_run0Rows.map Grid.ofRows
private theorem box35034_11_gram74_run0_eq : (box35034_11_gram72_right.bind (run row35034Orientation.signs 8 0x52a8a296a975a971527197402130a785a17592839573857382739173a75332717031)) = box35034_11_gram74_run0 := by decide +kernel

private def box35034_11_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram74_run0.bind (run row35034Orientation.signs 8 0x52a8a296a975a971527197402130a785a175))).map Grid.toRows)
private def box35034_11_gram74_run8 : Option (Grid 11) := box35034_11_gram74_run8Rows.map Grid.ofRows
private theorem box35034_11_gram74_run8_eq : (box35034_11_gram74_run0.bind (run row35034Orientation.signs 8 0x52a8a296a975a971527197402130a785a175)) = box35034_11_gram74_run8 := by decide +kernel

private def box35034_11_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram74_run8.bind (run row35034Orientation.signs 1 0x52a8))).map Grid.toRows)
private def box35034_11_gram74_run16 : Option (Grid 11) := box35034_11_gram74_run16Rows.map Grid.ofRows
private theorem box35034_11_gram74_run16_eq : (box35034_11_gram74_run8.bind (run row35034Orientation.signs 1 0x52a8)) = box35034_11_gram74_run16 := by decide +kernel

private theorem box35034_11_gram74_run : box35034_11_gram72_right.bind (run row35034Orientation.signs 17 0x52a8a296a975a971527197402130a785a17592839573857382739173a75332717031) = box35034_11_gram74_run16 :=
  run_from_eq row35034Orientation.signs 8 9 0x52a8a296a975a971527197402130a785a17592839573857382739173a75332717031 box35034_11_gram74_run0_eq (run_from_eq row35034Orientation.signs 8 1 0x52a8a296a975a971527197402130a785a175 box35034_11_gram74_run8_eq (box35034_11_gram74_run16_eq))

def box35034_11_gram74 : Tree 11 := .close 17 0x52a8a296a975a971527197402130a785a17592839573857382739173a75332717031
private theorem box35034_11_gram74_checked : box35034_11_gram74.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram74_run (by decide +kernel)

def box35034_11_gram72 : Tree 11 := .split 8 0x32104051532195402130504354714371 3 7 (112041907122222) box35034_11_gram73 box35034_11_gram74
private theorem box35034_11_gram72_checked : box35034_11_gram72.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram70_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram72_run box35034_11_gram72_left_eq box35034_11_gram72_right_eq box35034_11_gram73_checked box35034_11_gram74_checked

def box35034_11_gram70 : Tree 11 := .split 5 0x408195738073a7537031 1 7 (-87089276379344) box35034_11_gram71 box35034_11_gram72
private theorem box35034_11_gram70_checked : box35034_11_gram70.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram69_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram70_run box35034_11_gram70_left_eq box35034_11_gram70_right_eq box35034_11_gram71_checked box35034_11_gram72_checked

private def box35034_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram69_right.bind (run row35034Orientation.signs 8 0x52a8a296a975928395738273a75397533271))).map Grid.toRows)
private def box35034_11_gram75_run0 : Option (Grid 11) := box35034_11_gram75_run0Rows.map Grid.ofRows
private theorem box35034_11_gram75_run0_eq : (box35034_11_gram69_right.bind (run row35034Orientation.signs 8 0x52a8a296a975928395738273a75397533271)) = box35034_11_gram75_run0 := by decide +kernel

private def box35034_11_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram75_run0.bind (run row35034Orientation.signs 1 0x52a8))).map Grid.toRows)
private def box35034_11_gram75_run8 : Option (Grid 11) := box35034_11_gram75_run8Rows.map Grid.ofRows
private theorem box35034_11_gram75_run8_eq : (box35034_11_gram75_run0.bind (run row35034Orientation.signs 1 0x52a8)) = box35034_11_gram75_run8 := by decide +kernel

private theorem box35034_11_gram75_run : box35034_11_gram69_right.bind (run row35034Orientation.signs 9 0x52a8a296a975928395738273a75397533271) = box35034_11_gram75_run8 :=
  run_from_eq row35034Orientation.signs 8 1 0x52a8a296a975928395738273a75397533271 box35034_11_gram75_run0_eq (box35034_11_gram75_run8_eq)

def box35034_11_gram75 : Tree 11 := .close 9 0x52a8a296a975928395738273a75397533271
private theorem box35034_11_gram75_checked : box35034_11_gram75.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram75_run (by decide +kernel)

def box35034_11_gram69 : Tree 11 := .split 14 0x32107032984095402130321080732130a78585715471827132717031 3 7 (124518222493661) box35034_11_gram70 box35034_11_gram75
private theorem box35034_11_gram69_checked : box35034_11_gram69.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram68_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram69_run box35034_11_gram69_left_eq box35034_11_gram69_right_eq box35034_11_gram70_checked box35034_11_gram75_checked

private def box35034_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram68_right.bind (run row35034Orientation.signs 2 0xa7858571))).map Grid.toRows)
private def box35034_11_gram76_run0 : Option (Grid 11) := box35034_11_gram76_run0Rows.map Grid.ofRows
private theorem box35034_11_gram76_run0_eq : (box35034_11_gram68_right.bind (run row35034Orientation.signs 2 0xa7858571)) = box35034_11_gram76_run0 := by decide +kernel

private theorem box35034_11_gram76_run : box35034_11_gram68_right.bind (run row35034Orientation.signs 2 0xa7858571) = box35034_11_gram76_run0 :=
  box35034_11_gram76_run0_eq

private def box35034_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram76_run0 0 0 3 7 (124518222493661) false).map Grid.toRows)
private def box35034_11_gram76_left : Option (Grid 11) := box35034_11_gram76_leftRows.map Grid.ofRows
private theorem box35034_11_gram76_left_eq : splitChild? row35034Orientation.signs box35034_11_gram76_run0 0 0 3 7 (124518222493661) false = box35034_11_gram76_left := by decide +kernel

private def box35034_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram76_run0 0 0 3 7 (124518222493661) true).map Grid.toRows)
private def box35034_11_gram76_right : Option (Grid 11) := box35034_11_gram76_rightRows.map Grid.ofRows
private theorem box35034_11_gram76_right_eq : splitChild? row35034Orientation.signs box35034_11_gram76_run0 0 0 3 7 (124518222493661) true = box35034_11_gram76_right := by decide +kernel

private def box35034_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram76_left.bind (run row35034Orientation.signs 7 0x82712180827182738073a7537031))).map Grid.toRows)
private def box35034_11_gram77_run0 : Option (Grid 11) := box35034_11_gram77_run0Rows.map Grid.ofRows
private theorem box35034_11_gram77_run0_eq : (box35034_11_gram76_left.bind (run row35034Orientation.signs 7 0x82712180827182738073a7537031)) = box35034_11_gram77_run0 := by decide +kernel

private theorem box35034_11_gram77_run : box35034_11_gram76_left.bind (run row35034Orientation.signs 7 0x82712180827182738073a7537031) = box35034_11_gram77_run0 :=
  box35034_11_gram77_run0_eq

private def box35034_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram77_run0 0 0 1 7 (-62136645636466) false).map Grid.toRows)
private def box35034_11_gram77_left : Option (Grid 11) := box35034_11_gram77_leftRows.map Grid.ofRows
private theorem box35034_11_gram77_left_eq : splitChild? row35034Orientation.signs box35034_11_gram77_run0 0 0 1 7 (-62136645636466) false = box35034_11_gram77_left := by decide +kernel

private def box35034_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram77_run0 0 0 1 7 (-62136645636466) true).map Grid.toRows)
private def box35034_11_gram77_right : Option (Grid 11) := box35034_11_gram77_rightRows.map Grid.ofRows
private theorem box35034_11_gram77_right_eq : splitChild? row35034Orientation.signs box35034_11_gram77_run0 0 0 1 7 (-62136645636466) true = box35034_11_gram77_right := by decide +kernel

private def box35034_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram77_left.bind (run row35034Orientation.signs 8 0x21809540a785a47540818571a785a08381738073857154717031))).map Grid.toRows)
private def box35034_11_gram78_run0 : Option (Grid 11) := box35034_11_gram78_run0Rows.map Grid.ofRows
private theorem box35034_11_gram78_run0_eq : (box35034_11_gram77_left.bind (run row35034Orientation.signs 8 0x21809540a785a47540818571a785a08381738073857154717031)) = box35034_11_gram78_run0 := by decide +kernel

private def box35034_11_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram78_run0.bind (run row35034Orientation.signs 5 0x21809540a785a4754081))).map Grid.toRows)
private def box35034_11_gram78_run8 : Option (Grid 11) := box35034_11_gram78_run8Rows.map Grid.ofRows
private theorem box35034_11_gram78_run8_eq : (box35034_11_gram78_run0.bind (run row35034Orientation.signs 5 0x21809540a785a4754081)) = box35034_11_gram78_run8 := by decide +kernel

private theorem box35034_11_gram78_run : box35034_11_gram77_left.bind (run row35034Orientation.signs 13 0x21809540a785a47540818571a785a08381738073857154717031) = box35034_11_gram78_run8 :=
  run_from_eq row35034Orientation.signs 8 5 0x21809540a785a47540818571a785a08381738073857154717031 box35034_11_gram78_run0_eq (box35034_11_gram78_run8_eq)

private def box35034_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram78_run8 0 0 3 7 (112041907122222) false).map Grid.toRows)
private def box35034_11_gram78_left : Option (Grid 11) := box35034_11_gram78_leftRows.map Grid.ofRows
private theorem box35034_11_gram78_left_eq : splitChild? row35034Orientation.signs box35034_11_gram78_run8 0 0 3 7 (112041907122222) false = box35034_11_gram78_left := by decide +kernel

private def box35034_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram78_run8 0 0 3 7 (112041907122222) true).map Grid.toRows)
private def box35034_11_gram78_right : Option (Grid 11) := box35034_11_gram78_rightRows.map Grid.ofRows
private theorem box35034_11_gram78_right_eq : splitChild? row35034Orientation.signs box35034_11_gram78_run8 0 0 3 7 (112041907122222) true = box35034_11_gram78_right := by decide +kernel

private def box35034_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram78_left.bind (run row35034Orientation.signs 8 0x85a28271218052a8a296a285857392538271534121803270a940a475a08495738173807343717031))).map Grid.toRows)
private def box35034_11_gram79_run0 : Option (Grid 11) := box35034_11_gram79_run0Rows.map Grid.ofRows
private theorem box35034_11_gram79_run0_eq : (box35034_11_gram78_left.bind (run row35034Orientation.signs 8 0x85a28271218052a8a296a285857392538271534121803270a940a475a08495738173807343717031)) = box35034_11_gram79_run0 := by decide +kernel

private def box35034_11_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram79_run0.bind (run row35034Orientation.signs 8 0x85a28271218052a8a296a285857392538271534121803270))).map Grid.toRows)
private def box35034_11_gram79_run8 : Option (Grid 11) := box35034_11_gram79_run8Rows.map Grid.ofRows
private theorem box35034_11_gram79_run8_eq : (box35034_11_gram79_run0.bind (run row35034Orientation.signs 8 0x85a28271218052a8a296a285857392538271534121803270)) = box35034_11_gram79_run8 := by decide +kernel

private def box35034_11_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram79_run8.bind (run row35034Orientation.signs 4 0x85a28271218052a8))).map Grid.toRows)
private def box35034_11_gram79_run16 : Option (Grid 11) := box35034_11_gram79_run16Rows.map Grid.ofRows
private theorem box35034_11_gram79_run16_eq : (box35034_11_gram79_run8.bind (run row35034Orientation.signs 4 0x85a28271218052a8)) = box35034_11_gram79_run16 := by decide +kernel

private theorem box35034_11_gram79_run : box35034_11_gram78_left.bind (run row35034Orientation.signs 20 0x85a28271218052a8a296a285857392538271534121803270a940a475a08495738173807343717031) = box35034_11_gram79_run16 :=
  run_from_eq row35034Orientation.signs 8 12 0x85a28271218052a8a296a285857392538271534121803270a940a475a08495738173807343717031 box35034_11_gram79_run0_eq (run_from_eq row35034Orientation.signs 8 4 0x85a28271218052a8a296a285857392538271534121803270 box35034_11_gram79_run8_eq (box35034_11_gram79_run16_eq))

def box35034_11_gram79 : Tree 11 := .close 20 0x85a28271218052a8a296a285857392538271534121803270a940a475a08495738173807343717031
private theorem box35034_11_gram79_checked : box35034_11_gram79.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram79_run (by decide +kernel)

private def box35034_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram78_right.bind (run row35034Orientation.signs 8 0xa296a953a2539253a3828271218095403210a387a296a7859253a28185718271534140312180a940a475a175a0849573827381738073a7534371327170313210))).map Grid.toRows)
private def box35034_11_gram80_run0 : Option (Grid 11) := box35034_11_gram80_run0Rows.map Grid.ofRows
private theorem box35034_11_gram80_run0_eq : (box35034_11_gram78_right.bind (run row35034Orientation.signs 8 0xa296a953a2539253a3828271218095403210a387a296a7859253a28185718271534140312180a940a475a175a0849573827381738073a7534371327170313210)) = box35034_11_gram80_run0 := by decide +kernel

private def box35034_11_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram80_run0.bind (run row35034Orientation.signs 8 0xa296a953a2539253a3828271218095403210a387a296a7859253a28185718271534140312180a940a475a175a0849573))).map Grid.toRows)
private def box35034_11_gram80_run8 : Option (Grid 11) := box35034_11_gram80_run8Rows.map Grid.ofRows
private theorem box35034_11_gram80_run8_eq : (box35034_11_gram80_run0.bind (run row35034Orientation.signs 8 0xa296a953a2539253a3828271218095403210a387a296a7859253a28185718271534140312180a940a475a175a0849573)) = box35034_11_gram80_run8 := by decide +kernel

private def box35034_11_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram80_run8.bind (run row35034Orientation.signs 8 0xa296a953a2539253a3828271218095403210a387a296a7859253a28185718271))).map Grid.toRows)
private def box35034_11_gram80_run16 : Option (Grid 11) := box35034_11_gram80_run16Rows.map Grid.ofRows
private theorem box35034_11_gram80_run16_eq : (box35034_11_gram80_run8.bind (run row35034Orientation.signs 8 0xa296a953a2539253a3828271218095403210a387a296a7859253a28185718271)) = box35034_11_gram80_run16 := by decide +kernel

private def box35034_11_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram80_run16.bind (run row35034Orientation.signs 8 0xa296a953a2539253a382827121809540))).map Grid.toRows)
private def box35034_11_gram80_run24 : Option (Grid 11) := box35034_11_gram80_run24Rows.map Grid.ofRows
private theorem box35034_11_gram80_run24_eq : (box35034_11_gram80_run16.bind (run row35034Orientation.signs 8 0xa296a953a2539253a382827121809540)) = box35034_11_gram80_run24 := by decide +kernel

private theorem box35034_11_gram80_run : box35034_11_gram78_right.bind (run row35034Orientation.signs 32 0xa296a953a2539253a3828271218095403210a387a296a7859253a28185718271534140312180a940a475a175a0849573827381738073a7534371327170313210) = box35034_11_gram80_run24 :=
  run_from_eq row35034Orientation.signs 8 24 0xa296a953a2539253a3828271218095403210a387a296a7859253a28185718271534140312180a940a475a175a0849573827381738073a7534371327170313210 box35034_11_gram80_run0_eq (run_from_eq row35034Orientation.signs 8 16 0xa296a953a2539253a3828271218095403210a387a296a7859253a28185718271534140312180a940a475a175a0849573 box35034_11_gram80_run8_eq (run_from_eq row35034Orientation.signs 8 8 0xa296a953a2539253a3828271218095403210a387a296a7859253a28185718271 box35034_11_gram80_run16_eq (box35034_11_gram80_run24_eq)))

def box35034_11_gram80 : Tree 11 := .close 32 0xa296a953a2539253a3828271218095403210a387a296a7859253a28185718271534140312180a940a475a175a0849573827381738073a7534371327170313210
private theorem box35034_11_gram80_checked : box35034_11_gram80.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram80_run (by decide +kernel)

def box35034_11_gram78 : Tree 11 := .split 13 0x21809540a785a47540818571a785a08381738073857154717031 3 7 (112041907122222) box35034_11_gram79 box35034_11_gram80
private theorem box35034_11_gram78_checked : box35034_11_gram78.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram77_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram78_run box35034_11_gram78_left_eq box35034_11_gram78_right_eq box35034_11_gram79_checked box35034_11_gram80_checked

private def box35034_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram77_right.bind (run row35034Orientation.signs 8 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a296925382712180a940984095403210a475a0848271534140312180a087a785a4758173807350438571547143718271507170312180))).map Grid.toRows)
private def box35034_11_gram81_run0 : Option (Grid 11) := box35034_11_gram81_run0Rows.map Grid.ofRows
private theorem box35034_11_gram81_run0_eq : (box35034_11_gram77_right.bind (run row35034Orientation.signs 8 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a296925382712180a940984095403210a475a0848271534140312180a087a785a4758173807350438571547143718271507170312180)) = box35034_11_gram81_run0 := by decide +kernel

private def box35034_11_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram81_run0.bind (run row35034Orientation.signs 8 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a296925382712180a940984095403210a475a0848271534140312180a087a785a47581738073))).map Grid.toRows)
private def box35034_11_gram81_run8 : Option (Grid 11) := box35034_11_gram81_run8Rows.map Grid.ofRows
private theorem box35034_11_gram81_run8_eq : (box35034_11_gram81_run0.bind (run row35034Orientation.signs 8 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a296925382712180a940984095403210a475a0848271534140312180a087a785a47581738073)) = box35034_11_gram81_run8 := by decide +kernel

private def box35034_11_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram81_run8.bind (run row35034Orientation.signs 8 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a296925382712180a940984095403210a475a0848271))).map Grid.toRows)
private def box35034_11_gram81_run16 : Option (Grid 11) := box35034_11_gram81_run16Rows.map Grid.ofRows
private theorem box35034_11_gram81_run16_eq : (box35034_11_gram81_run8.bind (run row35034Orientation.signs 8 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a296925382712180a940984095403210a475a0848271)) = box35034_11_gram81_run16 := by decide +kernel

private def box35034_11_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram81_run16.bind (run row35034Orientation.signs 8 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a29692538271))).map Grid.toRows)
private def box35034_11_gram81_run24 : Option (Grid 11) := box35034_11_gram81_run24Rows.map Grid.ofRows
private theorem box35034_11_gram81_run24_eq : (box35034_11_gram81_run16.bind (run row35034Orientation.signs 8 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a29692538271)) = box35034_11_gram81_run24 := by decide +kernel

private def box35034_11_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram81_run24.bind (run row35034Orientation.signs 8 0xa182a15282a1a281827121a8a296a983))).map Grid.toRows)
private def box35034_11_gram81_run32 : Option (Grid 11) := box35034_11_gram81_run32Rows.map Grid.ofRows
private theorem box35034_11_gram81_run32_eq : (box35034_11_gram81_run24.bind (run row35034Orientation.signs 8 0xa182a15282a1a281827121a8a296a983)) = box35034_11_gram81_run32 := by decide +kernel

private theorem box35034_11_gram81_run : box35034_11_gram77_right.bind (run row35034Orientation.signs 40 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a296925382712180a940984095403210a475a0848271534140312180a087a785a4758173807350438571547143718271507170312180) = box35034_11_gram81_run32 :=
  run_from_eq row35034Orientation.signs 8 32 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a296925382712180a940984095403210a475a0848271534140312180a087a785a4758173807350438571547143718271507170312180 box35034_11_gram81_run0_eq (run_from_eq row35034Orientation.signs 8 24 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a296925382712180a940984095403210a475a0848271534140312180a087a785a47581738073 box35034_11_gram81_run8_eq (run_from_eq row35034Orientation.signs 8 16 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a296925382712180a940984095403210a475a0848271 box35034_11_gram81_run16_eq (run_from_eq row35034Orientation.signs 8 8 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a29692538271 box35034_11_gram81_run24_eq (box35034_11_gram81_run32_eq))))

def box35034_11_gram81 : Tree 11 := .close 40 0xa182a15282a1a281827121a8a296a9839253a182a352a1523210a296925382712180a940984095403210a475a0848271534140312180a087a785a4758173807350438571547143718271507170312180
private theorem box35034_11_gram81_checked : box35034_11_gram81.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram81_run (by decide +kernel)

def box35034_11_gram77 : Tree 11 := .split 7 0x82712180827182738073a7537031 1 7 (-62136645636466) box35034_11_gram78 box35034_11_gram81
private theorem box35034_11_gram77_checked : box35034_11_gram77.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram76_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram77_run box35034_11_gram77_left_eq box35034_11_gram77_right_eq box35034_11_gram78_checked box35034_11_gram81_checked

private def box35034_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram76_right.bind (run row35034Orientation.signs 8 0xa152a296a4759253532121303210954021303210a9759783a75340819840954021303210a3878073a7537032408121303210a0838073502121307093957332717031))).map Grid.toRows)
private def box35034_11_gram82_run0 : Option (Grid 11) := box35034_11_gram82_run0Rows.map Grid.ofRows
private theorem box35034_11_gram82_run0_eq : (box35034_11_gram76_right.bind (run row35034Orientation.signs 8 0xa152a296a4759253532121303210954021303210a9759783a75340819840954021303210a3878073a7537032408121303210a0838073502121307093957332717031)) = box35034_11_gram82_run0 := by decide +kernel

private def box35034_11_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram82_run0.bind (run row35034Orientation.signs 8 0xa152a296a4759253532121303210954021303210a9759783a75340819840954021303210a3878073a7537032408121303210))).map Grid.toRows)
private def box35034_11_gram82_run8 : Option (Grid 11) := box35034_11_gram82_run8Rows.map Grid.ofRows
private theorem box35034_11_gram82_run8_eq : (box35034_11_gram82_run0.bind (run row35034Orientation.signs 8 0xa152a296a4759253532121303210954021303210a9759783a75340819840954021303210a3878073a7537032408121303210)) = box35034_11_gram82_run8 := by decide +kernel

private def box35034_11_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram82_run8.bind (run row35034Orientation.signs 8 0xa152a296a4759253532121303210954021303210a9759783a7534081984095402130))).map Grid.toRows)
private def box35034_11_gram82_run16 : Option (Grid 11) := box35034_11_gram82_run16Rows.map Grid.ofRows
private theorem box35034_11_gram82_run16_eq : (box35034_11_gram82_run8.bind (run row35034Orientation.signs 8 0xa152a296a4759253532121303210954021303210a9759783a7534081984095402130)) = box35034_11_gram82_run16 := by decide +kernel

private def box35034_11_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram82_run16.bind (run row35034Orientation.signs 8 0xa152a296a475925353212130321095402130))).map Grid.toRows)
private def box35034_11_gram82_run24 : Option (Grid 11) := box35034_11_gram82_run24Rows.map Grid.ofRows
private theorem box35034_11_gram82_run24_eq : (box35034_11_gram82_run16.bind (run row35034Orientation.signs 8 0xa152a296a475925353212130321095402130)) = box35034_11_gram82_run24 := by decide +kernel

private def box35034_11_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram82_run24.bind (run row35034Orientation.signs 1 0xa152))).map Grid.toRows)
private def box35034_11_gram82_run32 : Option (Grid 11) := box35034_11_gram82_run32Rows.map Grid.ofRows
private theorem box35034_11_gram82_run32_eq : (box35034_11_gram82_run24.bind (run row35034Orientation.signs 1 0xa152)) = box35034_11_gram82_run32 := by decide +kernel

private theorem box35034_11_gram82_run : box35034_11_gram76_right.bind (run row35034Orientation.signs 33 0xa152a296a4759253532121303210954021303210a9759783a75340819840954021303210a3878073a7537032408121303210a0838073502121307093957332717031) = box35034_11_gram82_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0xa152a296a4759253532121303210954021303210a9759783a75340819840954021303210a3878073a7537032408121303210a0838073502121307093957332717031 box35034_11_gram82_run0_eq (run_from_eq row35034Orientation.signs 8 17 0xa152a296a4759253532121303210954021303210a9759783a75340819840954021303210a3878073a7537032408121303210 box35034_11_gram82_run8_eq (run_from_eq row35034Orientation.signs 8 9 0xa152a296a4759253532121303210954021303210a9759783a7534081984095402130 box35034_11_gram82_run16_eq (run_from_eq row35034Orientation.signs 8 1 0xa152a296a475925353212130321095402130 box35034_11_gram82_run24_eq (box35034_11_gram82_run32_eq))))

private def box35034_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram82_run32 0 0 1 7 (-62136645636466) false).map Grid.toRows)
private def box35034_11_gram82_left : Option (Grid 11) := box35034_11_gram82_leftRows.map Grid.ofRows
private theorem box35034_11_gram82_left_eq : splitChild? row35034Orientation.signs box35034_11_gram82_run32 0 0 1 7 (-62136645636466) false = box35034_11_gram82_left := by decide +kernel

private def box35034_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram82_run32 0 0 1 7 (-62136645636466) true).map Grid.toRows)
private def box35034_11_gram82_right : Option (Grid 11) := box35034_11_gram82_rightRows.map Grid.ofRows
private theorem box35034_11_gram82_right_eq : splitChild? row35034Orientation.signs box35034_11_gram82_run32 0 0 1 7 (-62136645636466) true = box35034_11_gram82_right := by decide +kernel

private def box35034_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram82_left.bind (run row35034Orientation.signs 8 0x52a8a296a97597839253827152718521532198409540213080735471827132717031))).map Grid.toRows)
private def box35034_11_gram83_run0 : Option (Grid 11) := box35034_11_gram83_run0Rows.map Grid.ofRows
private theorem box35034_11_gram83_run0_eq : (box35034_11_gram82_left.bind (run row35034Orientation.signs 8 0x52a8a296a97597839253827152718521532198409540213080735471827132717031)) = box35034_11_gram83_run0 := by decide +kernel

private def box35034_11_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram83_run0.bind (run row35034Orientation.signs 8 0x52a8a296a975978392538271527185215321))).map Grid.toRows)
private def box35034_11_gram83_run8 : Option (Grid 11) := box35034_11_gram83_run8Rows.map Grid.ofRows
private theorem box35034_11_gram83_run8_eq : (box35034_11_gram83_run0.bind (run row35034Orientation.signs 8 0x52a8a296a975978392538271527185215321)) = box35034_11_gram83_run8 := by decide +kernel

private def box35034_11_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram83_run8.bind (run row35034Orientation.signs 1 0x52a8))).map Grid.toRows)
private def box35034_11_gram83_run16 : Option (Grid 11) := box35034_11_gram83_run16Rows.map Grid.ofRows
private theorem box35034_11_gram83_run16_eq : (box35034_11_gram83_run8.bind (run row35034Orientation.signs 1 0x52a8)) = box35034_11_gram83_run16 := by decide +kernel

private theorem box35034_11_gram83_run : box35034_11_gram82_left.bind (run row35034Orientation.signs 17 0x52a8a296a97597839253827152718521532198409540213080735471827132717031) = box35034_11_gram83_run16 :=
  run_from_eq row35034Orientation.signs 8 9 0x52a8a296a97597839253827152718521532198409540213080735471827132717031 box35034_11_gram83_run0_eq (run_from_eq row35034Orientation.signs 8 1 0x52a8a296a975978392538271527185215321 box35034_11_gram83_run8_eq (box35034_11_gram83_run16_eq))

def box35034_11_gram83 : Tree 11 := .close 17 0x52a8a296a97597839253827152718521532198409540213080735471827132717031
private theorem box35034_11_gram83_checked : box35034_11_gram83.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram82_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram83_run (by decide +kernel)

private def box35034_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram82_right.bind (run row35034Orientation.signs 8 0x85a2a281857182712180a29692538132827153212180a940a475a0848073a45381327032a7815471437182717031))).map Grid.toRows)
private def box35034_11_gram84_run0 : Option (Grid 11) := box35034_11_gram84_run0Rows.map Grid.ofRows
private theorem box35034_11_gram84_run0_eq : (box35034_11_gram82_right.bind (run row35034Orientation.signs 8 0x85a2a281857182712180a29692538132827153212180a940a475a0848073a45381327032a7815471437182717031)) = box35034_11_gram84_run0 := by decide +kernel

private def box35034_11_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram84_run0.bind (run row35034Orientation.signs 8 0x85a2a281857182712180a29692538132827153212180a940a475a0848073))).map Grid.toRows)
private def box35034_11_gram84_run8 : Option (Grid 11) := box35034_11_gram84_run8Rows.map Grid.ofRows
private theorem box35034_11_gram84_run8_eq : (box35034_11_gram84_run0.bind (run row35034Orientation.signs 8 0x85a2a281857182712180a29692538132827153212180a940a475a0848073)) = box35034_11_gram84_run8 := by decide +kernel

private def box35034_11_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram84_run8.bind (run row35034Orientation.signs 7 0x85a2a281857182712180a2969253))).map Grid.toRows)
private def box35034_11_gram84_run16 : Option (Grid 11) := box35034_11_gram84_run16Rows.map Grid.ofRows
private theorem box35034_11_gram84_run16_eq : (box35034_11_gram84_run8.bind (run row35034Orientation.signs 7 0x85a2a281857182712180a2969253)) = box35034_11_gram84_run16 := by decide +kernel

private theorem box35034_11_gram84_run : box35034_11_gram82_right.bind (run row35034Orientation.signs 23 0x85a2a281857182712180a29692538132827153212180a940a475a0848073a45381327032a7815471437182717031) = box35034_11_gram84_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0x85a2a281857182712180a29692538132827153212180a940a475a0848073a45381327032a7815471437182717031 box35034_11_gram84_run0_eq (run_from_eq row35034Orientation.signs 8 7 0x85a2a281857182712180a29692538132827153212180a940a475a0848073 box35034_11_gram84_run8_eq (box35034_11_gram84_run16_eq))

def box35034_11_gram84 : Tree 11 := .close 23 0x85a2a281857182712180a29692538132827153212180a940a475a0848073a45381327032a7815471437182717031
private theorem box35034_11_gram84_checked : box35034_11_gram84.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram82_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram84_run (by decide +kernel)

def box35034_11_gram82 : Tree 11 := .split 33 0xa152a296a4759253532121303210954021303210a9759783a75340819840954021303210a3878073a7537032408121303210a0838073502121307093957332717031 1 7 (-62136645636466) box35034_11_gram83 box35034_11_gram84
private theorem box35034_11_gram82_checked : box35034_11_gram82.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram76_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram82_run box35034_11_gram82_left_eq box35034_11_gram82_right_eq box35034_11_gram83_checked box35034_11_gram84_checked

def box35034_11_gram76 : Tree 11 := .split 2 0xa7858571 3 7 (124518222493661) box35034_11_gram77 box35034_11_gram82
private theorem box35034_11_gram76_checked : box35034_11_gram76.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram76_run box35034_11_gram76_left_eq box35034_11_gram76_right_eq box35034_11_gram77_checked box35034_11_gram82_checked

def box35034_11_gram68 : Tree 11 := .split 0 0x0 1 7 (-74612961007905) box35034_11_gram69 box35034_11_gram76
private theorem box35034_11_gram68_checked : box35034_11_gram68.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram68_run box35034_11_gram68_left_eq box35034_11_gram68_right_eq box35034_11_gram69_checked box35034_11_gram76_checked

private def box35034_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram67_right.bind (run row35034Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box35034_11_gram85_run0 : Option (Grid 11) := box35034_11_gram85_run0Rows.map Grid.ofRows
private theorem box35034_11_gram85_run0_eq : (box35034_11_gram67_right.bind (run row35034Orientation.signs 2 0x31203271)) = box35034_11_gram85_run0 := by decide +kernel

private theorem box35034_11_gram85_run : box35034_11_gram67_right.bind (run row35034Orientation.signs 2 0x31203271) = box35034_11_gram85_run0 :=
  box35034_11_gram85_run0_eq

def box35034_11_gram85 : Tree 11 := .close 2 0x31203271
private theorem box35034_11_gram85_checked : box35034_11_gram85.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram85_run (by decide +kernel)

def box35034_11_gram67 : Tree 11 := .split 1 0x8541 3 7 (149470853236539) box35034_11_gram68 box35034_11_gram85
private theorem box35034_11_gram67_checked : box35034_11_gram67.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram67_run box35034_11_gram67_left_eq box35034_11_gram67_right_eq box35034_11_gram68_checked box35034_11_gram85_checked

private def box35034_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram66_right.bind (run row35034Orientation.signs 8 0xa785a4757154a753a05285715471a7857154504354714371854171545471))).map Grid.toRows)
private def box35034_11_gram86_run0 : Option (Grid 11) := box35034_11_gram86_run0Rows.map Grid.ofRows
private theorem box35034_11_gram86_run0_eq : (box35034_11_gram66_right.bind (run row35034Orientation.signs 8 0xa785a4757154a753a05285715471a7857154504354714371854171545471)) = box35034_11_gram86_run0 := by decide +kernel

private def box35034_11_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram86_run0.bind (run row35034Orientation.signs 7 0xa785a4757154a753a05285715471))).map Grid.toRows)
private def box35034_11_gram86_run8 : Option (Grid 11) := box35034_11_gram86_run8Rows.map Grid.ofRows
private theorem box35034_11_gram86_run8_eq : (box35034_11_gram86_run0.bind (run row35034Orientation.signs 7 0xa785a4757154a753a05285715471)) = box35034_11_gram86_run8 := by decide +kernel

private theorem box35034_11_gram86_run : box35034_11_gram66_right.bind (run row35034Orientation.signs 15 0xa785a4757154a753a05285715471a7857154504354714371854171545471) = box35034_11_gram86_run8 :=
  run_from_eq row35034Orientation.signs 8 7 0xa785a4757154a753a05285715471a7857154504354714371854171545471 box35034_11_gram86_run0_eq (box35034_11_gram86_run8_eq)

private def box35034_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram86_run8 0 0 3 7 (147547952207868) false).map Grid.toRows)
private def box35034_11_gram86_left : Option (Grid 11) := box35034_11_gram86_leftRows.map Grid.ofRows
private theorem box35034_11_gram86_left_eq : splitChild? row35034Orientation.signs box35034_11_gram86_run8 0 0 3 7 (147547952207868) false = box35034_11_gram86_left := by decide +kernel

private def box35034_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram86_run8 0 0 3 7 (147547952207868) true).map Grid.toRows)
private def box35034_11_gram86_right : Option (Grid 11) := box35034_11_gram86_rightRows.map Grid.ofRows
private theorem box35034_11_gram86_right_eq : splitChild? row35034Orientation.signs box35034_11_gram86_run8 0 0 3 7 (147547952207868) true = box35034_11_gram86_right := by decide +kernel

private def box35034_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram86_left.bind (run row35034Orientation.signs 8 0x954032108271218082712180a940a475a375a0848043437182712150a785a47571548073a7535043857154714371))).map Grid.toRows)
private def box35034_11_gram87_run0 : Option (Grid 11) := box35034_11_gram87_run0Rows.map Grid.ofRows
private theorem box35034_11_gram87_run0_eq : (box35034_11_gram86_left.bind (run row35034Orientation.signs 8 0x954032108271218082712180a940a475a375a0848043437182712150a785a47571548073a7535043857154714371)) = box35034_11_gram87_run0 := by decide +kernel

private def box35034_11_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram87_run0.bind (run row35034Orientation.signs 8 0x954032108271218082712180a940a475a375a0848043437182712150a785))).map Grid.toRows)
private def box35034_11_gram87_run8 : Option (Grid 11) := box35034_11_gram87_run8Rows.map Grid.ofRows
private theorem box35034_11_gram87_run8_eq : (box35034_11_gram87_run0.bind (run row35034Orientation.signs 8 0x954032108271218082712180a940a475a375a0848043437182712150a785)) = box35034_11_gram87_run8 := by decide +kernel

private def box35034_11_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram87_run8.bind (run row35034Orientation.signs 7 0x954032108271218082712180a940))).map Grid.toRows)
private def box35034_11_gram87_run16 : Option (Grid 11) := box35034_11_gram87_run16Rows.map Grid.ofRows
private theorem box35034_11_gram87_run16_eq : (box35034_11_gram87_run8.bind (run row35034Orientation.signs 7 0x954032108271218082712180a940)) = box35034_11_gram87_run16 := by decide +kernel

private theorem box35034_11_gram87_run : box35034_11_gram86_left.bind (run row35034Orientation.signs 23 0x954032108271218082712180a940a475a375a0848043437182712150a785a47571548073a7535043857154714371) = box35034_11_gram87_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0x954032108271218082712180a940a475a375a0848043437182712150a785a47571548073a7535043857154714371 box35034_11_gram87_run0_eq (run_from_eq row35034Orientation.signs 8 7 0x954032108271218082712180a940a475a375a0848043437182712150a785 box35034_11_gram87_run8_eq (box35034_11_gram87_run16_eq))

private def box35034_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram87_run16 0 0 3 7 (123556771979325) false).map Grid.toRows)
private def box35034_11_gram87_left : Option (Grid 11) := box35034_11_gram87_leftRows.map Grid.ofRows
private theorem box35034_11_gram87_left_eq : splitChild? row35034Orientation.signs box35034_11_gram87_run16 0 0 3 7 (123556771979325) false = box35034_11_gram87_left := by decide +kernel

private def box35034_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_11_gram87_run16 0 0 3 7 (123556771979325) true).map Grid.toRows)
private def box35034_11_gram87_right : Option (Grid 11) := box35034_11_gram87_rightRows.map Grid.ofRows
private theorem box35034_11_gram87_right_eq : splitChild? row35034Orientation.signs box35034_11_gram87_run16 0 0 3 7 (123556771979325) true = box35034_11_gram87_right := by decide +kernel

private def box35034_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram87_left.bind (run row35034Orientation.signs 8 0x92a6a285a9839253a3528571827153412180325098409540a2968173807392539543804353714371327150717031))).map Grid.toRows)
private def box35034_11_gram88_run0 : Option (Grid 11) := box35034_11_gram88_run0Rows.map Grid.ofRows
private theorem box35034_11_gram88_run0_eq : (box35034_11_gram87_left.bind (run row35034Orientation.signs 8 0x92a6a285a9839253a3528571827153412180325098409540a2968173807392539543804353714371327150717031)) = box35034_11_gram88_run0 := by decide +kernel

private def box35034_11_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram88_run0.bind (run row35034Orientation.signs 8 0x92a6a285a9839253a3528571827153412180325098409540a29681738073))).map Grid.toRows)
private def box35034_11_gram88_run8 : Option (Grid 11) := box35034_11_gram88_run8Rows.map Grid.ofRows
private theorem box35034_11_gram88_run8_eq : (box35034_11_gram88_run0.bind (run row35034Orientation.signs 8 0x92a6a285a9839253a3528571827153412180325098409540a29681738073)) = box35034_11_gram88_run8 := by decide +kernel

private def box35034_11_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram88_run8.bind (run row35034Orientation.signs 7 0x92a6a285a9839253a35285718271))).map Grid.toRows)
private def box35034_11_gram88_run16 : Option (Grid 11) := box35034_11_gram88_run16Rows.map Grid.ofRows
private theorem box35034_11_gram88_run16_eq : (box35034_11_gram88_run8.bind (run row35034Orientation.signs 7 0x92a6a285a9839253a35285718271)) = box35034_11_gram88_run16 := by decide +kernel

private theorem box35034_11_gram88_run : box35034_11_gram87_left.bind (run row35034Orientation.signs 23 0x92a6a285a9839253a3528571827153412180325098409540a2968173807392539543804353714371327150717031) = box35034_11_gram88_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0x92a6a285a9839253a3528571827153412180325098409540a2968173807392539543804353714371327150717031 box35034_11_gram88_run0_eq (run_from_eq row35034Orientation.signs 8 7 0x92a6a285a9839253a3528571827153412180325098409540a29681738073 box35034_11_gram88_run8_eq (box35034_11_gram88_run16_eq))

def box35034_11_gram88 : Tree 11 := .close 23 0x92a6a285a9839253a3528571827153412180325098409540a2968173807392539543804353714371327150717031
private theorem box35034_11_gram88_checked : box35034_11_gram88.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram87_left = true :=
  Tree.checkToFrom_close_eq box35034_11_gram88_run (by decide +kernel)

private def box35034_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram87_right.bind (run row35034Orientation.signs 8 0x21a8219792a6a296a9539753a253a352a152827121809540a296a3849253954380435371437150717031))).map Grid.toRows)
private def box35034_11_gram89_run0 : Option (Grid 11) := box35034_11_gram89_run0Rows.map Grid.ofRows
private theorem box35034_11_gram89_run0_eq : (box35034_11_gram87_right.bind (run row35034Orientation.signs 8 0x21a8219792a6a296a9539753a253a352a152827121809540a296a3849253954380435371437150717031)) = box35034_11_gram89_run0 := by decide +kernel

private def box35034_11_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram89_run0.bind (run row35034Orientation.signs 8 0x21a8219792a6a296a9539753a253a352a152827121809540a296))).map Grid.toRows)
private def box35034_11_gram89_run8 : Option (Grid 11) := box35034_11_gram89_run8Rows.map Grid.ofRows
private theorem box35034_11_gram89_run8_eq : (box35034_11_gram89_run0.bind (run row35034Orientation.signs 8 0x21a8219792a6a296a9539753a253a352a152827121809540a296)) = box35034_11_gram89_run8 := by decide +kernel

private def box35034_11_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram89_run8.bind (run row35034Orientation.signs 5 0x21a8219792a6a296a953))).map Grid.toRows)
private def box35034_11_gram89_run16 : Option (Grid 11) := box35034_11_gram89_run16Rows.map Grid.ofRows
private theorem box35034_11_gram89_run16_eq : (box35034_11_gram89_run8.bind (run row35034Orientation.signs 5 0x21a8219792a6a296a953)) = box35034_11_gram89_run16 := by decide +kernel

private theorem box35034_11_gram89_run : box35034_11_gram87_right.bind (run row35034Orientation.signs 21 0x21a8219792a6a296a9539753a253a352a152827121809540a296a3849253954380435371437150717031) = box35034_11_gram89_run16 :=
  run_from_eq row35034Orientation.signs 8 13 0x21a8219792a6a296a9539753a253a352a152827121809540a296a3849253954380435371437150717031 box35034_11_gram89_run0_eq (run_from_eq row35034Orientation.signs 8 5 0x21a8219792a6a296a9539753a253a352a152827121809540a296 box35034_11_gram89_run8_eq (box35034_11_gram89_run16_eq))

def box35034_11_gram89 : Tree 11 := .close 21 0x21a8219792a6a296a9539753a253a352a152827121809540a296a3849253954380435371437150717031
private theorem box35034_11_gram89_checked : box35034_11_gram89.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram89_run (by decide +kernel)

def box35034_11_gram87 : Tree 11 := .split 23 0x954032108271218082712180a940a475a375a0848043437182712150a785a47571548073a7535043857154714371 3 7 (123556771979325) box35034_11_gram88 box35034_11_gram89
private theorem box35034_11_gram87_checked : box35034_11_gram87.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram86_left = true :=
  Tree.checkToFrom_split_eq box35034_11_gram87_run box35034_11_gram87_left_eq box35034_11_gram87_right_eq box35034_11_gram88_checked box35034_11_gram89_checked

private def box35034_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram86_right.bind (run row35034Orientation.signs 8 0xa296a284a953a4534371927182719541213032105387a3847154217391435471437132719731))).map Grid.toRows)
private def box35034_11_gram90_run0 : Option (Grid 11) := box35034_11_gram90_run0Rows.map Grid.ofRows
private theorem box35034_11_gram90_run0_eq : (box35034_11_gram86_right.bind (run row35034Orientation.signs 8 0xa296a284a953a4534371927182719541213032105387a3847154217391435471437132719731)) = box35034_11_gram90_run0 := by decide +kernel

private def box35034_11_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram90_run0.bind (run row35034Orientation.signs 8 0xa296a284a953a4534371927182719541213032105387))).map Grid.toRows)
private def box35034_11_gram90_run8 : Option (Grid 11) := box35034_11_gram90_run8Rows.map Grid.ofRows
private theorem box35034_11_gram90_run8_eq : (box35034_11_gram90_run0.bind (run row35034Orientation.signs 8 0xa296a284a953a4534371927182719541213032105387)) = box35034_11_gram90_run8 := by decide +kernel

private def box35034_11_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_11_gram90_run8.bind (run row35034Orientation.signs 3 0xa296a284a953))).map Grid.toRows)
private def box35034_11_gram90_run16 : Option (Grid 11) := box35034_11_gram90_run16Rows.map Grid.ofRows
private theorem box35034_11_gram90_run16_eq : (box35034_11_gram90_run8.bind (run row35034Orientation.signs 3 0xa296a284a953)) = box35034_11_gram90_run16 := by decide +kernel

private theorem box35034_11_gram90_run : box35034_11_gram86_right.bind (run row35034Orientation.signs 19 0xa296a284a953a4534371927182719541213032105387a3847154217391435471437132719731) = box35034_11_gram90_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0xa296a284a953a4534371927182719541213032105387a3847154217391435471437132719731 box35034_11_gram90_run0_eq (run_from_eq row35034Orientation.signs 8 3 0xa296a284a953a4534371927182719541213032105387 box35034_11_gram90_run8_eq (box35034_11_gram90_run16_eq))

def box35034_11_gram90 : Tree 11 := .close 19 0xa296a284a953a4534371927182719541213032105387a3847154217391435471437132719731
private theorem box35034_11_gram90_checked : box35034_11_gram90.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram86_right = true :=
  Tree.checkToFrom_close_eq box35034_11_gram90_run (by decide +kernel)

def box35034_11_gram86 : Tree 11 := .split 15 0xa785a4757154a753a05285715471a7857154504354714371854171545471 3 7 (147547952207868) box35034_11_gram87 box35034_11_gram90
private theorem box35034_11_gram86_checked : box35034_11_gram86.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram86_run box35034_11_gram86_left_eq box35034_11_gram86_right_eq box35034_11_gram87_checked box35034_11_gram90_checked

def box35034_11_gram66 : Tree 11 := .split 0 0x0 1 7 (-49660330265027) box35034_11_gram67 box35034_11_gram86
private theorem box35034_11_gram66_checked : box35034_11_gram66.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram66_run box35034_11_gram66_left_eq box35034_11_gram66_right_eq box35034_11_gram67_checked box35034_11_gram86_checked

def box35034_11_gram30 : Tree 11 := .split 2 0x95415471 3 7 (99565591750783) box35034_11_gram31 box35034_11_gram66
private theorem box35034_11_gram30_checked : box35034_11_gram30.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box35034_11_gram30_run box35034_11_gram30_left_eq box35034_11_gram30_right_eq box35034_11_gram31_checked box35034_11_gram66_checked

def box35034_11_gram0 : Tree 11 := .split 5 0x50213210439021509140 1 7 (-99565591750783) box35034_11_gram1 box35034_11_gram30
private theorem box35034_11_gram0_checked : box35034_11_gram0.checkToFrom row35034Orientation.signs (fun _ => false) box35034_11_start = true :=
  Tree.checkToFrom_split_eq box35034_11_gram0_run box35034_11_gram0_left_eq box35034_11_gram0_right_eq box35034_11_gram1_checked box35034_11_gram30_checked

def box35034_11 : CoherenceTree 11 := .box box35034_11_gram0

theorem box35034_11_checked : box35034_11.withAngles row35034Pattern row35034Orientation.signs row35034Cuts
    (fun _ _ => false) (198946249656300, 199376114722296) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35034Pattern) (s := row35034Orientation.signs) (cuts := row35034Cuts)
    (finish := (fun _ _ => false)) (b := (198946249656300, 199376114722296)) (t := box35034_11_gram0)
    box35034_11_start_eq box35034_11_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
