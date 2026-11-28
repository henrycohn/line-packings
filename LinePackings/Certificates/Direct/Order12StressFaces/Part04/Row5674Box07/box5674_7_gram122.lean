module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

/-! # Gram checks for row 5674 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram70_right.bind (run row5674Orientation.signs 8 0x91622130321032969321213032103296916293212130321032969162932121303210329693212130321032969162932121309041))).map Grid.toRows)
private def box5674_7_gram122_run0 : Option (Grid 12) := box5674_7_gram122_run0Rows.map Grid.ofRows
private theorem box5674_7_gram122_run0_eq : (box5674_7_gram70_right.bind (run row5674Orientation.signs 8 0x91622130321032969321213032103296916293212130321032969162932121303210329693212130321032969162932121309041)) = box5674_7_gram122_run0 := by decide +kernel

private def box5674_7_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram122_run0.bind (run row5674Orientation.signs 8 0x916221303210329693212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_7_gram122_run8 : Option (Grid 12) := box5674_7_gram122_run8Rows.map Grid.ofRows
private theorem box5674_7_gram122_run8_eq : (box5674_7_gram122_run0.bind (run row5674Orientation.signs 8 0x916221303210329693212130321032969162932121303210329691629321213032103296)) = box5674_7_gram122_run8 := by decide +kernel

private def box5674_7_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram122_run8.bind (run row5674Orientation.signs 8 0x9162213032103296932121303210329691629321))).map Grid.toRows)
private def box5674_7_gram122_run16 : Option (Grid 12) := box5674_7_gram122_run16Rows.map Grid.ofRows
private theorem box5674_7_gram122_run16_eq : (box5674_7_gram122_run8.bind (run row5674Orientation.signs 8 0x9162213032103296932121303210329691629321)) = box5674_7_gram122_run16 := by decide +kernel

private def box5674_7_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram122_run16.bind (run row5674Orientation.signs 2 0x91622130))).map Grid.toRows)
private def box5674_7_gram122_run24 : Option (Grid 12) := box5674_7_gram122_run24Rows.map Grid.ofRows
private theorem box5674_7_gram122_run24_eq : (box5674_7_gram122_run16.bind (run row5674Orientation.signs 2 0x91622130)) = box5674_7_gram122_run24 := by decide +kernel

private theorem box5674_7_gram122_run : box5674_7_gram70_right.bind (run row5674Orientation.signs 26 0x91622130321032969321213032103296916293212130321032969162932121303210329693212130321032969162932121309041) = box5674_7_gram122_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x91622130321032969321213032103296916293212130321032969162932121303210329693212130321032969162932121309041 box5674_7_gram122_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x916221303210329693212130321032969162932121303210329691629321213032103296 box5674_7_gram122_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x9162213032103296932121303210329691629321 box5674_7_gram122_run16_eq (box5674_7_gram122_run24_eq)))

private def box5674_7_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram122_run24 0 0 7 9 (-67545793703079) false).map Grid.toRows)
private def box5674_7_gram122_left : Option (Grid 12) := box5674_7_gram122_leftRows.map Grid.ofRows
private theorem box5674_7_gram122_left_eq : splitChild? row5674Orientation.signs box5674_7_gram122_run24 0 0 7 9 (-67545793703079) false = box5674_7_gram122_left := by decide +kernel

private def box5674_7_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram122_run24 0 0 7 9 (-67545793703079) true).map Grid.toRows)
private def box5674_7_gram122_right : Option (Grid 12) := box5674_7_gram122_rightRows.map Grid.ofRows
private theorem box5674_7_gram122_right_eq : splitChild? row5674Orientation.signs box5674_7_gram122_run24 0 0 7 9 (-67545793703079) true = box5674_7_gram122_right := by decide +kernel

private def box5674_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram122_left.bind (run row5674Orientation.signs 8 0x3296932121303210329693212130321032969321213032103296916293212130321032969321213032103296932121303210329691629321213032103296932121303296932121303210))).map Grid.toRows)
private def box5674_7_gram123_run0 : Option (Grid 12) := box5674_7_gram123_run0Rows.map Grid.ofRows
private theorem box5674_7_gram123_run0_eq : (box5674_7_gram122_left.bind (run row5674Orientation.signs 8 0x3296932121303210329693212130321032969321213032103296916293212130321032969321213032103296932121303210329691629321213032103296932121303296932121303210)) = box5674_7_gram123_run0 := by decide +kernel

private def box5674_7_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram123_run0.bind (run row5674Orientation.signs 8 0x32969321213032103296932121303210329693212130321032969162932121303210329693212130321032969321213032103296916293212130))).map Grid.toRows)
private def box5674_7_gram123_run8 : Option (Grid 12) := box5674_7_gram123_run8Rows.map Grid.ofRows
private theorem box5674_7_gram123_run8_eq : (box5674_7_gram123_run0.bind (run row5674Orientation.signs 8 0x32969321213032103296932121303210329693212130321032969162932121303210329693212130321032969321213032103296916293212130)) = box5674_7_gram123_run8 := by decide +kernel

private def box5674_7_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram123_run8.bind (run row5674Orientation.signs 8 0x329693212130321032969321213032103296932121303210329691629321213032103296932121303210))).map Grid.toRows)
private def box5674_7_gram123_run16 : Option (Grid 12) := box5674_7_gram123_run16Rows.map Grid.ofRows
private theorem box5674_7_gram123_run16_eq : (box5674_7_gram123_run8.bind (run row5674Orientation.signs 8 0x329693212130321032969321213032103296932121303210329691629321213032103296932121303210)) = box5674_7_gram123_run16 := by decide +kernel

private def box5674_7_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram123_run16.bind (run row5674Orientation.signs 8 0x3296932121303210329693212130321032969321213032103296))).map Grid.toRows)
private def box5674_7_gram123_run24 : Option (Grid 12) := box5674_7_gram123_run24Rows.map Grid.ofRows
private theorem box5674_7_gram123_run24_eq : (box5674_7_gram123_run16.bind (run row5674Orientation.signs 8 0x3296932121303210329693212130321032969321213032103296)) = box5674_7_gram123_run24 := by decide +kernel

private def box5674_7_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram123_run24.bind (run row5674Orientation.signs 5 0x32969321213032103296))).map Grid.toRows)
private def box5674_7_gram123_run32 : Option (Grid 12) := box5674_7_gram123_run32Rows.map Grid.ofRows
private theorem box5674_7_gram123_run32_eq : (box5674_7_gram123_run24.bind (run row5674Orientation.signs 5 0x32969321213032103296)) = box5674_7_gram123_run32 := by decide +kernel

private theorem box5674_7_gram123_run : box5674_7_gram122_left.bind (run row5674Orientation.signs 37 0x3296932121303210329693212130321032969321213032103296916293212130321032969321213032103296932121303210329691629321213032103296932121303296932121303210) = box5674_7_gram123_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x3296932121303210329693212130321032969321213032103296916293212130321032969321213032103296932121303210329691629321213032103296932121303296932121303210 box5674_7_gram123_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x32969321213032103296932121303210329693212130321032969162932121303210329693212130321032969321213032103296916293212130 box5674_7_gram123_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x329693212130321032969321213032103296932121303210329691629321213032103296932121303210 box5674_7_gram123_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x3296932121303210329693212130321032969321213032103296 box5674_7_gram123_run24_eq (box5674_7_gram123_run32_eq))))

private def box5674_7_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram123_run32 0 0 3 9 (-98099704096957) false).map Grid.toRows)
private def box5674_7_gram123_left : Option (Grid 12) := box5674_7_gram123_leftRows.map Grid.ofRows
private theorem box5674_7_gram123_left_eq : splitChild? row5674Orientation.signs box5674_7_gram123_run32 0 0 3 9 (-98099704096957) false = box5674_7_gram123_left := by decide +kernel

private def box5674_7_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram123_run32 0 0 3 9 (-98099704096957) true).map Grid.toRows)
private def box5674_7_gram123_right : Option (Grid 12) := box5674_7_gram123_rightRows.map Grid.ofRows
private theorem box5674_7_gram123_right_eq : splitChild? row5674Orientation.signs box5674_7_gram123_run32 0 0 3 9 (-98099704096957) true = box5674_7_gram123_right := by decide +kernel

private def box5674_7_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram123_left.bind (run row5674Orientation.signs 8 0xb194b941b921b430b194b094b293b9324091926190319321b430213032103296b2939173b162b0624391409190319321b29371939173))).map Grid.toRows)
private def box5674_7_gram124_run0 : Option (Grid 12) := box5674_7_gram124_run0Rows.map Grid.ofRows
private theorem box5674_7_gram124_run0_eq : (box5674_7_gram123_left.bind (run row5674Orientation.signs 8 0xb194b941b921b430b194b094b293b9324091926190319321b430213032103296b2939173b162b0624391409190319321b29371939173)) = box5674_7_gram124_run0 := by decide +kernel

private def box5674_7_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram124_run0.bind (run row5674Orientation.signs 8 0xb194b941b921b430b194b094b293b9324091926190319321b430213032103296b2939173b162))).map Grid.toRows)
private def box5674_7_gram124_run8 : Option (Grid 12) := box5674_7_gram124_run8Rows.map Grid.ofRows
private theorem box5674_7_gram124_run8_eq : (box5674_7_gram124_run0.bind (run row5674Orientation.signs 8 0xb194b941b921b430b194b094b293b9324091926190319321b430213032103296b2939173b162)) = box5674_7_gram124_run8 := by decide +kernel

private def box5674_7_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram124_run8.bind (run row5674Orientation.signs 8 0xb194b941b921b430b194b094b293b932409192619031))).map Grid.toRows)
private def box5674_7_gram124_run16 : Option (Grid 12) := box5674_7_gram124_run16Rows.map Grid.ofRows
private theorem box5674_7_gram124_run16_eq : (box5674_7_gram124_run8.bind (run row5674Orientation.signs 8 0xb194b941b921b430b194b094b293b932409192619031)) = box5674_7_gram124_run16 := by decide +kernel

private def box5674_7_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram124_run16.bind (run row5674Orientation.signs 3 0xb194b941b921))).map Grid.toRows)
private def box5674_7_gram124_run24 : Option (Grid 12) := box5674_7_gram124_run24Rows.map Grid.ofRows
private theorem box5674_7_gram124_run24_eq : (box5674_7_gram124_run16.bind (run row5674Orientation.signs 3 0xb194b941b921)) = box5674_7_gram124_run24 := by decide +kernel

private theorem box5674_7_gram124_run : box5674_7_gram123_left.bind (run row5674Orientation.signs 27 0xb194b941b921b430b194b094b293b9324091926190319321b430213032103296b2939173b162b0624391409190319321b29371939173) = box5674_7_gram124_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0xb194b941b921b430b194b094b293b9324091926190319321b430213032103296b2939173b162b0624391409190319321b29371939173 box5674_7_gram124_run0_eq (run_from_eq row5674Orientation.signs 8 11 0xb194b941b921b430b194b094b293b9324091926190319321b430213032103296b2939173b162 box5674_7_gram124_run8_eq (run_from_eq row5674Orientation.signs 8 3 0xb194b941b921b430b194b094b293b932409192619031 box5674_7_gram124_run16_eq (box5674_7_gram124_run24_eq)))

def box5674_7_gram124 : Tree 12 := .close 27 0xb194b941b921b430b194b094b293b9324091926190319321b430213032103296b2939173b162b0624391409190319321b29371939173
private theorem box5674_7_gram124_checked : box5674_7_gram124.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram123_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram124_run (by decide +kernel)

private def box5674_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram123_right.bind (run row5674Orientation.signs 8 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3ba93b2939263906393629162b9329032603240919261213053203210a39753963296b293906393629162603221303210))).map Grid.toRows)
private def box5674_7_gram125_run0 : Option (Grid 12) := box5674_7_gram125_run0Rows.map Grid.ofRows
private theorem box5674_7_gram125_run0_eq : (box5674_7_gram123_right.bind (run row5674Orientation.signs 8 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3ba93b2939263906393629162b9329032603240919261213053203210a39753963296b293906393629162603221303210)) = box5674_7_gram125_run0 := by decide +kernel

private def box5674_7_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram125_run0.bind (run row5674Orientation.signs 8 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3ba93b2939263906393629162b9329032603240919261213053203210a3975396))).map Grid.toRows)
private def box5674_7_gram125_run8 : Option (Grid 12) := box5674_7_gram125_run8Rows.map Grid.ofRows
private theorem box5674_7_gram125_run8_eq : (box5674_7_gram125_run0.bind (run row5674Orientation.signs 8 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3ba93b2939263906393629162b9329032603240919261213053203210a3975396)) = box5674_7_gram125_run8 := by decide +kernel

private def box5674_7_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram125_run8.bind (run row5674Orientation.signs 8 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3ba93b2939263906393629162b9329032))).map Grid.toRows)
private def box5674_7_gram125_run16 : Option (Grid 12) := box5674_7_gram125_run16Rows.map Grid.ofRows
private theorem box5674_7_gram125_run16_eq : (box5674_7_gram125_run8.bind (run row5674Orientation.signs 8 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3ba93b2939263906393629162b9329032)) = box5674_7_gram125_run16 := by decide +kernel

private def box5674_7_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram125_run16.bind (run row5674Orientation.signs 8 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3))).map Grid.toRows)
private def box5674_7_gram125_run24 : Option (Grid 12) := box5674_7_gram125_run24Rows.map Grid.ofRows
private theorem box5674_7_gram125_run24_eq : (box5674_7_gram125_run16.bind (run row5674Orientation.signs 8 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3)) = box5674_7_gram125_run24 := by decide +kernel

private def box5674_7_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram125_run24.bind (run row5674Orientation.signs 7 0xb194b463b3a2649243929362b162))).map Grid.toRows)
private def box5674_7_gram125_run32 : Option (Grid 12) := box5674_7_gram125_run32Rows.map Grid.ofRows
private theorem box5674_7_gram125_run32_eq : (box5674_7_gram125_run24.bind (run row5674Orientation.signs 7 0xb194b463b3a2649243929362b162)) = box5674_7_gram125_run32 := by decide +kernel

private theorem box5674_7_gram125_run : box5674_7_gram123_right.bind (run row5674Orientation.signs 39 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3ba93b2939263906393629162b9329032603240919261213053203210a39753963296b293906393629162603221303210) = box5674_7_gram125_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3ba93b2939263906393629162b9329032603240919261213053203210a39753963296b293906393629162603221303210 box5674_7_gram125_run0_eq (run_from_eq row5674Orientation.signs 8 23 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3ba93b2939263906393629162b9329032603240919261213053203210a3975396 box5674_7_gram125_run8_eq (run_from_eq row5674Orientation.signs 8 15 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3ba93b2939263906393629162b9329032 box5674_7_gram125_run16_eq (run_from_eq row5674Orientation.signs 8 7 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3 box5674_7_gram125_run24_eq (box5674_7_gram125_run32_eq))))

def box5674_7_gram125 : Tree 12 := .close 39 0xb194b463b3a2649243929362b16242914290213042103210a29595b3a2b3ba93b2939263906393629162b9329032603240919261213053203210a39753963296b293906393629162603221303210
private theorem box5674_7_gram125_checked : box5674_7_gram125.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram123_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram125_run (by decide +kernel)

def box5674_7_gram123 : Tree 12 := .split 37 0x3296932121303210329693212130321032969321213032103296916293212130321032969321213032103296932121303210329691629321213032103296932121303296932121303210 3 9 (-98099704096957) box5674_7_gram124 box5674_7_gram125
private theorem box5674_7_gram123_checked : box5674_7_gram123.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram122_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram123_run box5674_7_gram123_left_eq box5674_7_gram123_right_eq box5674_7_gram124_checked box5674_7_gram125_checked

private def box5674_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram122_right.bind (run row5674Orientation.signs 8 0x32967693b29393212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_7_gram126_run0 : Option (Grid 12) := box5674_7_gram126_run0Rows.map Grid.ofRows
private theorem box5674_7_gram126_run0_eq : (box5674_7_gram122_right.bind (run row5674Orientation.signs 8 0x32967693b29393212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_7_gram126_run0 := by decide +kernel

private def box5674_7_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram126_run0.bind (run row5674Orientation.signs 8 0x32967693b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_7_gram126_run8 : Option (Grid 12) := box5674_7_gram126_run8Rows.map Grid.ofRows
private theorem box5674_7_gram126_run8_eq : (box5674_7_gram126_run0.bind (run row5674Orientation.signs 8 0x32967693b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162)) = box5674_7_gram126_run8 := by decide +kernel

private def box5674_7_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram126_run8.bind (run row5674Orientation.signs 8 0x32967693b2939321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_7_gram126_run16 : Option (Grid 12) := box5674_7_gram126_run16Rows.map Grid.ofRows
private theorem box5674_7_gram126_run16_eq : (box5674_7_gram126_run8.bind (run row5674Orientation.signs 8 0x32967693b2939321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130)) = box5674_7_gram126_run16 := by decide +kernel

private def box5674_7_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram126_run16.bind (run row5674Orientation.signs 8 0x32967693b29393212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_7_gram126_run24 : Option (Grid 12) := box5674_7_gram126_run24Rows.map Grid.ofRows
private theorem box5674_7_gram126_run24_eq : (box5674_7_gram126_run16.bind (run row5674Orientation.signs 8 0x32967693b29393212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296)) = box5674_7_gram126_run24 := by decide +kernel

private def box5674_7_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram126_run24.bind (run row5674Orientation.signs 8 0x32967693b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321))).map Grid.toRows)
private def box5674_7_gram126_run32 : Option (Grid 12) := box5674_7_gram126_run32Rows.map Grid.ofRows
private theorem box5674_7_gram126_run32_eq : (box5674_7_gram126_run24.bind (run row5674Orientation.signs 8 0x32967693b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321)) = box5674_7_gram126_run32 := by decide +kernel

private def box5674_7_gram126_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram126_run32.bind (run row5674Orientation.signs 8 0x32967693b2939321213032103296936291629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_7_gram126_run40 : Option (Grid 12) := box5674_7_gram126_run40Rows.map Grid.ofRows
private theorem box5674_7_gram126_run40_eq : (box5674_7_gram126_run32.bind (run row5674Orientation.signs 8 0x32967693b2939321213032103296936291629321213032103296916293212130321032969162932121303210)) = box5674_7_gram126_run40 := by decide +kernel

private def box5674_7_gram126_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram126_run40.bind (run row5674Orientation.signs 8 0x32967693b29393212130321032969362916293212130321032969162))).map Grid.toRows)
private def box5674_7_gram126_run48 : Option (Grid 12) := box5674_7_gram126_run48Rows.map Grid.ofRows
private theorem box5674_7_gram126_run48_eq : (box5674_7_gram126_run40.bind (run row5674Orientation.signs 8 0x32967693b29393212130321032969362916293212130321032969162)) = box5674_7_gram126_run48 := by decide +kernel

private def box5674_7_gram126_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram126_run48.bind (run row5674Orientation.signs 6 0x32967693b293932121303210))).map Grid.toRows)
private def box5674_7_gram126_run56 : Option (Grid 12) := box5674_7_gram126_run56Rows.map Grid.ofRows
private theorem box5674_7_gram126_run56_eq : (box5674_7_gram126_run48.bind (run row5674Orientation.signs 6 0x32967693b293932121303210)) = box5674_7_gram126_run56 := by decide +kernel

private theorem box5674_7_gram126_run : box5674_7_gram122_right.bind (run row5674Orientation.signs 62 0x32967693b29393212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210) = box5674_7_gram126_run56 :=
  run_from_eq row5674Orientation.signs 8 54 0x32967693b29393212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_7_gram126_run0_eq (run_from_eq row5674Orientation.signs 8 46 0x32967693b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162 box5674_7_gram126_run8_eq (run_from_eq row5674Orientation.signs 8 38 0x32967693b2939321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130 box5674_7_gram126_run16_eq (run_from_eq row5674Orientation.signs 8 30 0x32967693b29393212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296 box5674_7_gram126_run24_eq (run_from_eq row5674Orientation.signs 8 22 0x32967693b293932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321 box5674_7_gram126_run32_eq (run_from_eq row5674Orientation.signs 8 14 0x32967693b2939321213032103296936291629321213032103296916293212130321032969162932121303210 box5674_7_gram126_run40_eq (run_from_eq row5674Orientation.signs 8 6 0x32967693b29393212130321032969362916293212130321032969162 box5674_7_gram126_run48_eq (box5674_7_gram126_run56_eq)))))))

private def box5674_7_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram126_run56 0 0 3 9 (-98099704096957) false).map Grid.toRows)
private def box5674_7_gram126_left : Option (Grid 12) := box5674_7_gram126_leftRows.map Grid.ofRows
private theorem box5674_7_gram126_left_eq : splitChild? row5674Orientation.signs box5674_7_gram126_run56 0 0 3 9 (-98099704096957) false = box5674_7_gram126_left := by decide +kernel

private def box5674_7_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram126_run56 0 0 3 9 (-98099704096957) true).map Grid.toRows)
private def box5674_7_gram126_right : Option (Grid 12) := box5674_7_gram126_rightRows.map Grid.ofRows
private theorem box5674_7_gram126_right_eq : splitChild? row5674Orientation.signs box5674_7_gram126_run56 0 0 3 9 (-98099704096957) true = box5674_7_gram126_right := by decide +kernel

private def box5674_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram126_left.bind (run row5674Orientation.signs 8 0x21b6b194b941b43021303210b396b194b094b162b062b93243914091926190319321b43021303210b3963296b2939173b062b93260324391409190319321213032109173))).map Grid.toRows)
private def box5674_7_gram127_run0 : Option (Grid 12) := box5674_7_gram127_run0Rows.map Grid.ofRows
private theorem box5674_7_gram127_run0_eq : (box5674_7_gram126_left.bind (run row5674Orientation.signs 8 0x21b6b194b941b43021303210b396b194b094b162b062b93243914091926190319321b43021303210b3963296b2939173b062b93260324391409190319321213032109173)) = box5674_7_gram127_run0 := by decide +kernel

private def box5674_7_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram127_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b43021303210b396b194b094b162b062b93243914091926190319321b43021303210b3963296b2939173b062b932))).map Grid.toRows)
private def box5674_7_gram127_run8 : Option (Grid 12) := box5674_7_gram127_run8Rows.map Grid.ofRows
private theorem box5674_7_gram127_run8_eq : (box5674_7_gram127_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b43021303210b396b194b094b162b062b93243914091926190319321b43021303210b3963296b2939173b062b932)) = box5674_7_gram127_run8 := by decide +kernel

private def box5674_7_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram127_run8.bind (run row5674Orientation.signs 8 0x21b6b194b941b43021303210b396b194b094b162b062b93243914091926190319321b430))).map Grid.toRows)
private def box5674_7_gram127_run16 : Option (Grid 12) := box5674_7_gram127_run16Rows.map Grid.ofRows
private theorem box5674_7_gram127_run16_eq : (box5674_7_gram127_run8.bind (run row5674Orientation.signs 8 0x21b6b194b941b43021303210b396b194b094b162b062b93243914091926190319321b430)) = box5674_7_gram127_run16 := by decide +kernel

private def box5674_7_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram127_run16.bind (run row5674Orientation.signs 8 0x21b6b194b941b43021303210b396b194b094b162))).map Grid.toRows)
private def box5674_7_gram127_run24 : Option (Grid 12) := box5674_7_gram127_run24Rows.map Grid.ofRows
private theorem box5674_7_gram127_run24_eq : (box5674_7_gram127_run16.bind (run row5674Orientation.signs 8 0x21b6b194b941b43021303210b396b194b094b162)) = box5674_7_gram127_run24 := by decide +kernel

private def box5674_7_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram127_run24.bind (run row5674Orientation.signs 2 0x21b6b194))).map Grid.toRows)
private def box5674_7_gram127_run32 : Option (Grid 12) := box5674_7_gram127_run32Rows.map Grid.ofRows
private theorem box5674_7_gram127_run32_eq : (box5674_7_gram127_run24.bind (run row5674Orientation.signs 2 0x21b6b194)) = box5674_7_gram127_run32 := by decide +kernel

private theorem box5674_7_gram127_run : box5674_7_gram126_left.bind (run row5674Orientation.signs 34 0x21b6b194b941b43021303210b396b194b094b162b062b93243914091926190319321b43021303210b3963296b2939173b062b93260324391409190319321213032109173) = box5674_7_gram127_run32 :=
  run_from_eq row5674Orientation.signs 8 26 0x21b6b194b941b43021303210b396b194b094b162b062b93243914091926190319321b43021303210b3963296b2939173b062b93260324391409190319321213032109173 box5674_7_gram127_run0_eq (run_from_eq row5674Orientation.signs 8 18 0x21b6b194b941b43021303210b396b194b094b162b062b93243914091926190319321b43021303210b3963296b2939173b062b932 box5674_7_gram127_run8_eq (run_from_eq row5674Orientation.signs 8 10 0x21b6b194b941b43021303210b396b194b094b162b062b93243914091926190319321b430 box5674_7_gram127_run16_eq (run_from_eq row5674Orientation.signs 8 2 0x21b6b194b941b43021303210b396b194b094b162 box5674_7_gram127_run24_eq (box5674_7_gram127_run32_eq))))

def box5674_7_gram127 : Tree 12 := .close 34 0x21b6b194b941b43021303210b396b194b094b162b062b93243914091926190319321b43021303210b3963296b2939173b062b93260324391409190319321213032109173
private theorem box5674_7_gram127_checked : box5674_7_gram127.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram126_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram127_run (by decide +kernel)

private def box5674_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram126_right.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162b0625062b932613260329261213053203210a397509795b653963296b29391739263716390639362b932603221303210))).map Grid.toRows)
private def box5674_7_gram128_run0 : Option (Grid 12) := box5674_7_gram128_run0Rows.map Grid.ofRows
private theorem box5674_7_gram128_run0_eq : (box5674_7_gram126_right.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162b0625062b932613260329261213053203210a397509795b653963296b29391739263716390639362b932603221303210)) = box5674_7_gram128_run0 := by decide +kernel

private def box5674_7_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram128_run0.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162b0625062b932613260329261213053203210a397509795b653963296b2939173))).map Grid.toRows)
private def box5674_7_gram128_run8 : Option (Grid 12) := box5674_7_gram128_run8Rows.map Grid.ofRows
private theorem box5674_7_gram128_run8_eq : (box5674_7_gram128_run0.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162b0625062b932613260329261213053203210a397509795b653963296b2939173)) = box5674_7_gram128_run8 := by decide +kernel

private def box5674_7_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram128_run8.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162b0625062b93261326032926121305320))).map Grid.toRows)
private def box5674_7_gram128_run16 : Option (Grid 12) := box5674_7_gram128_run16Rows.map Grid.ofRows
private theorem box5674_7_gram128_run16_eq : (box5674_7_gram128_run8.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162b0625062b93261326032926121305320)) = box5674_7_gram128_run16 := by decide +kernel

private def box5674_7_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram128_run16.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162))).map Grid.toRows)
private def box5674_7_gram128_run24 : Option (Grid 12) := box5674_7_gram128_run24Rows.map Grid.ofRows
private theorem box5674_7_gram128_run24_eq : (box5674_7_gram128_run16.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162)) = box5674_7_gram128_run24 := by decide +kernel

private def box5674_7_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram128_run24.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b293))).map Grid.toRows)
private def box5674_7_gram128_run32 : Option (Grid 12) := box5674_7_gram128_run32Rows.map Grid.ofRows
private theorem box5674_7_gram128_run32_eq : (box5674_7_gram128_run24.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b293)) = box5674_7_gram128_run32 := by decide +kernel

private def box5674_7_gram128_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram128_run32.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b0213051203210))).map Grid.toRows)
private def box5674_7_gram128_run40 : Option (Grid 12) := box5674_7_gram128_run40Rows.map Grid.ofRows
private theorem box5674_7_gram128_run40_eq : (box5674_7_gram128_run32.bind (run row5674Orientation.signs 8 0x729595b37593729393625362b9329261652165b053b0213051203210)) = box5674_7_gram128_run40 := by decide +kernel

private def box5674_7_gram128_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram128_run40.bind (run row5674Orientation.signs 6 0x729595b37593729393625362))).map Grid.toRows)
private def box5674_7_gram128_run48 : Option (Grid 12) := box5674_7_gram128_run48Rows.map Grid.ofRows
private theorem box5674_7_gram128_run48_eq : (box5674_7_gram128_run40.bind (run row5674Orientation.signs 6 0x729595b37593729393625362)) = box5674_7_gram128_run48 := by decide +kernel

private theorem box5674_7_gram128_run : box5674_7_gram126_right.bind (run row5674Orientation.signs 54 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162b0625062b932613260329261213053203210a397509795b653963296b29391739263716390639362b932603221303210) = box5674_7_gram128_run48 :=
  run_from_eq row5674Orientation.signs 8 46 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162b0625062b932613260329261213053203210a397509795b653963296b29391739263716390639362b932603221303210 box5674_7_gram128_run0_eq (run_from_eq row5674Orientation.signs 8 38 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162b0625062b932613260329261213053203210a397509795b653963296b2939173 box5674_7_gram128_run8_eq (run_from_eq row5674Orientation.signs 8 30 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162b0625062b93261326032926121305320 box5674_7_gram128_run16_eq (run_from_eq row5674Orientation.signs 8 22 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162 box5674_7_gram128_run24_eq (run_from_eq row5674Orientation.signs 8 14 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b293 box5674_7_gram128_run32_eq (run_from_eq row5674Orientation.signs 8 6 0x729595b37593729393625362b9329261652165b053b0213051203210 box5674_7_gram128_run40_eq (box5674_7_gram128_run48_eq))))))

def box5674_7_gram128 : Tree 12 := .close 54 0x729595b37593729393625362b9329261652165b053b021305120321095ba509795b6b39651b3ba937593b2939263906365b253b261929362b1629162b0625062b932613260329261213053203210a397509795b653963296b29391739263716390639362b932603221303210
private theorem box5674_7_gram128_checked : box5674_7_gram128.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram126_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram128_run (by decide +kernel)

def box5674_7_gram126 : Tree 12 := .split 62 0x32967693b29393212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 3 9 (-98099704096957) box5674_7_gram127 box5674_7_gram128
private theorem box5674_7_gram126_checked : box5674_7_gram126.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram122_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram126_run box5674_7_gram126_left_eq box5674_7_gram126_right_eq box5674_7_gram127_checked box5674_7_gram128_checked

def box5674_7_gram122 : Tree 12 := .split 26 0x91622130321032969321213032103296916293212130321032969162932121303210329693212130321032969162932121309041 7 9 (-67545793703079) box5674_7_gram123 box5674_7_gram126
theorem box5674_7_gram122_checked : box5674_7_gram122.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram70_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram122_run box5674_7_gram122_left_eq box5674_7_gram122_right_eq box5674_7_gram123_checked box5674_7_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
