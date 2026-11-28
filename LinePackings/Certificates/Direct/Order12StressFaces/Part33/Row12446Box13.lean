module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12446_13_start : Option (Grid 12) := box12446_13_startRows.map Grid.ofRows
private theorem box12446_13_start_eq : (some (angleStart row12446Pattern row12446Cuts (208590549928640, 208959985835573))) = box12446_13_start := by decide +kernel

private def box12446_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_start.bind (run row12446Orientation.signs 8 0x2130a3b463b4b1a461a44253a372a072))).map Grid.toRows)
private def box12446_13_gram0_run0 : Option (Grid 12) := box12446_13_gram0_run0Rows.map Grid.ofRows
private theorem box12446_13_gram0_run0_eq : (box12446_13_start.bind (run row12446Orientation.signs 8 0x2130a3b463b4b1a461a44253a372a072)) = box12446_13_gram0_run0 := by decide +kernel

private theorem box12446_13_gram0_run : box12446_13_start.bind (run row12446Orientation.signs 8 0x2130a3b463b4b1a461a44253a372a072) = box12446_13_gram0_run0 :=
  box12446_13_gram0_run0_eq

private def box12446_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram0_run0 0 0 3 4 (104777512056598) false).map Grid.toRows)
private def box12446_13_gram0_left : Option (Grid 12) := box12446_13_gram0_leftRows.map Grid.ofRows
private theorem box12446_13_gram0_left_eq : splitChild? row12446Orientation.signs box12446_13_gram0_run0 0 0 3 4 (104777512056598) false = box12446_13_gram0_left := by decide +kernel

private def box12446_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram0_run0 0 0 3 4 (104777512056598) true).map Grid.toRows)
private def box12446_13_gram0_right : Option (Grid 12) := box12446_13_gram0_rightRows.map Grid.ofRows
private theorem box12446_13_gram0_right_eq : splitChild? row12446Orientation.signs box12446_13_gram0_run0 0 0 3 4 (104777512056598) true = box12446_13_gram0_right := by decide +kernel

private theorem box12446_13_gram1_run : box12446_13_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_13_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_13_gram0_left

private def box12446_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram0_left 0 0 3 10 (-105369267758398) false).map Grid.toRows)
private def box12446_13_gram1_left : Option (Grid 12) := box12446_13_gram1_leftRows.map Grid.ofRows
private theorem box12446_13_gram1_left_eq : splitChild? row12446Orientation.signs box12446_13_gram0_left 0 0 3 10 (-105369267758398) false = box12446_13_gram1_left := by decide +kernel

private def box12446_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram0_left 0 0 3 10 (-105369267758398) true).map Grid.toRows)
private def box12446_13_gram1_right : Option (Grid 12) := box12446_13_gram1_rightRows.map Grid.ofRows
private theorem box12446_13_gram1_right_eq : splitChild? row12446Orientation.signs box12446_13_gram0_left 0 0 3 10 (-105369267758398) true = box12446_13_gram1_right := by decide +kernel

private def box12446_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram1_left.bind (run row12446Orientation.signs 6 0x84a9a85353a7b3a481a3a543))).map Grid.toRows)
private def box12446_13_gram2_run0 : Option (Grid 12) := box12446_13_gram2_run0Rows.map Grid.ofRows
private theorem box12446_13_gram2_run0_eq : (box12446_13_gram1_left.bind (run row12446Orientation.signs 6 0x84a9a85353a7b3a481a3a543)) = box12446_13_gram2_run0 := by decide +kernel

private theorem box12446_13_gram2_run : box12446_13_gram1_left.bind (run row12446Orientation.signs 6 0x84a9a85353a7b3a481a3a543) = box12446_13_gram2_run0 :=
  box12446_13_gram2_run0_eq

private def box12446_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram2_run0 0 0 3 4 (66229902079463) false).map Grid.toRows)
private def box12446_13_gram2_left : Option (Grid 12) := box12446_13_gram2_leftRows.map Grid.ofRows
private theorem box12446_13_gram2_left_eq : splitChild? row12446Orientation.signs box12446_13_gram2_run0 0 0 3 4 (66229902079463) false = box12446_13_gram2_left := by decide +kernel

private def box12446_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram2_run0 0 0 3 4 (66229902079463) true).map Grid.toRows)
private def box12446_13_gram2_right : Option (Grid 12) := box12446_13_gram2_rightRows.map Grid.ofRows
private theorem box12446_13_gram2_right_eq : splitChild? row12446Orientation.signs box12446_13_gram2_run0 0 0 3 4 (66229902079463) true = box12446_13_gram2_right := by decide +kernel

private def box12446_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram2_left.bind (run row12446Orientation.signs 4 0xb064604363a44031))).map Grid.toRows)
private def box12446_13_gram3_run0 : Option (Grid 12) := box12446_13_gram3_run0Rows.map Grid.ofRows
private theorem box12446_13_gram3_run0_eq : (box12446_13_gram2_left.bind (run row12446Orientation.signs 4 0xb064604363a44031)) = box12446_13_gram3_run0 := by decide +kernel

private theorem box12446_13_gram3_run : box12446_13_gram2_left.bind (run row12446Orientation.signs 4 0xb064604363a44031) = box12446_13_gram3_run0 :=
  box12446_13_gram3_run0_eq

private def box12446_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram3_run0 0 0 3 10 (-132705422734380) false).map Grid.toRows)
private def box12446_13_gram3_left : Option (Grid 12) := box12446_13_gram3_leftRows.map Grid.ofRows
private theorem box12446_13_gram3_left_eq : splitChild? row12446Orientation.signs box12446_13_gram3_run0 0 0 3 10 (-132705422734380) false = box12446_13_gram3_left := by decide +kernel

private def box12446_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram3_run0 0 0 3 10 (-132705422734380) true).map Grid.toRows)
private def box12446_13_gram3_right : Option (Grid 12) := box12446_13_gram3_rightRows.map Grid.ofRows
private theorem box12446_13_gram3_right_eq : splitChild? row12446Orientation.signs box12446_13_gram3_run0 0 0 3 10 (-132705422734380) true = box12446_13_gram3_right := by decide +kernel

private def box12446_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram3_left.bind (run row12446Orientation.signs 19 0xb43242a13241a2302130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3a083ba43a543))).map Grid.toRows)
private def box12446_13_gram4_run0 : Option (Grid 12) := box12446_13_gram4_run0Rows.map Grid.ofRows
private theorem box12446_13_gram4_run0_eq : (box12446_13_gram3_left.bind (run row12446Orientation.signs 19 0xb43242a13241a2302130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3a083ba43a543)) = box12446_13_gram4_run0 := by decide +kernel

private theorem box12446_13_gram4_run : box12446_13_gram3_left.bind (run row12446Orientation.signs 19 0xb43242a13241a2302130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3a083ba43a543) = box12446_13_gram4_run0 :=
  box12446_13_gram4_run0_eq

def box12446_13_gram4 : Tree 12 := .close 19 0xb43242a13241a2302130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3a083ba43a543
private theorem box12446_13_gram4_checked : box12446_13_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_13_gram4_run (by decide +kernel)

private def box12446_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031))).map Grid.toRows)
private def box12446_13_gram5_run0 : Option (Grid 12) := box12446_13_gram5_run0Rows.map Grid.ofRows
private theorem box12446_13_gram5_run0_eq : (box12446_13_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031)) = box12446_13_gram5_run0 := by decide +kernel

private theorem box12446_13_gram5_run : box12446_13_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031) = box12446_13_gram5_run0 :=
  box12446_13_gram5_run0_eq

private def box12446_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram5_run0 0 0 3 4 (46956097090895) false).map Grid.toRows)
private def box12446_13_gram5_left : Option (Grid 12) := box12446_13_gram5_leftRows.map Grid.ofRows
private theorem box12446_13_gram5_left_eq : splitChild? row12446Orientation.signs box12446_13_gram5_run0 0 0 3 4 (46956097090895) false = box12446_13_gram5_left := by decide +kernel

private def box12446_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram5_run0 0 0 3 4 (46956097090895) true).map Grid.toRows)
private def box12446_13_gram5_right : Option (Grid 12) := box12446_13_gram5_rightRows.map Grid.ofRows
private theorem box12446_13_gram5_right_eq : splitChild? row12446Orientation.signs box12446_13_gram5_run0 0 0 3 4 (46956097090895) true = box12446_13_gram5_right := by decide +kernel

private def box12446_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram5_left.bind (run row12446Orientation.signs 29 0x84a9a8433240421084a9a843213084a9a84332404210213084a9a8433240421084a9213032404210213032404210a84321303240421063a44031))).map Grid.toRows)
private def box12446_13_gram6_run0 : Option (Grid 12) := box12446_13_gram6_run0Rows.map Grid.ofRows
private theorem box12446_13_gram6_run0_eq : (box12446_13_gram5_left.bind (run row12446Orientation.signs 29 0x84a9a8433240421084a9a843213084a9a84332404210213084a9a8433240421084a9213032404210213032404210a84321303240421063a44031)) = box12446_13_gram6_run0 := by decide +kernel

private theorem box12446_13_gram6_run : box12446_13_gram5_left.bind (run row12446Orientation.signs 29 0x84a9a8433240421084a9a843213084a9a84332404210213084a9a8433240421084a9213032404210213032404210a84321303240421063a44031) = box12446_13_gram6_run0 :=
  box12446_13_gram6_run0_eq

private def box12446_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram6_run0 0 0 3 10 (-119037345246389) false).map Grid.toRows)
private def box12446_13_gram6_left : Option (Grid 12) := box12446_13_gram6_leftRows.map Grid.ofRows
private theorem box12446_13_gram6_left_eq : splitChild? row12446Orientation.signs box12446_13_gram6_run0 0 0 3 10 (-119037345246389) false = box12446_13_gram6_left := by decide +kernel

private def box12446_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram6_run0 0 0 3 10 (-119037345246389) true).map Grid.toRows)
private def box12446_13_gram6_right : Option (Grid 12) := box12446_13_gram6_rightRows.map Grid.ofRows
private theorem box12446_13_gram6_right_eq : splitChild? row12446Orientation.signs box12446_13_gram6_run0 0 0 3 10 (-119037345246389) true = box12446_13_gram6_right := by decide +kernel

private def box12446_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram6_left.bind (run row12446Orientation.signs 32 0x312021bab1a832a663b4a1b4a894b253ba43b1a2b352a2b1b2a13241213084a9b1a8a27632b5a89476a3b2a13240421084a9b1a853a7a276b3a463a4a89476a384a381a3ba43a5432130))).map Grid.toRows)
private def box12446_13_gram7_run0 : Option (Grid 12) := box12446_13_gram7_run0Rows.map Grid.ofRows
private theorem box12446_13_gram7_run0_eq : (box12446_13_gram6_left.bind (run row12446Orientation.signs 32 0x312021bab1a832a663b4a1b4a894b253ba43b1a2b352a2b1b2a13241213084a9b1a8a27632b5a89476a3b2a13240421084a9b1a853a7a276b3a463a4a89476a384a381a3ba43a5432130)) = box12446_13_gram7_run0 := by decide +kernel

private def box12446_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram7_run0.bind (run row12446Orientation.signs 5 0x312021bab1a832a663b4))).map Grid.toRows)
private def box12446_13_gram7_run32 : Option (Grid 12) := box12446_13_gram7_run32Rows.map Grid.ofRows
private theorem box12446_13_gram7_run32_eq : (box12446_13_gram7_run0.bind (run row12446Orientation.signs 5 0x312021bab1a832a663b4)) = box12446_13_gram7_run32 := by decide +kernel

private theorem box12446_13_gram7_run : box12446_13_gram6_left.bind (run row12446Orientation.signs 37 0x312021bab1a832a663b4a1b4a894b253ba43b1a2b352a2b1b2a13241213084a9b1a8a27632b5a89476a3b2a13240421084a9b1a853a7a276b3a463a4a89476a384a381a3ba43a5432130) = box12446_13_gram7_run32 :=
  run_from_eq row12446Orientation.signs 32 5 0x312021bab1a832a663b4a1b4a894b253ba43b1a2b352a2b1b2a13241213084a9b1a8a27632b5a89476a3b2a13240421084a9b1a853a7a276b3a463a4a89476a384a381a3ba43a5432130 box12446_13_gram7_run0_eq (box12446_13_gram7_run32_eq)

def box12446_13_gram7 : Tree 12 := .close 37 0x312021bab1a832a663b4a1b4a894b253ba43b1a2b352a2b1b2a13241213084a9b1a8a27632b5a89476a3b2a13240421084a9b1a853a7a276b3a463a4a89476a384a381a3ba43a5432130
private theorem box12446_13_gram7_checked : box12446_13_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box12446_13_gram7_run (by decide +kernel)

private def box12446_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram6_right.bind (run row12446Orientation.signs 15 0x324042102130324042102130324042102130324042102130324042102130))).map Grid.toRows)
private def box12446_13_gram8_run0 : Option (Grid 12) := box12446_13_gram8_run0Rows.map Grid.ofRows
private theorem box12446_13_gram8_run0_eq : (box12446_13_gram6_right.bind (run row12446Orientation.signs 15 0x324042102130324042102130324042102130324042102130324042102130)) = box12446_13_gram8_run0 := by decide +kernel

private theorem box12446_13_gram8_run : box12446_13_gram6_right.bind (run row12446Orientation.signs 15 0x324042102130324042102130324042102130324042102130324042102130) = box12446_13_gram8_run0 :=
  box12446_13_gram8_run0_eq

private def box12446_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram8_run0 0 0 3 4 (37319194596611) false).map Grid.toRows)
private def box12446_13_gram8_left : Option (Grid 12) := box12446_13_gram8_leftRows.map Grid.ofRows
private theorem box12446_13_gram8_left_eq : splitChild? row12446Orientation.signs box12446_13_gram8_run0 0 0 3 4 (37319194596611) false = box12446_13_gram8_left := by decide +kernel

private def box12446_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram8_run0 0 0 3 4 (37319194596611) true).map Grid.toRows)
private def box12446_13_gram8_right : Option (Grid 12) := box12446_13_gram8_rightRows.map Grid.ofRows
private theorem box12446_13_gram8_right_eq : splitChild? row12446Orientation.signs box12446_13_gram8_run0 0 0 3 4 (37319194596611) true = box12446_13_gram8_right := by decide +kernel

private def box12446_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram8_left.bind (run row12446Orientation.signs 32 0xb432321021bab398b183a2634253ba43b943b243b3522130321021bab1a8b39853a7b26563b4a2634263ba43b943a543b1a2b352653232402130b39853a763b4a26342634253ba43b943b3526340324063b44253b1436043b352b340b24032404253a843a543b043b052324053a784934253a54350433240421053a7b2a593a463a4a54365434031))).map Grid.toRows)
private def box12446_13_gram9_run0 : Option (Grid 12) := box12446_13_gram9_run0Rows.map Grid.ofRows
private theorem box12446_13_gram9_run0_eq : (box12446_13_gram8_left.bind (run row12446Orientation.signs 32 0xb432321021bab398b183a2634253ba43b943b243b3522130321021bab1a8b39853a7b26563b4a2634263ba43b943a543b1a2b352653232402130b39853a763b4a26342634253ba43b943b3526340324063b44253b1436043b352b340b24032404253a843a543b043b052324053a784934253a54350433240421053a7b2a593a463a4a54365434031)) = box12446_13_gram9_run0 := by decide +kernel

private def box12446_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram9_run0.bind (run row12446Orientation.signs 32 0xb432321021bab398b183a2634253ba43b943b243b3522130321021bab1a8b39853a7b26563b4a2634263ba43b943a543b1a2b352653232402130b39853a763b4a26342634253ba43))).map Grid.toRows)
private def box12446_13_gram9_run32 : Option (Grid 12) := box12446_13_gram9_run32Rows.map Grid.ofRows
private theorem box12446_13_gram9_run32_eq : (box12446_13_gram9_run0.bind (run row12446Orientation.signs 32 0xb432321021bab398b183a2634253ba43b943b243b3522130321021bab1a8b39853a7b26563b4a2634263ba43b943a543b1a2b352653232402130b39853a763b4a26342634253ba43)) = box12446_13_gram9_run32 := by decide +kernel

private def box12446_13_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram9_run32.bind (run row12446Orientation.signs 4 0xb432321021bab398))).map Grid.toRows)
private def box12446_13_gram9_run64 : Option (Grid 12) := box12446_13_gram9_run64Rows.map Grid.ofRows
private theorem box12446_13_gram9_run64_eq : (box12446_13_gram9_run32.bind (run row12446Orientation.signs 4 0xb432321021bab398)) = box12446_13_gram9_run64 := by decide +kernel

private theorem box12446_13_gram9_run : box12446_13_gram8_left.bind (run row12446Orientation.signs 68 0xb432321021bab398b183a2634253ba43b943b243b3522130321021bab1a8b39853a7b26563b4a2634263ba43b943a543b1a2b352653232402130b39853a763b4a26342634253ba43b943b3526340324063b44253b1436043b352b340b24032404253a843a543b043b052324053a784934253a54350433240421053a7b2a593a463a4a54365434031) = box12446_13_gram9_run64 :=
  run_from_eq row12446Orientation.signs 32 36 0xb432321021bab398b183a2634253ba43b943b243b3522130321021bab1a8b39853a7b26563b4a2634263ba43b943a543b1a2b352653232402130b39853a763b4a26342634253ba43b943b3526340324063b44253b1436043b352b340b24032404253a843a543b043b052324053a784934253a54350433240421053a7b2a593a463a4a54365434031 box12446_13_gram9_run0_eq (run_from_eq row12446Orientation.signs 32 4 0xb432321021bab398b183a2634253ba43b943b243b3522130321021bab1a8b39853a7b26563b4a2634263ba43b943a543b1a2b352653232402130b39853a763b4a26342634253ba43 box12446_13_gram9_run32_eq (box12446_13_gram9_run64_eq))

def box12446_13_gram9 : Tree 12 := .close 68 0xb432321021bab398b183a2634253ba43b943b243b3522130321021bab1a8b39853a7b26563b4a2634263ba43b943a543b1a2b352653232402130b39853a763b4a26342634253ba43b943b3526340324063b44253b1436043b352b340b24032404253a843a543b043b052324053a784934253a54350433240421053a7b2a593a463a4a54365434031
private theorem box12446_13_gram9_checked : box12446_13_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box12446_13_gram9_run (by decide +kernel)

private def box12446_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram8_right.bind (run row12446Orientation.signs 11 0xb652653263403240421053a763a4a543604340312130))).map Grid.toRows)
private def box12446_13_gram10_run0 : Option (Grid 12) := box12446_13_gram10_run0Rows.map Grid.ofRows
private theorem box12446_13_gram10_run0_eq : (box12446_13_gram8_right.bind (run row12446Orientation.signs 11 0xb652653263403240421053a763a4a543604340312130)) = box12446_13_gram10_run0 := by decide +kernel

private theorem box12446_13_gram10_run : box12446_13_gram8_right.bind (run row12446Orientation.signs 11 0xb652653263403240421053a763a4a543604340312130) = box12446_13_gram10_run0 :=
  box12446_13_gram10_run0_eq

def box12446_13_gram10 : Tree 12 := .close 11 0xb652653263403240421053a763a4a543604340312130
private theorem box12446_13_gram10_checked : box12446_13_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box12446_13_gram10_run (by decide +kernel)

def box12446_13_gram8 : Tree 12 := .split 15 0x324042102130324042102130324042102130324042102130324042102130 3 4 (37319194596611) box12446_13_gram9 box12446_13_gram10
private theorem box12446_13_gram8_checked : box12446_13_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_13_gram8_run box12446_13_gram8_left_eq box12446_13_gram8_right_eq box12446_13_gram9_checked box12446_13_gram10_checked

def box12446_13_gram6 : Tree 12 := .split 29 0x84a9a8433240421084a9a843213084a9a84332404210213084a9a8433240421084a9213032404210213032404210a84321303240421063a44031 3 10 (-119037345246389) box12446_13_gram7 box12446_13_gram8
private theorem box12446_13_gram6_checked : box12446_13_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_13_gram6_run box12446_13_gram6_left_eq box12446_13_gram6_right_eq box12446_13_gram7_checked box12446_13_gram8_checked

private def box12446_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram5_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_13_gram11_run0 : Option (Grid 12) := box12446_13_gram11_run0Rows.map Grid.ofRows
private theorem box12446_13_gram11_run0_eq : (box12446_13_gram5_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_13_gram11_run0 := by decide +kernel

private theorem box12446_13_gram11_run : box12446_13_gram5_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_13_gram11_run0 :=
  box12446_13_gram11_run0_eq

def box12446_13_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12446_13_gram11_checked : box12446_13_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_13_gram11_run (by decide +kernel)

def box12446_13_gram5 : Tree 12 := .split 4 0x2130327070a3a031 3 4 (46956097090895) box12446_13_gram6 box12446_13_gram11
private theorem box12446_13_gram5_checked : box12446_13_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_13_gram5_run box12446_13_gram5_left_eq box12446_13_gram5_right_eq box12446_13_gram6_checked box12446_13_gram11_checked

def box12446_13_gram3 : Tree 12 := .split 4 0xb064604363a44031 3 10 (-132705422734380) box12446_13_gram4 box12446_13_gram5
private theorem box12446_13_gram3_checked : box12446_13_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_13_gram3_run box12446_13_gram3_left_eq box12446_13_gram3_right_eq box12446_13_gram4_checked box12446_13_gram5_checked

private def box12446_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram2_right.bind (run row12446Orientation.signs 12 0x321021bab1a8a2b532b5b2a5b3a4a89484a3ba43a5438143))).map Grid.toRows)
private def box12446_13_gram12_run0 : Option (Grid 12) := box12446_13_gram12_run0Rows.map Grid.ofRows
private theorem box12446_13_gram12_run0_eq : (box12446_13_gram2_right.bind (run row12446Orientation.signs 12 0x321021bab1a8a2b532b5b2a5b3a4a89484a3ba43a5438143)) = box12446_13_gram12_run0 := by decide +kernel

private theorem box12446_13_gram12_run : box12446_13_gram2_right.bind (run row12446Orientation.signs 12 0x321021bab1a8a2b532b5b2a5b3a4a89484a3ba43a5438143) = box12446_13_gram12_run0 :=
  box12446_13_gram12_run0_eq

def box12446_13_gram12 : Tree 12 := .close 12 0x321021bab1a8a2b532b5b2a5b3a4a89484a3ba43a5438143
private theorem box12446_13_gram12_checked : box12446_13_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_13_gram12_run (by decide +kernel)

def box12446_13_gram2 : Tree 12 := .split 6 0x84a9a85353a7b3a481a3a543 3 4 (66229902079463) box12446_13_gram3 box12446_13_gram12
private theorem box12446_13_gram2_checked : box12446_13_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_13_gram2_run box12446_13_gram2_left_eq box12446_13_gram2_right_eq box12446_13_gram3_checked box12446_13_gram12_checked

private def box12446_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7))).map Grid.toRows)
private def box12446_13_gram13_run0 : Option (Grid 12) := box12446_13_gram13_run0Rows.map Grid.ofRows
private theorem box12446_13_gram13_run0_eq : (box12446_13_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7)) = box12446_13_gram13_run0 := by decide +kernel

private theorem box12446_13_gram13_run : box12446_13_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7) = box12446_13_gram13_run0 :=
  box12446_13_gram13_run0_eq

private def box12446_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram13_run0 0 0 3 4 (66229902079463) false).map Grid.toRows)
private def box12446_13_gram13_left : Option (Grid 12) := box12446_13_gram13_leftRows.map Grid.ofRows
private theorem box12446_13_gram13_left_eq : splitChild? row12446Orientation.signs box12446_13_gram13_run0 0 0 3 4 (66229902079463) false = box12446_13_gram13_left := by decide +kernel

private def box12446_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram13_run0 0 0 3 4 (66229902079463) true).map Grid.toRows)
private def box12446_13_gram13_right : Option (Grid 12) := box12446_13_gram13_rightRows.map Grid.ofRows
private theorem box12446_13_gram13_right_eq : splitChild? row12446Orientation.signs box12446_13_gram13_run0 0 0 3 4 (66229902079463) true = box12446_13_gram13_right := by decide +kernel

private theorem box12446_13_gram14_run : box12446_13_gram13_left.bind (run row12446Orientation.signs 0 0x0) = box12446_13_gram13_left :=
  run_from_zero row12446Orientation.signs 0 box12446_13_gram13_left

private def box12446_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram13_left 0 0 3 10 (-74859022951069) false).map Grid.toRows)
private def box12446_13_gram14_left : Option (Grid 12) := box12446_13_gram14_leftRows.map Grid.ofRows
private theorem box12446_13_gram14_left_eq : splitChild? row12446Orientation.signs box12446_13_gram13_left 0 0 3 10 (-74859022951069) false = box12446_13_gram14_left := by decide +kernel

private def box12446_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram13_left 0 0 3 10 (-74859022951069) true).map Grid.toRows)
private def box12446_13_gram14_right : Option (Grid 12) := box12446_13_gram14_rightRows.map Grid.ofRows
private theorem box12446_13_gram14_right_eq : splitChild? row12446Orientation.signs box12446_13_gram13_left 0 0 3 10 (-74859022951069) true = box12446_13_gram14_right := by decide +kernel

private def box12446_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram14_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_13_gram15_run0 : Option (Grid 12) := box12446_13_gram15_run0Rows.map Grid.ofRows
private theorem box12446_13_gram15_run0_eq : (box12446_13_gram14_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_13_gram15_run0 := by decide +kernel

private theorem box12446_13_gram15_run : box12446_13_gram14_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_13_gram15_run0 :=
  box12446_13_gram15_run0_eq

private def box12446_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram15_run0 0 0 3 4 (46956097090895) false).map Grid.toRows)
private def box12446_13_gram15_left : Option (Grid 12) := box12446_13_gram15_leftRows.map Grid.ofRows
private theorem box12446_13_gram15_left_eq : splitChild? row12446Orientation.signs box12446_13_gram15_run0 0 0 3 4 (46956097090895) false = box12446_13_gram15_left := by decide +kernel

private def box12446_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram15_run0 0 0 3 4 (46956097090895) true).map Grid.toRows)
private def box12446_13_gram15_right : Option (Grid 12) := box12446_13_gram15_rightRows.map Grid.ofRows
private theorem box12446_13_gram15_right_eq : splitChild? row12446Orientation.signs box12446_13_gram15_run0 0 0 3 4 (46956097090895) true = box12446_13_gram15_right := by decide +kernel

private def box12446_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram15_left.bind (run row12446Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12446_13_gram16_run0 : Option (Grid 12) := box12446_13_gram16_run0Rows.map Grid.ofRows
private theorem box12446_13_gram16_run0_eq : (box12446_13_gram15_left.bind (run row12446Orientation.signs 1 0x4031)) = box12446_13_gram16_run0 := by decide +kernel

private theorem box12446_13_gram16_run : box12446_13_gram15_left.bind (run row12446Orientation.signs 1 0x4031) = box12446_13_gram16_run0 :=
  box12446_13_gram16_run0_eq

private def box12446_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram16_run0 0 0 3 10 (-90114145354734) false).map Grid.toRows)
private def box12446_13_gram16_left : Option (Grid 12) := box12446_13_gram16_leftRows.map Grid.ofRows
private theorem box12446_13_gram16_left_eq : splitChild? row12446Orientation.signs box12446_13_gram16_run0 0 0 3 10 (-90114145354734) false = box12446_13_gram16_left := by decide +kernel

private def box12446_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram16_run0 0 0 3 10 (-90114145354734) true).map Grid.toRows)
private def box12446_13_gram16_right : Option (Grid 12) := box12446_13_gram16_rightRows.map Grid.ofRows
private theorem box12446_13_gram16_right_eq : splitChild? row12446Orientation.signs box12446_13_gram16_run0 0 0 3 10 (-90114145354734) true = box12446_13_gram16_right := by decide +kernel

private def box12446_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram16_left.bind (run row12446Orientation.signs 9 0x32a0a276b06476a36043b3a463a4a043a031))).map Grid.toRows)
private def box12446_13_gram17_run0 : Option (Grid 12) := box12446_13_gram17_run0Rows.map Grid.ofRows
private theorem box12446_13_gram17_run0_eq : (box12446_13_gram16_left.bind (run row12446Orientation.signs 9 0x32a0a276b06476a36043b3a463a4a043a031)) = box12446_13_gram17_run0 := by decide +kernel

private theorem box12446_13_gram17_run : box12446_13_gram16_left.bind (run row12446Orientation.signs 9 0x32a0a276b06476a36043b3a463a4a043a031) = box12446_13_gram17_run0 :=
  box12446_13_gram17_run0_eq

private def box12446_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram17_run0 0 0 3 4 (37319194596611) false).map Grid.toRows)
private def box12446_13_gram17_left : Option (Grid 12) := box12446_13_gram17_leftRows.map Grid.ofRows
private theorem box12446_13_gram17_left_eq : splitChild? row12446Orientation.signs box12446_13_gram17_run0 0 0 3 4 (37319194596611) false = box12446_13_gram17_left := by decide +kernel

private def box12446_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram17_run0 0 0 3 4 (37319194596611) true).map Grid.toRows)
private def box12446_13_gram17_right : Option (Grid 12) := box12446_13_gram17_rightRows.map Grid.ofRows
private theorem box12446_13_gram17_right_eq : splitChild? row12446Orientation.signs box12446_13_gram17_run0 0 0 3 4 (37319194596611) true = box12446_13_gram17_right := by decide +kernel

private def box12446_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram17_left.bind (run row12446Orientation.signs 32 0xb432324142b02130b39832b5b943b043b062b34032404210b39853a7b943a543b243b0436043b062b3402130b39853a763b44253b943a543b243b062b340b24032404210b39853a7b943a543b043b062b2402130421053a7b384b0848493a543b0436043b062b2a132402130421053a793a463a4ba43a543b143a14360434031))).map Grid.toRows)
private def box12446_13_gram18_run0 : Option (Grid 12) := box12446_13_gram18_run0Rows.map Grid.ofRows
private theorem box12446_13_gram18_run0_eq : (box12446_13_gram17_left.bind (run row12446Orientation.signs 32 0xb432324142b02130b39832b5b943b043b062b34032404210b39853a7b943a543b243b0436043b062b3402130b39853a763b44253b943a543b243b062b340b24032404210b39853a7b943a543b043b062b2402130421053a7b384b0848493a543b0436043b062b2a132402130421053a793a463a4ba43a543b143a14360434031)) = box12446_13_gram18_run0 := by decide +kernel

private def box12446_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram18_run0.bind (run row12446Orientation.signs 32 0xb432324142b02130b39832b5b943b043b062b34032404210b39853a7b943a543b243b0436043b062b3402130b39853a763b44253b943a543b243b062b340b240))).map Grid.toRows)
private def box12446_13_gram18_run32 : Option (Grid 12) := box12446_13_gram18_run32Rows.map Grid.ofRows
private theorem box12446_13_gram18_run32_eq : (box12446_13_gram18_run0.bind (run row12446Orientation.signs 32 0xb432324142b02130b39832b5b943b043b062b34032404210b39853a7b943a543b243b0436043b062b3402130b39853a763b44253b943a543b243b062b340b240)) = box12446_13_gram18_run32 := by decide +kernel

private theorem box12446_13_gram18_run : box12446_13_gram17_left.bind (run row12446Orientation.signs 64 0xb432324142b02130b39832b5b943b043b062b34032404210b39853a7b943a543b243b0436043b062b3402130b39853a763b44253b943a543b243b062b340b24032404210b39853a7b943a543b043b062b2402130421053a7b384b0848493a543b0436043b062b2a132402130421053a793a463a4ba43a543b143a14360434031) = box12446_13_gram18_run32 :=
  run_from_eq row12446Orientation.signs 32 32 0xb432324142b02130b39832b5b943b043b062b34032404210b39853a7b943a543b243b0436043b062b3402130b39853a763b44253b943a543b243b062b340b24032404210b39853a7b943a543b043b062b2402130421053a7b384b0848493a543b0436043b062b2a132402130421053a793a463a4ba43a543b143a14360434031 box12446_13_gram18_run0_eq (box12446_13_gram18_run32_eq)

def box12446_13_gram18 : Tree 12 := .close 64 0xb432324142b02130b39832b5b943b043b062b34032404210b39853a7b943a543b243b0436043b062b3402130b39853a763b44253b943a543b243b062b340b24032404210b39853a7b943a543b043b062b2402130421053a7b384b0848493a543b0436043b062b2a132402130421053a793a463a4ba43a543b143a14360434031
private theorem box12446_13_gram18_checked : box12446_13_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box12446_13_gram18_run (by decide +kernel)

private def box12446_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram17_right.bind (run row12446Orientation.signs 14 0x321032a621a44263a14363403240a2302130421063a4a04360434031))).map Grid.toRows)
private def box12446_13_gram19_run0 : Option (Grid 12) := box12446_13_gram19_run0Rows.map Grid.ofRows
private theorem box12446_13_gram19_run0_eq : (box12446_13_gram17_right.bind (run row12446Orientation.signs 14 0x321032a621a44263a14363403240a2302130421063a4a04360434031)) = box12446_13_gram19_run0 := by decide +kernel

private theorem box12446_13_gram19_run : box12446_13_gram17_right.bind (run row12446Orientation.signs 14 0x321032a621a44263a14363403240a2302130421063a4a04360434031) = box12446_13_gram19_run0 :=
  box12446_13_gram19_run0_eq

def box12446_13_gram19 : Tree 12 := .close 14 0x321032a621a44263a14363403240a2302130421063a4a04360434031
private theorem box12446_13_gram19_checked : box12446_13_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_13_gram19_run (by decide +kernel)

def box12446_13_gram17 : Tree 12 := .split 9 0x32a0a276b06476a36043b3a463a4a043a031 3 4 (37319194596611) box12446_13_gram18 box12446_13_gram19
private theorem box12446_13_gram17_checked : box12446_13_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_13_gram17_run box12446_13_gram17_left_eq box12446_13_gram17_right_eq box12446_13_gram18_checked box12446_13_gram19_checked

private def box12446_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram16_right.bind (run row12446Orientation.signs 25 0x21a3a27370322130321021a3a273213032102130321021a3a273321021a3a2732130321021a3a273213032a7a23070a3a031))).map Grid.toRows)
private def box12446_13_gram20_run0 : Option (Grid 12) := box12446_13_gram20_run0Rows.map Grid.ofRows
private theorem box12446_13_gram20_run0_eq : (box12446_13_gram16_right.bind (run row12446Orientation.signs 25 0x21a3a27370322130321021a3a273213032102130321021a3a273321021a3a2732130321021a3a273213032a7a23070a3a031)) = box12446_13_gram20_run0 := by decide +kernel

private theorem box12446_13_gram20_run : box12446_13_gram16_right.bind (run row12446Orientation.signs 25 0x21a3a27370322130321021a3a273213032102130321021a3a273321021a3a2732130321021a3a273213032a7a23070a3a031) = box12446_13_gram20_run0 :=
  box12446_13_gram20_run0_eq

private def box12446_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram20_run0 0 0 3 4 (37319194596611) false).map Grid.toRows)
private def box12446_13_gram20_left : Option (Grid 12) := box12446_13_gram20_leftRows.map Grid.ofRows
private theorem box12446_13_gram20_left_eq : splitChild? row12446Orientation.signs box12446_13_gram20_run0 0 0 3 4 (37319194596611) false = box12446_13_gram20_left := by decide +kernel

private def box12446_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_13_gram20_run0 0 0 3 4 (37319194596611) true).map Grid.toRows)
private def box12446_13_gram20_right : Option (Grid 12) := box12446_13_gram20_rightRows.map Grid.ofRows
private theorem box12446_13_gram20_right_eq : splitChild? row12446Orientation.signs box12446_13_gram20_run0 0 0 3 4 (37319194596611) true = box12446_13_gram20_right := by decide +kernel

private def box12446_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram20_left.bind (run row12446Orientation.signs 32 0x40b840b3b043b062b432b34032404210b39842b3b943b243b04380436043b062b2a121304210321063b4a194b384b06421a38493a27342539143604363a02130321053a793a463a4a57474a321a3a273ba43b143a0434031743021303210))).map Grid.toRows)
private def box12446_13_gram21_run0 : Option (Grid 12) := box12446_13_gram21_run0Rows.map Grid.ofRows
private theorem box12446_13_gram21_run0_eq : (box12446_13_gram20_left.bind (run row12446Orientation.signs 32 0x40b840b3b043b062b432b34032404210b39842b3b943b243b04380436043b062b2a121304210321063b4a194b384b06421a38493a27342539143604363a02130321053a793a463a4a57474a321a3a273ba43b143a0434031743021303210)) = box12446_13_gram21_run0 := by decide +kernel

private def box12446_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram21_run0.bind (run row12446Orientation.signs 15 0x40b840b3b043b062b432b34032404210b39842b3b943b243b04380436043))).map Grid.toRows)
private def box12446_13_gram21_run32 : Option (Grid 12) := box12446_13_gram21_run32Rows.map Grid.ofRows
private theorem box12446_13_gram21_run32_eq : (box12446_13_gram21_run0.bind (run row12446Orientation.signs 15 0x40b840b3b043b062b432b34032404210b39842b3b943b243b04380436043)) = box12446_13_gram21_run32 := by decide +kernel

private theorem box12446_13_gram21_run : box12446_13_gram20_left.bind (run row12446Orientation.signs 47 0x40b840b3b043b062b432b34032404210b39842b3b943b243b04380436043b062b2a121304210321063b4a194b384b06421a38493a27342539143604363a02130321053a793a463a4a57474a321a3a273ba43b143a0434031743021303210) = box12446_13_gram21_run32 :=
  run_from_eq row12446Orientation.signs 32 15 0x40b840b3b043b062b432b34032404210b39842b3b943b243b04380436043b062b2a121304210321063b4a194b384b06421a38493a27342539143604363a02130321053a793a463a4a57474a321a3a273ba43b143a0434031743021303210 box12446_13_gram21_run0_eq (box12446_13_gram21_run32_eq)

def box12446_13_gram21 : Tree 12 := .close 47 0x40b840b3b043b062b432b34032404210b39842b3b943b243b04380436043b062b2a121304210321063b4a194b384b06421a38493a27342539143604363a02130321053a793a463a4a57474a321a3a273ba43b143a0434031743021303210
private theorem box12446_13_gram21_checked : box12446_13_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box12446_13_gram21_run (by decide +kernel)

private def box12446_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram20_right.bind (run row12446Orientation.signs 8 0xa36263423240a230421063a4a0434031))).map Grid.toRows)
private def box12446_13_gram22_run0 : Option (Grid 12) := box12446_13_gram22_run0Rows.map Grid.ofRows
private theorem box12446_13_gram22_run0_eq : (box12446_13_gram20_right.bind (run row12446Orientation.signs 8 0xa36263423240a230421063a4a0434031)) = box12446_13_gram22_run0 := by decide +kernel

private theorem box12446_13_gram22_run : box12446_13_gram20_right.bind (run row12446Orientation.signs 8 0xa36263423240a230421063a4a0434031) = box12446_13_gram22_run0 :=
  box12446_13_gram22_run0_eq

def box12446_13_gram22 : Tree 12 := .close 8 0xa36263423240a230421063a4a0434031
private theorem box12446_13_gram22_checked : box12446_13_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box12446_13_gram22_run (by decide +kernel)

def box12446_13_gram20 : Tree 12 := .split 25 0x21a3a27370322130321021a3a273213032102130321021a3a273321021a3a2732130321021a3a273213032a7a23070a3a031 3 4 (37319194596611) box12446_13_gram21 box12446_13_gram22
private theorem box12446_13_gram20_checked : box12446_13_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box12446_13_gram20_run box12446_13_gram20_left_eq box12446_13_gram20_right_eq box12446_13_gram21_checked box12446_13_gram22_checked

def box12446_13_gram16 : Tree 12 := .split 1 0x4031 3 10 (-90114145354734) box12446_13_gram17 box12446_13_gram20
private theorem box12446_13_gram16_checked : box12446_13_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_13_gram16_run box12446_13_gram16_left_eq box12446_13_gram16_right_eq box12446_13_gram17_checked box12446_13_gram20_checked

private def box12446_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram15_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_13_gram23_run0 : Option (Grid 12) := box12446_13_gram23_run0Rows.map Grid.ofRows
private theorem box12446_13_gram23_run0_eq : (box12446_13_gram15_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_13_gram23_run0 := by decide +kernel

private theorem box12446_13_gram23_run : box12446_13_gram15_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_13_gram23_run0 :=
  box12446_13_gram23_run0_eq

def box12446_13_gram23 : Tree 12 := .close 2 0x43204031
private theorem box12446_13_gram23_checked : box12446_13_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_13_gram23_run (by decide +kernel)

def box12446_13_gram15 : Tree 12 := .split 1 0xa083 3 4 (46956097090895) box12446_13_gram16 box12446_13_gram23
private theorem box12446_13_gram15_checked : box12446_13_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box12446_13_gram15_run box12446_13_gram15_left_eq box12446_13_gram15_right_eq box12446_13_gram16_checked box12446_13_gram23_checked

private def box12446_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram14_right.bind (run row12446Orientation.signs 16 0xa162a23121306120321021a3a273a3726072a2312130321021a370a3a273a031))).map Grid.toRows)
private def box12446_13_gram24_run0 : Option (Grid 12) := box12446_13_gram24_run0Rows.map Grid.ofRows
private theorem box12446_13_gram24_run0_eq : (box12446_13_gram14_right.bind (run row12446Orientation.signs 16 0xa162a23121306120321021a3a273a3726072a2312130321021a370a3a273a031)) = box12446_13_gram24_run0 := by decide +kernel

private theorem box12446_13_gram24_run : box12446_13_gram14_right.bind (run row12446Orientation.signs 16 0xa162a23121306120321021a3a273a3726072a2312130321021a370a3a273a031) = box12446_13_gram24_run0 :=
  box12446_13_gram24_run0_eq

def box12446_13_gram24 : Tree 12 := .close 16 0xa162a23121306120321021a3a273a3726072a2312130321021a370a3a273a031
private theorem box12446_13_gram24_checked : box12446_13_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box12446_13_gram24_run (by decide +kernel)

def box12446_13_gram14 : Tree 12 := .split 0 0x0 3 10 (-74859022951069) box12446_13_gram15 box12446_13_gram24
private theorem box12446_13_gram14_checked : box12446_13_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box12446_13_gram14_run box12446_13_gram14_left_eq box12446_13_gram14_right_eq box12446_13_gram15_checked box12446_13_gram24_checked

private def box12446_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram13_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_13_gram25_run0 : Option (Grid 12) := box12446_13_gram25_run0Rows.map Grid.ofRows
private theorem box12446_13_gram25_run0_eq : (box12446_13_gram13_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_13_gram25_run0 := by decide +kernel

private theorem box12446_13_gram25_run : box12446_13_gram13_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_13_gram25_run0 :=
  box12446_13_gram25_run0_eq

def box12446_13_gram25 : Tree 12 := .close 2 0x43204031
private theorem box12446_13_gram25_checked : box12446_13_gram25.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box12446_13_gram25_run (by decide +kernel)

def box12446_13_gram13 : Tree 12 := .split 2 0x213032a7 3 4 (66229902079463) box12446_13_gram14 box12446_13_gram25
private theorem box12446_13_gram13_checked : box12446_13_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_13_gram13_run box12446_13_gram13_left_eq box12446_13_gram13_right_eq box12446_13_gram14_checked box12446_13_gram25_checked

def box12446_13_gram1 : Tree 12 := .split 0 0x0 3 10 (-105369267758398) box12446_13_gram2 box12446_13_gram13
private theorem box12446_13_gram1_checked : box12446_13_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_13_gram1_run box12446_13_gram1_left_eq box12446_13_gram1_right_eq box12446_13_gram2_checked box12446_13_gram13_checked

private def box12446_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_13_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_13_gram26_run0 : Option (Grid 12) := box12446_13_gram26_run0Rows.map Grid.ofRows
private theorem box12446_13_gram26_run0_eq : (box12446_13_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_13_gram26_run0 := by decide +kernel

private theorem box12446_13_gram26_run : box12446_13_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_13_gram26_run0 :=
  box12446_13_gram26_run0_eq

def box12446_13_gram26 : Tree 12 := .close 1 0x3041
private theorem box12446_13_gram26_checked : box12446_13_gram26.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_13_gram26_run (by decide +kernel)

def box12446_13_gram0 : Tree 12 := .split 8 0x2130a3b463b4b1a461a44253a372a072 3 4 (104777512056598) box12446_13_gram1 box12446_13_gram26
private theorem box12446_13_gram0_checked : box12446_13_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_13_start = true :=
  Tree.checkToFrom_split_eq box12446_13_gram0_run box12446_13_gram0_left_eq box12446_13_gram0_right_eq box12446_13_gram1_checked box12446_13_gram26_checked

def box12446_13 : CoherenceTree 12 := .box box12446_13_gram0

theorem box12446_13_checked : box12446_13.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12446_13_gram0)
    box12446_13_start_eq box12446_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
