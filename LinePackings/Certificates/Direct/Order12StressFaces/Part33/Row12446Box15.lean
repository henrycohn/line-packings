module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12446_15_start : Option (Grid 12) := box12446_15_startRows.map Grid.ofRows
private theorem box12446_15_start_eq : (some (angleStart row12446Pattern row12446Cuts (209329421742506, 209698857649439))) = box12446_15_start := by decide +kernel

private def box12446_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_start.bind (run row12446Orientation.signs 7 0x63b4b1a461a4a3944253a372a072))).map Grid.toRows)
private def box12446_15_gram0_run0 : Option (Grid 12) := box12446_15_gram0_run0Rows.map Grid.ofRows
private theorem box12446_15_gram0_run0_eq : (box12446_15_start.bind (run row12446Orientation.signs 7 0x63b4b1a461a4a3944253a372a072)) = box12446_15_gram0_run0 := by decide +kernel

private theorem box12446_15_gram0_run : box12446_15_start.bind (run row12446Orientation.signs 7 0x63b4b1a461a4a3944253a372a072) = box12446_15_gram0_run0 :=
  box12446_15_gram0_run0_eq

private def box12446_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram0_run0 0 0 3 4 (104906853276244) false).map Grid.toRows)
private def box12446_15_gram0_left : Option (Grid 12) := box12446_15_gram0_leftRows.map Grid.ofRows
private theorem box12446_15_gram0_left_eq : splitChild? row12446Orientation.signs box12446_15_gram0_run0 0 0 3 4 (104906853276244) false = box12446_15_gram0_left := by decide +kernel

private def box12446_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram0_run0 0 0 3 4 (104906853276244) true).map Grid.toRows)
private def box12446_15_gram0_right : Option (Grid 12) := box12446_15_gram0_rightRows.map Grid.ofRows
private theorem box12446_15_gram0_right_eq : splitChild? row12446Orientation.signs box12446_15_gram0_run0 0 0 3 4 (104906853276244) true = box12446_15_gram0_right := by decide +kernel

private theorem box12446_15_gram1_run : box12446_15_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_15_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_15_gram0_left

private def box12446_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram0_left 0 0 3 10 (-105555312960075) false).map Grid.toRows)
private def box12446_15_gram1_left : Option (Grid 12) := box12446_15_gram1_leftRows.map Grid.ofRows
private theorem box12446_15_gram1_left_eq : splitChild? row12446Orientation.signs box12446_15_gram0_left 0 0 3 10 (-105555312960075) false = box12446_15_gram1_left := by decide +kernel

private def box12446_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram0_left 0 0 3 10 (-105555312960075) true).map Grid.toRows)
private def box12446_15_gram1_right : Option (Grid 12) := box12446_15_gram1_rightRows.map Grid.ofRows
private theorem box12446_15_gram1_right_eq : splitChild? row12446Orientation.signs box12446_15_gram0_left 0 0 3 10 (-105555312960075) true = box12446_15_gram1_right := by decide +kernel

private def box12446_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a484a381a3a083a543))).map Grid.toRows)
private def box12446_15_gram2_run0 : Option (Grid 12) := box12446_15_gram2_run0Rows.map Grid.ofRows
private theorem box12446_15_gram2_run0_eq : (box12446_15_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a484a381a3a083a543)) = box12446_15_gram2_run0 := by decide +kernel

private theorem box12446_15_gram2_run : box12446_15_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a484a381a3a083a543) = box12446_15_gram2_run0 :=
  box12446_15_gram2_run0_eq

private def box12446_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram2_run0 0 0 3 4 (67391612614923) false).map Grid.toRows)
private def box12446_15_gram2_left : Option (Grid 12) := box12446_15_gram2_leftRows.map Grid.ofRows
private theorem box12446_15_gram2_left_eq : splitChild? row12446Orientation.signs box12446_15_gram2_run0 0 0 3 4 (67391612614923) false = box12446_15_gram2_left := by decide +kernel

private def box12446_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram2_run0 0 0 3 4 (67391612614923) true).map Grid.toRows)
private def box12446_15_gram2_right : Option (Grid 12) := box12446_15_gram2_rightRows.map Grid.ofRows
private theorem box12446_15_gram2_right_eq : splitChild? row12446Orientation.signs box12446_15_gram2_run0 0 0 3 4 (67391612614923) true = box12446_15_gram2_right := by decide +kernel

private def box12446_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram2_left.bind (run row12446Orientation.signs 2 0x84a9a853))).map Grid.toRows)
private def box12446_15_gram3_run0 : Option (Grid 12) := box12446_15_gram3_run0Rows.map Grid.ofRows
private theorem box12446_15_gram3_run0_eq : (box12446_15_gram2_left.bind (run row12446Orientation.signs 2 0x84a9a853)) = box12446_15_gram3_run0 := by decide +kernel

private theorem box12446_15_gram3_run : box12446_15_gram2_left.bind (run row12446Orientation.signs 2 0x84a9a853) = box12446_15_gram3_run0 :=
  box12446_15_gram3_run0_eq

private def box12446_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram3_run0 0 0 3 10 (-131236431060783) false).map Grid.toRows)
private def box12446_15_gram3_left : Option (Grid 12) := box12446_15_gram3_leftRows.map Grid.ofRows
private theorem box12446_15_gram3_left_eq : splitChild? row12446Orientation.signs box12446_15_gram3_run0 0 0 3 10 (-131236431060783) false = box12446_15_gram3_left := by decide +kernel

private def box12446_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram3_run0 0 0 3 10 (-131236431060783) true).map Grid.toRows)
private def box12446_15_gram3_right : Option (Grid 12) := box12446_15_gram3_rightRows.map Grid.ofRows
private theorem box12446_15_gram3_right_eq : splitChild? row12446Orientation.signs box12446_15_gram3_run0 0 0 3 10 (-131236431060783) true = box12446_15_gram3_right := by decide +kernel

private def box12446_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram3_left.bind (run row12446Orientation.signs 12 0x312021bab1a8a2b532b5b2a5b3a4a89484a381a3ba43a543))).map Grid.toRows)
private def box12446_15_gram4_run0 : Option (Grid 12) := box12446_15_gram4_run0Rows.map Grid.ofRows
private theorem box12446_15_gram4_run0_eq : (box12446_15_gram3_left.bind (run row12446Orientation.signs 12 0x312021bab1a8a2b532b5b2a5b3a4a89484a381a3ba43a543)) = box12446_15_gram4_run0 := by decide +kernel

private theorem box12446_15_gram4_run : box12446_15_gram3_left.bind (run row12446Orientation.signs 12 0x312021bab1a8a2b532b5b2a5b3a4a89484a381a3ba43a543) = box12446_15_gram4_run0 :=
  box12446_15_gram4_run0_eq

def box12446_15_gram4 : Tree 12 := .close 12 0x312021bab1a8a2b532b5b2a5b3a4a89484a381a3ba43a543
private theorem box12446_15_gram4_checked : box12446_15_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_15_gram4_run (by decide +kernel)

private def box12446_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031))).map Grid.toRows)
private def box12446_15_gram5_run0 : Option (Grid 12) := box12446_15_gram5_run0Rows.map Grid.ofRows
private theorem box12446_15_gram5_run0_eq : (box12446_15_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031)) = box12446_15_gram5_run0 := by decide +kernel

private theorem box12446_15_gram5_run : box12446_15_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031) = box12446_15_gram5_run0 :=
  box12446_15_gram5_run0_eq

private def box12446_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram5_run0 0 0 3 4 (48633992284262) false).map Grid.toRows)
private def box12446_15_gram5_left : Option (Grid 12) := box12446_15_gram5_leftRows.map Grid.ofRows
private theorem box12446_15_gram5_left_eq : splitChild? row12446Orientation.signs box12446_15_gram5_run0 0 0 3 4 (48633992284262) false = box12446_15_gram5_left := by decide +kernel

private def box12446_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram5_run0 0 0 3 4 (48633992284262) true).map Grid.toRows)
private def box12446_15_gram5_right : Option (Grid 12) := box12446_15_gram5_rightRows.map Grid.ofRows
private theorem box12446_15_gram5_right_eq : splitChild? row12446Orientation.signs box12446_15_gram5_run0 0 0 3 4 (48633992284262) true = box12446_15_gram5_right := by decide +kernel

private def box12446_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram5_left.bind (run row12446Orientation.signs 22 0x3240421084a9213032404210213032404210a843213032404210213032404210213060433240421063a44031))).map Grid.toRows)
private def box12446_15_gram6_run0 : Option (Grid 12) := box12446_15_gram6_run0Rows.map Grid.ofRows
private theorem box12446_15_gram6_run0_eq : (box12446_15_gram5_left.bind (run row12446Orientation.signs 22 0x3240421084a9213032404210213032404210a843213032404210213032404210213060433240421063a44031)) = box12446_15_gram6_run0 := by decide +kernel

private theorem box12446_15_gram6_run : box12446_15_gram5_left.bind (run row12446Orientation.signs 22 0x3240421084a9213032404210213032404210a843213032404210213032404210213060433240421063a44031) = box12446_15_gram6_run0 :=
  box12446_15_gram6_run0_eq

private def box12446_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram6_run0 0 0 3 10 (-118395872010429) false).map Grid.toRows)
private def box12446_15_gram6_left : Option (Grid 12) := box12446_15_gram6_leftRows.map Grid.ofRows
private theorem box12446_15_gram6_left_eq : splitChild? row12446Orientation.signs box12446_15_gram6_run0 0 0 3 10 (-118395872010429) false = box12446_15_gram6_left := by decide +kernel

private def box12446_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram6_run0 0 0 3 10 (-118395872010429) true).map Grid.toRows)
private def box12446_15_gram6_right : Option (Grid 12) := box12446_15_gram6_rightRows.map Grid.ofRows
private theorem box12446_15_gram6_right_eq : splitChild? row12446Orientation.signs box12446_15_gram6_run0 0 0 3 10 (-118395872010429) true = box12446_15_gram6_right := by decide +kernel

private def box12446_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram6_left.bind (run row12446Orientation.signs 31 0x312021bab1a832a6a27663b4a1b4a89476a3b253ba43b1a2b352a2b1b2a13241213084a9b1a853a7a27632b5b2a5b3a463a4a89476a384a381a3ba43a543))).map Grid.toRows)
private def box12446_15_gram7_run0 : Option (Grid 12) := box12446_15_gram7_run0Rows.map Grid.ofRows
private theorem box12446_15_gram7_run0_eq : (box12446_15_gram6_left.bind (run row12446Orientation.signs 31 0x312021bab1a832a6a27663b4a1b4a89476a3b253ba43b1a2b352a2b1b2a13241213084a9b1a853a7a27632b5b2a5b3a463a4a89476a384a381a3ba43a543)) = box12446_15_gram7_run0 := by decide +kernel

private theorem box12446_15_gram7_run : box12446_15_gram6_left.bind (run row12446Orientation.signs 31 0x312021bab1a832a6a27663b4a1b4a89476a3b253ba43b1a2b352a2b1b2a13241213084a9b1a853a7a27632b5b2a5b3a463a4a89476a384a381a3ba43a543) = box12446_15_gram7_run0 :=
  box12446_15_gram7_run0_eq

def box12446_15_gram7 : Tree 12 := .close 31 0x312021bab1a832a6a27663b4a1b4a89476a3b253ba43b1a2b352a2b1b2a13241213084a9b1a853a7a27632b5b2a5b3a463a4a89476a384a381a3ba43a543
private theorem box12446_15_gram7_checked : box12446_15_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box12446_15_gram7_run (by decide +kernel)

private def box12446_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram6_right.bind (run row12446Orientation.signs 21 0x324042102130324042102130324042102130324042102130324042102130b06232404210b2a5a5432130))).map Grid.toRows)
private def box12446_15_gram8_run0 : Option (Grid 12) := box12446_15_gram8_run0Rows.map Grid.ofRows
private theorem box12446_15_gram8_run0_eq : (box12446_15_gram6_right.bind (run row12446Orientation.signs 21 0x324042102130324042102130324042102130324042102130324042102130b06232404210b2a5a5432130)) = box12446_15_gram8_run0 := by decide +kernel

private theorem box12446_15_gram8_run : box12446_15_gram6_right.bind (run row12446Orientation.signs 21 0x324042102130324042102130324042102130324042102130324042102130b06232404210b2a5a5432130) = box12446_15_gram8_run0 :=
  box12446_15_gram8_run0_eq

private def box12446_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram8_run0 0 0 3 4 (39255182118932) false).map Grid.toRows)
private def box12446_15_gram8_left : Option (Grid 12) := box12446_15_gram8_leftRows.map Grid.ofRows
private theorem box12446_15_gram8_left_eq : splitChild? row12446Orientation.signs box12446_15_gram8_run0 0 0 3 4 (39255182118932) false = box12446_15_gram8_left := by decide +kernel

private def box12446_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram8_run0 0 0 3 4 (39255182118932) true).map Grid.toRows)
private def box12446_15_gram8_right : Option (Grid 12) := box12446_15_gram8_rightRows.map Grid.ofRows
private theorem box12446_15_gram8_right_eq : splitChild? row12446Orientation.signs box12446_15_gram8_run0 0 0 3 4 (39255182118932) true = box12446_15_gram8_right := by decide +kernel

private def box12446_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram8_left.bind (run row12446Orientation.signs 32 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382a362b352b432a2b182312130321082ba21bab1a8b39892b6b26563b4a1b4b9a4b4a364a3b983a2634253ba4396439243b1a2b35265328132a2b182312130321082ba21bab1a853a792b6b26563b4a26342634253ba43b943a543b1a2b35265323240213053a763b4a26342634253ba43a543b243b3523240214053a763b44253a543b340324053a74253a843a543b052b240324053a7a19484934253a5436543b14391435043b062b2403240421053a793a463a4a54382438143b04340312130))).map Grid.toRows)
private def box12446_15_gram9_run0 : Option (Grid 12) := box12446_15_gram9_run0Rows.map Grid.ofRows
private theorem box12446_15_gram9_run0_eq : (box12446_15_gram8_left.bind (run row12446Orientation.signs 32 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382a362b352b432a2b182312130321082ba21bab1a8b39892b6b26563b4a1b4b9a4b4a364a3b983a2634253ba4396439243b1a2b35265328132a2b182312130321082ba21bab1a853a792b6b26563b4a26342634253ba43b943a543b1a2b35265323240213053a763b4a26342634253ba43a543b243b3523240214053a763b44253a543b340324053a74253a843a543b052b240324053a7a19484934253a5436543b14391435043b062b2403240421053a793a463a4a54382438143b04340312130)) = box12446_15_gram9_run0 := by decide +kernel

private def box12446_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram9_run0.bind (run row12446Orientation.signs 32 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382a362b352b432a2b182312130321082ba21bab1a8b39892b6b26563b4a1b4b9a4b4a364a3b983a2634253ba4396439243b1a2b35265328132a2b182312130321082ba21bab1a853a792b6b26563b4a26342634253ba43b943a543b1a2b35265323240213053a763b4a26342634253ba43a543b243b3523240214053a763b44253))).map Grid.toRows)
private def box12446_15_gram9_run32 : Option (Grid 12) := box12446_15_gram9_run32Rows.map Grid.ofRows
private theorem box12446_15_gram9_run32_eq : (box12446_15_gram9_run0.bind (run row12446Orientation.signs 32 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382a362b352b432a2b182312130321082ba21bab1a8b39892b6b26563b4a1b4b9a4b4a364a3b983a2634253ba4396439243b1a2b35265328132a2b182312130321082ba21bab1a853a792b6b26563b4a26342634253ba43b943a543b1a2b35265323240213053a763b4a26342634253ba43a543b243b3523240214053a763b44253)) = box12446_15_gram9_run32 := by decide +kernel

private def box12446_15_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram9_run32.bind (run row12446Orientation.signs 32 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382a362b352b432a2b182312130321082ba21bab1a8b39892b6b26563b4a1b4b9a4b4a364a3b983a2634253ba4396439243b1a2b35265328132a2b1823121303210))).map Grid.toRows)
private def box12446_15_gram9_run64 : Option (Grid 12) := box12446_15_gram9_run64Rows.map Grid.ofRows
private theorem box12446_15_gram9_run64_eq : (box12446_15_gram9_run32.bind (run row12446Orientation.signs 32 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382a362b352b432a2b182312130321082ba21bab1a8b39892b6b26563b4a1b4b9a4b4a364a3b983a2634253ba4396439243b1a2b35265328132a2b1823121303210)) = box12446_15_gram9_run64 := by decide +kernel

private def box12446_15_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram9_run64.bind (run row12446Orientation.signs 12 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382))).map Grid.toRows)
private def box12446_15_gram9_run96 : Option (Grid 12) := box12446_15_gram9_run96Rows.map Grid.ofRows
private theorem box12446_15_gram9_run96_eq : (box12446_15_gram9_run64.bind (run row12446Orientation.signs 12 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382)) = box12446_15_gram9_run96 := by decide +kernel

private theorem box12446_15_gram9_run : box12446_15_gram8_left.bind (run row12446Orientation.signs 108 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382a362b352b432a2b182312130321082ba21bab1a8b39892b6b26563b4a1b4b9a4b4a364a3b983a2634253ba4396439243b1a2b35265328132a2b182312130321082ba21bab1a853a792b6b26563b4a26342634253ba43b943a543b1a2b35265323240213053a763b4a26342634253ba43a543b243b3523240214053a763b44253a543b340324053a74253a843a543b052b240324053a7a19484934253a5436543b14391435043b062b2403240421053a793a463a4a54382438143b04340312130) = box12446_15_gram9_run96 :=
  run_from_eq row12446Orientation.signs 32 76 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382a362b352b432a2b182312130321082ba21bab1a8b39892b6b26563b4a1b4b9a4b4a364a3b983a2634253ba4396439243b1a2b35265328132a2b182312130321082ba21bab1a853a792b6b26563b4a26342634253ba43b943a543b1a2b35265323240213053a763b4a26342634253ba43a543b243b3523240214053a763b44253a543b340324053a74253a843a543b052b240324053a7a19484934253a5436543b14391435043b062b2403240421053a793a463a4a54382438143b04340312130 box12446_15_gram9_run0_eq (run_from_eq row12446Orientation.signs 32 44 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382a362b352b432a2b182312130321082ba21bab1a8b39892b6b26563b4a1b4b9a4b4a364a3b983a2634253ba4396439243b1a2b35265328132a2b182312130321082ba21bab1a853a792b6b26563b4a26342634253ba43b943a543b1a2b35265323240213053a763b4a26342634253ba43a543b243b3523240214053a763b44253 box12446_15_gram9_run32_eq (run_from_eq row12446Orientation.signs 32 12 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382a362b352b432a2b182312130321082ba21bab1a8b39892b6b26563b4a1b4b9a4b4a364a3b983a2634253ba4396439243b1a2b35265328132a2b1823121303210 box12446_15_gram9_run64_eq (box12446_15_gram9_run96_eq)))

def box12446_15_gram9 : Tree 12 := .close 108 0xb254b2a342a3b493b983a2634263ba43b94363a2b3829382a362b352b432a2b182312130321082ba21bab1a8b39892b6b26563b4a1b4b9a4b4a364a3b983a2634253ba4396439243b1a2b35265328132a2b182312130321082ba21bab1a853a792b6b26563b4a26342634253ba43b943a543b1a2b35265323240213053a763b4a26342634253ba43a543b243b3523240214053a763b44253a543b340324053a74253a843a543b052b240324053a7a19484934253a5436543b14391435043b062b2403240421053a793a463a4a54382438143b04340312130
private theorem box12446_15_gram9_checked : box12446_15_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box12446_15_gram9_run (by decide +kernel)

private def box12446_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram8_right.bind (run row12446Orientation.signs 6 0x432032b5b2a5b3a4a5434031))).map Grid.toRows)
private def box12446_15_gram10_run0 : Option (Grid 12) := box12446_15_gram10_run0Rows.map Grid.ofRows
private theorem box12446_15_gram10_run0_eq : (box12446_15_gram8_right.bind (run row12446Orientation.signs 6 0x432032b5b2a5b3a4a5434031)) = box12446_15_gram10_run0 := by decide +kernel

private theorem box12446_15_gram10_run : box12446_15_gram8_right.bind (run row12446Orientation.signs 6 0x432032b5b2a5b3a4a5434031) = box12446_15_gram10_run0 :=
  box12446_15_gram10_run0_eq

def box12446_15_gram10 : Tree 12 := .close 6 0x432032b5b2a5b3a4a5434031
private theorem box12446_15_gram10_checked : box12446_15_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box12446_15_gram10_run (by decide +kernel)

def box12446_15_gram8 : Tree 12 := .split 21 0x324042102130324042102130324042102130324042102130324042102130b06232404210b2a5a5432130 3 4 (39255182118932) box12446_15_gram9 box12446_15_gram10
private theorem box12446_15_gram8_checked : box12446_15_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_15_gram8_run box12446_15_gram8_left_eq box12446_15_gram8_right_eq box12446_15_gram9_checked box12446_15_gram10_checked

def box12446_15_gram6 : Tree 12 := .split 22 0x3240421084a9213032404210213032404210a843213032404210213032404210213060433240421063a44031 3 10 (-118395872010429) box12446_15_gram7 box12446_15_gram8
private theorem box12446_15_gram6_checked : box12446_15_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_15_gram6_run box12446_15_gram6_left_eq box12446_15_gram6_right_eq box12446_15_gram7_checked box12446_15_gram8_checked

private def box12446_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram5_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_15_gram11_run0 : Option (Grid 12) := box12446_15_gram11_run0Rows.map Grid.ofRows
private theorem box12446_15_gram11_run0_eq : (box12446_15_gram5_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_15_gram11_run0 := by decide +kernel

private theorem box12446_15_gram11_run : box12446_15_gram5_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_15_gram11_run0 :=
  box12446_15_gram11_run0_eq

def box12446_15_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12446_15_gram11_checked : box12446_15_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_15_gram11_run (by decide +kernel)

def box12446_15_gram5 : Tree 12 := .split 4 0x2130327070a3a031 3 4 (48633992284262) box12446_15_gram6 box12446_15_gram11
private theorem box12446_15_gram5_checked : box12446_15_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_15_gram5_run box12446_15_gram5_left_eq box12446_15_gram5_right_eq box12446_15_gram6_checked box12446_15_gram11_checked

def box12446_15_gram3 : Tree 12 := .split 2 0x84a9a853 3 10 (-131236431060783) box12446_15_gram4 box12446_15_gram5
private theorem box12446_15_gram3_checked : box12446_15_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_15_gram3_run box12446_15_gram3_left_eq box12446_15_gram3_right_eq box12446_15_gram4_checked box12446_15_gram5_checked

private def box12446_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram2_right.bind (run row12446Orientation.signs 13 0x321032ba21bab1a8a2b5b2a5a5b4a3b4b3a4a89484a3ba43a543))).map Grid.toRows)
private def box12446_15_gram12_run0 : Option (Grid 12) := box12446_15_gram12_run0Rows.map Grid.ofRows
private theorem box12446_15_gram12_run0_eq : (box12446_15_gram2_right.bind (run row12446Orientation.signs 13 0x321032ba21bab1a8a2b5b2a5a5b4a3b4b3a4a89484a3ba43a543)) = box12446_15_gram12_run0 := by decide +kernel

private theorem box12446_15_gram12_run : box12446_15_gram2_right.bind (run row12446Orientation.signs 13 0x321032ba21bab1a8a2b5b2a5a5b4a3b4b3a4a89484a3ba43a543) = box12446_15_gram12_run0 :=
  box12446_15_gram12_run0_eq

def box12446_15_gram12 : Tree 12 := .close 13 0x321032ba21bab1a8a2b5b2a5a5b4a3b4b3a4a89484a3ba43a543
private theorem box12446_15_gram12_checked : box12446_15_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_15_gram12_run (by decide +kernel)

def box12446_15_gram2 : Tree 12 := .split 7 0x84a953a7b3a484a381a3a083a543 3 4 (67391612614923) box12446_15_gram3 box12446_15_gram12
private theorem box12446_15_gram2_checked : box12446_15_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_15_gram2_run box12446_15_gram2_left_eq box12446_15_gram2_right_eq box12446_15_gram3_checked box12446_15_gram12_checked

private def box12446_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7))).map Grid.toRows)
private def box12446_15_gram13_run0 : Option (Grid 12) := box12446_15_gram13_run0Rows.map Grid.ofRows
private theorem box12446_15_gram13_run0_eq : (box12446_15_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7)) = box12446_15_gram13_run0 := by decide +kernel

private theorem box12446_15_gram13_run : box12446_15_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7) = box12446_15_gram13_run0 :=
  box12446_15_gram13_run0_eq

private def box12446_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram13_run0 0 0 3 4 (67391612614923) false).map Grid.toRows)
private def box12446_15_gram13_left : Option (Grid 12) := box12446_15_gram13_leftRows.map Grid.ofRows
private theorem box12446_15_gram13_left_eq : splitChild? row12446Orientation.signs box12446_15_gram13_run0 0 0 3 4 (67391612614923) false = box12446_15_gram13_left := by decide +kernel

private def box12446_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram13_run0 0 0 3 4 (67391612614923) true).map Grid.toRows)
private def box12446_15_gram13_right : Option (Grid 12) := box12446_15_gram13_rightRows.map Grid.ofRows
private theorem box12446_15_gram13_right_eq : splitChild? row12446Orientation.signs box12446_15_gram13_run0 0 0 3 4 (67391612614923) true = box12446_15_gram13_right := by decide +kernel

private theorem box12446_15_gram14_run : box12446_15_gram13_left.bind (run row12446Orientation.signs 0 0x0) = box12446_15_gram13_left :=
  run_from_zero row12446Orientation.signs 0 box12446_15_gram13_left

private def box12446_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram13_left 0 0 3 10 (-77467396590256) false).map Grid.toRows)
private def box12446_15_gram14_left : Option (Grid 12) := box12446_15_gram14_leftRows.map Grid.ofRows
private theorem box12446_15_gram14_left_eq : splitChild? row12446Orientation.signs box12446_15_gram13_left 0 0 3 10 (-77467396590256) false = box12446_15_gram14_left := by decide +kernel

private def box12446_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram13_left 0 0 3 10 (-77467396590256) true).map Grid.toRows)
private def box12446_15_gram14_right : Option (Grid 12) := box12446_15_gram14_rightRows.map Grid.ofRows
private theorem box12446_15_gram14_right_eq : splitChild? row12446Orientation.signs box12446_15_gram13_left 0 0 3 10 (-77467396590256) true = box12446_15_gram14_right := by decide +kernel

private def box12446_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram14_left.bind (run row12446Orientation.signs 2 0xb3a4a083))).map Grid.toRows)
private def box12446_15_gram15_run0 : Option (Grid 12) := box12446_15_gram15_run0Rows.map Grid.ofRows
private theorem box12446_15_gram15_run0_eq : (box12446_15_gram14_left.bind (run row12446Orientation.signs 2 0xb3a4a083)) = box12446_15_gram15_run0 := by decide +kernel

private theorem box12446_15_gram15_run : box12446_15_gram14_left.bind (run row12446Orientation.signs 2 0xb3a4a083) = box12446_15_gram15_run0 :=
  box12446_15_gram15_run0_eq

private def box12446_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram15_run0 0 0 3 4 (48633992284262) false).map Grid.toRows)
private def box12446_15_gram15_left : Option (Grid 12) := box12446_15_gram15_leftRows.map Grid.ofRows
private theorem box12446_15_gram15_left_eq : splitChild? row12446Orientation.signs box12446_15_gram15_run0 0 0 3 4 (48633992284262) false = box12446_15_gram15_left := by decide +kernel

private def box12446_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram15_run0 0 0 3 4 (48633992284262) true).map Grid.toRows)
private def box12446_15_gram15_right : Option (Grid 12) := box12446_15_gram15_rightRows.map Grid.ofRows
private theorem box12446_15_gram15_right_eq : splitChild? row12446Orientation.signs box12446_15_gram15_run0 0 0 3 4 (48633992284262) true = box12446_15_gram15_right := by decide +kernel

private theorem box12446_15_gram16_run : box12446_15_gram15_left.bind (run row12446Orientation.signs 0 0x0) = box12446_15_gram15_left :=
  run_from_zero row12446Orientation.signs 0 box12446_15_gram15_left

private def box12446_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram15_left 0 0 3 10 (-91511354775166) false).map Grid.toRows)
private def box12446_15_gram16_left : Option (Grid 12) := box12446_15_gram16_leftRows.map Grid.ofRows
private theorem box12446_15_gram16_left_eq : splitChild? row12446Orientation.signs box12446_15_gram15_left 0 0 3 10 (-91511354775166) false = box12446_15_gram16_left := by decide +kernel

private def box12446_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram15_left 0 0 3 10 (-91511354775166) true).map Grid.toRows)
private def box12446_15_gram16_right : Option (Grid 12) := box12446_15_gram16_rightRows.map Grid.ofRows
private theorem box12446_15_gram16_right_eq : splitChild? row12446Orientation.signs box12446_15_gram15_left 0 0 3 10 (-91511354775166) true = box12446_15_gram16_right := by decide +kernel

private def box12446_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram16_left.bind (run row12446Orientation.signs 4 0x53a7b3a4a543a031))).map Grid.toRows)
private def box12446_15_gram17_run0 : Option (Grid 12) := box12446_15_gram17_run0Rows.map Grid.ofRows
private theorem box12446_15_gram17_run0_eq : (box12446_15_gram16_left.bind (run row12446Orientation.signs 4 0x53a7b3a4a543a031)) = box12446_15_gram17_run0 := by decide +kernel

private theorem box12446_15_gram17_run : box12446_15_gram16_left.bind (run row12446Orientation.signs 4 0x53a7b3a4a543a031) = box12446_15_gram17_run0 :=
  box12446_15_gram17_run0_eq

private def box12446_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram17_run0 0 0 3 4 (39255182118932) false).map Grid.toRows)
private def box12446_15_gram17_left : Option (Grid 12) := box12446_15_gram17_leftRows.map Grid.ofRows
private theorem box12446_15_gram17_left_eq : splitChild? row12446Orientation.signs box12446_15_gram17_run0 0 0 3 4 (39255182118932) false = box12446_15_gram17_left := by decide +kernel

private def box12446_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram17_run0 0 0 3 4 (39255182118932) true).map Grid.toRows)
private def box12446_15_gram17_right : Option (Grid 12) := box12446_15_gram17_rightRows.map Grid.ofRows
private theorem box12446_15_gram17_right_eq : splitChild? row12446Orientation.signs box12446_15_gram17_run0 0 0 3 4 (39255182118932) true = box12446_15_gram17_right := by decide +kernel

private def box12446_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram17_left.bind (run row12446Orientation.signs 32 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a763b4a2634263b943a543b243b043b062b340324021304210b39853a763b44263b943a543b243b043b062b340324021304210b39853a763b4b943a543b243b143b043b062b340324021304210b39853a74253b943a543b243b043b062b340324021304210b39853a7b943a543b2436043b062b340324021304210b39853a763b44253b943a543b243b062b340b24032402130421053a7a543b043b0623240213053a7a194b38484934253a543b243914360433240421053a793a463a4a5434031))).map Grid.toRows)
private def box12446_15_gram18_run0 : Option (Grid 12) := box12446_15_gram18_run0Rows.map Grid.ofRows
private theorem box12446_15_gram18_run0_eq : (box12446_15_gram17_left.bind (run row12446Orientation.signs 32 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a763b4a2634263b943a543b243b043b062b340324021304210b39853a763b44263b943a543b243b043b062b340324021304210b39853a763b4b943a543b243b143b043b062b340324021304210b39853a74253b943a543b243b043b062b340324021304210b39853a7b943a543b2436043b062b340324021304210b39853a763b44253b943a543b243b062b340b24032402130421053a7a543b043b0623240213053a7a194b38484934253a543b243914360433240421053a793a463a4a5434031)) = box12446_15_gram18_run0 := by decide +kernel

private def box12446_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram18_run0.bind (run row12446Orientation.signs 32 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a763b4a2634263b943a543b243b043b062b340324021304210b39853a763b44263b943a543b243b043b062b340324021304210b39853a763b4b943a543b243b143b043b062b340324021304210b39853a74253b943a543b243b043b062b340324021304210b39853a7b943a543b2436043b062b340324021304210b39853a763b4))).map Grid.toRows)
private def box12446_15_gram18_run32 : Option (Grid 12) := box12446_15_gram18_run32Rows.map Grid.ofRows
private theorem box12446_15_gram18_run32_eq : (box12446_15_gram18_run0.bind (run row12446Orientation.signs 32 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a763b4a2634263b943a543b243b043b062b340324021304210b39853a763b44263b943a543b243b043b062b340324021304210b39853a763b4b943a543b243b143b043b062b340324021304210b39853a74253b943a543b243b043b062b340324021304210b39853a7b943a543b2436043b062b340324021304210b39853a763b4)) = box12446_15_gram18_run32 := by decide +kernel

private def box12446_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram18_run32.bind (run row12446Orientation.signs 32 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a763b4a2634263b943a543b243b043b062b340324021304210b39853a763b44263b943a543b243b043b062b340324021304210b39853a763b4b943a543b243b143))).map Grid.toRows)
private def box12446_15_gram18_run64 : Option (Grid 12) := box12446_15_gram18_run64Rows.map Grid.ofRows
private theorem box12446_15_gram18_run64_eq : (box12446_15_gram18_run32.bind (run row12446Orientation.signs 32 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a763b4a2634263b943a543b243b043b062b340324021304210b39853a763b44263b943a543b243b043b062b340324021304210b39853a763b4b943a543b243b143)) = box12446_15_gram18_run64 := by decide +kernel

private def box12446_15_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram18_run64.bind (run row12446Orientation.signs 32 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a7))).map Grid.toRows)
private def box12446_15_gram18_run96 : Option (Grid 12) := box12446_15_gram18_run96Rows.map Grid.ofRows
private theorem box12446_15_gram18_run96_eq : (box12446_15_gram18_run64.bind (run row12446Orientation.signs 32 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a7)) = box12446_15_gram18_run96 := by decide +kernel

private def box12446_15_gram18_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram18_run96.bind (run row12446Orientation.signs 15 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b34032402130))).map Grid.toRows)
private def box12446_15_gram18_run128 : Option (Grid 12) := box12446_15_gram18_run128Rows.map Grid.ofRows
private theorem box12446_15_gram18_run128_eq : (box12446_15_gram18_run96.bind (run row12446Orientation.signs 15 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b34032402130)) = box12446_15_gram18_run128 := by decide +kernel

private theorem box12446_15_gram18_run : box12446_15_gram17_left.bind (run row12446Orientation.signs 143 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a763b4a2634263b943a543b243b043b062b340324021304210b39853a763b44263b943a543b243b043b062b340324021304210b39853a763b4b943a543b243b143b043b062b340324021304210b39853a74253b943a543b243b043b062b340324021304210b39853a7b943a543b2436043b062b340324021304210b39853a763b44253b943a543b243b062b340b24032402130421053a7a543b043b0623240213053a7a194b38484934253a543b243914360433240421053a793a463a4a5434031) = box12446_15_gram18_run128 :=
  run_from_eq row12446Orientation.signs 32 111 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a763b4a2634263b943a543b243b043b062b340324021304210b39853a763b44263b943a543b243b043b062b340324021304210b39853a763b4b943a543b243b143b043b062b340324021304210b39853a74253b943a543b243b043b062b340324021304210b39853a7b943a543b2436043b062b340324021304210b39853a763b44253b943a543b243b062b340b24032402130421053a7a543b043b0623240213053a7a194b38484934253a543b243914360433240421053a793a463a4a5434031 box12446_15_gram18_run0_eq (run_from_eq row12446Orientation.signs 32 79 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a763b4a2634263b943a543b243b043b062b340324021304210b39853a763b44263b943a543b243b043b062b340324021304210b39853a763b4b943a543b243b143b043b062b340324021304210b39853a74253b943a543b243b043b062b340324021304210b39853a7b943a543b2436043b062b340324021304210b39853a763b4 box12446_15_gram18_run32_eq (run_from_eq row12446Orientation.signs 32 47 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a763b4a2634263b943a543b243b043b062b340324021304210b39853a763b44263b943a543b243b043b062b340324021304210b39853a763b4b943a543b243b143 box12446_15_gram18_run64_eq (run_from_eq row12446Orientation.signs 32 15 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a7 box12446_15_gram18_run96_eq (box12446_15_gram18_run128_eq))))

private def box12446_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram18_run128 0 0 3 10 (-98533333867621) false).map Grid.toRows)
private def box12446_15_gram18_left : Option (Grid 12) := box12446_15_gram18_leftRows.map Grid.ofRows
private theorem box12446_15_gram18_left_eq : splitChild? row12446Orientation.signs box12446_15_gram18_run128 0 0 3 10 (-98533333867621) false = box12446_15_gram18_left := by decide +kernel

private def box12446_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram18_run128 0 0 3 10 (-98533333867621) true).map Grid.toRows)
private def box12446_15_gram18_right : Option (Grid 12) := box12446_15_gram18_rightRows.map Grid.ofRows
private theorem box12446_15_gram18_right_eq : splitChild? row12446Orientation.signs box12446_15_gram18_run128 0 0 3 10 (-98533333867621) true = box12446_15_gram18_right := by decide +kernel

private def box12446_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram18_left.bind (run row12446Orientation.signs 7 0xb432324142b02130b42042103210))).map Grid.toRows)
private def box12446_15_gram19_run0 : Option (Grid 12) := box12446_15_gram19_run0Rows.map Grid.ofRows
private theorem box12446_15_gram19_run0_eq : (box12446_15_gram18_left.bind (run row12446Orientation.signs 7 0xb432324142b02130b42042103210)) = box12446_15_gram19_run0 := by decide +kernel

private theorem box12446_15_gram19_run : box12446_15_gram18_left.bind (run row12446Orientation.signs 7 0xb432324142b02130b42042103210) = box12446_15_gram19_run0 :=
  box12446_15_gram19_run0_eq

def box12446_15_gram19 : Tree 12 := .close 7 0xb432324142b02130b42042103210
private theorem box12446_15_gram19_checked : box12446_15_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box12446_15_gram19_run (by decide +kernel)

private def box12446_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram18_right.bind (run row12446Orientation.signs 7 0xb432324142b02130b42042103210))).map Grid.toRows)
private def box12446_15_gram20_run0 : Option (Grid 12) := box12446_15_gram20_run0Rows.map Grid.ofRows
private theorem box12446_15_gram20_run0_eq : (box12446_15_gram18_right.bind (run row12446Orientation.signs 7 0xb432324142b02130b42042103210)) = box12446_15_gram20_run0 := by decide +kernel

private theorem box12446_15_gram20_run : box12446_15_gram18_right.bind (run row12446Orientation.signs 7 0xb432324142b02130b42042103210) = box12446_15_gram20_run0 :=
  box12446_15_gram20_run0_eq

def box12446_15_gram20 : Tree 12 := .close 7 0xb432324142b02130b42042103210
private theorem box12446_15_gram20_checked : box12446_15_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box12446_15_gram20_run (by decide +kernel)

def box12446_15_gram18 : Tree 12 := .split 143 0x21bab39832b542b3b183a263ba43b943b243b043b062a2b1b340324021304210b39853a732b563b4b1834263b943a543b2438143b043b1a2b062b3403240b39853a732b54263ba43b943a543b243b043b062b340324021304210b39853a763b4a2634263b943a543b243b043b062b340324021304210b39853a763b44263b943a543b243b043b062b340324021304210b39853a763b4b943a543b243b143b043b062b340324021304210b39853a74253b943a543b243b043b062b340324021304210b39853a7b943a543b2436043b062b340324021304210b39853a763b44253b943a543b243b062b340b24032402130421053a7a543b043b0623240213053a7a194b38484934253a543b243914360433240421053a793a463a4a5434031 3 10 (-98533333867621) box12446_15_gram19 box12446_15_gram20
private theorem box12446_15_gram18_checked : box12446_15_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box12446_15_gram18_run box12446_15_gram18_left_eq box12446_15_gram18_right_eq box12446_15_gram19_checked box12446_15_gram20_checked

private def box12446_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram17_right.bind (run row12446Orientation.signs 7 0x312032a62140a23063a4a0434031))).map Grid.toRows)
private def box12446_15_gram21_run0 : Option (Grid 12) := box12446_15_gram21_run0Rows.map Grid.ofRows
private theorem box12446_15_gram21_run0_eq : (box12446_15_gram17_right.bind (run row12446Orientation.signs 7 0x312032a62140a23063a4a0434031)) = box12446_15_gram21_run0 := by decide +kernel

private theorem box12446_15_gram21_run : box12446_15_gram17_right.bind (run row12446Orientation.signs 7 0x312032a62140a23063a4a0434031) = box12446_15_gram21_run0 :=
  box12446_15_gram21_run0_eq

def box12446_15_gram21 : Tree 12 := .close 7 0x312032a62140a23063a4a0434031
private theorem box12446_15_gram21_checked : box12446_15_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_15_gram21_run (by decide +kernel)

def box12446_15_gram17 : Tree 12 := .split 4 0x53a7b3a4a543a031 3 4 (39255182118932) box12446_15_gram18 box12446_15_gram21
private theorem box12446_15_gram17_checked : box12446_15_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_15_gram17_run box12446_15_gram17_left_eq box12446_15_gram17_right_eq box12446_15_gram18_checked box12446_15_gram21_checked

private def box12446_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram16_right.bind (run row12446Orientation.signs 4 0x213032a7a273a031))).map Grid.toRows)
private def box12446_15_gram22_run0 : Option (Grid 12) := box12446_15_gram22_run0Rows.map Grid.ofRows
private theorem box12446_15_gram22_run0_eq : (box12446_15_gram16_right.bind (run row12446Orientation.signs 4 0x213032a7a273a031)) = box12446_15_gram22_run0 := by decide +kernel

private theorem box12446_15_gram22_run : box12446_15_gram16_right.bind (run row12446Orientation.signs 4 0x213032a7a273a031) = box12446_15_gram22_run0 :=
  box12446_15_gram22_run0_eq

private def box12446_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram22_run0 0 0 3 4 (39255182118932) false).map Grid.toRows)
private def box12446_15_gram22_left : Option (Grid 12) := box12446_15_gram22_leftRows.map Grid.ofRows
private theorem box12446_15_gram22_left_eq : splitChild? row12446Orientation.signs box12446_15_gram22_run0 0 0 3 4 (39255182118932) false = box12446_15_gram22_left := by decide +kernel

private def box12446_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_15_gram22_run0 0 0 3 4 (39255182118932) true).map Grid.toRows)
private def box12446_15_gram22_right : Option (Grid 12) := box12446_15_gram22_rightRows.map Grid.ofRows
private theorem box12446_15_gram22_right_eq : splitChild? row12446Orientation.signs box12446_15_gram22_run0 0 0 3 4 (39255182118932) true = box12446_15_gram22_right := by decide +kernel

private def box12446_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram22_left.bind (run row12446Orientation.signs 32 0x40b840b3b0438043b062b432b34032404210b39860b442b3b943b243b043b062b3402130b398b943b243b062b34032404210b3984253b943b243b0436043b062b2a1213053a763b4a194b384a57474a38493a2739143604363a032a07430421093a463a470a3ba43b143a0434031))).map Grid.toRows)
private def box12446_15_gram23_run0 : Option (Grid 12) := box12446_15_gram23_run0Rows.map Grid.ofRows
private theorem box12446_15_gram23_run0_eq : (box12446_15_gram22_left.bind (run row12446Orientation.signs 32 0x40b840b3b0438043b062b432b34032404210b39860b442b3b943b243b043b062b3402130b398b943b243b062b34032404210b3984253b943b243b0436043b062b2a1213053a763b4a194b384a57474a38493a2739143604363a032a07430421093a463a470a3ba43b143a0434031)) = box12446_15_gram23_run0 := by decide +kernel

private def box12446_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram23_run0.bind (run row12446Orientation.signs 23 0x40b840b3b0438043b062b432b34032404210b39860b442b3b943b243b043b062b3402130b398b943b243b062b340))).map Grid.toRows)
private def box12446_15_gram23_run32 : Option (Grid 12) := box12446_15_gram23_run32Rows.map Grid.ofRows
private theorem box12446_15_gram23_run32_eq : (box12446_15_gram23_run0.bind (run row12446Orientation.signs 23 0x40b840b3b0438043b062b432b34032404210b39860b442b3b943b243b043b062b3402130b398b943b243b062b340)) = box12446_15_gram23_run32 := by decide +kernel

private theorem box12446_15_gram23_run : box12446_15_gram22_left.bind (run row12446Orientation.signs 55 0x40b840b3b0438043b062b432b34032404210b39860b442b3b943b243b043b062b3402130b398b943b243b062b34032404210b3984253b943b243b0436043b062b2a1213053a763b4a194b384a57474a38493a2739143604363a032a07430421093a463a470a3ba43b143a0434031) = box12446_15_gram23_run32 :=
  run_from_eq row12446Orientation.signs 32 23 0x40b840b3b0438043b062b432b34032404210b39860b442b3b943b243b043b062b3402130b398b943b243b062b34032404210b3984253b943b243b0436043b062b2a1213053a763b4a194b384a57474a38493a2739143604363a032a07430421093a463a470a3ba43b143a0434031 box12446_15_gram23_run0_eq (box12446_15_gram23_run32_eq)

def box12446_15_gram23 : Tree 12 := .close 55 0x40b840b3b0438043b062b432b34032404210b39860b442b3b943b243b043b062b3402130b398b943b243b062b34032404210b3984253b943b243b0436043b062b2a1213053a763b4a194b384a57474a38493a2739143604363a032a07430421093a463a470a3ba43b143a0434031
private theorem box12446_15_gram23_checked : box12446_15_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box12446_15_gram23_run (by decide +kernel)

private def box12446_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram22_right.bind (run row12446Orientation.signs 10 0xa3626342423132402140a230421063a4a0434031))).map Grid.toRows)
private def box12446_15_gram24_run0 : Option (Grid 12) := box12446_15_gram24_run0Rows.map Grid.ofRows
private theorem box12446_15_gram24_run0_eq : (box12446_15_gram22_right.bind (run row12446Orientation.signs 10 0xa3626342423132402140a230421063a4a0434031)) = box12446_15_gram24_run0 := by decide +kernel

private theorem box12446_15_gram24_run : box12446_15_gram22_right.bind (run row12446Orientation.signs 10 0xa3626342423132402140a230421063a4a0434031) = box12446_15_gram24_run0 :=
  box12446_15_gram24_run0_eq

def box12446_15_gram24 : Tree 12 := .close 10 0xa3626342423132402140a230421063a4a0434031
private theorem box12446_15_gram24_checked : box12446_15_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box12446_15_gram24_run (by decide +kernel)

def box12446_15_gram22 : Tree 12 := .split 4 0x213032a7a273a031 3 4 (39255182118932) box12446_15_gram23 box12446_15_gram24
private theorem box12446_15_gram22_checked : box12446_15_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box12446_15_gram22_run box12446_15_gram22_left_eq box12446_15_gram22_right_eq box12446_15_gram23_checked box12446_15_gram24_checked

def box12446_15_gram16 : Tree 12 := .split 0 0x0 3 10 (-91511354775166) box12446_15_gram17 box12446_15_gram22
private theorem box12446_15_gram16_checked : box12446_15_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_15_gram16_run box12446_15_gram16_left_eq box12446_15_gram16_right_eq box12446_15_gram17_checked box12446_15_gram22_checked

private def box12446_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram15_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_15_gram25_run0 : Option (Grid 12) := box12446_15_gram25_run0Rows.map Grid.ofRows
private theorem box12446_15_gram25_run0_eq : (box12446_15_gram15_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_15_gram25_run0 := by decide +kernel

private theorem box12446_15_gram25_run : box12446_15_gram15_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_15_gram25_run0 :=
  box12446_15_gram25_run0_eq

def box12446_15_gram25 : Tree 12 := .close 2 0x43204031
private theorem box12446_15_gram25_checked : box12446_15_gram25.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_15_gram25_run (by decide +kernel)

def box12446_15_gram15 : Tree 12 := .split 2 0xb3a4a083 3 4 (48633992284262) box12446_15_gram16 box12446_15_gram25
private theorem box12446_15_gram15_checked : box12446_15_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box12446_15_gram15_run box12446_15_gram15_left_eq box12446_15_gram15_right_eq box12446_15_gram16_checked box12446_15_gram25_checked

private def box12446_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram14_right.bind (run row12446Orientation.signs 18 0x21a661a2a132a23121306120321021a3a273a3726072a2312130321021a370a3a273a031))).map Grid.toRows)
private def box12446_15_gram26_run0 : Option (Grid 12) := box12446_15_gram26_run0Rows.map Grid.ofRows
private theorem box12446_15_gram26_run0_eq : (box12446_15_gram14_right.bind (run row12446Orientation.signs 18 0x21a661a2a132a23121306120321021a3a273a3726072a2312130321021a370a3a273a031)) = box12446_15_gram26_run0 := by decide +kernel

private theorem box12446_15_gram26_run : box12446_15_gram14_right.bind (run row12446Orientation.signs 18 0x21a661a2a132a23121306120321021a3a273a3726072a2312130321021a370a3a273a031) = box12446_15_gram26_run0 :=
  box12446_15_gram26_run0_eq

def box12446_15_gram26 : Tree 12 := .close 18 0x21a661a2a132a23121306120321021a3a273a3726072a2312130321021a370a3a273a031
private theorem box12446_15_gram26_checked : box12446_15_gram26.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box12446_15_gram26_run (by decide +kernel)

def box12446_15_gram14 : Tree 12 := .split 0 0x0 3 10 (-77467396590256) box12446_15_gram15 box12446_15_gram26
private theorem box12446_15_gram14_checked : box12446_15_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box12446_15_gram14_run box12446_15_gram14_left_eq box12446_15_gram14_right_eq box12446_15_gram15_checked box12446_15_gram26_checked

private def box12446_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram13_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_15_gram27_run0 : Option (Grid 12) := box12446_15_gram27_run0Rows.map Grid.ofRows
private theorem box12446_15_gram27_run0_eq : (box12446_15_gram13_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_15_gram27_run0 := by decide +kernel

private theorem box12446_15_gram27_run : box12446_15_gram13_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_15_gram27_run0 :=
  box12446_15_gram27_run0_eq

def box12446_15_gram27 : Tree 12 := .close 2 0x43204031
private theorem box12446_15_gram27_checked : box12446_15_gram27.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box12446_15_gram27_run (by decide +kernel)

def box12446_15_gram13 : Tree 12 := .split 2 0x213032a7 3 4 (67391612614923) box12446_15_gram14 box12446_15_gram27
private theorem box12446_15_gram13_checked : box12446_15_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_15_gram13_run box12446_15_gram13_left_eq box12446_15_gram13_right_eq box12446_15_gram14_checked box12446_15_gram27_checked

def box12446_15_gram1 : Tree 12 := .split 0 0x0 3 10 (-105555312960075) box12446_15_gram2 box12446_15_gram13
private theorem box12446_15_gram1_checked : box12446_15_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_15_gram1_run box12446_15_gram1_left_eq box12446_15_gram1_right_eq box12446_15_gram2_checked box12446_15_gram13_checked

private def box12446_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_15_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_15_gram28_run0 : Option (Grid 12) := box12446_15_gram28_run0Rows.map Grid.ofRows
private theorem box12446_15_gram28_run0_eq : (box12446_15_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_15_gram28_run0 := by decide +kernel

private theorem box12446_15_gram28_run : box12446_15_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_15_gram28_run0 :=
  box12446_15_gram28_run0_eq

def box12446_15_gram28 : Tree 12 := .close 1 0x3041
private theorem box12446_15_gram28_checked : box12446_15_gram28.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_15_gram28_run (by decide +kernel)

def box12446_15_gram0 : Tree 12 := .split 7 0x63b4b1a461a4a3944253a372a072 3 4 (104906853276244) box12446_15_gram1 box12446_15_gram28
private theorem box12446_15_gram0_checked : box12446_15_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_15_start = true :=
  Tree.checkToFrom_split_eq box12446_15_gram0_run box12446_15_gram0_left_eq box12446_15_gram0_right_eq box12446_15_gram1_checked box12446_15_gram28_checked

def box12446_15 : CoherenceTree 12 := .box box12446_15_gram0

theorem box12446_15_checked : box12446_15.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12446_15_gram0)
    box12446_15_start_eq box12446_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
