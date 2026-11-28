module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12446_14_start : Option (Grid 12) := box12446_14_startRows.map Grid.ofRows
private theorem box12446_14_start_eq : (some (angleStart row12446Pattern row12446Cuts (208959985835573, 209329421742506))) = box12446_14_start := by decide +kernel

private def box12446_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_start.bind (run row12446Orientation.signs 7 0xa3b463b4b1a461a44253a372a072))).map Grid.toRows)
private def box12446_14_gram0_run0 : Option (Grid 12) := box12446_14_gram0_run0Rows.map Grid.ofRows
private theorem box12446_14_gram0_run0_eq : (box12446_14_start.bind (run row12446Orientation.signs 7 0xa3b463b4b1a461a44253a372a072)) = box12446_14_gram0_run0 := by decide +kernel

private theorem box12446_14_gram0_run : box12446_14_start.bind (run row12446Orientation.signs 7 0xa3b463b4b1a461a44253a372a072) = box12446_14_gram0_run0 :=
  box12446_14_gram0_run0_eq

private def box12446_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram0_run0 0 0 3 4 (104845622248726) false).map Grid.toRows)
private def box12446_14_gram0_left : Option (Grid 12) := box12446_14_gram0_leftRows.map Grid.ofRows
private theorem box12446_14_gram0_left_eq : splitChild? row12446Orientation.signs box12446_14_gram0_run0 0 0 3 4 (104845622248726) false = box12446_14_gram0_left := by decide +kernel

private def box12446_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram0_run0 0 0 3 4 (104845622248726) true).map Grid.toRows)
private def box12446_14_gram0_right : Option (Grid 12) := box12446_14_gram0_rightRows.map Grid.ofRows
private theorem box12446_14_gram0_right_eq : splitChild? row12446Orientation.signs box12446_14_gram0_run0 0 0 3 4 (104845622248726) true = box12446_14_gram0_right := by decide +kernel

private theorem box12446_14_gram1_run : box12446_14_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_14_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_14_gram0_left

private def box12446_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram0_left 0 0 3 10 (-105463878393110) false).map Grid.toRows)
private def box12446_14_gram1_left : Option (Grid 12) := box12446_14_gram1_leftRows.map Grid.ofRows
private theorem box12446_14_gram1_left_eq : splitChild? row12446Orientation.signs box12446_14_gram0_left 0 0 3 10 (-105463878393110) false = box12446_14_gram1_left := by decide +kernel

private def box12446_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram0_left 0 0 3 10 (-105463878393110) true).map Grid.toRows)
private def box12446_14_gram1_right : Option (Grid 12) := box12446_14_gram1_rightRows.map Grid.ofRows
private theorem box12446_14_gram1_right_eq : splitChild? row12446Orientation.signs box12446_14_gram0_left 0 0 3 10 (-105463878393110) true = box12446_14_gram1_right := by decide +kernel

private def box12446_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram1_left.bind (run row12446Orientation.signs 7 0x213084a9a85353a7b3a484a3a543))).map Grid.toRows)
private def box12446_14_gram2_run0 : Option (Grid 12) := box12446_14_gram2_run0Rows.map Grid.ofRows
private theorem box12446_14_gram2_run0_eq : (box12446_14_gram1_left.bind (run row12446Orientation.signs 7 0x213084a9a85353a7b3a484a3a543)) = box12446_14_gram2_run0 := by decide +kernel

private theorem box12446_14_gram2_run : box12446_14_gram1_left.bind (run row12446Orientation.signs 7 0x213084a9a85353a7b3a484a3a543) = box12446_14_gram2_run0 :=
  box12446_14_gram2_run0_eq

private def box12446_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram2_run0 0 0 3 4 (66811992253718) false).map Grid.toRows)
private def box12446_14_gram2_left : Option (Grid 12) := box12446_14_gram2_leftRows.map Grid.ofRows
private theorem box12446_14_gram2_left_eq : splitChild? row12446Orientation.signs box12446_14_gram2_run0 0 0 3 4 (66811992253718) false = box12446_14_gram2_left := by decide +kernel

private def box12446_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram2_run0 0 0 3 4 (66811992253718) true).map Grid.toRows)
private def box12446_14_gram2_right : Option (Grid 12) := box12446_14_gram2_rightRows.map Grid.ofRows
private theorem box12446_14_gram2_right_eq : splitChild? row12446Orientation.signs box12446_14_gram2_run0 0 0 3 4 (66811992253718) true = box12446_14_gram2_right := by decide +kernel

private def box12446_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram2_left.bind (run row12446Orientation.signs 4 0x2130327063a4a394))).map Grid.toRows)
private def box12446_14_gram3_run0 : Option (Grid 12) := box12446_14_gram3_run0Rows.map Grid.ofRows
private theorem box12446_14_gram3_run0_eq : (box12446_14_gram2_left.bind (run row12446Orientation.signs 4 0x2130327063a4a394)) = box12446_14_gram3_run0 := by decide +kernel

private theorem box12446_14_gram3_run : box12446_14_gram2_left.bind (run row12446Orientation.signs 4 0x2130327063a4a394) = box12446_14_gram3_run0 :=
  box12446_14_gram3_run0_eq

private def box12446_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram3_run0 0 0 3 10 (-131974100692962) false).map Grid.toRows)
private def box12446_14_gram3_left : Option (Grid 12) := box12446_14_gram3_leftRows.map Grid.ofRows
private theorem box12446_14_gram3_left_eq : splitChild? row12446Orientation.signs box12446_14_gram3_run0 0 0 3 10 (-131974100692962) false = box12446_14_gram3_left := by decide +kernel

private def box12446_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram3_run0 0 0 3 10 (-131974100692962) true).map Grid.toRows)
private def box12446_14_gram3_right : Option (Grid 12) := box12446_14_gram3_rightRows.map Grid.ofRows
private theorem box12446_14_gram3_right_eq : splitChild? row12446Orientation.signs box12446_14_gram3_run0 0 0 3 10 (-131974100692962) true = box12446_14_gram3_right := by decide +kernel

private def box12446_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram3_left.bind (run row12446Orientation.signs 15 0xba212130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3ba43a543))).map Grid.toRows)
private def box12446_14_gram4_run0 : Option (Grid 12) := box12446_14_gram4_run0Rows.map Grid.ofRows
private theorem box12446_14_gram4_run0_eq : (box12446_14_gram3_left.bind (run row12446Orientation.signs 15 0xba212130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3ba43a543)) = box12446_14_gram4_run0 := by decide +kernel

private theorem box12446_14_gram4_run : box12446_14_gram3_left.bind (run row12446Orientation.signs 15 0xba212130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3ba43a543) = box12446_14_gram4_run0 :=
  box12446_14_gram4_run0_eq

def box12446_14_gram4 : Tree 12 := .close 15 0xba212130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3ba43a543
private theorem box12446_14_gram4_checked : box12446_14_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_14_gram4_run (by decide +kernel)

private theorem box12446_14_gram5_run : box12446_14_gram3_right.bind (run row12446Orientation.signs 0 0x0) = box12446_14_gram3_right :=
  run_from_zero row12446Orientation.signs 0 box12446_14_gram3_right

private def box12446_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram3_right 0 0 3 4 (47795177256214) false).map Grid.toRows)
private def box12446_14_gram5_left : Option (Grid 12) := box12446_14_gram5_leftRows.map Grid.ofRows
private theorem box12446_14_gram5_left_eq : splitChild? row12446Orientation.signs box12446_14_gram3_right 0 0 3 4 (47795177256214) false = box12446_14_gram5_left := by decide +kernel

private def box12446_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram3_right 0 0 3 4 (47795177256214) true).map Grid.toRows)
private def box12446_14_gram5_right : Option (Grid 12) := box12446_14_gram5_rightRows.map Grid.ofRows
private theorem box12446_14_gram5_right_eq : splitChild? row12446Orientation.signs box12446_14_gram3_right 0 0 3 4 (47795177256214) true = box12446_14_gram5_right := by decide +kernel

private def box12446_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram5_left.bind (run row12446Orientation.signs 19 0x3240421021303240421021303240421021303240421021303240421021306043324042104031))).map Grid.toRows)
private def box12446_14_gram6_run0 : Option (Grid 12) := box12446_14_gram6_run0Rows.map Grid.ofRows
private theorem box12446_14_gram6_run0_eq : (box12446_14_gram5_left.bind (run row12446Orientation.signs 19 0x3240421021303240421021303240421021303240421021303240421021306043324042104031)) = box12446_14_gram6_run0 := by decide +kernel

private theorem box12446_14_gram6_run : box12446_14_gram5_left.bind (run row12446Orientation.signs 19 0x3240421021303240421021303240421021303240421021303240421021306043324042104031) = box12446_14_gram6_run0 :=
  box12446_14_gram6_run0_eq

private def box12446_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram6_run0 0 0 3 10 (-118718989543036) false).map Grid.toRows)
private def box12446_14_gram6_left : Option (Grid 12) := box12446_14_gram6_leftRows.map Grid.ofRows
private theorem box12446_14_gram6_left_eq : splitChild? row12446Orientation.signs box12446_14_gram6_run0 0 0 3 10 (-118718989543036) false = box12446_14_gram6_left := by decide +kernel

private def box12446_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram6_run0 0 0 3 10 (-118718989543036) true).map Grid.toRows)
private def box12446_14_gram6_right : Option (Grid 12) := box12446_14_gram6_rightRows.map Grid.ofRows
private theorem box12446_14_gram6_right_eq : splitChild? row12446Orientation.signs box12446_14_gram6_run0 0 0 3 10 (-118718989543036) true = box12446_14_gram6_right := by decide +kernel

private def box12446_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram6_left.bind (run row12446Orientation.signs 10 0x32414230213032b5b26565a353a7b3a463a4a543))).map Grid.toRows)
private def box12446_14_gram7_run0 : Option (Grid 12) := box12446_14_gram7_run0Rows.map Grid.ofRows
private theorem box12446_14_gram7_run0_eq : (box12446_14_gram6_left.bind (run row12446Orientation.signs 10 0x32414230213032b5b26565a353a7b3a463a4a543)) = box12446_14_gram7_run0 := by decide +kernel

private theorem box12446_14_gram7_run : box12446_14_gram6_left.bind (run row12446Orientation.signs 10 0x32414230213032b5b26565a353a7b3a463a4a543) = box12446_14_gram7_run0 :=
  box12446_14_gram7_run0_eq

def box12446_14_gram7 : Tree 12 := .close 10 0x32414230213032b5b26565a353a7b3a463a4a543
private theorem box12446_14_gram7_checked : box12446_14_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box12446_14_gram7_run (by decide +kernel)

private def box12446_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram6_right.bind (run row12446Orientation.signs 21 0x324042102130324042102130324042102130324042102130324042102130b06232404210b2a5a5432130))).map Grid.toRows)
private def box12446_14_gram8_run0 : Option (Grid 12) := box12446_14_gram8_run0Rows.map Grid.ofRows
private theorem box12446_14_gram8_run0_eq : (box12446_14_gram6_right.bind (run row12446Orientation.signs 21 0x324042102130324042102130324042102130324042102130324042102130b06232404210b2a5a5432130)) = box12446_14_gram8_run0 := by decide +kernel

private theorem box12446_14_gram8_run : box12446_14_gram6_right.bind (run row12446Orientation.signs 21 0x324042102130324042102130324042102130324042102130324042102130b06232404210b2a5a5432130) = box12446_14_gram8_run0 :=
  box12446_14_gram8_run0_eq

private def box12446_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram8_run0 0 0 3 4 (38286769757462) false).map Grid.toRows)
private def box12446_14_gram8_left : Option (Grid 12) := box12446_14_gram8_leftRows.map Grid.ofRows
private theorem box12446_14_gram8_left_eq : splitChild? row12446Orientation.signs box12446_14_gram8_run0 0 0 3 4 (38286769757462) false = box12446_14_gram8_left := by decide +kernel

private def box12446_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram8_run0 0 0 3 4 (38286769757462) true).map Grid.toRows)
private def box12446_14_gram8_right : Option (Grid 12) := box12446_14_gram8_rightRows.map Grid.ofRows
private theorem box12446_14_gram8_right_eq : splitChild? row12446Orientation.signs box12446_14_gram8_run0 0 0 3 4 (38286769757462) true = box12446_14_gram8_right := by decide +kernel

private def box12446_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram8_left.bind (run row12446Orientation.signs 32 0xb432321021bab1a8b398b265a1b4b9a4b4a3a2634253ba43b1a2b35265328132a2b12130321082ba21bab1a853a7b26563b4a263ba43a543b1a2b352653282403240213053a782b663b4a2634263b2534253ba43a543b352324053a763b44253a5438243b143b352b340324053a74253a843a543b243b052324053a7a19465a384934253a543b243914350433240421053a793a463a4a543814340312130))).map Grid.toRows)
private def box12446_14_gram9_run0 : Option (Grid 12) := box12446_14_gram9_run0Rows.map Grid.ofRows
private theorem box12446_14_gram9_run0_eq : (box12446_14_gram8_left.bind (run row12446Orientation.signs 32 0xb432321021bab1a8b398b265a1b4b9a4b4a3a2634253ba43b1a2b35265328132a2b12130321082ba21bab1a853a7b26563b4a263ba43a543b1a2b352653282403240213053a782b663b4a2634263b2534253ba43a543b352324053a763b44253a5438243b143b352b340324053a74253a843a543b243b052324053a7a19465a384934253a543b243914350433240421053a793a463a4a543814340312130)) = box12446_14_gram9_run0 := by decide +kernel

private def box12446_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram9_run0.bind (run row12446Orientation.signs 32 0xb432321021bab1a8b398b265a1b4b9a4b4a3a2634253ba43b1a2b35265328132a2b12130321082ba21bab1a853a7b26563b4a263ba43a543b1a2b352653282403240213053a782b663b4a2634263b2534253ba43a543b352324053a763b4))).map Grid.toRows)
private def box12446_14_gram9_run32 : Option (Grid 12) := box12446_14_gram9_run32Rows.map Grid.ofRows
private theorem box12446_14_gram9_run32_eq : (box12446_14_gram9_run0.bind (run row12446Orientation.signs 32 0xb432321021bab1a8b398b265a1b4b9a4b4a3a2634253ba43b1a2b35265328132a2b12130321082ba21bab1a853a7b26563b4a263ba43a543b1a2b352653282403240213053a782b663b4a2634263b2534253ba43a543b352324053a763b4)) = box12446_14_gram9_run32 := by decide +kernel

private def box12446_14_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram9_run32.bind (run row12446Orientation.signs 15 0xb432321021bab1a8b398b265a1b4b9a4b4a3a2634253ba43b1a2b3526532))).map Grid.toRows)
private def box12446_14_gram9_run64 : Option (Grid 12) := box12446_14_gram9_run64Rows.map Grid.ofRows
private theorem box12446_14_gram9_run64_eq : (box12446_14_gram9_run32.bind (run row12446Orientation.signs 15 0xb432321021bab1a8b398b265a1b4b9a4b4a3a2634253ba43b1a2b3526532)) = box12446_14_gram9_run64 := by decide +kernel

private theorem box12446_14_gram9_run : box12446_14_gram8_left.bind (run row12446Orientation.signs 79 0xb432321021bab1a8b398b265a1b4b9a4b4a3a2634253ba43b1a2b35265328132a2b12130321082ba21bab1a853a7b26563b4a263ba43a543b1a2b352653282403240213053a782b663b4a2634263b2534253ba43a543b352324053a763b44253a5438243b143b352b340324053a74253a843a543b243b052324053a7a19465a384934253a543b243914350433240421053a793a463a4a543814340312130) = box12446_14_gram9_run64 :=
  run_from_eq row12446Orientation.signs 32 47 0xb432321021bab1a8b398b265a1b4b9a4b4a3a2634253ba43b1a2b35265328132a2b12130321082ba21bab1a853a7b26563b4a263ba43a543b1a2b352653282403240213053a782b663b4a2634263b2534253ba43a543b352324053a763b44253a5438243b143b352b340324053a74253a843a543b243b052324053a7a19465a384934253a543b243914350433240421053a793a463a4a543814340312130 box12446_14_gram9_run0_eq (run_from_eq row12446Orientation.signs 32 15 0xb432321021bab1a8b398b265a1b4b9a4b4a3a2634253ba43b1a2b35265328132a2b12130321082ba21bab1a853a7b26563b4a263ba43a543b1a2b352653282403240213053a782b663b4a2634263b2534253ba43a543b352324053a763b4 box12446_14_gram9_run32_eq (box12446_14_gram9_run64_eq))

def box12446_14_gram9 : Tree 12 := .close 79 0xb432321021bab1a8b398b265a1b4b9a4b4a3a2634253ba43b1a2b35265328132a2b12130321082ba21bab1a853a7b26563b4a263ba43a543b1a2b352653282403240213053a782b663b4a2634263b2534253ba43a543b352324053a763b44253a5438243b143b352b340324053a74253a843a543b243b052324053a7a19465a384934253a543b243914350433240421053a793a463a4a543814340312130
private theorem box12446_14_gram9_checked : box12446_14_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box12446_14_gram9_run (by decide +kernel)

private def box12446_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram8_right.bind (run row12446Orientation.signs 10 0xb652653263403240421053a763a4a54360434031))).map Grid.toRows)
private def box12446_14_gram10_run0 : Option (Grid 12) := box12446_14_gram10_run0Rows.map Grid.ofRows
private theorem box12446_14_gram10_run0_eq : (box12446_14_gram8_right.bind (run row12446Orientation.signs 10 0xb652653263403240421053a763a4a54360434031)) = box12446_14_gram10_run0 := by decide +kernel

private theorem box12446_14_gram10_run : box12446_14_gram8_right.bind (run row12446Orientation.signs 10 0xb652653263403240421053a763a4a54360434031) = box12446_14_gram10_run0 :=
  box12446_14_gram10_run0_eq

def box12446_14_gram10 : Tree 12 := .close 10 0xb652653263403240421053a763a4a54360434031
private theorem box12446_14_gram10_checked : box12446_14_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box12446_14_gram10_run (by decide +kernel)

def box12446_14_gram8 : Tree 12 := .split 21 0x324042102130324042102130324042102130324042102130324042102130b06232404210b2a5a5432130 3 4 (38286769757462) box12446_14_gram9 box12446_14_gram10
private theorem box12446_14_gram8_checked : box12446_14_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_14_gram8_run box12446_14_gram8_left_eq box12446_14_gram8_right_eq box12446_14_gram9_checked box12446_14_gram10_checked

def box12446_14_gram6 : Tree 12 := .split 19 0x3240421021303240421021303240421021303240421021303240421021306043324042104031 3 10 (-118718989543036) box12446_14_gram7 box12446_14_gram8
private theorem box12446_14_gram6_checked : box12446_14_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_14_gram6_run box12446_14_gram6_left_eq box12446_14_gram6_right_eq box12446_14_gram7_checked box12446_14_gram8_checked

private def box12446_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram5_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_14_gram11_run0 : Option (Grid 12) := box12446_14_gram11_run0Rows.map Grid.ofRows
private theorem box12446_14_gram11_run0_eq : (box12446_14_gram5_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_14_gram11_run0 := by decide +kernel

private theorem box12446_14_gram11_run : box12446_14_gram5_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_14_gram11_run0 :=
  box12446_14_gram11_run0_eq

def box12446_14_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12446_14_gram11_checked : box12446_14_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_14_gram11_run (by decide +kernel)

def box12446_14_gram5 : Tree 12 := .split 0 0x0 3 4 (47795177256214) box12446_14_gram6 box12446_14_gram11
private theorem box12446_14_gram5_checked : box12446_14_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_14_gram5_run box12446_14_gram5_left_eq box12446_14_gram5_right_eq box12446_14_gram6_checked box12446_14_gram11_checked

def box12446_14_gram3 : Tree 12 := .split 4 0x2130327063a4a394 3 10 (-131974100692962) box12446_14_gram4 box12446_14_gram5
private theorem box12446_14_gram3_checked : box12446_14_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_14_gram3_run box12446_14_gram3_left_eq box12446_14_gram3_right_eq box12446_14_gram4_checked box12446_14_gram5_checked

private def box12446_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram2_right.bind (run row12446Orientation.signs 15 0x321032ba21a882b6a2b5b2a586b4a3b486a4b3a4a89484a3ba43a5438143))).map Grid.toRows)
private def box12446_14_gram12_run0 : Option (Grid 12) := box12446_14_gram12_run0Rows.map Grid.ofRows
private theorem box12446_14_gram12_run0_eq : (box12446_14_gram2_right.bind (run row12446Orientation.signs 15 0x321032ba21a882b6a2b5b2a586b4a3b486a4b3a4a89484a3ba43a5438143)) = box12446_14_gram12_run0 := by decide +kernel

private theorem box12446_14_gram12_run : box12446_14_gram2_right.bind (run row12446Orientation.signs 15 0x321032ba21a882b6a2b5b2a586b4a3b486a4b3a4a89484a3ba43a5438143) = box12446_14_gram12_run0 :=
  box12446_14_gram12_run0_eq

def box12446_14_gram12 : Tree 12 := .close 15 0x321032ba21a882b6a2b5b2a586b4a3b486a4b3a4a89484a3ba43a5438143
private theorem box12446_14_gram12_checked : box12446_14_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_14_gram12_run (by decide +kernel)

def box12446_14_gram2 : Tree 12 := .split 7 0x213084a9a85353a7b3a484a3a543 3 4 (66811992253718) box12446_14_gram3 box12446_14_gram12
private theorem box12446_14_gram2_checked : box12446_14_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_14_gram2_run box12446_14_gram2_left_eq box12446_14_gram2_right_eq box12446_14_gram3_checked box12446_14_gram12_checked

private def box12446_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7))).map Grid.toRows)
private def box12446_14_gram13_run0 : Option (Grid 12) := box12446_14_gram13_run0Rows.map Grid.ofRows
private theorem box12446_14_gram13_run0_eq : (box12446_14_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7)) = box12446_14_gram13_run0 := by decide +kernel

private theorem box12446_14_gram13_run : box12446_14_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7) = box12446_14_gram13_run0 :=
  box12446_14_gram13_run0_eq

private def box12446_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram13_run0 0 0 3 4 (66811992253718) false).map Grid.toRows)
private def box12446_14_gram13_left : Option (Grid 12) := box12446_14_gram13_leftRows.map Grid.ofRows
private theorem box12446_14_gram13_left_eq : splitChild? row12446Orientation.signs box12446_14_gram13_run0 0 0 3 4 (66811992253718) false = box12446_14_gram13_left := by decide +kernel

private def box12446_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram13_run0 0 0 3 4 (66811992253718) true).map Grid.toRows)
private def box12446_14_gram13_right : Option (Grid 12) := box12446_14_gram13_rightRows.map Grid.ofRows
private theorem box12446_14_gram13_right_eq : splitChild? row12446Orientation.signs box12446_14_gram13_run0 0 0 3 4 (66811992253718) true = box12446_14_gram13_right := by decide +kernel

private theorem box12446_14_gram14_run : box12446_14_gram13_left.bind (run row12446Orientation.signs 0 0x0) = box12446_14_gram13_left :=
  run_from_zero row12446Orientation.signs 0 box12446_14_gram13_left

private def box12446_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram13_left 0 0 3 10 (-76148034573043) false).map Grid.toRows)
private def box12446_14_gram14_left : Option (Grid 12) := box12446_14_gram14_leftRows.map Grid.ofRows
private theorem box12446_14_gram14_left_eq : splitChild? row12446Orientation.signs box12446_14_gram13_left 0 0 3 10 (-76148034573043) false = box12446_14_gram14_left := by decide +kernel

private def box12446_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram13_left 0 0 3 10 (-76148034573043) true).map Grid.toRows)
private def box12446_14_gram14_right : Option (Grid 12) := box12446_14_gram14_rightRows.map Grid.ofRows
private theorem box12446_14_gram14_right_eq : splitChild? row12446Orientation.signs box12446_14_gram13_left 0 0 3 10 (-76148034573043) true = box12446_14_gram14_right := by decide +kernel

private def box12446_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram14_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_14_gram15_run0 : Option (Grid 12) := box12446_14_gram15_run0Rows.map Grid.ofRows
private theorem box12446_14_gram15_run0_eq : (box12446_14_gram14_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_14_gram15_run0 := by decide +kernel

private theorem box12446_14_gram15_run : box12446_14_gram14_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_14_gram15_run0 :=
  box12446_14_gram15_run0_eq

private def box12446_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram15_run0 0 0 3 4 (47795177256214) false).map Grid.toRows)
private def box12446_14_gram15_left : Option (Grid 12) := box12446_14_gram15_leftRows.map Grid.ofRows
private theorem box12446_14_gram15_left_eq : splitChild? row12446Orientation.signs box12446_14_gram15_run0 0 0 3 4 (47795177256214) false = box12446_14_gram15_left := by decide +kernel

private def box12446_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram15_run0 0 0 3 4 (47795177256214) true).map Grid.toRows)
private def box12446_14_gram15_right : Option (Grid 12) := box12446_14_gram15_rightRows.map Grid.ofRows
private theorem box12446_14_gram15_right_eq : splitChild? row12446Orientation.signs box12446_14_gram15_run0 0 0 3 4 (47795177256214) true = box12446_14_gram15_right := by decide +kernel

private def box12446_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram15_left.bind (run row12446Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12446_14_gram16_run0 : Option (Grid 12) := box12446_14_gram16_run0Rows.map Grid.ofRows
private theorem box12446_14_gram16_run0_eq : (box12446_14_gram15_left.bind (run row12446Orientation.signs 1 0x4031)) = box12446_14_gram16_run0 := by decide +kernel

private theorem box12446_14_gram16_run : box12446_14_gram15_left.bind (run row12446Orientation.signs 1 0x4031) = box12446_14_gram16_run0 :=
  box12446_14_gram16_run0_eq

private def box12446_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram16_run0 0 0 3 10 (-90805956483077) false).map Grid.toRows)
private def box12446_14_gram16_left : Option (Grid 12) := box12446_14_gram16_leftRows.map Grid.ofRows
private theorem box12446_14_gram16_left_eq : splitChild? row12446Orientation.signs box12446_14_gram16_run0 0 0 3 10 (-90805956483077) false = box12446_14_gram16_left := by decide +kernel

private def box12446_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram16_run0 0 0 3 10 (-90805956483077) true).map Grid.toRows)
private def box12446_14_gram16_right : Option (Grid 12) := box12446_14_gram16_rightRows.map Grid.ofRows
private theorem box12446_14_gram16_right_eq : splitChild? row12446Orientation.signs box12446_14_gram16_run0 0 0 3 10 (-90805956483077) true = box12446_14_gram16_right := by decide +kernel

private def box12446_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram16_left.bind (run row12446Orientation.signs 8 0x4210a276b06476a36043b3a463a4a031))).map Grid.toRows)
private def box12446_14_gram17_run0 : Option (Grid 12) := box12446_14_gram17_run0Rows.map Grid.ofRows
private theorem box12446_14_gram17_run0_eq : (box12446_14_gram16_left.bind (run row12446Orientation.signs 8 0x4210a276b06476a36043b3a463a4a031)) = box12446_14_gram17_run0 := by decide +kernel

private theorem box12446_14_gram17_run : box12446_14_gram16_left.bind (run row12446Orientation.signs 8 0x4210a276b06476a36043b3a463a4a031) = box12446_14_gram17_run0 :=
  box12446_14_gram17_run0_eq

private def box12446_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram17_run0 0 0 3 4 (38286769757462) false).map Grid.toRows)
private def box12446_14_gram17_left : Option (Grid 12) := box12446_14_gram17_leftRows.map Grid.ofRows
private theorem box12446_14_gram17_left_eq : splitChild? row12446Orientation.signs box12446_14_gram17_run0 0 0 3 4 (38286769757462) false = box12446_14_gram17_left := by decide +kernel

private def box12446_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram17_run0 0 0 3 4 (38286769757462) true).map Grid.toRows)
private def box12446_14_gram17_right : Option (Grid 12) := box12446_14_gram17_rightRows.map Grid.ofRows
private theorem box12446_14_gram17_right_eq : splitChild? row12446Orientation.signs box12446_14_gram17_run0 0 0 3 4 (38286769757462) true = box12446_14_gram17_right := by decide +kernel

private def box12446_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram17_left.bind (run row12446Orientation.signs 32 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143b043b1a2b062b3403240214021304210b39853a732b563b44263ba43b943a543b243b043b062b340324021304210b39853a74253b943a543b243b143b043b062b340324021304210b39853a763b4b943a543b243b0436043b062b340324021304210b39853a763b44253b943a543b243b062b340b240324021304210b39853a7b943a543b043b062b24032402130421053a7a194b384b0848493a54391436043b062b2a132402130421053a793a463a4ba43a543b143b043a043604340313240))).map Grid.toRows)
private def box12446_14_gram18_run0 : Option (Grid 12) := box12446_14_gram18_run0Rows.map Grid.ofRows
private theorem box12446_14_gram18_run0_eq : (box12446_14_gram17_left.bind (run row12446Orientation.signs 32 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143b043b1a2b062b3403240214021304210b39853a732b563b44263ba43b943a543b243b043b062b340324021304210b39853a74253b943a543b243b143b043b062b340324021304210b39853a763b4b943a543b243b0436043b062b340324021304210b39853a763b44253b943a543b243b062b340b240324021304210b39853a7b943a543b043b062b24032402130421053a7a194b384b0848493a54391436043b062b2a132402130421053a793a463a4ba43a543b143b043a043604340313240)) = box12446_14_gram18_run0 := by decide +kernel

private def box12446_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram18_run0.bind (run row12446Orientation.signs 32 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143b043b1a2b062b3403240214021304210b39853a732b563b44263ba43b943a543b243b043b062b340324021304210b39853a74253b943a543b243b143b043b062b340324021304210b39853a763b4b943a543b243b0436043b062b340324021304210b39853a763b44253b943a543b243b062b340b240324021304210b39853a7))).map Grid.toRows)
private def box12446_14_gram18_run32 : Option (Grid 12) := box12446_14_gram18_run32Rows.map Grid.ofRows
private theorem box12446_14_gram18_run32_eq : (box12446_14_gram18_run0.bind (run row12446Orientation.signs 32 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143b043b1a2b062b3403240214021304210b39853a732b563b44263ba43b943a543b243b043b062b340324021304210b39853a74253b943a543b243b143b043b062b340324021304210b39853a763b4b943a543b243b0436043b062b340324021304210b39853a763b44253b943a543b243b062b340b240324021304210b39853a7)) = box12446_14_gram18_run32 := by decide +kernel

private def box12446_14_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram18_run32.bind (run row12446Orientation.signs 32 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143b043b1a2b062b3403240214021304210b39853a732b563b44263ba43b943a543b243b043b062b340324021304210b39853a74253b943a543b243b143b043b062))).map Grid.toRows)
private def box12446_14_gram18_run64 : Option (Grid 12) := box12446_14_gram18_run64Rows.map Grid.ofRows
private theorem box12446_14_gram18_run64_eq : (box12446_14_gram18_run32.bind (run row12446Orientation.signs 32 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143b043b1a2b062b3403240214021304210b39853a732b563b44263ba43b943a543b243b043b062b340324021304210b39853a74253b943a543b243b143b043b062)) = box12446_14_gram18_run64 := by decide +kernel

private def box12446_14_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram18_run64.bind (run row12446Orientation.signs 16 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143))).map Grid.toRows)
private def box12446_14_gram18_run96 : Option (Grid 12) := box12446_14_gram18_run96Rows.map Grid.ofRows
private theorem box12446_14_gram18_run96_eq : (box12446_14_gram18_run64.bind (run row12446Orientation.signs 16 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143)) = box12446_14_gram18_run96 := by decide +kernel

private theorem box12446_14_gram18_run : box12446_14_gram17_left.bind (run row12446Orientation.signs 112 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143b043b1a2b062b3403240214021304210b39853a732b563b44263ba43b943a543b243b043b062b340324021304210b39853a74253b943a543b243b143b043b062b340324021304210b39853a763b4b943a543b243b0436043b062b340324021304210b39853a763b44253b943a543b243b062b340b240324021304210b39853a7b943a543b043b062b24032402130421053a7a194b384b0848493a54391436043b062b2a132402130421053a793a463a4ba43a543b143b043a043604340313240) = box12446_14_gram18_run96 :=
  run_from_eq row12446Orientation.signs 32 80 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143b043b1a2b062b3403240214021304210b39853a732b563b44263ba43b943a543b243b043b062b340324021304210b39853a74253b943a543b243b143b043b062b340324021304210b39853a763b4b943a543b243b0436043b062b340324021304210b39853a763b44253b943a543b243b062b340b240324021304210b39853a7b943a543b043b062b24032402130421053a7a194b384b0848493a54391436043b062b2a132402130421053a793a463a4ba43a543b143b043a043604340313240 box12446_14_gram18_run0_eq (run_from_eq row12446Orientation.signs 32 48 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143b043b1a2b062b3403240214021304210b39853a732b563b44263ba43b943a543b243b043b062b340324021304210b39853a74253b943a543b243b143b043b062b340324021304210b39853a763b4b943a543b243b0436043b062b340324021304210b39853a763b44253b943a543b243b062b340b240324021304210b39853a7 box12446_14_gram18_run32_eq (run_from_eq row12446Orientation.signs 32 16 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143b043b1a2b062b3403240214021304210b39853a732b563b44263ba43b943a543b243b043b062b340324021304210b39853a74253b943a543b243b143b043b062 box12446_14_gram18_run64_eq (box12446_14_gram18_run96_eq)))

def box12446_14_gram18 : Tree 12 := .close 112 0xa432a2b1b2a142a1a2413241ba2142b02140a230213032b542b3b183a2638143b043b1a2b062b3403240214021304210b39853a732b563b44263ba43b943a543b243b043b062b340324021304210b39853a74253b943a543b243b143b043b062b340324021304210b39853a763b4b943a543b243b0436043b062b340324021304210b39853a763b44253b943a543b243b062b340b240324021304210b39853a7b943a543b043b062b24032402130421053a7a194b384b0848493a54391436043b062b2a132402130421053a793a463a4ba43a543b143b043a043604340313240
private theorem box12446_14_gram18_checked : box12446_14_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box12446_14_gram18_run (by decide +kernel)

private def box12446_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram17_right.bind (run row12446Orientation.signs 8 0x312032a663402140a230a04360434031))).map Grid.toRows)
private def box12446_14_gram19_run0 : Option (Grid 12) := box12446_14_gram19_run0Rows.map Grid.ofRows
private theorem box12446_14_gram19_run0_eq : (box12446_14_gram17_right.bind (run row12446Orientation.signs 8 0x312032a663402140a230a04360434031)) = box12446_14_gram19_run0 := by decide +kernel

private theorem box12446_14_gram19_run : box12446_14_gram17_right.bind (run row12446Orientation.signs 8 0x312032a663402140a230a04360434031) = box12446_14_gram19_run0 :=
  box12446_14_gram19_run0_eq

def box12446_14_gram19 : Tree 12 := .close 8 0x312032a663402140a230a04360434031
private theorem box12446_14_gram19_checked : box12446_14_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_14_gram19_run (by decide +kernel)

def box12446_14_gram17 : Tree 12 := .split 8 0x4210a276b06476a36043b3a463a4a031 3 4 (38286769757462) box12446_14_gram18 box12446_14_gram19
private theorem box12446_14_gram17_checked : box12446_14_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_14_gram17_run box12446_14_gram17_left_eq box12446_14_gram17_right_eq box12446_14_gram18_checked box12446_14_gram19_checked

private def box12446_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram16_right.bind (run row12446Orientation.signs 4 0xa273213032a7a031))).map Grid.toRows)
private def box12446_14_gram20_run0 : Option (Grid 12) := box12446_14_gram20_run0Rows.map Grid.ofRows
private theorem box12446_14_gram20_run0_eq : (box12446_14_gram16_right.bind (run row12446Orientation.signs 4 0xa273213032a7a031)) = box12446_14_gram20_run0 := by decide +kernel

private theorem box12446_14_gram20_run : box12446_14_gram16_right.bind (run row12446Orientation.signs 4 0xa273213032a7a031) = box12446_14_gram20_run0 :=
  box12446_14_gram20_run0_eq

private def box12446_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram20_run0 0 0 3 4 (38286769757462) false).map Grid.toRows)
private def box12446_14_gram20_left : Option (Grid 12) := box12446_14_gram20_leftRows.map Grid.ofRows
private theorem box12446_14_gram20_left_eq : splitChild? row12446Orientation.signs box12446_14_gram20_run0 0 0 3 4 (38286769757462) false = box12446_14_gram20_left := by decide +kernel

private def box12446_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_14_gram20_run0 0 0 3 4 (38286769757462) true).map Grid.toRows)
private def box12446_14_gram20_right : Option (Grid 12) := box12446_14_gram20_rightRows.map Grid.ofRows
private theorem box12446_14_gram20_right_eq : splitChild? row12446Orientation.signs box12446_14_gram20_run0 0 0 3 4 (38286769757462) true = box12446_14_gram20_right := by decide +kernel

private def box12446_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram20_left.bind (run row12446Orientation.signs 32 0xb483b432b3403240421040b8b39842b3b943b062b3402130b3984253b943b243b04380436043b062b2a163a032a0a230213053a763b4b384a574b06474a38493a2736043a03163a032a07430421093a463a470a3ba43b143a143a0434031))).map Grid.toRows)
private def box12446_14_gram21_run0 : Option (Grid 12) := box12446_14_gram21_run0Rows.map Grid.ofRows
private theorem box12446_14_gram21_run0_eq : (box12446_14_gram20_left.bind (run row12446Orientation.signs 32 0xb483b432b3403240421040b8b39842b3b943b062b3402130b3984253b943b243b04380436043b062b2a163a032a0a230213053a763b4b384a574b06474a38493a2736043a03163a032a07430421093a463a470a3ba43b143a143a0434031)) = box12446_14_gram21_run0 := by decide +kernel

private def box12446_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram21_run0.bind (run row12446Orientation.signs 15 0xb483b432b3403240421040b8b39842b3b943b062b3402130b3984253b943))).map Grid.toRows)
private def box12446_14_gram21_run32 : Option (Grid 12) := box12446_14_gram21_run32Rows.map Grid.ofRows
private theorem box12446_14_gram21_run32_eq : (box12446_14_gram21_run0.bind (run row12446Orientation.signs 15 0xb483b432b3403240421040b8b39842b3b943b062b3402130b3984253b943)) = box12446_14_gram21_run32 := by decide +kernel

private theorem box12446_14_gram21_run : box12446_14_gram20_left.bind (run row12446Orientation.signs 47 0xb483b432b3403240421040b8b39842b3b943b062b3402130b3984253b943b243b04380436043b062b2a163a032a0a230213053a763b4b384a574b06474a38493a2736043a03163a032a07430421093a463a470a3ba43b143a143a0434031) = box12446_14_gram21_run32 :=
  run_from_eq row12446Orientation.signs 32 15 0xb483b432b3403240421040b8b39842b3b943b062b3402130b3984253b943b243b04380436043b062b2a163a032a0a230213053a763b4b384a574b06474a38493a2736043a03163a032a07430421093a463a470a3ba43b143a143a0434031 box12446_14_gram21_run0_eq (box12446_14_gram21_run32_eq)

def box12446_14_gram21 : Tree 12 := .close 47 0xb483b432b3403240421040b8b39842b3b943b062b3402130b3984253b943b243b04380436043b062b2a163a032a0a230213053a763b4b384a574b06474a38493a2736043a03163a032a07430421093a463a470a3ba43b143a143a0434031
private theorem box12446_14_gram21_checked : box12446_14_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box12446_14_gram21_run (by decide +kernel)

private def box12446_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram20_right.bind (run row12446Orientation.signs 15 0xa3626342423132402140a23021304210321063a421a34253a143a0434031))).map Grid.toRows)
private def box12446_14_gram22_run0 : Option (Grid 12) := box12446_14_gram22_run0Rows.map Grid.ofRows
private theorem box12446_14_gram22_run0_eq : (box12446_14_gram20_right.bind (run row12446Orientation.signs 15 0xa3626342423132402140a23021304210321063a421a34253a143a0434031)) = box12446_14_gram22_run0 := by decide +kernel

private theorem box12446_14_gram22_run : box12446_14_gram20_right.bind (run row12446Orientation.signs 15 0xa3626342423132402140a23021304210321063a421a34253a143a0434031) = box12446_14_gram22_run0 :=
  box12446_14_gram22_run0_eq

def box12446_14_gram22 : Tree 12 := .close 15 0xa3626342423132402140a23021304210321063a421a34253a143a0434031
private theorem box12446_14_gram22_checked : box12446_14_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box12446_14_gram22_run (by decide +kernel)

def box12446_14_gram20 : Tree 12 := .split 4 0xa273213032a7a031 3 4 (38286769757462) box12446_14_gram21 box12446_14_gram22
private theorem box12446_14_gram20_checked : box12446_14_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box12446_14_gram20_run box12446_14_gram20_left_eq box12446_14_gram20_right_eq box12446_14_gram21_checked box12446_14_gram22_checked

def box12446_14_gram16 : Tree 12 := .split 1 0x4031 3 10 (-90805956483077) box12446_14_gram17 box12446_14_gram20
private theorem box12446_14_gram16_checked : box12446_14_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_14_gram16_run box12446_14_gram16_left_eq box12446_14_gram16_right_eq box12446_14_gram17_checked box12446_14_gram20_checked

private def box12446_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram15_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_14_gram23_run0 : Option (Grid 12) := box12446_14_gram23_run0Rows.map Grid.ofRows
private theorem box12446_14_gram23_run0_eq : (box12446_14_gram15_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_14_gram23_run0 := by decide +kernel

private theorem box12446_14_gram23_run : box12446_14_gram15_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_14_gram23_run0 :=
  box12446_14_gram23_run0_eq

def box12446_14_gram23 : Tree 12 := .close 2 0x43204031
private theorem box12446_14_gram23_checked : box12446_14_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_14_gram23_run (by decide +kernel)

def box12446_14_gram15 : Tree 12 := .split 1 0xa083 3 4 (47795177256214) box12446_14_gram16 box12446_14_gram23
private theorem box12446_14_gram15_checked : box12446_14_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box12446_14_gram15_run box12446_14_gram15_left_eq box12446_14_gram15_right_eq box12446_14_gram16_checked box12446_14_gram23_checked

private def box12446_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram14_right.bind (run row12446Orientation.signs 19 0xa362a231632121306120321063a421a3a273a3726072a23172302130321021a370a3a273a031))).map Grid.toRows)
private def box12446_14_gram24_run0 : Option (Grid 12) := box12446_14_gram24_run0Rows.map Grid.ofRows
private theorem box12446_14_gram24_run0_eq : (box12446_14_gram14_right.bind (run row12446Orientation.signs 19 0xa362a231632121306120321063a421a3a273a3726072a23172302130321021a370a3a273a031)) = box12446_14_gram24_run0 := by decide +kernel

private theorem box12446_14_gram24_run : box12446_14_gram14_right.bind (run row12446Orientation.signs 19 0xa362a231632121306120321063a421a3a273a3726072a23172302130321021a370a3a273a031) = box12446_14_gram24_run0 :=
  box12446_14_gram24_run0_eq

def box12446_14_gram24 : Tree 12 := .close 19 0xa362a231632121306120321063a421a3a273a3726072a23172302130321021a370a3a273a031
private theorem box12446_14_gram24_checked : box12446_14_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box12446_14_gram24_run (by decide +kernel)

def box12446_14_gram14 : Tree 12 := .split 0 0x0 3 10 (-76148034573043) box12446_14_gram15 box12446_14_gram24
private theorem box12446_14_gram14_checked : box12446_14_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box12446_14_gram14_run box12446_14_gram14_left_eq box12446_14_gram14_right_eq box12446_14_gram15_checked box12446_14_gram24_checked

private def box12446_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram13_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_14_gram25_run0 : Option (Grid 12) := box12446_14_gram25_run0Rows.map Grid.ofRows
private theorem box12446_14_gram25_run0_eq : (box12446_14_gram13_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_14_gram25_run0 := by decide +kernel

private theorem box12446_14_gram25_run : box12446_14_gram13_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_14_gram25_run0 :=
  box12446_14_gram25_run0_eq

def box12446_14_gram25 : Tree 12 := .close 2 0x43204031
private theorem box12446_14_gram25_checked : box12446_14_gram25.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box12446_14_gram25_run (by decide +kernel)

def box12446_14_gram13 : Tree 12 := .split 2 0x213032a7 3 4 (66811992253718) box12446_14_gram14 box12446_14_gram25
private theorem box12446_14_gram13_checked : box12446_14_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_14_gram13_run box12446_14_gram13_left_eq box12446_14_gram13_right_eq box12446_14_gram14_checked box12446_14_gram25_checked

def box12446_14_gram1 : Tree 12 := .split 0 0x0 3 10 (-105463878393110) box12446_14_gram2 box12446_14_gram13
private theorem box12446_14_gram1_checked : box12446_14_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_14_gram1_run box12446_14_gram1_left_eq box12446_14_gram1_right_eq box12446_14_gram2_checked box12446_14_gram13_checked

private def box12446_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_14_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_14_gram26_run0 : Option (Grid 12) := box12446_14_gram26_run0Rows.map Grid.ofRows
private theorem box12446_14_gram26_run0_eq : (box12446_14_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_14_gram26_run0 := by decide +kernel

private theorem box12446_14_gram26_run : box12446_14_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_14_gram26_run0 :=
  box12446_14_gram26_run0_eq

def box12446_14_gram26 : Tree 12 := .close 1 0x3041
private theorem box12446_14_gram26_checked : box12446_14_gram26.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_14_gram26_run (by decide +kernel)

def box12446_14_gram0 : Tree 12 := .split 7 0xa3b463b4b1a461a44253a372a072 3 4 (104845622248726) box12446_14_gram1 box12446_14_gram26
private theorem box12446_14_gram0_checked : box12446_14_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_14_start = true :=
  Tree.checkToFrom_split_eq box12446_14_gram0_run box12446_14_gram0_left_eq box12446_14_gram0_right_eq box12446_14_gram1_checked box12446_14_gram26_checked

def box12446_14 : CoherenceTree 12 := .box box12446_14_gram0

theorem box12446_14_checked : box12446_14.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12446_14_gram0)
    box12446_14_start_eq box12446_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
