module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box9517_6_start : Option (Grid 12) := box9517_6_startRows.map Grid.ofRows
private theorem box9517_6_start_eq : (some (angleStart row9517Pattern row9517Cuts (206004498580110, 206373934487043))) = box9517_6_start := by decide +kernel

private def box9517_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_start.bind (run row9517Orientation.signs 30 0x403143804310403143804310403143804310403143804310403143804310321092ba97a5ba7540314380431075ba40314380ba754021214075ba85b7))).map Grid.toRows)
private def box9517_6_gram0_run0 : Option (Grid 12) := box9517_6_gram0_run0Rows.map Grid.ofRows
private theorem box9517_6_gram0_run0_eq : (box9517_6_start.bind (run row9517Orientation.signs 30 0x403143804310403143804310403143804310403143804310403143804310321092ba97a5ba7540314380431075ba40314380ba754021214075ba85b7)) = box9517_6_gram0_run0 := by decide +kernel

private theorem box9517_6_gram0_run : box9517_6_start.bind (run row9517Orientation.signs 30 0x403143804310403143804310403143804310403143804310403143804310321092ba97a5ba7540314380431075ba40314380ba754021214075ba85b7) = box9517_6_gram0_run0 :=
  box9517_6_gram0_run0_eq

private def box9517_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram0_run0 0 0 5 6 (113219021286510) false).map Grid.toRows)
private def box9517_6_gram0_left : Option (Grid 12) := box9517_6_gram0_leftRows.map Grid.ofRows
private theorem box9517_6_gram0_left_eq : splitChild? row9517Orientation.signs box9517_6_gram0_run0 0 0 5 6 (113219021286510) false = box9517_6_gram0_left := by decide +kernel

private def box9517_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram0_run0 0 0 5 6 (113219021286510) true).map Grid.toRows)
private def box9517_6_gram0_right : Option (Grid 12) := box9517_6_gram0_rightRows.map Grid.ofRows
private theorem box9517_6_gram0_right_eq : splitChild? row9517Orientation.signs box9517_6_gram0_run0 0 0 5 6 (113219021286510) true = box9517_6_gram0_right := by decide +kernel

private def box9517_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram0_left.bind (run row9517Orientation.signs 26 0x8143324043104031438043104031438043104031438043104031438040314310403143804310403143804310b265403143804310))).map Grid.toRows)
private def box9517_6_gram1_run0 : Option (Grid 12) := box9517_6_gram1_run0Rows.map Grid.ofRows
private theorem box9517_6_gram1_run0_eq : (box9517_6_gram0_left.bind (run row9517Orientation.signs 26 0x8143324043104031438043104031438043104031438043104031438040314310403143804310403143804310b265403143804310)) = box9517_6_gram1_run0 := by decide +kernel

private theorem box9517_6_gram1_run : box9517_6_gram0_left.bind (run row9517Orientation.signs 26 0x8143324043104031438043104031438043104031438043104031438040314310403143804310403143804310b265403143804310) = box9517_6_gram1_run0 :=
  box9517_6_gram1_run0_eq

private def box9517_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram1_run0 0 0 6 9 (-115447380884958) false).map Grid.toRows)
private def box9517_6_gram1_left : Option (Grid 12) := box9517_6_gram1_leftRows.map Grid.ofRows
private theorem box9517_6_gram1_left_eq : splitChild? row9517Orientation.signs box9517_6_gram1_run0 0 0 6 9 (-115447380884958) false = box9517_6_gram1_left := by decide +kernel

private def box9517_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram1_run0 0 0 6 9 (-115447380884958) true).map Grid.toRows)
private def box9517_6_gram1_right : Option (Grid 12) := box9517_6_gram1_rightRows.map Grid.ofRows
private theorem box9517_6_gram1_right_eq : splitChild? row9517Orientation.signs box9517_6_gram1_run0 0 0 6 9 (-115447380884958) true = box9517_6_gram1_right := by decide +kernel

private def box9517_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram1_left.bind (run row9517Orientation.signs 15 0x824121848241218482412184824121848241218482b6608486b982412130))).map Grid.toRows)
private def box9517_6_gram2_run0 : Option (Grid 12) := box9517_6_gram2_run0Rows.map Grid.ofRows
private theorem box9517_6_gram2_run0_eq : (box9517_6_gram1_left.bind (run row9517Orientation.signs 15 0x824121848241218482412184824121848241218482b6608486b982412130)) = box9517_6_gram2_run0 := by decide +kernel

private theorem box9517_6_gram2_run : box9517_6_gram1_left.bind (run row9517Orientation.signs 15 0x824121848241218482412184824121848241218482b6608486b982412130) = box9517_6_gram2_run0 :=
  box9517_6_gram2_run0_eq

private def box9517_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram2_run0 0 0 5 6 (66641564686244) false).map Grid.toRows)
private def box9517_6_gram2_left : Option (Grid 12) := box9517_6_gram2_leftRows.map Grid.ofRows
private theorem box9517_6_gram2_left_eq : splitChild? row9517Orientation.signs box9517_6_gram2_run0 0 0 5 6 (66641564686244) false = box9517_6_gram2_left := by decide +kernel

private def box9517_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram2_run0 0 0 5 6 (66641564686244) true).map Grid.toRows)
private def box9517_6_gram2_right : Option (Grid 12) := box9517_6_gram2_rightRows.map Grid.ofRows
private theorem box9517_6_gram2_right_eq : splitChild? row9517Orientation.signs box9517_6_gram2_run0 0 0 5 6 (66641564686244) true = box9517_6_gram2_right := by decide +kernel

private def box9517_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram2_left.bind (run row9517Orientation.signs 32 0x84208210421082b980b990b8b09890b7b9a597a5ba75b265926521847083814365b2ba9243824082b062904282412130321092ba82b975a99765b2659265218487b365b2ba92b36282b9b2659265))).map Grid.toRows)
private def box9517_6_gram3_run0 : Option (Grid 12) := box9517_6_gram3_run0Rows.map Grid.ofRows
private theorem box9517_6_gram3_run0_eq : (box9517_6_gram2_left.bind (run row9517Orientation.signs 32 0x84208210421082b980b990b8b09890b7b9a597a5ba75b265926521847083814365b2ba9243824082b062904282412130321092ba82b975a99765b2659265218487b365b2ba92b36282b9b2659265)) = box9517_6_gram3_run0 := by decide +kernel

private def box9517_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram3_run0.bind (run row9517Orientation.signs 7 0x84208210421082b980b990b8b098))).map Grid.toRows)
private def box9517_6_gram3_run32 : Option (Grid 12) := box9517_6_gram3_run32Rows.map Grid.ofRows
private theorem box9517_6_gram3_run32_eq : (box9517_6_gram3_run0.bind (run row9517Orientation.signs 7 0x84208210421082b980b990b8b098)) = box9517_6_gram3_run32 := by decide +kernel

private theorem box9517_6_gram3_run : box9517_6_gram2_left.bind (run row9517Orientation.signs 39 0x84208210421082b980b990b8b09890b7b9a597a5ba75b265926521847083814365b2ba9243824082b062904282412130321092ba82b975a99765b2659265218487b365b2ba92b36282b9b2659265) = box9517_6_gram3_run32 :=
  run_from_eq row9517Orientation.signs 32 7 0x84208210421082b980b990b8b09890b7b9a597a5ba75b265926521847083814365b2ba9243824082b062904282412130321092ba82b975a99765b2659265218487b365b2ba92b36282b9b2659265 box9517_6_gram3_run0_eq (box9517_6_gram3_run32_eq)

def box9517_6_gram3 : Tree 12 := .close 39 0x84208210421082b980b990b8b09890b7b9a597a5ba75b265926521847083814365b2ba9243824082b062904282412130321092ba82b975a99765b2659265218487b365b2ba92b36282b9b2659265
private theorem box9517_6_gram3_checked : box9517_6_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box9517_6_gram3_run (by decide +kernel)

private def box9517_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram2_right.bind (run row9517Orientation.signs 27 0x90b8b09890b7b084b092b0629042904192bab2a9b49774969276917672b597a5ba75b975967575a997a575a997a575a997657465b265))).map Grid.toRows)
private def box9517_6_gram4_run0 : Option (Grid 12) := box9517_6_gram4_run0Rows.map Grid.ofRows
private theorem box9517_6_gram4_run0_eq : (box9517_6_gram2_right.bind (run row9517Orientation.signs 27 0x90b8b09890b7b084b092b0629042904192bab2a9b49774969276917672b597a5ba75b975967575a997a575a997a575a997657465b265)) = box9517_6_gram4_run0 := by decide +kernel

private theorem box9517_6_gram4_run : box9517_6_gram2_right.bind (run row9517Orientation.signs 27 0x90b8b09890b7b084b092b0629042904192bab2a9b49774969276917672b597a5ba75b975967575a997a575a997a575a997657465b265) = box9517_6_gram4_run0 :=
  box9517_6_gram4_run0_eq

def box9517_6_gram4 : Tree 12 := .close 27 0x90b8b09890b7b084b092b0629042904192bab2a9b49774969276917672b597a5ba75b975967575a997a575a997a575a997657465b265
private theorem box9517_6_gram4_checked : box9517_6_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box9517_6_gram4_run (by decide +kernel)

def box9517_6_gram2 : Tree 12 := .split 15 0x824121848241218482412184824121848241218482b6608486b982412130 5 6 (66641564686244) box9517_6_gram3 box9517_6_gram4
private theorem box9517_6_gram2_checked : box9517_6_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box9517_6_gram2_run box9517_6_gram2_left_eq box9517_6_gram2_right_eq box9517_6_gram3_checked box9517_6_gram4_checked

private def box9517_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram1_right.bind (run row9517Orientation.signs 7 0x82412184608482b6869482412130))).map Grid.toRows)
private def box9517_6_gram5_run0 : Option (Grid 12) := box9517_6_gram5_run0Rows.map Grid.ofRows
private theorem box9517_6_gram5_run0_eq : (box9517_6_gram1_right.bind (run row9517Orientation.signs 7 0x82412184608482b6869482412130)) = box9517_6_gram5_run0 := by decide +kernel

private theorem box9517_6_gram5_run : box9517_6_gram1_right.bind (run row9517Orientation.signs 7 0x82412184608482b6869482412130) = box9517_6_gram5_run0 :=
  box9517_6_gram5_run0_eq

private def box9517_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram5_run0 0 0 5 6 (66641564686244) false).map Grid.toRows)
private def box9517_6_gram5_left : Option (Grid 12) := box9517_6_gram5_leftRows.map Grid.ofRows
private theorem box9517_6_gram5_left_eq : splitChild? row9517Orientation.signs box9517_6_gram5_run0 0 0 5 6 (66641564686244) false = box9517_6_gram5_left := by decide +kernel

private def box9517_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram5_run0 0 0 5 6 (66641564686244) true).map Grid.toRows)
private def box9517_6_gram5_right : Option (Grid 12) := box9517_6_gram5_rightRows.map Grid.ofRows
private theorem box9517_6_gram5_right_eq : splitChild? row9517Orientation.signs box9517_6_gram5_run0 0 0 5 6 (66641564686244) true = box9517_6_gram5_right := by decide +kernel

private def box9517_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram5_left.bind (run row9517Orientation.signs 7 0xb26565b2b26565b2b26565b2b265))).map Grid.toRows)
private def box9517_6_gram6_run0 : Option (Grid 12) := box9517_6_gram6_run0Rows.map Grid.ofRows
private theorem box9517_6_gram6_run0_eq : (box9517_6_gram5_left.bind (run row9517Orientation.signs 7 0xb26565b2b26565b2b26565b2b265)) = box9517_6_gram6_run0 := by decide +kernel

private theorem box9517_6_gram6_run : box9517_6_gram5_left.bind (run row9517Orientation.signs 7 0xb26565b2b26565b2b26565b2b265) = box9517_6_gram6_run0 :=
  box9517_6_gram6_run0_eq

private def box9517_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram6_run0 0 0 6 9 (-69984104083916) false).map Grid.toRows)
private def box9517_6_gram6_left : Option (Grid 12) := box9517_6_gram6_leftRows.map Grid.ofRows
private theorem box9517_6_gram6_left_eq : splitChild? row9517Orientation.signs box9517_6_gram6_run0 0 0 6 9 (-69984104083916) false = box9517_6_gram6_left := by decide +kernel

private def box9517_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram6_run0 0 0 6 9 (-69984104083916) true).map Grid.toRows)
private def box9517_6_gram6_right : Option (Grid 12) := box9517_6_gram6_rightRows.map Grid.ofRows
private theorem box9517_6_gram6_right_eq : splitChild? row9517Orientation.signs box9517_6_gram6_run0 0 0 6 9 (-69984104083916) true = box9517_6_gram6_right := by decide +kernel

private def box9517_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram6_left.bind (run row9517Orientation.signs 12 0x428082408230321021848143438282b992b6b965926565b2))).map Grid.toRows)
private def box9517_6_gram7_run0 : Option (Grid 12) := box9517_6_gram7_run0Rows.map Grid.ofRows
private theorem box9517_6_gram7_run0_eq : (box9517_6_gram6_left.bind (run row9517Orientation.signs 12 0x428082408230321021848143438282b992b6b965926565b2)) = box9517_6_gram7_run0 := by decide +kernel

private theorem box9517_6_gram7_run : box9517_6_gram6_left.bind (run row9517Orientation.signs 12 0x428082408230321021848143438282b992b6b965926565b2) = box9517_6_gram7_run0 :=
  box9517_6_gram7_run0_eq

def box9517_6_gram7 : Tree 12 := .close 12 0x428082408230321021848143438282b992b6b965926565b2
private theorem box9517_6_gram7_checked : box9517_6_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box9517_6_gram7_run (by decide +kernel)

private def box9517_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram6_right.bind (run row9517Orientation.signs 3 0x86b9b9658694))).map Grid.toRows)
private def box9517_6_gram8_run0 : Option (Grid 12) := box9517_6_gram8_run0Rows.map Grid.ofRows
private theorem box9517_6_gram8_run0_eq : (box9517_6_gram6_right.bind (run row9517Orientation.signs 3 0x86b9b9658694)) = box9517_6_gram8_run0 := by decide +kernel

private theorem box9517_6_gram8_run : box9517_6_gram6_right.bind (run row9517Orientation.signs 3 0x86b9b9658694) = box9517_6_gram8_run0 :=
  box9517_6_gram8_run0_eq

def box9517_6_gram8 : Tree 12 := .close 3 0x86b9b9658694
private theorem box9517_6_gram8_checked : box9517_6_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box9517_6_gram8_run (by decide +kernel)

def box9517_6_gram6 : Tree 12 := .split 7 0xb26565b2b26565b2b26565b2b265 6 9 (-69984104083916) box9517_6_gram7 box9517_6_gram8
private theorem box9517_6_gram6_checked : box9517_6_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box9517_6_gram6_run box9517_6_gram6_left_eq box9517_6_gram6_right_eq box9517_6_gram7_checked box9517_6_gram8_checked

private def box9517_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram5_right.bind (run row9517Orientation.signs 1 0xb487))).map Grid.toRows)
private def box9517_6_gram9_run0 : Option (Grid 12) := box9517_6_gram9_run0Rows.map Grid.ofRows
private theorem box9517_6_gram9_run0_eq : (box9517_6_gram5_right.bind (run row9517Orientation.signs 1 0xb487)) = box9517_6_gram9_run0 := by decide +kernel

private theorem box9517_6_gram9_run : box9517_6_gram5_right.bind (run row9517Orientation.signs 1 0xb487) = box9517_6_gram9_run0 :=
  box9517_6_gram9_run0_eq

private def box9517_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram9_run0 0 0 6 9 (-69984104083916) false).map Grid.toRows)
private def box9517_6_gram9_left : Option (Grid 12) := box9517_6_gram9_leftRows.map Grid.ofRows
private theorem box9517_6_gram9_left_eq : splitChild? row9517Orientation.signs box9517_6_gram9_run0 0 0 6 9 (-69984104083916) false = box9517_6_gram9_left := by decide +kernel

private def box9517_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram9_run0 0 0 6 9 (-69984104083916) true).map Grid.toRows)
private def box9517_6_gram9_right : Option (Grid 12) := box9517_6_gram9_rightRows.map Grid.ofRows
private theorem box9517_6_gram9_right_eq : splitChild? row9517Orientation.signs box9517_6_gram9_run0 0 0 6 9 (-69984104083916) true = box9517_6_gram9_right := by decide +kernel

private theorem box9517_6_gram10_run : box9517_6_gram9_left.bind (run row9517Orientation.signs 0 0x0) = box9517_6_gram9_left :=
  run_from_zero row9517Orientation.signs 0 box9517_6_gram9_left

private def box9517_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram9_left 0 0 5 6 (89930292986377) false).map Grid.toRows)
private def box9517_6_gram10_left : Option (Grid 12) := box9517_6_gram10_leftRows.map Grid.ofRows
private theorem box9517_6_gram10_left_eq : splitChild? row9517Orientation.signs box9517_6_gram9_left 0 0 5 6 (89930292986377) false = box9517_6_gram10_left := by decide +kernel

private def box9517_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram9_left 0 0 5 6 (89930292986377) true).map Grid.toRows)
private def box9517_6_gram10_right : Option (Grid 12) := box9517_6_gram10_rightRows.map Grid.ofRows
private theorem box9517_6_gram10_right_eq : splitChild? row9517Orientation.signs box9517_6_gram9_left 0 0 5 6 (89930292986377) true = box9517_6_gram10_right := by decide +kernel

private def box9517_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram10_left.bind (run row9517Orientation.signs 2 0xb062b265))).map Grid.toRows)
private def box9517_6_gram11_run0 : Option (Grid 12) := box9517_6_gram11_run0Rows.map Grid.ofRows
private theorem box9517_6_gram11_run0_eq : (box9517_6_gram10_left.bind (run row9517Orientation.signs 2 0xb062b265)) = box9517_6_gram11_run0 := by decide +kernel

private theorem box9517_6_gram11_run : box9517_6_gram10_left.bind (run row9517Orientation.signs 2 0xb062b265) = box9517_6_gram11_run0 :=
  box9517_6_gram11_run0_eq

private def box9517_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram11_run0 0 0 6 9 (-92715742484437) false).map Grid.toRows)
private def box9517_6_gram11_left : Option (Grid 12) := box9517_6_gram11_leftRows.map Grid.ofRows
private theorem box9517_6_gram11_left_eq : splitChild? row9517Orientation.signs box9517_6_gram11_run0 0 0 6 9 (-92715742484437) false = box9517_6_gram11_left := by decide +kernel

private def box9517_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_6_gram11_run0 0 0 6 9 (-92715742484437) true).map Grid.toRows)
private def box9517_6_gram11_right : Option (Grid 12) := box9517_6_gram11_rightRows.map Grid.ofRows
private theorem box9517_6_gram11_right_eq : splitChild? row9517Orientation.signs box9517_6_gram11_run0 0 0 6 9 (-92715742484437) true = box9517_6_gram11_right := by decide +kernel

private def box9517_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram11_left.bind (run row9517Orientation.signs 16 0x8042402142808240823021303210218481434382824121303210218482b99265))).map Grid.toRows)
private def box9517_6_gram12_run0 : Option (Grid 12) := box9517_6_gram12_run0Rows.map Grid.ofRows
private theorem box9517_6_gram12_run0_eq : (box9517_6_gram11_left.bind (run row9517Orientation.signs 16 0x8042402142808240823021303210218481434382824121303210218482b99265)) = box9517_6_gram12_run0 := by decide +kernel

private theorem box9517_6_gram12_run : box9517_6_gram11_left.bind (run row9517Orientation.signs 16 0x8042402142808240823021303210218481434382824121303210218482b99265) = box9517_6_gram12_run0 :=
  box9517_6_gram12_run0_eq

def box9517_6_gram12 : Tree 12 := .close 16 0x8042402142808240823021303210218481434382824121303210218482b99265
private theorem box9517_6_gram12_checked : box9517_6_gram12.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box9517_6_gram12_run (by decide +kernel)

private def box9517_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram11_right.bind (run row9517Orientation.signs 12 0x421040b8b496b4862184824186b982b68196b96586949164))).map Grid.toRows)
private def box9517_6_gram13_run0 : Option (Grid 12) := box9517_6_gram13_run0Rows.map Grid.ofRows
private theorem box9517_6_gram13_run0_eq : (box9517_6_gram11_right.bind (run row9517Orientation.signs 12 0x421040b8b496b4862184824186b982b68196b96586949164)) = box9517_6_gram13_run0 := by decide +kernel

private theorem box9517_6_gram13_run : box9517_6_gram11_right.bind (run row9517Orientation.signs 12 0x421040b8b496b4862184824186b982b68196b96586949164) = box9517_6_gram13_run0 :=
  box9517_6_gram13_run0_eq

def box9517_6_gram13 : Tree 12 := .close 12 0x421040b8b496b4862184824186b982b68196b96586949164
private theorem box9517_6_gram13_checked : box9517_6_gram13.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box9517_6_gram13_run (by decide +kernel)

def box9517_6_gram11 : Tree 12 := .split 2 0xb062b265 6 9 (-92715742484437) box9517_6_gram12 box9517_6_gram13
private theorem box9517_6_gram11_checked : box9517_6_gram11.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box9517_6_gram11_run box9517_6_gram11_left_eq box9517_6_gram11_right_eq box9517_6_gram12_checked box9517_6_gram13_checked

private def box9517_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram10_right.bind (run row9517Orientation.signs 11 0x428082408230321021848143438282b982b6b2659265))).map Grid.toRows)
private def box9517_6_gram14_run0 : Option (Grid 12) := box9517_6_gram14_run0Rows.map Grid.ofRows
private theorem box9517_6_gram14_run0_eq : (box9517_6_gram10_right.bind (run row9517Orientation.signs 11 0x428082408230321021848143438282b982b6b2659265)) = box9517_6_gram14_run0 := by decide +kernel

private theorem box9517_6_gram14_run : box9517_6_gram10_right.bind (run row9517Orientation.signs 11 0x428082408230321021848143438282b982b6b2659265) = box9517_6_gram14_run0 :=
  box9517_6_gram14_run0_eq

def box9517_6_gram14 : Tree 12 := .close 11 0x428082408230321021848143438282b982b6b2659265
private theorem box9517_6_gram14_checked : box9517_6_gram14.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box9517_6_gram14_run (by decide +kernel)

def box9517_6_gram10 : Tree 12 := .split 0 0x0 5 6 (89930292986377) box9517_6_gram11 box9517_6_gram14
private theorem box9517_6_gram10_checked : box9517_6_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box9517_6_gram10_run box9517_6_gram10_left_eq box9517_6_gram10_right_eq box9517_6_gram11_checked box9517_6_gram14_checked

private def box9517_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram9_right.bind (run row9517Orientation.signs 11 0x21b6b186819461949684b1849184986486b986949164))).map Grid.toRows)
private def box9517_6_gram15_run0 : Option (Grid 12) := box9517_6_gram15_run0Rows.map Grid.ofRows
private theorem box9517_6_gram15_run0_eq : (box9517_6_gram9_right.bind (run row9517Orientation.signs 11 0x21b6b186819461949684b1849184986486b986949164)) = box9517_6_gram15_run0 := by decide +kernel

private theorem box9517_6_gram15_run : box9517_6_gram9_right.bind (run row9517Orientation.signs 11 0x21b6b186819461949684b1849184986486b986949164) = box9517_6_gram15_run0 :=
  box9517_6_gram15_run0_eq

def box9517_6_gram15 : Tree 12 := .close 11 0x21b6b186819461949684b1849184986486b986949164
private theorem box9517_6_gram15_checked : box9517_6_gram15.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box9517_6_gram15_run (by decide +kernel)

def box9517_6_gram9 : Tree 12 := .split 1 0xb487 6 9 (-69984104083916) box9517_6_gram10 box9517_6_gram15
private theorem box9517_6_gram9_checked : box9517_6_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box9517_6_gram9_run box9517_6_gram9_left_eq box9517_6_gram9_right_eq box9517_6_gram10_checked box9517_6_gram15_checked

def box9517_6_gram5 : Tree 12 := .split 7 0x82412184608482b6869482412130 5 6 (66641564686244) box9517_6_gram6 box9517_6_gram9
private theorem box9517_6_gram5_checked : box9517_6_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box9517_6_gram5_run box9517_6_gram5_left_eq box9517_6_gram5_right_eq box9517_6_gram6_checked box9517_6_gram9_checked

def box9517_6_gram1 : Tree 12 := .split 26 0x8143324043104031438043104031438043104031438043104031438040314310403143804310403143804310b265403143804310 6 9 (-115447380884958) box9517_6_gram2 box9517_6_gram5
private theorem box9517_6_gram1_checked : box9517_6_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_6_gram1_run box9517_6_gram1_left_eq box9517_6_gram1_right_eq box9517_6_gram2_checked box9517_6_gram5_checked

private def box9517_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram0_right.bind (run row9517Orientation.signs 32 0x43a5a495a385a3754375a4657465a8645364a65486545463a8535362a34275617580548043808540324065b85187508785b686b5a49570858764865463545463536250626031403143808540324085b686546354546353625062603140314380854032406354546381435362506240314380324060845364865463545463536263426571437175614031438032404310a46574655164403143804310))).map Grid.toRows)
private def box9517_6_gram16_run0 : Option (Grid 12) := box9517_6_gram16_run0Rows.map Grid.ofRows
private theorem box9517_6_gram16_run0_eq : (box9517_6_gram0_right.bind (run row9517Orientation.signs 32 0x43a5a495a385a3754375a4657465a8645364a65486545463a8535362a34275617580548043808540324065b85187508785b686b5a49570858764865463545463536250626031403143808540324085b686546354546353625062603140314380854032406354546381435362506240314380324060845364865463545463536263426571437175614031438032404310a46574655164403143804310)) = box9517_6_gram16_run0 := by decide +kernel

private def box9517_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram16_run0.bind (run row9517Orientation.signs 32 0x43a5a495a385a3754375a4657465a8645364a65486545463a8535362a34275617580548043808540324065b85187508785b686b5a49570858764865463545463536250626031403143808540324085b6865463545463536250626031))).map Grid.toRows)
private def box9517_6_gram16_run32 : Option (Grid 12) := box9517_6_gram16_run32Rows.map Grid.ofRows
private theorem box9517_6_gram16_run32_eq : (box9517_6_gram16_run0.bind (run row9517Orientation.signs 32 0x43a5a495a385a3754375a4657465a8645364a65486545463a8535362a34275617580548043808540324065b85187508785b686b5a49570858764865463545463536250626031403143808540324085b6865463545463536250626031)) = box9517_6_gram16_run32 := by decide +kernel

private def box9517_6_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_6_gram16_run32.bind (run row9517Orientation.signs 14 0x43a5a495a385a3754375a4657465a8645364a65486545463a8535362))).map Grid.toRows)
private def box9517_6_gram16_run64 : Option (Grid 12) := box9517_6_gram16_run64Rows.map Grid.ofRows
private theorem box9517_6_gram16_run64_eq : (box9517_6_gram16_run32.bind (run row9517Orientation.signs 14 0x43a5a495a385a3754375a4657465a8645364a65486545463a8535362)) = box9517_6_gram16_run64 := by decide +kernel

private theorem box9517_6_gram16_run : box9517_6_gram0_right.bind (run row9517Orientation.signs 78 0x43a5a495a385a3754375a4657465a8645364a65486545463a8535362a34275617580548043808540324065b85187508785b686b5a49570858764865463545463536250626031403143808540324085b686546354546353625062603140314380854032406354546381435362506240314380324060845364865463545463536263426571437175614031438032404310a46574655164403143804310) = box9517_6_gram16_run64 :=
  run_from_eq row9517Orientation.signs 32 46 0x43a5a495a385a3754375a4657465a8645364a65486545463a8535362a34275617580548043808540324065b85187508785b686b5a49570858764865463545463536250626031403143808540324085b686546354546353625062603140314380854032406354546381435362506240314380324060845364865463545463536263426571437175614031438032404310a46574655164403143804310 box9517_6_gram16_run0_eq (run_from_eq row9517Orientation.signs 32 14 0x43a5a495a385a3754375a4657465a8645364a65486545463a8535362a34275617580548043808540324065b85187508785b686b5a49570858764865463545463536250626031403143808540324085b6865463545463536250626031 box9517_6_gram16_run32_eq (box9517_6_gram16_run64_eq))

def box9517_6_gram16 : Tree 12 := .close 78 0x43a5a495a385a3754375a4657465a8645364a65486545463a8535362a34275617580548043808540324065b85187508785b686b5a49570858764865463545463536250626031403143808540324085b686546354546353625062603140314380854032406354546381435362506240314380324060845364865463545463536263426571437175614031438032404310a46574655164403143804310
private theorem box9517_6_gram16_checked : box9517_6_gram16.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box9517_6_gram16_run (by decide +kernel)

def box9517_6_gram0 : Tree 12 := .split 30 0x403143804310403143804310403143804310403143804310403143804310321092ba97a5ba7540314380431075ba40314380ba754021214075ba85b7 5 6 (113219021286510) box9517_6_gram1 box9517_6_gram16
private theorem box9517_6_gram0_checked : box9517_6_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_6_start = true :=
  Tree.checkToFrom_split_eq box9517_6_gram0_run box9517_6_gram0_left_eq box9517_6_gram0_right_eq box9517_6_gram1_checked box9517_6_gram16_checked

def box9517_6 : CoherenceTree 12 := .box box9517_6_gram0

theorem box9517_6_checked : box9517_6.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box9517_6_gram0)
    box9517_6_start_eq box9517_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
