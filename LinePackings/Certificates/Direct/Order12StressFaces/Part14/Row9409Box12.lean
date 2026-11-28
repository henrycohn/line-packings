module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box9409_12_start : Option (Grid 12) := box9409_12_startRows.map Grid.ofRows
private theorem box9409_12_start_eq : (some (angleStart row9409Pattern row9409Cuts (208221114021707, 208590549928640))) = box9409_12_start := by decide +kernel

private def box9409_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_start.bind (run row9409Orientation.signs 2 0xb0725042))).map Grid.toRows)
private def box9409_12_gram0_run0 : Option (Grid 12) := box9409_12_gram0_run0Rows.map Grid.ofRows
private theorem box9409_12_gram0_run0_eq : (box9409_12_start.bind (run row9409Orientation.signs 2 0xb0725042)) = box9409_12_gram0_run0 := by decide +kernel

private theorem box9409_12_gram0_run : box9409_12_start.bind (run row9409Orientation.signs 2 0xb0725042) = box9409_12_gram0_run0 :=
  box9409_12_gram0_run0_eq

private def box9409_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram0_run0 0 0 6 9 (-119621583717204) false).map Grid.toRows)
private def box9409_12_gram0_left : Option (Grid 12) := box9409_12_gram0_leftRows.map Grid.ofRows
private theorem box9409_12_gram0_left_eq : splitChild? row9409Orientation.signs box9409_12_gram0_run0 0 0 6 9 (-119621583717204) false = box9409_12_gram0_left := by decide +kernel

private def box9409_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram0_run0 0 0 6 9 (-119621583717204) true).map Grid.toRows)
private def box9409_12_gram0_right : Option (Grid 12) := box9409_12_gram0_rightRows.map Grid.ofRows
private theorem box9409_12_gram0_right_eq : splitChild? row9409Orientation.signs box9409_12_gram0_run0 0 0 6 9 (-119621583717204) true = box9409_12_gram0_right := by decide +kernel

private def box9409_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram0_left.bind (run row9409Orientation.signs 12 0x4031438043104031438043104031438086a9926440314380))).map Grid.toRows)
private def box9409_12_gram1_run0 : Option (Grid 12) := box9409_12_gram1_run0Rows.map Grid.ofRows
private theorem box9409_12_gram1_run0_eq : (box9409_12_gram0_left.bind (run row9409Orientation.signs 12 0x4031438043104031438043104031438086a9926440314380)) = box9409_12_gram1_run0 := by decide +kernel

private theorem box9409_12_gram1_run : box9409_12_gram0_left.bind (run row9409Orientation.signs 12 0x4031438043104031438043104031438086a9926440314380) = box9409_12_gram1_run0 :=
  box9409_12_gram1_run0_eq

private def box9409_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram1_run0 0 0 5 6 (90353871826200) false).map Grid.toRows)
private def box9409_12_gram1_left : Option (Grid 12) := box9409_12_gram1_leftRows.map Grid.ofRows
private theorem box9409_12_gram1_left_eq : splitChild? row9409Orientation.signs box9409_12_gram1_run0 0 0 5 6 (90353871826200) false = box9409_12_gram1_left := by decide +kernel

private def box9409_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram1_run0 0 0 5 6 (90353871826200) true).map Grid.toRows)
private def box9409_12_gram1_right : Option (Grid 12) := box9409_12_gram1_rightRows.map Grid.ofRows
private theorem box9409_12_gram1_right_eq : splitChild? row9409Orientation.signs box9409_12_gram1_run0 0 0 5 6 (90353871826200) true = box9409_12_gram1_right := by decide +kernel

private def box9409_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram1_left.bind (run row9409Orientation.signs 4 0x4380214040314310))).map Grid.toRows)
private def box9409_12_gram2_run0 : Option (Grid 12) := box9409_12_gram2_run0Rows.map Grid.ofRows
private theorem box9409_12_gram2_run0_eq : (box9409_12_gram1_left.bind (run row9409Orientation.signs 4 0x4380214040314310)) = box9409_12_gram2_run0 := by decide +kernel

private theorem box9409_12_gram2_run : box9409_12_gram1_left.bind (run row9409Orientation.signs 4 0x4380214040314310) = box9409_12_gram2_run0 :=
  box9409_12_gram2_run0_eq

private def box9409_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram2_run0 0 0 6 9 (-164106066822922) false).map Grid.toRows)
private def box9409_12_gram2_left : Option (Grid 12) := box9409_12_gram2_leftRows.map Grid.ofRows
private theorem box9409_12_gram2_left_eq : splitChild? row9409Orientation.signs box9409_12_gram2_run0 0 0 6 9 (-164106066822922) false = box9409_12_gram2_left := by decide +kernel

private def box9409_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram2_run0 0 0 6 9 (-164106066822922) true).map Grid.toRows)
private def box9409_12_gram2_right : Option (Grid 12) := box9409_12_gram2_rightRows.map Grid.ofRows
private theorem box9409_12_gram2_right_eq : splitChild? row9409Orientation.signs box9409_12_gram2_run0 0 0 6 9 (-164106066822922) true = box9409_12_gram2_right := by decide +kernel

private def box9409_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram2_left.bind (run row9409Orientation.signs 3 0x209692a5a962))).map Grid.toRows)
private def box9409_12_gram3_run0 : Option (Grid 12) := box9409_12_gram3_run0Rows.map Grid.ofRows
private theorem box9409_12_gram3_run0_eq : (box9409_12_gram2_left.bind (run row9409Orientation.signs 3 0x209692a5a962)) = box9409_12_gram3_run0 := by decide +kernel

private theorem box9409_12_gram3_run : box9409_12_gram2_left.bind (run row9409Orientation.signs 3 0x209692a5a962) = box9409_12_gram3_run0 :=
  box9409_12_gram3_run0_eq

def box9409_12_gram3 : Tree 12 := .close 3 0x209692a5a962
private theorem box9409_12_gram3_checked : box9409_12_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_12_gram3_run (by decide +kernel)

private def box9409_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram2_right.bind (run row9409Orientation.signs 1 0x9864))).map Grid.toRows)
private def box9409_12_gram4_run0 : Option (Grid 12) := box9409_12_gram4_run0Rows.map Grid.ofRows
private theorem box9409_12_gram4_run0_eq : (box9409_12_gram2_right.bind (run row9409Orientation.signs 1 0x9864)) = box9409_12_gram4_run0 := by decide +kernel

private theorem box9409_12_gram4_run : box9409_12_gram2_right.bind (run row9409Orientation.signs 1 0x9864) = box9409_12_gram4_run0 :=
  box9409_12_gram4_run0_eq

private def box9409_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram4_run0 0 0 5 6 (58471016655329) false).map Grid.toRows)
private def box9409_12_gram4_left : Option (Grid 12) := box9409_12_gram4_leftRows.map Grid.ofRows
private theorem box9409_12_gram4_left_eq : splitChild? row9409Orientation.signs box9409_12_gram4_run0 0 0 5 6 (58471016655329) false = box9409_12_gram4_left := by decide +kernel

private def box9409_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram4_run0 0 0 5 6 (58471016655329) true).map Grid.toRows)
private def box9409_12_gram4_right : Option (Grid 12) := box9409_12_gram4_rightRows.map Grid.ofRows
private theorem box9409_12_gram4_right_eq : splitChild? row9409Orientation.signs box9409_12_gram4_run0 0 0 5 6 (58471016655329) true = box9409_12_gram4_right := by decide +kernel

private def box9409_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram4_left.bind (run row9409Orientation.signs 1 0xa652))).map Grid.toRows)
private def box9409_12_gram5_run0 : Option (Grid 12) := box9409_12_gram5_run0Rows.map Grid.ofRows
private theorem box9409_12_gram5_run0_eq : (box9409_12_gram4_left.bind (run row9409Orientation.signs 1 0xa652)) = box9409_12_gram5_run0 := by decide +kernel

private theorem box9409_12_gram5_run : box9409_12_gram4_left.bind (run row9409Orientation.signs 1 0xa652) = box9409_12_gram5_run0 :=
  box9409_12_gram5_run0_eq

def box9409_12_gram5 : Tree 12 := .close 1 0xa652
private theorem box9409_12_gram5_checked : box9409_12_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box9409_12_gram5_run (by decide +kernel)

private def box9409_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram4_right.bind (run row9409Orientation.signs 8 0xb27676b982a982a697657465a2659265))).map Grid.toRows)
private def box9409_12_gram6_run0 : Option (Grid 12) := box9409_12_gram6_run0Rows.map Grid.ofRows
private theorem box9409_12_gram6_run0_eq : (box9409_12_gram4_right.bind (run row9409Orientation.signs 8 0xb27676b982a982a697657465a2659265)) = box9409_12_gram6_run0 := by decide +kernel

private theorem box9409_12_gram6_run : box9409_12_gram4_right.bind (run row9409Orientation.signs 8 0xb27676b982a982a697657465a2659265) = box9409_12_gram6_run0 :=
  box9409_12_gram6_run0_eq

private def box9409_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram6_run0 0 0 6 9 (-141863825270063) false).map Grid.toRows)
private def box9409_12_gram6_left : Option (Grid 12) := box9409_12_gram6_leftRows.map Grid.ofRows
private theorem box9409_12_gram6_left_eq : splitChild? row9409Orientation.signs box9409_12_gram6_run0 0 0 6 9 (-141863825270063) false = box9409_12_gram6_left := by decide +kernel

private def box9409_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram6_run0 0 0 6 9 (-141863825270063) true).map Grid.toRows)
private def box9409_12_gram6_right : Option (Grid 12) := box9409_12_gram6_rightRows.map Grid.ofRows
private theorem box9409_12_gram6_right_eq : splitChild? row9409Orientation.signs box9409_12_gram6_run0 0 0 6 9 (-141863825270063) true = box9409_12_gram6_right := by decide +kernel

private def box9409_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram6_left.bind (run row9409Orientation.signs 3 0x97b676959765))).map Grid.toRows)
private def box9409_12_gram7_run0 : Option (Grid 12) := box9409_12_gram7_run0Rows.map Grid.ofRows
private theorem box9409_12_gram7_run0_eq : (box9409_12_gram6_left.bind (run row9409Orientation.signs 3 0x97b676959765)) = box9409_12_gram7_run0 := by decide +kernel

private theorem box9409_12_gram7_run : box9409_12_gram6_left.bind (run row9409Orientation.signs 3 0x97b676959765) = box9409_12_gram7_run0 :=
  box9409_12_gram7_run0_eq

def box9409_12_gram7 : Tree 12 := .close 3 0x97b676959765
private theorem box9409_12_gram7_checked : box9409_12_gram7.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box9409_12_gram7_run (by decide +kernel)

private def box9409_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram6_right.bind (run row9409Orientation.signs 32 0x21844082817287328231403121303210218443828172874282312130321021848172874282312130321021848172874282312130321021748172874282312130321042a62174a4b28172874282312130321042a62174a4b28172874282312130321042a62174a4b28172874282312130321042a62174a4b2817287422130321042a62174a4b22130321042a6b2762174a4b276b9a4b974b9b496))).map Grid.toRows)
private def box9409_12_gram8_run0 : Option (Grid 12) := box9409_12_gram8_run0Rows.map Grid.ofRows
private theorem box9409_12_gram8_run0_eq : (box9409_12_gram6_right.bind (run row9409Orientation.signs 32 0x21844082817287328231403121303210218443828172874282312130321021848172874282312130321021848172874282312130321021748172874282312130321042a62174a4b28172874282312130321042a62174a4b28172874282312130321042a62174a4b28172874282312130321042a62174a4b2817287422130321042a62174a4b22130321042a6b2762174a4b276b9a4b974b9b496)) = box9409_12_gram8_run0 := by decide +kernel

private def box9409_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram8_run0.bind (run row9409Orientation.signs 32 0x21844082817287328231403121303210218443828172874282312130321021848172874282312130321021848172874282312130321021748172874282312130321042a62174a4b28172874282312130321042a62174a4b28172))).map Grid.toRows)
private def box9409_12_gram8_run32 : Option (Grid 12) := box9409_12_gram8_run32Rows.map Grid.ofRows
private theorem box9409_12_gram8_run32_eq : (box9409_12_gram8_run0.bind (run row9409Orientation.signs 32 0x21844082817287328231403121303210218443828172874282312130321021848172874282312130321021848172874282312130321021748172874282312130321042a62174a4b28172874282312130321042a62174a4b28172)) = box9409_12_gram8_run32 := by decide +kernel

private def box9409_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram8_run32.bind (run row9409Orientation.signs 13 0x2184408281728732823140312130321021844382817287428231))).map Grid.toRows)
private def box9409_12_gram8_run64 : Option (Grid 12) := box9409_12_gram8_run64Rows.map Grid.ofRows
private theorem box9409_12_gram8_run64_eq : (box9409_12_gram8_run32.bind (run row9409Orientation.signs 13 0x2184408281728732823140312130321021844382817287428231)) = box9409_12_gram8_run64 := by decide +kernel

private theorem box9409_12_gram8_run : box9409_12_gram6_right.bind (run row9409Orientation.signs 77 0x21844082817287328231403121303210218443828172874282312130321021848172874282312130321021848172874282312130321021748172874282312130321042a62174a4b28172874282312130321042a62174a4b28172874282312130321042a62174a4b28172874282312130321042a62174a4b2817287422130321042a62174a4b22130321042a6b2762174a4b276b9a4b974b9b496) = box9409_12_gram8_run64 :=
  run_from_eq row9409Orientation.signs 32 45 0x21844082817287328231403121303210218443828172874282312130321021848172874282312130321021848172874282312130321021748172874282312130321042a62174a4b28172874282312130321042a62174a4b28172874282312130321042a62174a4b28172874282312130321042a62174a4b2817287422130321042a62174a4b22130321042a6b2762174a4b276b9a4b974b9b496 box9409_12_gram8_run0_eq (run_from_eq row9409Orientation.signs 32 13 0x21844082817287328231403121303210218443828172874282312130321021848172874282312130321021848172874282312130321021748172874282312130321042a62174a4b28172874282312130321042a62174a4b28172 box9409_12_gram8_run32_eq (box9409_12_gram8_run64_eq))

private def box9409_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram8_run64 0 0 5 6 (74412444240764) false).map Grid.toRows)
private def box9409_12_gram8_left : Option (Grid 12) := box9409_12_gram8_leftRows.map Grid.ofRows
private theorem box9409_12_gram8_left_eq : splitChild? row9409Orientation.signs box9409_12_gram8_run64 0 0 5 6 (74412444240764) false = box9409_12_gram8_left := by decide +kernel

private def box9409_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram8_run64 0 0 5 6 (74412444240764) true).map Grid.toRows)
private def box9409_12_gram8_right : Option (Grid 12) := box9409_12_gram8_rightRows.map Grid.ofRows
private theorem box9409_12_gram8_right_eq : splitChild? row9409Orientation.signs box9409_12_gram8_run64 0 0 5 6 (74412444240764) true = box9409_12_gram8_right := by decide +kernel

private def box9409_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram8_left.bind (run row9409Orientation.signs 3 0x428082404210))).map Grid.toRows)
private def box9409_12_gram9_run0 : Option (Grid 12) := box9409_12_gram9_run0Rows.map Grid.ofRows
private theorem box9409_12_gram9_run0_eq : (box9409_12_gram8_left.bind (run row9409Orientation.signs 3 0x428082404210)) = box9409_12_gram9_run0 := by decide +kernel

private theorem box9409_12_gram9_run : box9409_12_gram8_left.bind (run row9409Orientation.signs 3 0x428082404210) = box9409_12_gram9_run0 :=
  box9409_12_gram9_run0_eq

def box9409_12_gram9 : Tree 12 := .close 3 0x428082404210
private theorem box9409_12_gram9_checked : box9409_12_gram9.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box9409_12_gram9_run (by decide +kernel)

private def box9409_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram8_right.bind (run row9409Orientation.signs 3 0x428082404210))).map Grid.toRows)
private def box9409_12_gram10_run0 : Option (Grid 12) := box9409_12_gram10_run0Rows.map Grid.ofRows
private theorem box9409_12_gram10_run0_eq : (box9409_12_gram8_right.bind (run row9409Orientation.signs 3 0x428082404210)) = box9409_12_gram10_run0 := by decide +kernel

private theorem box9409_12_gram10_run : box9409_12_gram8_right.bind (run row9409Orientation.signs 3 0x428082404210) = box9409_12_gram10_run0 :=
  box9409_12_gram10_run0_eq

def box9409_12_gram10 : Tree 12 := .close 3 0x428082404210
private theorem box9409_12_gram10_checked : box9409_12_gram10.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box9409_12_gram10_run (by decide +kernel)

def box9409_12_gram8 : Tree 12 := .split 77 0x21844082817287328231403121303210218443828172874282312130321021848172874282312130321021848172874282312130321021748172874282312130321042a62174a4b28172874282312130321042a62174a4b28172874282312130321042a62174a4b28172874282312130321042a62174a4b2817287422130321042a62174a4b22130321042a6b2762174a4b276b9a4b974b9b496 5 6 (74412444240764) box9409_12_gram9 box9409_12_gram10
private theorem box9409_12_gram8_checked : box9409_12_gram8.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box9409_12_gram8_run box9409_12_gram8_left_eq box9409_12_gram8_right_eq box9409_12_gram9_checked box9409_12_gram10_checked

def box9409_12_gram6 : Tree 12 := .split 8 0xb27676b982a982a697657465a2659265 6 9 (-141863825270063) box9409_12_gram7 box9409_12_gram8
private theorem box9409_12_gram6_checked : box9409_12_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box9409_12_gram6_run box9409_12_gram6_left_eq box9409_12_gram6_right_eq box9409_12_gram7_checked box9409_12_gram8_checked

def box9409_12_gram4 : Tree 12 := .split 1 0x9864 5 6 (58471016655329) box9409_12_gram5 box9409_12_gram6
private theorem box9409_12_gram4_checked : box9409_12_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box9409_12_gram4_run box9409_12_gram4_left_eq box9409_12_gram4_right_eq box9409_12_gram5_checked box9409_12_gram6_checked

def box9409_12_gram2 : Tree 12 := .split 4 0x4380214040314310 6 9 (-164106066822922) box9409_12_gram3 box9409_12_gram4
private theorem box9409_12_gram2_checked : box9409_12_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box9409_12_gram2_run box9409_12_gram2_left_eq box9409_12_gram2_right_eq box9409_12_gram3_checked box9409_12_gram4_checked

private def box9409_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram1_right.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_12_gram11_run0 : Option (Grid 12) := box9409_12_gram11_run0Rows.map Grid.ofRows
private theorem box9409_12_gram11_run0_eq : (box9409_12_gram1_right.bind (run row9409Orientation.signs 1 0x9065)) = box9409_12_gram11_run0 := by decide +kernel

private theorem box9409_12_gram11_run : box9409_12_gram1_right.bind (run row9409Orientation.signs 1 0x9065) = box9409_12_gram11_run0 :=
  box9409_12_gram11_run0_eq

def box9409_12_gram11 : Tree 12 := .close 1 0x9065
private theorem box9409_12_gram11_checked : box9409_12_gram11.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box9409_12_gram11_run (by decide +kernel)

def box9409_12_gram1 : Tree 12 := .split 12 0x4031438043104031438043104031438086a9926440314380 5 6 (90353871826200) box9409_12_gram2 box9409_12_gram11
private theorem box9409_12_gram1_checked : box9409_12_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_12_gram1_run box9409_12_gram1_left_eq box9409_12_gram1_right_eq box9409_12_gram2_checked box9409_12_gram11_checked

private def box9409_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram0_right.bind (run row9409Orientation.signs 27 0x403143804310403143804310403143804310403143804310403143804310403143804031438043104031438043108694916440314380))).map Grid.toRows)
private def box9409_12_gram12_run0 : Option (Grid 12) := box9409_12_gram12_run0Rows.map Grid.ofRows
private theorem box9409_12_gram12_run0_eq : (box9409_12_gram0_right.bind (run row9409Orientation.signs 27 0x403143804310403143804310403143804310403143804310403143804310403143804031438043104031438043108694916440314380)) = box9409_12_gram12_run0 := by decide +kernel

private theorem box9409_12_gram12_run : box9409_12_gram0_right.bind (run row9409Orientation.signs 27 0x403143804310403143804310403143804310403143804310403143804310403143804031438043104031438043108694916440314380) = box9409_12_gram12_run0 :=
  box9409_12_gram12_run0_eq

private def box9409_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram12_run0 0 0 5 6 (111757922944421) false).map Grid.toRows)
private def box9409_12_gram12_left : Option (Grid 12) := box9409_12_gram12_leftRows.map Grid.ofRows
private theorem box9409_12_gram12_left_eq : splitChild? row9409Orientation.signs box9409_12_gram12_run0 0 0 5 6 (111757922944421) false = box9409_12_gram12_left := by decide +kernel

private def box9409_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram12_run0 0 0 5 6 (111757922944421) true).map Grid.toRows)
private def box9409_12_gram12_right : Option (Grid 12) := box9409_12_gram12_rightRows.map Grid.ofRows
private theorem box9409_12_gram12_right_eq : splitChild? row9409Orientation.signs box9409_12_gram12_run0 0 0 5 6 (111757922944421) true = box9409_12_gram12_right := by decide +kernel

private def box9409_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram12_left.bind (run row9409Orientation.signs 4 0x814343102140a265))).map Grid.toRows)
private def box9409_12_gram13_run0 : Option (Grid 12) := box9409_12_gram13_run0Rows.map Grid.ofRows
private theorem box9409_12_gram13_run0_eq : (box9409_12_gram12_left.bind (run row9409Orientation.signs 4 0x814343102140a265)) = box9409_12_gram13_run0 := by decide +kernel

private theorem box9409_12_gram13_run : box9409_12_gram12_left.bind (run row9409Orientation.signs 4 0x814343102140a265) = box9409_12_gram13_run0 :=
  box9409_12_gram13_run0_eq

private def box9409_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram13_run0 0 0 6 9 (-75137100611486) false).map Grid.toRows)
private def box9409_12_gram13_left : Option (Grid 12) := box9409_12_gram13_leftRows.map Grid.ofRows
private theorem box9409_12_gram13_left_eq : splitChild? row9409Orientation.signs box9409_12_gram13_run0 0 0 6 9 (-75137100611486) false = box9409_12_gram13_left := by decide +kernel

private def box9409_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram13_run0 0 0 6 9 (-75137100611486) true).map Grid.toRows)
private def box9409_12_gram13_right : Option (Grid 12) := box9409_12_gram13_rightRows.map Grid.ofRows
private theorem box9409_12_gram13_right_eq : splitChild? row9409Orientation.signs box9409_12_gram13_run0 0 0 6 9 (-75137100611486) true = box9409_12_gram13_right := by decide +kernel

private theorem box9409_12_gram14_run : box9409_12_gram13_left.bind (run row9409Orientation.signs 0 0x0) = box9409_12_gram13_left :=
  run_from_zero row9409Orientation.signs 0 box9409_12_gram13_left

private def box9409_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram13_left 0 0 5 6 (69173042214439) false).map Grid.toRows)
private def box9409_12_gram14_left : Option (Grid 12) := box9409_12_gram14_leftRows.map Grid.ofRows
private theorem box9409_12_gram14_left_eq : splitChild? row9409Orientation.signs box9409_12_gram13_left 0 0 5 6 (69173042214439) false = box9409_12_gram14_left := by decide +kernel

private def box9409_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram13_left 0 0 5 6 (69173042214439) true).map Grid.toRows)
private def box9409_12_gram14_right : Option (Grid 12) := box9409_12_gram14_rightRows.map Grid.ofRows
private theorem box9409_12_gram14_right_eq : splitChild? row9409Orientation.signs box9409_12_gram13_left 0 0 5 6 (69173042214439) true = box9409_12_gram14_right := by decide +kernel

private def box9409_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box9409_12_gram15_run0 : Option (Grid 12) := box9409_12_gram15_run0Rows.map Grid.ofRows
private theorem box9409_12_gram15_run0_eq : (box9409_12_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265)) = box9409_12_gram15_run0 := by decide +kernel

private theorem box9409_12_gram15_run : box9409_12_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265) = box9409_12_gram15_run0 :=
  box9409_12_gram15_run0_eq

def box9409_12_gram15 : Tree 12 := .close 2 0xa652a265
private theorem box9409_12_gram15_checked : box9409_12_gram15.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box9409_12_gram15_run (by decide +kernel)

private def box9409_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram14_right.bind (run row9409Orientation.signs 1 0x5164))).map Grid.toRows)
private def box9409_12_gram16_run0 : Option (Grid 12) := box9409_12_gram16_run0Rows.map Grid.ofRows
private theorem box9409_12_gram16_run0_eq : (box9409_12_gram14_right.bind (run row9409Orientation.signs 1 0x5164)) = box9409_12_gram16_run0 := by decide +kernel

private theorem box9409_12_gram16_run : box9409_12_gram14_right.bind (run row9409Orientation.signs 1 0x5164) = box9409_12_gram16_run0 :=
  box9409_12_gram16_run0_eq

private def box9409_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram16_run0 0 0 6 9 (-97379342164345) false).map Grid.toRows)
private def box9409_12_gram16_left : Option (Grid 12) := box9409_12_gram16_leftRows.map Grid.ofRows
private theorem box9409_12_gram16_left_eq : splitChild? row9409Orientation.signs box9409_12_gram16_run0 0 0 6 9 (-97379342164345) false = box9409_12_gram16_left := by decide +kernel

private def box9409_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram16_run0 0 0 6 9 (-97379342164345) true).map Grid.toRows)
private def box9409_12_gram16_right : Option (Grid 12) := box9409_12_gram16_rightRows.map Grid.ofRows
private theorem box9409_12_gram16_right_eq : splitChild? row9409Orientation.signs box9409_12_gram16_run0 0 0 6 9 (-97379342164345) true = box9409_12_gram16_right := by decide +kernel

private def box9409_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram16_left.bind (run row9409Orientation.signs 3 0xb194b496a496))).map Grid.toRows)
private def box9409_12_gram17_run0 : Option (Grid 12) := box9409_12_gram17_run0Rows.map Grid.ofRows
private theorem box9409_12_gram17_run0_eq : (box9409_12_gram16_left.bind (run row9409Orientation.signs 3 0xb194b496a496)) = box9409_12_gram17_run0 := by decide +kernel

private theorem box9409_12_gram17_run : box9409_12_gram16_left.bind (run row9409Orientation.signs 3 0xb194b496a496) = box9409_12_gram17_run0 :=
  box9409_12_gram17_run0_eq

private def box9409_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram17_run0 0 0 5 6 (90465482579430) false).map Grid.toRows)
private def box9409_12_gram17_left : Option (Grid 12) := box9409_12_gram17_leftRows.map Grid.ofRows
private theorem box9409_12_gram17_left_eq : splitChild? row9409Orientation.signs box9409_12_gram17_run0 0 0 5 6 (90465482579430) false = box9409_12_gram17_left := by decide +kernel

private def box9409_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram17_run0 0 0 5 6 (90465482579430) true).map Grid.toRows)
private def box9409_12_gram17_right : Option (Grid 12) := box9409_12_gram17_rightRows.map Grid.ofRows
private theorem box9409_12_gram17_right_eq : splitChild? row9409Orientation.signs box9409_12_gram17_run0 0 0 5 6 (90465482579430) true = box9409_12_gram17_right := by decide +kernel

private def box9409_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram17_left.bind (run row9409Orientation.signs 3 0x82a69765a265))).map Grid.toRows)
private def box9409_12_gram18_run0 : Option (Grid 12) := box9409_12_gram18_run0Rows.map Grid.ofRows
private theorem box9409_12_gram18_run0_eq : (box9409_12_gram17_left.bind (run row9409Orientation.signs 3 0x82a69765a265)) = box9409_12_gram18_run0 := by decide +kernel

private theorem box9409_12_gram18_run : box9409_12_gram17_left.bind (run row9409Orientation.signs 3 0x82a69765a265) = box9409_12_gram18_run0 :=
  box9409_12_gram18_run0_eq

private def box9409_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram18_run0 0 0 6 9 (-108500462940775) false).map Grid.toRows)
private def box9409_12_gram18_left : Option (Grid 12) := box9409_12_gram18_leftRows.map Grid.ofRows
private theorem box9409_12_gram18_left_eq : splitChild? row9409Orientation.signs box9409_12_gram18_run0 0 0 6 9 (-108500462940775) false = box9409_12_gram18_left := by decide +kernel

private def box9409_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram18_run0 0 0 6 9 (-108500462940775) true).map Grid.toRows)
private def box9409_12_gram18_right : Option (Grid 12) := box9409_12_gram18_rightRows.map Grid.ofRows
private theorem box9409_12_gram18_right_eq : splitChild? row9409Orientation.signs box9409_12_gram18_run0 0 0 6 9 (-108500462940775) true = box9409_12_gram18_right := by decide +kernel

private def box9409_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram18_left.bind (run row9409Orientation.signs 32 0x824082a942a840a8a496a975a765a783a3929372a06287426071407182312130321093b72184718370838143704343828742b34287327032823143212130321021a6a184a1b281728742604282412130321042a621a6a496a184a4b2a1b2a152b2765176b19476b974b982a9b496a49697659265))).map Grid.toRows)
private def box9409_12_gram19_run0 : Option (Grid 12) := box9409_12_gram19_run0Rows.map Grid.ofRows
private theorem box9409_12_gram19_run0_eq : (box9409_12_gram18_left.bind (run row9409Orientation.signs 32 0x824082a942a840a8a496a975a765a783a3929372a06287426071407182312130321093b72184718370838143704343828742b34287327032823143212130321021a6a184a1b281728742604282412130321042a621a6a496a184a4b2a1b2a152b2765176b19476b974b982a9b496a49697659265)) = box9409_12_gram19_run0 := by decide +kernel

private def box9409_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram19_run0.bind (run row9409Orientation.signs 26 0x824082a942a840a8a496a975a765a783a3929372a06287426071407182312130321093b72184718370838143704343828742b342))).map Grid.toRows)
private def box9409_12_gram19_run32 : Option (Grid 12) := box9409_12_gram19_run32Rows.map Grid.ofRows
private theorem box9409_12_gram19_run32_eq : (box9409_12_gram19_run0.bind (run row9409Orientation.signs 26 0x824082a942a840a8a496a975a765a783a3929372a06287426071407182312130321093b72184718370838143704343828742b342)) = box9409_12_gram19_run32 := by decide +kernel

private theorem box9409_12_gram19_run : box9409_12_gram18_left.bind (run row9409Orientation.signs 58 0x824082a942a840a8a496a975a765a783a3929372a06287426071407182312130321093b72184718370838143704343828742b34287327032823143212130321021a6a184a1b281728742604282412130321042a621a6a496a184a4b2a1b2a152b2765176b19476b974b982a9b496a49697659265) = box9409_12_gram19_run32 :=
  run_from_eq row9409Orientation.signs 32 26 0x824082a942a840a8a496a975a765a783a3929372a06287426071407182312130321093b72184718370838143704343828742b34287327032823143212130321021a6a184a1b281728742604282412130321042a621a6a496a184a4b2a1b2a152b2765176b19476b974b982a9b496a49697659265 box9409_12_gram19_run0_eq (box9409_12_gram19_run32_eq)

def box9409_12_gram19 : Tree 12 := .close 58 0x824082a942a840a8a496a975a765a783a3929372a06287426071407182312130321093b72184718370838143704343828742b34287327032823143212130321021a6a184a1b281728742604282412130321042a621a6a496a184a4b2a1b2a152b2765176b19476b974b982a9b496a49697659265
private theorem box9409_12_gram19_checked : box9409_12_gram19.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box9409_12_gram19_run (by decide +kernel)

private def box9409_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram18_right.bind (run row9409Orientation.signs 24 0x40828042823140312130321021848143438232102184824182ba42a6a4968196b276b86476b9a4b986a9ba96b4968694))).map Grid.toRows)
private def box9409_12_gram20_run0 : Option (Grid 12) := box9409_12_gram20_run0Rows.map Grid.ofRows
private theorem box9409_12_gram20_run0_eq : (box9409_12_gram18_right.bind (run row9409Orientation.signs 24 0x40828042823140312130321021848143438232102184824182ba42a6a4968196b276b86476b9a4b986a9ba96b4968694)) = box9409_12_gram20_run0 := by decide +kernel

private theorem box9409_12_gram20_run : box9409_12_gram18_right.bind (run row9409Orientation.signs 24 0x40828042823140312130321021848143438232102184824182ba42a6a4968196b276b86476b9a4b986a9ba96b4968694) = box9409_12_gram20_run0 :=
  box9409_12_gram20_run0_eq

def box9409_12_gram20 : Tree 12 := .close 24 0x40828042823140312130321021848143438232102184824182ba42a6a4968196b276b86476b9a4b986a9ba96b4968694
private theorem box9409_12_gram20_checked : box9409_12_gram20.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box9409_12_gram20_run (by decide +kernel)

def box9409_12_gram18 : Tree 12 := .split 3 0x82a69765a265 6 9 (-108500462940775) box9409_12_gram19 box9409_12_gram20
private theorem box9409_12_gram18_checked : box9409_12_gram18.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box9409_12_gram18_run box9409_12_gram18_left_eq box9409_12_gram18_right_eq box9409_12_gram19_checked box9409_12_gram20_checked

private def box9409_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram17_right.bind (run row9409Orientation.signs 32 0x4073438270824082874280428732703282312130321021a6a1848143a4b2438282412130321082a921a6b27672a5a975a765a184a4b2a1b2a792a15276b974b982a6b276517676959765a26592655164))).map Grid.toRows)
private def box9409_12_gram21_run0 : Option (Grid 12) := box9409_12_gram21_run0Rows.map Grid.ofRows
private theorem box9409_12_gram21_run0_eq : (box9409_12_gram17_right.bind (run row9409Orientation.signs 32 0x4073438270824082874280428732703282312130321021a6a1848143a4b2438282412130321082a921a6b27672a5a975a765a184a4b2a1b2a792a15276b974b982a6b276517676959765a26592655164)) = box9409_12_gram21_run0 := by decide +kernel

private def box9409_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram21_run0.bind (run row9409Orientation.signs 8 0x40734382708240828742804287327032))).map Grid.toRows)
private def box9409_12_gram21_run32 : Option (Grid 12) := box9409_12_gram21_run32Rows.map Grid.ofRows
private theorem box9409_12_gram21_run32_eq : (box9409_12_gram21_run0.bind (run row9409Orientation.signs 8 0x40734382708240828742804287327032)) = box9409_12_gram21_run32 := by decide +kernel

private theorem box9409_12_gram21_run : box9409_12_gram17_right.bind (run row9409Orientation.signs 40 0x4073438270824082874280428732703282312130321021a6a1848143a4b2438282412130321082a921a6b27672a5a975a765a184a4b2a1b2a792a15276b974b982a6b276517676959765a26592655164) = box9409_12_gram21_run32 :=
  run_from_eq row9409Orientation.signs 32 8 0x4073438270824082874280428732703282312130321021a6a1848143a4b2438282412130321082a921a6b27672a5a975a765a184a4b2a1b2a792a15276b974b982a6b276517676959765a26592655164 box9409_12_gram21_run0_eq (box9409_12_gram21_run32_eq)

def box9409_12_gram21 : Tree 12 := .close 40 0x4073438270824082874280428732703282312130321021a6a1848143a4b2438282412130321082a921a6b27672a5a975a765a184a4b2a1b2a792a15276b974b982a6b276517676959765a26592655164
private theorem box9409_12_gram21_checked : box9409_12_gram21.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box9409_12_gram21_run (by decide +kernel)

def box9409_12_gram17 : Tree 12 := .split 3 0xb194b496a496 5 6 (90465482579430) box9409_12_gram18 box9409_12_gram21
private theorem box9409_12_gram17_checked : box9409_12_gram17.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box9409_12_gram17_run box9409_12_gram17_left_eq box9409_12_gram17_right_eq box9409_12_gram18_checked box9409_12_gram21_checked

private def box9409_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram16_right.bind (run row9409Orientation.signs 8 0x819661848196608486a9b49686949164))).map Grid.toRows)
private def box9409_12_gram22_run0 : Option (Grid 12) := box9409_12_gram22_run0Rows.map Grid.ofRows
private theorem box9409_12_gram22_run0_eq : (box9409_12_gram16_right.bind (run row9409Orientation.signs 8 0x819661848196608486a9b49686949164)) = box9409_12_gram22_run0 := by decide +kernel

private theorem box9409_12_gram22_run : box9409_12_gram16_right.bind (run row9409Orientation.signs 8 0x819661848196608486a9b49686949164) = box9409_12_gram22_run0 :=
  box9409_12_gram22_run0_eq

private def box9409_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram22_run0 0 0 5 6 (90465482579430) false).map Grid.toRows)
private def box9409_12_gram22_left : Option (Grid 12) := box9409_12_gram22_leftRows.map Grid.ofRows
private theorem box9409_12_gram22_left_eq : splitChild? row9409Orientation.signs box9409_12_gram22_run0 0 0 5 6 (90465482579430) false = box9409_12_gram22_left := by decide +kernel

private def box9409_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram22_run0 0 0 5 6 (90465482579430) true).map Grid.toRows)
private def box9409_12_gram22_right : Option (Grid 12) := box9409_12_gram22_rightRows.map Grid.ofRows
private theorem box9409_12_gram22_right_eq : splitChild? row9409Orientation.signs box9409_12_gram22_run0 0 0 5 6 (90465482579430) true = box9409_12_gram22_right := by decide +kernel

private def box9409_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram22_left.bind (run row9409Orientation.signs 9 0x421040a8a4962184a062a4b982a6a965a265))).map Grid.toRows)
private def box9409_12_gram23_run0 : Option (Grid 12) := box9409_12_gram23_run0Rows.map Grid.ofRows
private theorem box9409_12_gram23_run0_eq : (box9409_12_gram22_left.bind (run row9409Orientation.signs 9 0x421040a8a4962184a062a4b982a6a965a265)) = box9409_12_gram23_run0 := by decide +kernel

private theorem box9409_12_gram23_run : box9409_12_gram22_left.bind (run row9409Orientation.signs 9 0x421040a8a4962184a062a4b982a6a965a265) = box9409_12_gram23_run0 :=
  box9409_12_gram23_run0_eq

def box9409_12_gram23 : Tree 12 := .close 9 0x421040a8a4962184a062a4b982a6a965a265
private theorem box9409_12_gram23_checked : box9409_12_gram23.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box9409_12_gram23_run (by decide +kernel)

private def box9409_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram22_right.bind (run row9409Orientation.signs 13 0x4082804282314031213032102184438282313210218482a6a265))).map Grid.toRows)
private def box9409_12_gram24_run0 : Option (Grid 12) := box9409_12_gram24_run0Rows.map Grid.ofRows
private theorem box9409_12_gram24_run0_eq : (box9409_12_gram22_right.bind (run row9409Orientation.signs 13 0x4082804282314031213032102184438282313210218482a6a265)) = box9409_12_gram24_run0 := by decide +kernel

private theorem box9409_12_gram24_run : box9409_12_gram22_right.bind (run row9409Orientation.signs 13 0x4082804282314031213032102184438282313210218482a6a265) = box9409_12_gram24_run0 :=
  box9409_12_gram24_run0_eq

def box9409_12_gram24 : Tree 12 := .close 13 0x4082804282314031213032102184438282313210218482a6a265
private theorem box9409_12_gram24_checked : box9409_12_gram24.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box9409_12_gram24_run (by decide +kernel)

def box9409_12_gram22 : Tree 12 := .split 8 0x819661848196608486a9b49686949164 5 6 (90465482579430) box9409_12_gram23 box9409_12_gram24
private theorem box9409_12_gram22_checked : box9409_12_gram22.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box9409_12_gram22_run box9409_12_gram22_left_eq box9409_12_gram22_right_eq box9409_12_gram23_checked box9409_12_gram24_checked

def box9409_12_gram16 : Tree 12 := .split 1 0x5164 6 9 (-97379342164345) box9409_12_gram17 box9409_12_gram22
private theorem box9409_12_gram16_checked : box9409_12_gram16.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box9409_12_gram16_run box9409_12_gram16_left_eq box9409_12_gram16_right_eq box9409_12_gram17_checked box9409_12_gram22_checked

def box9409_12_gram14 : Tree 12 := .split 0 0x0 5 6 (69173042214439) box9409_12_gram15 box9409_12_gram16
private theorem box9409_12_gram14_checked : box9409_12_gram14.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box9409_12_gram14_run box9409_12_gram14_left_eq box9409_12_gram14_right_eq box9409_12_gram15_checked box9409_12_gram16_checked

private def box9409_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram13_right.bind (run row9409Orientation.signs 16 0x82318240321021b882a642a6a4968196a486b276b1949684b86486a9b4968694))).map Grid.toRows)
private def box9409_12_gram25_run0 : Option (Grid 12) := box9409_12_gram25_run0Rows.map Grid.ofRows
private theorem box9409_12_gram25_run0_eq : (box9409_12_gram13_right.bind (run row9409Orientation.signs 16 0x82318240321021b882a642a6a4968196a486b276b1949684b86486a9b4968694)) = box9409_12_gram25_run0 := by decide +kernel

private theorem box9409_12_gram25_run : box9409_12_gram13_right.bind (run row9409Orientation.signs 16 0x82318240321021b882a642a6a4968196a486b276b1949684b86486a9b4968694) = box9409_12_gram25_run0 :=
  box9409_12_gram25_run0_eq

def box9409_12_gram25 : Tree 12 := .close 16 0x82318240321021b882a642a6a4968196a486b276b1949684b86486a9b4968694
private theorem box9409_12_gram25_checked : box9409_12_gram25.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box9409_12_gram25_run (by decide +kernel)

def box9409_12_gram13 : Tree 12 := .split 4 0x814343102140a265 6 9 (-75137100611486) box9409_12_gram14 box9409_12_gram25
private theorem box9409_12_gram13_checked : box9409_12_gram13.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box9409_12_gram13_run box9409_12_gram13_left_eq box9409_12_gram13_right_eq box9409_12_gram14_checked box9409_12_gram25_checked

private def box9409_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram12_right.bind (run row9409Orientation.signs 31 0xa062a2656574825474b9547697656574765474b9547697656574765474b9976560845062605265714031438021404310b5a6b46574656084516440314310))).map Grid.toRows)
private def box9409_12_gram26_run0 : Option (Grid 12) := box9409_12_gram26_run0Rows.map Grid.ofRows
private theorem box9409_12_gram26_run0_eq : (box9409_12_gram12_right.bind (run row9409Orientation.signs 31 0xa062a2656574825474b9547697656574765474b9547697656574765474b9976560845062605265714031438021404310b5a6b46574656084516440314310)) = box9409_12_gram26_run0 := by decide +kernel

private theorem box9409_12_gram26_run : box9409_12_gram12_right.bind (run row9409Orientation.signs 31 0xa062a2656574825474b9547697656574765474b9547697656574765474b9976560845062605265714031438021404310b5a6b46574656084516440314310) = box9409_12_gram26_run0 :=
  box9409_12_gram26_run0_eq

private def box9409_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram26_run0 0 0 6 9 (-75137100611486) false).map Grid.toRows)
private def box9409_12_gram26_left : Option (Grid 12) := box9409_12_gram26_leftRows.map Grid.ofRows
private theorem box9409_12_gram26_left_eq : splitChild? row9409Orientation.signs box9409_12_gram26_run0 0 0 6 9 (-75137100611486) false = box9409_12_gram26_left := by decide +kernel

private def box9409_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_12_gram26_run0 0 0 6 9 (-75137100611486) true).map Grid.toRows)
private def box9409_12_gram26_right : Option (Grid 12) := box9409_12_gram26_rightRows.map Grid.ofRows
private theorem box9409_12_gram26_right_eq : splitChild? row9409Orientation.signs box9409_12_gram26_run0 0 0 6 9 (-75137100611486) true = box9409_12_gram26_right := by decide +kernel

private def box9409_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram26_left.bind (run row9409Orientation.signs 32 0x80434382408282312130321082a621a6427686a5a18486547654a4b2a1b28172a452a1528542854082a982a65476b2765176a2659265b19465748764765474b9b4969765))).map Grid.toRows)
private def box9409_12_gram27_run0 : Option (Grid 12) := box9409_12_gram27_run0Rows.map Grid.ofRows
private theorem box9409_12_gram27_run0_eq : (box9409_12_gram26_left.bind (run row9409Orientation.signs 32 0x80434382408282312130321082a621a6427686a5a18486547654a4b2a1b28172a452a1528542854082a982a65476b2765176a2659265b19465748764765474b9b4969765)) = box9409_12_gram27_run0 := by decide +kernel

private def box9409_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram27_run0.bind (run row9409Orientation.signs 2 0x80434382))).map Grid.toRows)
private def box9409_12_gram27_run32 : Option (Grid 12) := box9409_12_gram27_run32Rows.map Grid.ofRows
private theorem box9409_12_gram27_run32_eq : (box9409_12_gram27_run0.bind (run row9409Orientation.signs 2 0x80434382)) = box9409_12_gram27_run32 := by decide +kernel

private theorem box9409_12_gram27_run : box9409_12_gram26_left.bind (run row9409Orientation.signs 34 0x80434382408282312130321082a621a6427686a5a18486547654a4b2a1b28172a452a1528542854082a982a65476b2765176a2659265b19465748764765474b9b4969765) = box9409_12_gram27_run32 :=
  run_from_eq row9409Orientation.signs 32 2 0x80434382408282312130321082a621a6427686a5a18486547654a4b2a1b28172a452a1528542854082a982a65476b2765176a2659265b19465748764765474b9b4969765 box9409_12_gram27_run0_eq (box9409_12_gram27_run32_eq)

def box9409_12_gram27 : Tree 12 := .close 34 0x80434382408282312130321082a621a6427686a5a18486547654a4b2a1b28172a452a1528542854082a982a65476b2765176a2659265b19465748764765474b9b4969765
private theorem box9409_12_gram27_checked : box9409_12_gram27.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box9409_12_gram27_run (by decide +kernel)

private def box9409_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_12_gram26_right.bind (run row9409Orientation.signs 18 0x40b8b0a840a8b496a496a096a4869086b08596846084b86498648564904186a9b4968694))).map Grid.toRows)
private def box9409_12_gram28_run0 : Option (Grid 12) := box9409_12_gram28_run0Rows.map Grid.ofRows
private theorem box9409_12_gram28_run0_eq : (box9409_12_gram26_right.bind (run row9409Orientation.signs 18 0x40b8b0a840a8b496a496a096a4869086b08596846084b86498648564904186a9b4968694)) = box9409_12_gram28_run0 := by decide +kernel

private theorem box9409_12_gram28_run : box9409_12_gram26_right.bind (run row9409Orientation.signs 18 0x40b8b0a840a8b496a496a096a4869086b08596846084b86498648564904186a9b4968694) = box9409_12_gram28_run0 :=
  box9409_12_gram28_run0_eq

def box9409_12_gram28 : Tree 12 := .close 18 0x40b8b0a840a8b496a496a096a4869086b08596846084b86498648564904186a9b4968694
private theorem box9409_12_gram28_checked : box9409_12_gram28.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box9409_12_gram28_run (by decide +kernel)

def box9409_12_gram26 : Tree 12 := .split 31 0xa062a2656574825474b9547697656574765474b9547697656574765474b9976560845062605265714031438021404310b5a6b46574656084516440314310 6 9 (-75137100611486) box9409_12_gram27 box9409_12_gram28
private theorem box9409_12_gram26_checked : box9409_12_gram26.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box9409_12_gram26_run box9409_12_gram26_left_eq box9409_12_gram26_right_eq box9409_12_gram27_checked box9409_12_gram28_checked

def box9409_12_gram12 : Tree 12 := .split 27 0x403143804310403143804310403143804310403143804310403143804310403143804031438043104031438043108694916440314380 5 6 (111757922944421) box9409_12_gram13 box9409_12_gram26
private theorem box9409_12_gram12_checked : box9409_12_gram12.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_12_gram12_run box9409_12_gram12_left_eq box9409_12_gram12_right_eq box9409_12_gram13_checked box9409_12_gram26_checked

def box9409_12_gram0 : Tree 12 := .split 2 0xb0725042 6 9 (-119621583717204) box9409_12_gram1 box9409_12_gram12
private theorem box9409_12_gram0_checked : box9409_12_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_12_start = true :=
  Tree.checkToFrom_split_eq box9409_12_gram0_run box9409_12_gram0_left_eq box9409_12_gram0_right_eq box9409_12_gram1_checked box9409_12_gram12_checked

def box9409_12 : CoherenceTree 12 := .box box9409_12_gram0

theorem box9409_12_checked : box9409_12.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box9409_12_gram0)
    box9409_12_start_eq box9409_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
