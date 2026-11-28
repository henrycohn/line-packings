module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box9517_5_start : Option (Grid 12) := box9517_5_startRows.map Grid.ofRows
private theorem box9517_5_start_eq : (some (angleStart row9517Pattern row9517Cuts (205635062673177, 206004498580110))) = box9517_5_start := by decide +kernel

private def box9517_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_start.bind (run row9517Orientation.signs 27 0x4031438043104031438043104031438043104031438043104031438040314310403143804310321092ba97a5ba754021214075ba85b7))).map Grid.toRows)
private def box9517_5_gram0_run0 : Option (Grid 12) := box9517_5_gram0_run0Rows.map Grid.ofRows
private theorem box9517_5_gram0_run0_eq : (box9517_5_start.bind (run row9517Orientation.signs 27 0x4031438043104031438043104031438043104031438043104031438040314310403143804310321092ba97a5ba754021214075ba85b7)) = box9517_5_gram0_run0 := by decide +kernel

private theorem box9517_5_gram0_run : box9517_5_start.bind (run row9517Orientation.signs 27 0x4031438043104031438043104031438043104031438043104031438040314310403143804310321092ba97a5ba754021214075ba85b7) = box9517_5_gram0_run0 :=
  box9517_5_gram0_run0_eq

private def box9517_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_5_gram0_run0 0 0 5 6 (112494026408898) false).map Grid.toRows)
private def box9517_5_gram0_left : Option (Grid 12) := box9517_5_gram0_leftRows.map Grid.ofRows
private theorem box9517_5_gram0_left_eq : splitChild? row9517Orientation.signs box9517_5_gram0_run0 0 0 5 6 (112494026408898) false = box9517_5_gram0_left := by decide +kernel

private def box9517_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_5_gram0_run0 0 0 5 6 (112494026408898) true).map Grid.toRows)
private def box9517_5_gram0_right : Option (Grid 12) := box9517_5_gram0_rightRows.map Grid.ofRows
private theorem box9517_5_gram0_right_eq : splitChild? row9517Orientation.signs box9517_5_gram0_run0 0 0 5 6 (112494026408898) true = box9517_5_gram0_right := by decide +kernel

private def box9517_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram0_left.bind (run row9517Orientation.signs 16 0x814343104031438043104031438032404310403143804310b265403143804310))).map Grid.toRows)
private def box9517_5_gram1_run0 : Option (Grid 12) := box9517_5_gram1_run0Rows.map Grid.ofRows
private theorem box9517_5_gram1_run0_eq : (box9517_5_gram0_left.bind (run row9517Orientation.signs 16 0x814343104031438043104031438032404310403143804310b265403143804310)) = box9517_5_gram1_run0 := by decide +kernel

private theorem box9517_5_gram1_run : box9517_5_gram0_left.bind (run row9517Orientation.signs 16 0x814343104031438043104031438032404310403143804310b265403143804310) = box9517_5_gram1_run0 :=
  box9517_5_gram1_run0_eq

private def box9517_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_5_gram1_run0 0 0 6 9 (-114756288986715) false).map Grid.toRows)
private def box9517_5_gram1_left : Option (Grid 12) := box9517_5_gram1_leftRows.map Grid.ofRows
private theorem box9517_5_gram1_left_eq : splitChild? row9517Orientation.signs box9517_5_gram1_run0 0 0 6 9 (-114756288986715) false = box9517_5_gram1_left := by decide +kernel

private def box9517_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_5_gram1_run0 0 0 6 9 (-114756288986715) true).map Grid.toRows)
private def box9517_5_gram1_right : Option (Grid 12) := box9517_5_gram1_rightRows.map Grid.ofRows
private theorem box9517_5_gram1_right_eq : splitChild? row9517Orientation.signs box9517_5_gram1_run0 0 0 6 9 (-114756288986715) true = box9517_5_gram1_right := by decide +kernel

private def box9517_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram1_left.bind (run row9517Orientation.signs 6 0x8241218482b686b982412130))).map Grid.toRows)
private def box9517_5_gram2_run0 : Option (Grid 12) := box9517_5_gram2_run0Rows.map Grid.ofRows
private theorem box9517_5_gram2_run0_eq : (box9517_5_gram1_left.bind (run row9517Orientation.signs 6 0x8241218482b686b982412130)) = box9517_5_gram2_run0 := by decide +kernel

private theorem box9517_5_gram2_run : box9517_5_gram1_left.bind (run row9517Orientation.signs 6 0x8241218482b686b982412130) = box9517_5_gram2_run0 :=
  box9517_5_gram2_run0_eq

private def box9517_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_5_gram2_run0 0 0 5 6 (65738790323292) false).map Grid.toRows)
private def box9517_5_gram2_left : Option (Grid 12) := box9517_5_gram2_leftRows.map Grid.ofRows
private theorem box9517_5_gram2_left_eq : splitChild? row9517Orientation.signs box9517_5_gram2_run0 0 0 5 6 (65738790323292) false = box9517_5_gram2_left := by decide +kernel

private def box9517_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_5_gram2_run0 0 0 5 6 (65738790323292) true).map Grid.toRows)
private def box9517_5_gram2_right : Option (Grid 12) := box9517_5_gram2_rightRows.map Grid.ofRows
private theorem box9517_5_gram2_right_eq : splitChild? row9517Orientation.signs box9517_5_gram2_run0 0 0 5 6 (65738790323292) true = box9517_5_gram2_right := by decide +kernel

private def box9517_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram2_left.bind (run row9517Orientation.signs 15 0x4082804282314031432121308120321082b99265218465b282b9b2659265))).map Grid.toRows)
private def box9517_5_gram3_run0 : Option (Grid 12) := box9517_5_gram3_run0Rows.map Grid.ofRows
private theorem box9517_5_gram3_run0_eq : (box9517_5_gram2_left.bind (run row9517Orientation.signs 15 0x4082804282314031432121308120321082b99265218465b282b9b2659265)) = box9517_5_gram3_run0 := by decide +kernel

private theorem box9517_5_gram3_run : box9517_5_gram2_left.bind (run row9517Orientation.signs 15 0x4082804282314031432121308120321082b99265218465b282b9b2659265) = box9517_5_gram3_run0 :=
  box9517_5_gram3_run0_eq

def box9517_5_gram3 : Tree 12 := .close 15 0x4082804282314031432121308120321082b99265218465b282b9b2659265
private theorem box9517_5_gram3_checked : box9517_5_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box9517_5_gram3_run (by decide +kernel)

private def box9517_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram2_right.bind (run row9517Orientation.signs 20 0x4280824082303210218481434382408282b9927672b597a5967575a997a575a997a575a99765b265))).map Grid.toRows)
private def box9517_5_gram4_run0 : Option (Grid 12) := box9517_5_gram4_run0Rows.map Grid.ofRows
private theorem box9517_5_gram4_run0_eq : (box9517_5_gram2_right.bind (run row9517Orientation.signs 20 0x4280824082303210218481434382408282b9927672b597a5967575a997a575a997a575a99765b265)) = box9517_5_gram4_run0 := by decide +kernel

private theorem box9517_5_gram4_run : box9517_5_gram2_right.bind (run row9517Orientation.signs 20 0x4280824082303210218481434382408282b9927672b597a5967575a997a575a997a575a99765b265) = box9517_5_gram4_run0 :=
  box9517_5_gram4_run0_eq

def box9517_5_gram4 : Tree 12 := .close 20 0x4280824082303210218481434382408282b9927672b597a5967575a997a575a997a575a99765b265
private theorem box9517_5_gram4_checked : box9517_5_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box9517_5_gram4_run (by decide +kernel)

def box9517_5_gram2 : Tree 12 := .split 6 0x8241218482b686b982412130 5 6 (65738790323292) box9517_5_gram3 box9517_5_gram4
private theorem box9517_5_gram2_checked : box9517_5_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box9517_5_gram2_run box9517_5_gram2_left_eq box9517_5_gram2_right_eq box9517_5_gram3_checked box9517_5_gram4_checked

private def box9517_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram1_right.bind (run row9517Orientation.signs 19 0x21848241213032102184824121303210218482412130321021303210218482b6869482412130))).map Grid.toRows)
private def box9517_5_gram5_run0 : Option (Grid 12) := box9517_5_gram5_run0Rows.map Grid.ofRows
private theorem box9517_5_gram5_run0_eq : (box9517_5_gram1_right.bind (run row9517Orientation.signs 19 0x21848241213032102184824121303210218482412130321021303210218482b6869482412130)) = box9517_5_gram5_run0 := by decide +kernel

private theorem box9517_5_gram5_run : box9517_5_gram1_right.bind (run row9517Orientation.signs 19 0x21848241213032102184824121303210218482412130321021303210218482b6869482412130) = box9517_5_gram5_run0 :=
  box9517_5_gram5_run0_eq

private def box9517_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_5_gram5_run0 0 0 5 6 (65738790323292) false).map Grid.toRows)
private def box9517_5_gram5_left : Option (Grid 12) := box9517_5_gram5_leftRows.map Grid.ofRows
private theorem box9517_5_gram5_left_eq : splitChild? row9517Orientation.signs box9517_5_gram5_run0 0 0 5 6 (65738790323292) false = box9517_5_gram5_left := by decide +kernel

private def box9517_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_5_gram5_run0 0 0 5 6 (65738790323292) true).map Grid.toRows)
private def box9517_5_gram5_right : Option (Grid 12) := box9517_5_gram5_rightRows.map Grid.ofRows
private theorem box9517_5_gram5_right_eq : splitChild? row9517Orientation.signs box9517_5_gram5_run0 0 0 5 6 (65738790323292) true = box9517_5_gram5_right := by decide +kernel

private def box9517_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram5_left.bind (run row9517Orientation.signs 32 0x428082b9928585b28240824121303210218482412130321082b985b69265218465b282412130321082b9b2659265218465b2824121303210b265218465b2824121303210b265218465b2824121303210b265218465b2824121303210b2652184824121303210))).map Grid.toRows)
private def box9517_5_gram6_run0 : Option (Grid 12) := box9517_5_gram6_run0Rows.map Grid.ofRows
private theorem box9517_5_gram6_run0_eq : (box9517_5_gram5_left.bind (run row9517Orientation.signs 32 0x428082b9928585b28240824121303210218482412130321082b985b69265218465b282412130321082b9b2659265218465b2824121303210b265218465b2824121303210b265218465b2824121303210b265218465b2824121303210b2652184824121303210)) = box9517_5_gram6_run0 := by decide +kernel

private def box9517_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram6_run0.bind (run row9517Orientation.signs 19 0x428082b9928585b28240824121303210218482412130321082b985b69265218465b282412130))).map Grid.toRows)
private def box9517_5_gram6_run32 : Option (Grid 12) := box9517_5_gram6_run32Rows.map Grid.ofRows
private theorem box9517_5_gram6_run32_eq : (box9517_5_gram6_run0.bind (run row9517Orientation.signs 19 0x428082b9928585b28240824121303210218482412130321082b985b69265218465b282412130)) = box9517_5_gram6_run32 := by decide +kernel

private theorem box9517_5_gram6_run : box9517_5_gram5_left.bind (run row9517Orientation.signs 51 0x428082b9928585b28240824121303210218482412130321082b985b69265218465b282412130321082b9b2659265218465b2824121303210b265218465b2824121303210b265218465b2824121303210b265218465b2824121303210b2652184824121303210) = box9517_5_gram6_run32 :=
  run_from_eq row9517Orientation.signs 32 19 0x428082b9928585b28240824121303210218482412130321082b985b69265218465b282412130321082b9b2659265218465b2824121303210b265218465b2824121303210b265218465b2824121303210b265218465b2824121303210b2652184824121303210 box9517_5_gram6_run0_eq (box9517_5_gram6_run32_eq)

def box9517_5_gram6 : Tree 12 := .close 51 0x428082b9928585b28240824121303210218482412130321082b985b69265218465b282412130321082b9b2659265218465b2824121303210b265218465b2824121303210b265218465b2824121303210b265218465b2824121303210b2652184824121303210
private theorem box9517_5_gram6_checked : box9517_5_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box9517_5_gram6_run (by decide +kernel)

private def box9517_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram5_right.bind (run row9517Orientation.signs 32 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210))).map Grid.toRows)
private def box9517_5_gram7_run0 : Option (Grid 12) := box9517_5_gram7_run0Rows.map Grid.ofRows
private theorem box9517_5_gram7_run0_eq : (box9517_5_gram5_right.bind (run row9517Orientation.signs 32 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210)) = box9517_5_gram7_run0 := by decide +kernel

private def box9517_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram7_run0.bind (run row9517Orientation.signs 12 0x218482412130321021848241213032102184824121303210))).map Grid.toRows)
private def box9517_5_gram7_run32 : Option (Grid 12) := box9517_5_gram7_run32Rows.map Grid.ofRows
private theorem box9517_5_gram7_run32_eq : (box9517_5_gram7_run0.bind (run row9517Orientation.signs 12 0x218482412130321021848241213032102184824121303210)) = box9517_5_gram7_run32 := by decide +kernel

private theorem box9517_5_gram7_run : box9517_5_gram5_right.bind (run row9517Orientation.signs 44 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210) = box9517_5_gram7_run32 :=
  run_from_eq row9517Orientation.signs 32 12 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210 box9517_5_gram7_run0_eq (box9517_5_gram7_run32_eq)

private def box9517_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_5_gram7_run32 0 0 6 9 (-69132184190017) false).map Grid.toRows)
private def box9517_5_gram7_left : Option (Grid 12) := box9517_5_gram7_leftRows.map Grid.ofRows
private theorem box9517_5_gram7_left_eq : splitChild? row9517Orientation.signs box9517_5_gram7_run32 0 0 6 9 (-69132184190017) false = box9517_5_gram7_left := by decide +kernel

private def box9517_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_5_gram7_run32 0 0 6 9 (-69132184190017) true).map Grid.toRows)
private def box9517_5_gram7_right : Option (Grid 12) := box9517_5_gram7_rightRows.map Grid.ofRows
private theorem box9517_5_gram7_right_eq : splitChild? row9517Orientation.signs box9517_5_gram7_run32 0 0 6 9 (-69132184190017) true = box9517_5_gram7_right := by decide +kernel

private def box9517_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram7_left.bind (run row9517Orientation.signs 17 0x42808240804282412130321082b68196218482412130321086b92184824121303210))).map Grid.toRows)
private def box9517_5_gram8_run0 : Option (Grid 12) := box9517_5_gram8_run0Rows.map Grid.ofRows
private theorem box9517_5_gram8_run0_eq : (box9517_5_gram7_left.bind (run row9517Orientation.signs 17 0x42808240804282412130321082b68196218482412130321086b92184824121303210)) = box9517_5_gram8_run0 := by decide +kernel

private theorem box9517_5_gram8_run : box9517_5_gram7_left.bind (run row9517Orientation.signs 17 0x42808240804282412130321082b68196218482412130321086b92184824121303210) = box9517_5_gram8_run0 :=
  box9517_5_gram8_run0_eq

def box9517_5_gram8 : Tree 12 := .close 17 0x42808240804282412130321082b68196218482412130321086b92184824121303210
private theorem box9517_5_gram8_checked : box9517_5_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box9517_5_gram8_run (by decide +kernel)

private def box9517_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram7_right.bind (run row9517Orientation.signs 11 0x21b6b196b986b186619496849184986486b986949164))).map Grid.toRows)
private def box9517_5_gram9_run0 : Option (Grid 12) := box9517_5_gram9_run0Rows.map Grid.ofRows
private theorem box9517_5_gram9_run0_eq : (box9517_5_gram7_right.bind (run row9517Orientation.signs 11 0x21b6b196b986b186619496849184986486b986949164)) = box9517_5_gram9_run0 := by decide +kernel

private theorem box9517_5_gram9_run : box9517_5_gram7_right.bind (run row9517Orientation.signs 11 0x21b6b196b986b186619496849184986486b986949164) = box9517_5_gram9_run0 :=
  box9517_5_gram9_run0_eq

def box9517_5_gram9 : Tree 12 := .close 11 0x21b6b196b986b186619496849184986486b986949164
private theorem box9517_5_gram9_checked : box9517_5_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box9517_5_gram9_run (by decide +kernel)

def box9517_5_gram7 : Tree 12 := .split 44 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210 6 9 (-69132184190017) box9517_5_gram8 box9517_5_gram9
private theorem box9517_5_gram7_checked : box9517_5_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box9517_5_gram7_run box9517_5_gram7_left_eq box9517_5_gram7_right_eq box9517_5_gram8_checked box9517_5_gram9_checked

def box9517_5_gram5 : Tree 12 := .split 19 0x21848241213032102184824121303210218482412130321021303210218482b6869482412130 5 6 (65738790323292) box9517_5_gram6 box9517_5_gram7
private theorem box9517_5_gram5_checked : box9517_5_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box9517_5_gram5_run box9517_5_gram5_left_eq box9517_5_gram5_right_eq box9517_5_gram6_checked box9517_5_gram7_checked

def box9517_5_gram1 : Tree 12 := .split 16 0x814343104031438043104031438032404310403143804310b265403143804310 6 9 (-114756288986715) box9517_5_gram2 box9517_5_gram5
private theorem box9517_5_gram1_checked : box9517_5_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_5_gram1_run box9517_5_gram1_left_eq box9517_5_gram1_right_eq box9517_5_gram2_checked box9517_5_gram5_checked

private def box9517_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram0_right.bind (run row9517Orientation.signs 32 0x8065608450848564865480545463408253625062605240518241603154802150854065b85187508785b682b686b5708587648654635454635163814353625062603185403240b2a985b686546354925454635362506260314031438085403240213043106354546353625062403143803240608486546354546353624031438032404310ba75635454635362634265717561403143803240431074655164403143804310))).map Grid.toRows)
private def box9517_5_gram10_run0 : Option (Grid 12) := box9517_5_gram10_run0Rows.map Grid.ofRows
private theorem box9517_5_gram10_run0_eq : (box9517_5_gram0_right.bind (run row9517Orientation.signs 32 0x8065608450848564865480545463408253625062605240518241603154802150854065b85187508785b682b686b5708587648654635454635163814353625062603185403240b2a985b686546354925454635362506260314031438085403240213043106354546353625062403143803240608486546354546353624031438032404310ba75635454635362634265717561403143803240431074655164403143804310)) = box9517_5_gram10_run0 := by decide +kernel

private def box9517_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram10_run0.bind (run row9517Orientation.signs 32 0x8065608450848564865480545463408253625062605240518241603154802150854065b85187508785b682b686b5708587648654635454635163814353625062603185403240b2a985b68654635492545463536250626031403143808540324021304310))).map Grid.toRows)
private def box9517_5_gram10_run32 : Option (Grid 12) := box9517_5_gram10_run32Rows.map Grid.ofRows
private theorem box9517_5_gram10_run32_eq : (box9517_5_gram10_run0.bind (run row9517Orientation.signs 32 0x8065608450848564865480545463408253625062605240518241603154802150854065b85187508785b682b686b5708587648654635454635163814353625062603185403240b2a985b68654635492545463536250626031403143808540324021304310)) = box9517_5_gram10_run32 := by decide +kernel

private def box9517_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_5_gram10_run32.bind (run row9517Orientation.signs 18 0x8065608450848564865480545463408253625062605240518241603154802150854065b8))).map Grid.toRows)
private def box9517_5_gram10_run64 : Option (Grid 12) := box9517_5_gram10_run64Rows.map Grid.ofRows
private theorem box9517_5_gram10_run64_eq : (box9517_5_gram10_run32.bind (run row9517Orientation.signs 18 0x8065608450848564865480545463408253625062605240518241603154802150854065b8)) = box9517_5_gram10_run64 := by decide +kernel

private theorem box9517_5_gram10_run : box9517_5_gram0_right.bind (run row9517Orientation.signs 82 0x8065608450848564865480545463408253625062605240518241603154802150854065b85187508785b682b686b5708587648654635454635163814353625062603185403240b2a985b686546354925454635362506260314031438085403240213043106354546353625062403143803240608486546354546353624031438032404310ba75635454635362634265717561403143803240431074655164403143804310) = box9517_5_gram10_run64 :=
  run_from_eq row9517Orientation.signs 32 50 0x8065608450848564865480545463408253625062605240518241603154802150854065b85187508785b682b686b5708587648654635454635163814353625062603185403240b2a985b686546354925454635362506260314031438085403240213043106354546353625062403143803240608486546354546353624031438032404310ba75635454635362634265717561403143803240431074655164403143804310 box9517_5_gram10_run0_eq (run_from_eq row9517Orientation.signs 32 18 0x8065608450848564865480545463408253625062605240518241603154802150854065b85187508785b682b686b5708587648654635454635163814353625062603185403240b2a985b68654635492545463536250626031403143808540324021304310 box9517_5_gram10_run32_eq (box9517_5_gram10_run64_eq))

def box9517_5_gram10 : Tree 12 := .close 82 0x8065608450848564865480545463408253625062605240518241603154802150854065b85187508785b682b686b5708587648654635454635163814353625062603185403240b2a985b686546354925454635362506260314031438085403240213043106354546353625062403143803240608486546354546353624031438032404310ba75635454635362634265717561403143803240431074655164403143804310
private theorem box9517_5_gram10_checked : box9517_5_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box9517_5_gram10_run (by decide +kernel)

def box9517_5_gram0 : Tree 12 := .split 27 0x4031438043104031438043104031438043104031438043104031438040314310403143804310321092ba97a5ba754021214075ba85b7 5 6 (112494026408898) box9517_5_gram1 box9517_5_gram10
private theorem box9517_5_gram0_checked : box9517_5_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_5_start = true :=
  Tree.checkToFrom_split_eq box9517_5_gram0_run box9517_5_gram0_left_eq box9517_5_gram0_right_eq box9517_5_gram1_checked box9517_5_gram10_checked

def box9517_5 : CoherenceTree 12 := .box box9517_5_gram0

theorem box9517_5_checked : box9517_5.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box9517_5_gram0)
    box9517_5_start_eq box9517_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
