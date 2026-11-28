module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27087_8_start : Option (Grid 12) := box27087_8_startRows.map Grid.ofRows
private theorem box27087_8_start_eq : (some (angleStart row27087Pattern row27087Cuts (206743370393976, 207112806300908))) = box27087_8_start := by decide +kernel

private def box27087_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_start.bind (run row27087Orientation.signs 8 0xa253321021505021a043615280919041))).map Grid.toRows)
private def box27087_8_gram0_run0 : Option (Grid 12) := box27087_8_gram0_run0Rows.map Grid.ofRows
private theorem box27087_8_gram0_run0_eq : (box27087_8_start.bind (run row27087Orientation.signs 8 0xa253321021505021a043615280919041)) = box27087_8_gram0_run0 := by decide +kernel

private theorem box27087_8_gram0_run : box27087_8_start.bind (run row27087Orientation.signs 8 0xa253321021505021a043615280919041) = box27087_8_gram0_run0 :=
  box27087_8_gram0_run0_eq

private def box27087_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram0_run0 0 0 3 7 (114671920349500) false).map Grid.toRows)
private def box27087_8_gram0_left : Option (Grid 12) := box27087_8_gram0_leftRows.map Grid.ofRows
private theorem box27087_8_gram0_left_eq : splitChild? row27087Orientation.signs box27087_8_gram0_run0 0 0 3 7 (114671920349500) false = box27087_8_gram0_left := by decide +kernel

private def box27087_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram0_run0 0 0 3 7 (114671920349500) true).map Grid.toRows)
private def box27087_8_gram0_right : Option (Grid 12) := box27087_8_gram0_rightRows.map Grid.ofRows
private theorem box27087_8_gram0_right_eq : splitChild? row27087Orientation.signs box27087_8_gram0_run0 0 0 3 7 (114671920349500) true = box27087_8_gram0_right := by decide +kernel

private theorem box27087_8_gram1_run : box27087_8_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_8_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_8_gram0_left

private def box27087_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram0_left 0 0 0 7 (109746076732428) false).map Grid.toRows)
private def box27087_8_gram1_left : Option (Grid 12) := box27087_8_gram1_leftRows.map Grid.ofRows
private theorem box27087_8_gram1_left_eq : splitChild? row27087Orientation.signs box27087_8_gram0_left 0 0 0 7 (109746076732428) false = box27087_8_gram1_left := by decide +kernel

private def box27087_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram0_left 0 0 0 7 (109746076732428) true).map Grid.toRows)
private def box27087_8_gram1_right : Option (Grid 12) := box27087_8_gram1_rightRows.map Grid.ofRows
private theorem box27087_8_gram1_right_eq : splitChild? row27087Orientation.signs box27087_8_gram0_left 0 0 0 7 (109746076732428) true = box27087_8_gram1_right := by decide +kernel

private theorem box27087_8_gram2_run : box27087_8_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_8_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_8_gram1_left

private def box27087_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram1_left 0 0 3 7 (68451477373796) false).map Grid.toRows)
private def box27087_8_gram2_left : Option (Grid 12) := box27087_8_gram2_leftRows.map Grid.ofRows
private theorem box27087_8_gram2_left_eq : splitChild? row27087Orientation.signs box27087_8_gram1_left 0 0 3 7 (68451477373796) false = box27087_8_gram2_left := by decide +kernel

private def box27087_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram1_left 0 0 3 7 (68451477373796) true).map Grid.toRows)
private def box27087_8_gram2_right : Option (Grid 12) := box27087_8_gram2_rightRows.map Grid.ofRows
private theorem box27087_8_gram2_right_eq : splitChild? row27087Orientation.signs box27087_8_gram1_left 0 0 3 7 (68451477373796) true = box27087_8_gram2_right := by decide +kernel

private def box27087_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram2_left.bind (run row27087Orientation.signs 14 0x54a2a532542142302130321032a7a273a25342314230213032a7a573))).map Grid.toRows)
private def box27087_8_gram3_run0 : Option (Grid 12) := box27087_8_gram3_run0Rows.map Grid.ofRows
private theorem box27087_8_gram3_run0_eq : (box27087_8_gram2_left.bind (run row27087Orientation.signs 14 0x54a2a532542142302130321032a7a273a25342314230213032a7a573)) = box27087_8_gram3_run0 := by decide +kernel

private theorem box27087_8_gram3_run : box27087_8_gram2_left.bind (run row27087Orientation.signs 14 0x54a2a532542142302130321032a7a273a25342314230213032a7a573) = box27087_8_gram3_run0 :=
  box27087_8_gram3_run0_eq

def box27087_8_gram3 : Tree 12 := .close 14 0x54a2a532542142302130321032a7a273a25342314230213032a7a573
private theorem box27087_8_gram3_checked : box27087_8_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_8_gram3_run (by decide +kernel)

private def box27087_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram2_right.bind (run row27087Orientation.signs 5 0x4210a2532130a5733270))).map Grid.toRows)
private def box27087_8_gram4_run0 : Option (Grid 12) := box27087_8_gram4_run0Rows.map Grid.ofRows
private theorem box27087_8_gram4_run0_eq : (box27087_8_gram2_right.bind (run row27087Orientation.signs 5 0x4210a2532130a5733270)) = box27087_8_gram4_run0 := by decide +kernel

private theorem box27087_8_gram4_run : box27087_8_gram2_right.bind (run row27087Orientation.signs 5 0x4210a2532130a5733270) = box27087_8_gram4_run0 :=
  box27087_8_gram4_run0_eq

private def box27087_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram4_run0 0 0 0 7 (65988555565260) false).map Grid.toRows)
private def box27087_8_gram4_left : Option (Grid 12) := box27087_8_gram4_leftRows.map Grid.ofRows
private theorem box27087_8_gram4_left_eq : splitChild? row27087Orientation.signs box27087_8_gram4_run0 0 0 0 7 (65988555565260) false = box27087_8_gram4_left := by decide +kernel

private def box27087_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram4_run0 0 0 0 7 (65988555565260) true).map Grid.toRows)
private def box27087_8_gram4_right : Option (Grid 12) := box27087_8_gram4_rightRows.map Grid.ofRows
private theorem box27087_8_gram4_right_eq : splitChild? row27087Orientation.signs box27087_8_gram4_run0 0 0 0 7 (65988555565260) true = box27087_8_gram4_right := by decide +kernel

private def box27087_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270))).map Grid.toRows)
private def box27087_8_gram5_run0 : Option (Grid 12) := box27087_8_gram5_run0Rows.map Grid.ofRows
private theorem box27087_8_gram5_run0_eq : (box27087_8_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270)) = box27087_8_gram5_run0 := by decide +kernel

private theorem box27087_8_gram5_run : box27087_8_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270) = box27087_8_gram5_run0 :=
  box27087_8_gram5_run0_eq

def box27087_8_gram5 : Tree 12 := .close 9 0xa073a043a372a07270327320321021303270
private theorem box27087_8_gram5_checked : box27087_8_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_8_gram5_run (by decide +kernel)

private def box27087_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram4_right.bind (run row27087Orientation.signs 9 0x32109240a1302130a0724231327097407430))).map Grid.toRows)
private def box27087_8_gram6_run0 : Option (Grid 12) := box27087_8_gram6_run0Rows.map Grid.ofRows
private theorem box27087_8_gram6_run0_eq : (box27087_8_gram4_right.bind (run row27087Orientation.signs 9 0x32109240a1302130a0724231327097407430)) = box27087_8_gram6_run0 := by decide +kernel

private theorem box27087_8_gram6_run : box27087_8_gram4_right.bind (run row27087Orientation.signs 9 0x32109240a1302130a0724231327097407430) = box27087_8_gram6_run0 :=
  box27087_8_gram6_run0_eq

private def box27087_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram6_run0 0 0 3 7 (91561698861648) false).map Grid.toRows)
private def box27087_8_gram6_left : Option (Grid 12) := box27087_8_gram6_leftRows.map Grid.ofRows
private theorem box27087_8_gram6_left_eq : splitChild? row27087Orientation.signs box27087_8_gram6_run0 0 0 3 7 (91561698861648) false = box27087_8_gram6_left := by decide +kernel

private def box27087_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram6_run0 0 0 3 7 (91561698861648) true).map Grid.toRows)
private def box27087_8_gram6_right : Option (Grid 12) := box27087_8_gram6_rightRows.map Grid.ofRows
private theorem box27087_8_gram6_right_eq : splitChild? row27087Orientation.signs box27087_8_gram6_run0 0 0 3 7 (91561698861648) true = box27087_8_gram6_right := by decide +kernel

private def box27087_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430))).map Grid.toRows)
private def box27087_8_gram7_run0 : Option (Grid 12) := box27087_8_gram7_run0Rows.map Grid.ofRows
private theorem box27087_8_gram7_run0_eq : (box27087_8_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430)) = box27087_8_gram7_run0 := by decide +kernel

private theorem box27087_8_gram7_run : box27087_8_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430) = box27087_8_gram7_run0 :=
  box27087_8_gram7_run0_eq

def box27087_8_gram7 : Tree 12 := .close 3 0x70a4a0737430
private theorem box27087_8_gram7_checked : box27087_8_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27087_8_gram7_run (by decide +kernel)

private def box27087_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram6_right.bind (run row27087Orientation.signs 32 0x8194847391628132829192819261962174a061a88273a143a043a372916261529681928196718621321061a852a792b6b2a6a573a2738273ba53a3727642a532813242318621532121308620321061a886a7a273827376a260525041542121303210a273a253b35242312130321032a7a253814380439781a530213032108473502184a074a0a1402130a0738073827132707130))).map Grid.toRows)
private def box27087_8_gram8_run0 : Option (Grid 12) := box27087_8_gram8_run0Rows.map Grid.ofRows
private theorem box27087_8_gram8_run0_eq : (box27087_8_gram6_right.bind (run row27087Orientation.signs 32 0x8194847391628132829192819261962174a061a88273a143a043a372916261529681928196718621321061a852a792b6b2a6a573a2738273ba53a3727642a532813242318621532121308620321061a886a7a273827376a260525041542121303210a273a253b35242312130321032a7a253814380439781a530213032108473502184a074a0a1402130a0738073827132707130)) = box27087_8_gram8_run0 := by decide +kernel

private def box27087_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram8_run0.bind (run row27087Orientation.signs 32 0x8194847391628132829192819261962174a061a88273a143a043a372916261529681928196718621321061a852a792b6b2a6a573a2738273ba53a3727642a532813242318621532121308620321061a886a7a273))).map Grid.toRows)
private def box27087_8_gram8_run32 : Option (Grid 12) := box27087_8_gram8_run32Rows.map Grid.ofRows
private theorem box27087_8_gram8_run32_eq : (box27087_8_gram8_run0.bind (run row27087Orientation.signs 32 0x8194847391628132829192819261962174a061a88273a143a043a372916261529681928196718621321061a852a792b6b2a6a573a2738273ba53a3727642a532813242318621532121308620321061a886a7a273)) = box27087_8_gram8_run32 := by decide +kernel

private def box27087_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram8_run32.bind (run row27087Orientation.signs 10 0x8194847391628132829192819261962174a061a8))).map Grid.toRows)
private def box27087_8_gram8_run64 : Option (Grid 12) := box27087_8_gram8_run64Rows.map Grid.ofRows
private theorem box27087_8_gram8_run64_eq : (box27087_8_gram8_run32.bind (run row27087Orientation.signs 10 0x8194847391628132829192819261962174a061a8)) = box27087_8_gram8_run64 := by decide +kernel

private theorem box27087_8_gram8_run : box27087_8_gram6_right.bind (run row27087Orientation.signs 74 0x8194847391628132829192819261962174a061a88273a143a043a372916261529681928196718621321061a852a792b6b2a6a573a2738273ba53a3727642a532813242318621532121308620321061a886a7a273827376a260525041542121303210a273a253b35242312130321032a7a253814380439781a530213032108473502184a074a0a1402130a0738073827132707130) = box27087_8_gram8_run64 :=
  run_from_eq row27087Orientation.signs 32 42 0x8194847391628132829192819261962174a061a88273a143a043a372916261529681928196718621321061a852a792b6b2a6a573a2738273ba53a3727642a532813242318621532121308620321061a886a7a273827376a260525041542121303210a273a253b35242312130321032a7a253814380439781a530213032108473502184a074a0a1402130a0738073827132707130 box27087_8_gram8_run0_eq (run_from_eq row27087Orientation.signs 32 10 0x8194847391628132829192819261962174a061a88273a143a043a372916261529681928196718621321061a852a792b6b2a6a573a2738273ba53a3727642a532813242318621532121308620321061a886a7a273 box27087_8_gram8_run32_eq (box27087_8_gram8_run64_eq))

def box27087_8_gram8 : Tree 12 := .close 74 0x8194847391628132829192819261962174a061a88273a143a043a372916261529681928196718621321061a852a792b6b2a6a573a2738273ba53a3727642a532813242318621532121308620321061a886a7a273827376a260525041542121303210a273a253b35242312130321032a7a253814380439781a530213032108473502184a074a0a1402130a0738073827132707130
private theorem box27087_8_gram8_checked : box27087_8_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27087_8_gram8_run (by decide +kernel)

def box27087_8_gram6 : Tree 12 := .split 9 0x32109240a1302130a0724231327097407430 3 7 (91561698861648) box27087_8_gram7 box27087_8_gram8
private theorem box27087_8_gram6_checked : box27087_8_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27087_8_gram6_run box27087_8_gram6_left_eq box27087_8_gram6_right_eq box27087_8_gram7_checked box27087_8_gram8_checked

def box27087_8_gram4 : Tree 12 := .split 5 0x4210a2532130a5733270 0 7 (65988555565260) box27087_8_gram5 box27087_8_gram6
private theorem box27087_8_gram4_checked : box27087_8_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_8_gram4_run box27087_8_gram4_left_eq box27087_8_gram4_right_eq box27087_8_gram5_checked box27087_8_gram6_checked

def box27087_8_gram2 : Tree 12 := .split 0 0x0 3 7 (68451477373796) box27087_8_gram3 box27087_8_gram4
private theorem box27087_8_gram2_checked : box27087_8_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_8_gram2_run box27087_8_gram2_left_eq box27087_8_gram2_right_eq box27087_8_gram3_checked box27087_8_gram4_checked

private def box27087_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram1_right.bind (run row27087Orientation.signs 4 0x80a3a07270919740))).map Grid.toRows)
private def box27087_8_gram9_run0 : Option (Grid 12) := box27087_8_gram9_run0Rows.map Grid.ofRows
private theorem box27087_8_gram9_run0_eq : (box27087_8_gram1_right.bind (run row27087Orientation.signs 4 0x80a3a07270919740)) = box27087_8_gram9_run0 := by decide +kernel

private theorem box27087_8_gram9_run : box27087_8_gram1_right.bind (run row27087Orientation.signs 4 0x80a3a07270919740) = box27087_8_gram9_run0 :=
  box27087_8_gram9_run0_eq

private def box27087_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram9_run0 0 0 3 7 (68451477373796) false).map Grid.toRows)
private def box27087_8_gram9_left : Option (Grid 12) := box27087_8_gram9_leftRows.map Grid.ofRows
private theorem box27087_8_gram9_left_eq : splitChild? row27087Orientation.signs box27087_8_gram9_run0 0 0 3 7 (68451477373796) false = box27087_8_gram9_left := by decide +kernel

private def box27087_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram9_run0 0 0 3 7 (68451477373796) true).map Grid.toRows)
private def box27087_8_gram9_right : Option (Grid 12) := box27087_8_gram9_rightRows.map Grid.ofRows
private theorem box27087_8_gram9_right_eq : splitChild? row27087Orientation.signs box27087_8_gram9_run0 0 0 3 7 (68451477373796) true = box27087_8_gram9_right := by decide +kernel

private def box27087_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram9_left.bind (run row27087Orientation.signs 10 0x532032a750a770a3a083a5738073a07270917130))).map Grid.toRows)
private def box27087_8_gram10_run0 : Option (Grid 12) := box27087_8_gram10_run0Rows.map Grid.ofRows
private theorem box27087_8_gram10_run0_eq : (box27087_8_gram9_left.bind (run row27087Orientation.signs 10 0x532032a750a770a3a083a5738073a07270917130)) = box27087_8_gram10_run0 := by decide +kernel

private theorem box27087_8_gram10_run : box27087_8_gram9_left.bind (run row27087Orientation.signs 10 0x532032a750a770a3a083a5738073a07270917130) = box27087_8_gram10_run0 :=
  box27087_8_gram10_run0_eq

def box27087_8_gram10 : Tree 12 := .close 10 0x532032a750a770a3a083a5738073a07270917130
private theorem box27087_8_gram10_checked : box27087_8_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box27087_8_gram10_run (by decide +kernel)

private def box27087_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram9_right.bind (run row27087Orientation.signs 7 0xa2533270a5738073709197817130))).map Grid.toRows)
private def box27087_8_gram11_run0 : Option (Grid 12) := box27087_8_gram11_run0Rows.map Grid.ofRows
private theorem box27087_8_gram11_run0_eq : (box27087_8_gram9_right.bind (run row27087Orientation.signs 7 0xa2533270a5738073709197817130)) = box27087_8_gram11_run0 := by decide +kernel

private theorem box27087_8_gram11_run : box27087_8_gram9_right.bind (run row27087Orientation.signs 7 0xa2533270a5738073709197817130) = box27087_8_gram11_run0 :=
  box27087_8_gram11_run0_eq

private def box27087_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram11_run0 0 0 0 7 (151087868991480) false).map Grid.toRows)
private def box27087_8_gram11_left : Option (Grid 12) := box27087_8_gram11_leftRows.map Grid.ofRows
private theorem box27087_8_gram11_left_eq : splitChild? row27087Orientation.signs box27087_8_gram11_run0 0 0 0 7 (151087868991480) false = box27087_8_gram11_left := by decide +kernel

private def box27087_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram11_run0 0 0 0 7 (151087868991480) true).map Grid.toRows)
private def box27087_8_gram11_right : Option (Grid 12) := box27087_8_gram11_rightRows.map Grid.ofRows
private theorem box27087_8_gram11_right_eq : splitChild? row27087Orientation.signs box27087_8_gram11_run0 0 0 0 7 (151087868991480) true = box27087_8_gram11_right := by decide +kernel

private def box27087_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram11_left.bind (run row27087Orientation.signs 14 0xa074a0837081807174808170741071a484a0a140a13080a3a0727430))).map Grid.toRows)
private def box27087_8_gram12_run0 : Option (Grid 12) := box27087_8_gram12_run0Rows.map Grid.ofRows
private theorem box27087_8_gram12_run0_eq : (box27087_8_gram11_left.bind (run row27087Orientation.signs 14 0xa074a0837081807174808170741071a484a0a140a13080a3a0727430)) = box27087_8_gram12_run0 := by decide +kernel

private theorem box27087_8_gram12_run : box27087_8_gram11_left.bind (run row27087Orientation.signs 14 0xa074a0837081807174808170741071a484a0a140a13080a3a0727430) = box27087_8_gram12_run0 :=
  box27087_8_gram12_run0_eq

def box27087_8_gram12 : Tree 12 := .close 14 0xa074a0837081807174808170741071a484a0a140a13080a3a0727430
private theorem box27087_8_gram12_checked : box27087_8_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box27087_8_gram12_run (by decide +kernel)

private def box27087_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram11_right.bind (run row27087Orientation.signs 32 0x4032324142312180827082403240843042a78043423184a074902180827032507410508785a380a342838073a053a0725072a532709197819071827032707130))).map Grid.toRows)
private def box27087_8_gram13_run0 : Option (Grid 12) := box27087_8_gram13_run0Rows.map Grid.ofRows
private theorem box27087_8_gram13_run0_eq : (box27087_8_gram11_right.bind (run row27087Orientation.signs 32 0x4032324142312180827082403240843042a78043423184a074902180827032507410508785a380a342838073a053a0725072a532709197819071827032707130)) = box27087_8_gram13_run0 := by decide +kernel

private theorem box27087_8_gram13_run : box27087_8_gram11_right.bind (run row27087Orientation.signs 32 0x4032324142312180827082403240843042a78043423184a074902180827032507410508785a380a342838073a053a0725072a532709197819071827032707130) = box27087_8_gram13_run0 :=
  box27087_8_gram13_run0_eq

def box27087_8_gram13 : Tree 12 := .close 32 0x4032324142312180827082403240843042a78043423184a074902180827032507410508785a380a342838073a053a0725072a532709197819071827032707130
private theorem box27087_8_gram13_checked : box27087_8_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box27087_8_gram13_run (by decide +kernel)

def box27087_8_gram11 : Tree 12 := .split 7 0xa2533270a5738073709197817130 0 7 (151087868991480) box27087_8_gram12 box27087_8_gram13
private theorem box27087_8_gram11_checked : box27087_8_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27087_8_gram11_run box27087_8_gram11_left_eq box27087_8_gram11_right_eq box27087_8_gram12_checked box27087_8_gram13_checked

def box27087_8_gram9 : Tree 12 := .split 4 0x80a3a07270919740 3 7 (68451477373796) box27087_8_gram10 box27087_8_gram11
private theorem box27087_8_gram9_checked : box27087_8_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_8_gram9_run box27087_8_gram9_left_eq box27087_8_gram9_right_eq box27087_8_gram10_checked box27087_8_gram11_checked

def box27087_8_gram1 : Tree 12 := .split 0 0x0 0 7 (109746076732428) box27087_8_gram2 box27087_8_gram9
private theorem box27087_8_gram1_checked : box27087_8_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_8_gram1_run box27087_8_gram1_left_eq box27087_8_gram1_right_eq box27087_8_gram2_checked box27087_8_gram9_checked

private def box27087_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram0_right.bind (run row27087Orientation.signs 5 0x92414231421021303275))).map Grid.toRows)
private def box27087_8_gram14_run0 : Option (Grid 12) := box27087_8_gram14_run0Rows.map Grid.ofRows
private theorem box27087_8_gram14_run0_eq : (box27087_8_gram0_right.bind (run row27087Orientation.signs 5 0x92414231421021303275)) = box27087_8_gram14_run0 := by decide +kernel

private theorem box27087_8_gram14_run : box27087_8_gram0_right.bind (run row27087Orientation.signs 5 0x92414231421021303275) = box27087_8_gram14_run0 :=
  box27087_8_gram14_run0_eq

private def box27087_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram14_run0 0 0 0 7 (120280148175034) false).map Grid.toRows)
private def box27087_8_gram14_left : Option (Grid 12) := box27087_8_gram14_leftRows.map Grid.ofRows
private theorem box27087_8_gram14_left_eq : splitChild? row27087Orientation.signs box27087_8_gram14_run0 0 0 0 7 (120280148175034) false = box27087_8_gram14_left := by decide +kernel

private def box27087_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram14_run0 0 0 0 7 (120280148175034) true).map Grid.toRows)
private def box27087_8_gram14_right : Option (Grid 12) := box27087_8_gram14_rightRows.map Grid.ofRows
private theorem box27087_8_gram14_right_eq : splitChild? row27087Orientation.signs box27087_8_gram14_run0 0 0 0 7 (120280148175034) true = box27087_8_gram14_right := by decide +kernel

private def box27087_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram14_left.bind (run row27087Orientation.signs 6 0x21303210a253213032103270))).map Grid.toRows)
private def box27087_8_gram15_run0 : Option (Grid 12) := box27087_8_gram15_run0Rows.map Grid.ofRows
private theorem box27087_8_gram15_run0_eq : (box27087_8_gram14_left.bind (run row27087Orientation.signs 6 0x21303210a253213032103270)) = box27087_8_gram15_run0 := by decide +kernel

private theorem box27087_8_gram15_run : box27087_8_gram14_left.bind (run row27087Orientation.signs 6 0x21303210a253213032103270) = box27087_8_gram15_run0 :=
  box27087_8_gram15_run0_eq

private def box27087_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram15_run0 0 0 0 7 (84357347673227) false).map Grid.toRows)
private def box27087_8_gram15_left : Option (Grid 12) := box27087_8_gram15_leftRows.map Grid.ofRows
private theorem box27087_8_gram15_left_eq : splitChild? row27087Orientation.signs box27087_8_gram15_run0 0 0 0 7 (84357347673227) false = box27087_8_gram15_left := by decide +kernel

private def box27087_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram15_run0 0 0 0 7 (84357347673227) true).map Grid.toRows)
private def box27087_8_gram15_right : Option (Grid 12) := box27087_8_gram15_rightRows.map Grid.ofRows
private theorem box27087_8_gram15_right_eq : splitChild? row27087Orientation.signs box27087_8_gram15_run0 0 0 0 7 (84357347673227) true = box27087_8_gram15_right := by decide +kernel

private def box27087_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram15_left.bind (run row27087Orientation.signs 5 0x31203270703232703210))).map Grid.toRows)
private def box27087_8_gram16_run0 : Option (Grid 12) := box27087_8_gram16_run0Rows.map Grid.ofRows
private theorem box27087_8_gram16_run0_eq : (box27087_8_gram15_left.bind (run row27087Orientation.signs 5 0x31203270703232703210)) = box27087_8_gram16_run0 := by decide +kernel

private theorem box27087_8_gram16_run : box27087_8_gram15_left.bind (run row27087Orientation.signs 5 0x31203270703232703210) = box27087_8_gram16_run0 :=
  box27087_8_gram16_run0_eq

def box27087_8_gram16 : Tree 12 := .close 5 0x31203270703232703210
private theorem box27087_8_gram16_checked : box27087_8_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27087_8_gram16_run (by decide +kernel)

private def box27087_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram15_right.bind (run row27087Orientation.signs 19 0x6320321060522130321050a3a041532121303210a174a1302130a07232709740734074307130))).map Grid.toRows)
private def box27087_8_gram17_run0 : Option (Grid 12) := box27087_8_gram17_run0Rows.map Grid.ofRows
private theorem box27087_8_gram17_run0_eq : (box27087_8_gram15_right.bind (run row27087Orientation.signs 19 0x6320321060522130321050a3a041532121303210a174a1302130a07232709740734074307130)) = box27087_8_gram17_run0 := by decide +kernel

private theorem box27087_8_gram17_run : box27087_8_gram15_right.bind (run row27087Orientation.signs 19 0x6320321060522130321050a3a041532121303210a174a1302130a07232709740734074307130) = box27087_8_gram17_run0 :=
  box27087_8_gram17_run0_eq

private def box27087_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram17_run0 0 0 3 7 (137950226829691) false).map Grid.toRows)
private def box27087_8_gram17_left : Option (Grid 12) := box27087_8_gram17_leftRows.map Grid.ofRows
private theorem box27087_8_gram17_left_eq : splitChild? row27087Orientation.signs box27087_8_gram17_run0 0 0 3 7 (137950226829691) false = box27087_8_gram17_left := by decide +kernel

private def box27087_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram17_run0 0 0 3 7 (137950226829691) true).map Grid.toRows)
private def box27087_8_gram17_right : Option (Grid 12) := box27087_8_gram17_rightRows.map Grid.ofRows
private theorem box27087_8_gram17_right_eq : splitChild? row27087Orientation.signs box27087_8_gram17_run0 0 0 3 7 (137950226829691) true = box27087_8_gram17_right := by decide +kernel

private def box27087_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram17_left.bind (run row27087Orientation.signs 12 0xa041a17484a074a0a140a0418620a17482738073827174a0))).map Grid.toRows)
private def box27087_8_gram18_run0 : Option (Grid 12) := box27087_8_gram18_run0Rows.map Grid.ofRows
private theorem box27087_8_gram18_run0_eq : (box27087_8_gram17_left.bind (run row27087Orientation.signs 12 0xa041a17484a074a0a140a0418620a17482738073827174a0)) = box27087_8_gram18_run0 := by decide +kernel

private theorem box27087_8_gram18_run : box27087_8_gram17_left.bind (run row27087Orientation.signs 12 0xa041a17484a074a0a140a0418620a17482738073827174a0) = box27087_8_gram18_run0 :=
  box27087_8_gram18_run0_eq

private def box27087_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram18_run0 0 0 0 7 (102318747924130) false).map Grid.toRows)
private def box27087_8_gram18_left : Option (Grid 12) := box27087_8_gram18_leftRows.map Grid.ofRows
private theorem box27087_8_gram18_left_eq : splitChild? row27087Orientation.signs box27087_8_gram18_run0 0 0 0 7 (102318747924130) false = box27087_8_gram18_left := by decide +kernel

private def box27087_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram18_run0 0 0 0 7 (102318747924130) true).map Grid.toRows)
private def box27087_8_gram18_right : Option (Grid 12) := box27087_8_gram18_rightRows.map Grid.ofRows
private theorem box27087_8_gram18_right_eq : splitChild? row27087Orientation.signs box27087_8_gram18_run0 0 0 0 7 (102318747924130) true = box27087_8_gram18_right := by decide +kernel

private def box27087_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram18_left.bind (run row27087Orientation.signs 22 0x81628691962186a02130321061a89281967186217621a140213061a88273814376a2a07297818470a2703270))).map Grid.toRows)
private def box27087_8_gram19_run0 : Option (Grid 12) := box27087_8_gram19_run0Rows.map Grid.ofRows
private theorem box27087_8_gram19_run0_eq : (box27087_8_gram18_left.bind (run row27087Orientation.signs 22 0x81628691962186a02130321061a89281967186217621a140213061a88273814376a2a07297818470a2703270)) = box27087_8_gram19_run0 := by decide +kernel

private theorem box27087_8_gram19_run : box27087_8_gram18_left.bind (run row27087Orientation.signs 22 0x81628691962186a02130321061a89281967186217621a140213061a88273814376a2a07297818470a2703270) = box27087_8_gram19_run0 :=
  box27087_8_gram19_run0_eq

def box27087_8_gram19 : Tree 12 := .close 22 0x81628691962186a02130321061a89281967186217621a140213061a88273814376a2a07297818470a2703270
private theorem box27087_8_gram19_checked : box27087_8_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box27087_8_gram19_run (by decide +kernel)

private def box27087_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram18_right.bind (run row27087Orientation.signs 31 0xa0646472607274627642769197816471762174a0427061a842a78143a041862184a074a08270a140213061a8a17480738143a072827174a0847032707130))).map Grid.toRows)
private def box27087_8_gram20_run0 : Option (Grid 12) := box27087_8_gram20_run0Rows.map Grid.ofRows
private theorem box27087_8_gram20_run0_eq : (box27087_8_gram18_right.bind (run row27087Orientation.signs 31 0xa0646472607274627642769197816471762174a0427061a842a78143a041862184a074a08270a140213061a8a17480738143a072827174a0847032707130)) = box27087_8_gram20_run0 := by decide +kernel

private theorem box27087_8_gram20_run : box27087_8_gram18_right.bind (run row27087Orientation.signs 31 0xa0646472607274627642769197816471762174a0427061a842a78143a041862184a074a08270a140213061a8a17480738143a072827174a0847032707130) = box27087_8_gram20_run0 :=
  box27087_8_gram20_run0_eq

def box27087_8_gram20 : Tree 12 := .close 31 0xa0646472607274627642769197816471762174a0427061a842a78143a041862184a074a08270a140213061a8a17480738143a072827174a0847032707130
private theorem box27087_8_gram20_checked : box27087_8_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box27087_8_gram20_run (by decide +kernel)

def box27087_8_gram18 : Tree 12 := .split 12 0xa041a17484a074a0a140a0418620a17482738073827174a0 0 7 (102318747924130) box27087_8_gram19 box27087_8_gram20
private theorem box27087_8_gram18_checked : box27087_8_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box27087_8_gram18_run box27087_8_gram18_left_eq box27087_8_gram18_right_eq box27087_8_gram19_checked box27087_8_gram20_checked

private def box27087_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram17_right.bind (run row27087Orientation.signs 24 0x916261529281967176217130213061a792b63275b265917465a3a5738273527376537043537263529781327074307130))).map Grid.toRows)
private def box27087_8_gram21_run0 : Option (Grid 12) := box27087_8_gram21_run0Rows.map Grid.ofRows
private theorem box27087_8_gram21_run0_eq : (box27087_8_gram17_right.bind (run row27087Orientation.signs 24 0x916261529281967176217130213061a792b63275b265917465a3a5738273527376537043537263529781327074307130)) = box27087_8_gram21_run0 := by decide +kernel

private theorem box27087_8_gram21_run : box27087_8_gram17_right.bind (run row27087Orientation.signs 24 0x916261529281967176217130213061a792b63275b265917465a3a5738273527376537043537263529781327074307130) = box27087_8_gram21_run0 :=
  box27087_8_gram21_run0_eq

def box27087_8_gram21 : Tree 12 := .close 24 0x916261529281967176217130213061a792b63275b265917465a3a5738273527376537043537263529781327074307130
private theorem box27087_8_gram21_checked : box27087_8_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box27087_8_gram21_run (by decide +kernel)

def box27087_8_gram17 : Tree 12 := .split 19 0x6320321060522130321050a3a041532121303210a174a1302130a07232709740734074307130 3 7 (137950226829691) box27087_8_gram18 box27087_8_gram21
private theorem box27087_8_gram17_checked : box27087_8_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box27087_8_gram17_run box27087_8_gram17_left_eq box27087_8_gram17_right_eq box27087_8_gram18_checked box27087_8_gram21_checked

def box27087_8_gram15 : Tree 12 := .split 6 0x21303210a253213032103270 0 7 (84357347673227) box27087_8_gram16 box27087_8_gram17
private theorem box27087_8_gram15_checked : box27087_8_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box27087_8_gram15_run box27087_8_gram15_left_eq box27087_8_gram15_right_eq box27087_8_gram16_checked box27087_8_gram17_checked

private def box27087_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram14_right.bind (run row27087Orientation.signs 5 0x60727091807197407130))).map Grid.toRows)
private def box27087_8_gram22_run0 : Option (Grid 12) := box27087_8_gram22_run0Rows.map Grid.ofRows
private theorem box27087_8_gram22_run0_eq : (box27087_8_gram14_right.bind (run row27087Orientation.signs 5 0x60727091807197407130)) = box27087_8_gram22_run0 := by decide +kernel

private theorem box27087_8_gram22_run : box27087_8_gram14_right.bind (run row27087Orientation.signs 5 0x60727091807197407130) = box27087_8_gram22_run0 :=
  box27087_8_gram22_run0_eq

private def box27087_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram22_run0 0 0 0 7 (155247636020860) false).map Grid.toRows)
private def box27087_8_gram22_left : Option (Grid 12) := box27087_8_gram22_leftRows.map Grid.ofRows
private theorem box27087_8_gram22_left_eq : splitChild? row27087Orientation.signs box27087_8_gram22_run0 0 0 0 7 (155247636020860) false = box27087_8_gram22_left := by decide +kernel

private def box27087_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram22_run0 0 0 0 7 (155247636020860) true).map Grid.toRows)
private def box27087_8_gram22_right : Option (Grid 12) := box27087_8_gram22_rightRows.map Grid.ofRows
private theorem box27087_8_gram22_right_eq : splitChild? row27087Orientation.signs box27087_8_gram22_run0 0 0 0 7 (155247636020860) true = box27087_8_gram22_right := by decide +kernel

private def box27087_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram22_left.bind (run row27087Orientation.signs 32 0xa2538043a072a04184a03210a174a253804384a074a021808270a041a1748043a07284a074a03210a25354a1a041a140a530a1305087a17480a3a07274307130))).map Grid.toRows)
private def box27087_8_gram23_run0 : Option (Grid 12) := box27087_8_gram23_run0Rows.map Grid.ofRows
private theorem box27087_8_gram23_run0_eq : (box27087_8_gram22_left.bind (run row27087Orientation.signs 32 0xa2538043a072a04184a03210a174a253804384a074a021808270a041a1748043a07284a074a03210a25354a1a041a140a530a1305087a17480a3a07274307130)) = box27087_8_gram23_run0 := by decide +kernel

private theorem box27087_8_gram23_run : box27087_8_gram22_left.bind (run row27087Orientation.signs 32 0xa2538043a072a04184a03210a174a253804384a074a021808270a041a1748043a07284a074a03210a25354a1a041a140a530a1305087a17480a3a07274307130) = box27087_8_gram23_run0 :=
  box27087_8_gram23_run0_eq

private def box27087_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram23_run0 0 0 3 7 (142065195606136) false).map Grid.toRows)
private def box27087_8_gram23_left : Option (Grid 12) := box27087_8_gram23_leftRows.map Grid.ofRows
private theorem box27087_8_gram23_left_eq : splitChild? row27087Orientation.signs box27087_8_gram23_run0 0 0 3 7 (142065195606136) false = box27087_8_gram23_left := by decide +kernel

private def box27087_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_8_gram23_run0 0 0 3 7 (142065195606136) true).map Grid.toRows)
private def box27087_8_gram23_right : Option (Grid 12) := box27087_8_gram23_rightRows.map Grid.ofRows
private theorem box27087_8_gram23_right_eq : splitChild? row27087Orientation.signs box27087_8_gram23_run0 0 0 3 7 (142065195606136) true = box27087_8_gram23_right := by decide +kernel

private def box27087_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram23_left.bind (run row27087Orientation.signs 32 0x60a46072769197816471762161a8862121808270862061a776538143804360525341504184a054a082706350a14084306320541065a38043a07260525341a041504184a054a0632054105087a1748073a2538043a0726052a571504184a074a03270a140))).map Grid.toRows)
private def box27087_8_gram24_run0 : Option (Grid 12) := box27087_8_gram24_run0Rows.map Grid.ofRows
private theorem box27087_8_gram24_run0_eq : (box27087_8_gram23_left.bind (run row27087Orientation.signs 32 0x60a46072769197816471762161a8862121808270862061a776538143804360525341504184a054a082706350a14084306320541065a38043a07260525341a041504184a054a0632054105087a1748073a2538043a0726052a571504184a074a03270a140)) = box27087_8_gram24_run0 := by decide +kernel

private def box27087_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram24_run0.bind (run row27087Orientation.signs 18 0x60a46072769197816471762161a8862121808270862061a7765381438043605253415041))).map Grid.toRows)
private def box27087_8_gram24_run32 : Option (Grid 12) := box27087_8_gram24_run32Rows.map Grid.ofRows
private theorem box27087_8_gram24_run32_eq : (box27087_8_gram24_run0.bind (run row27087Orientation.signs 18 0x60a46072769197816471762161a8862121808270862061a7765381438043605253415041)) = box27087_8_gram24_run32 := by decide +kernel

private theorem box27087_8_gram24_run : box27087_8_gram23_left.bind (run row27087Orientation.signs 50 0x60a46072769197816471762161a8862121808270862061a776538143804360525341504184a054a082706350a14084306320541065a38043a07260525341a041504184a054a0632054105087a1748073a2538043a0726052a571504184a074a03270a140) = box27087_8_gram24_run32 :=
  run_from_eq row27087Orientation.signs 32 18 0x60a46072769197816471762161a8862121808270862061a776538143804360525341504184a054a082706350a14084306320541065a38043a07260525341a041504184a054a0632054105087a1748073a2538043a0726052a571504184a074a03270a140 box27087_8_gram24_run0_eq (box27087_8_gram24_run32_eq)

def box27087_8_gram24 : Tree 12 := .close 50 0x60a46072769197816471762161a8862121808270862061a776538143804360525341504184a054a082706350a14084306320541065a38043a07260525341a041504184a054a0632054105087a1748073a2538043a0726052a571504184a074a03270a140
private theorem box27087_8_gram24_checked : box27087_8_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box27087_8_gram24_run (by decide +kernel)

private def box27087_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram23_right.bind (run row27087Orientation.signs 2 0xa065a573))).map Grid.toRows)
private def box27087_8_gram25_run0 : Option (Grid 12) := box27087_8_gram25_run0Rows.map Grid.ofRows
private theorem box27087_8_gram25_run0_eq : (box27087_8_gram23_right.bind (run row27087Orientation.signs 2 0xa065a573)) = box27087_8_gram25_run0 := by decide +kernel

private theorem box27087_8_gram25_run : box27087_8_gram23_right.bind (run row27087Orientation.signs 2 0xa065a573) = box27087_8_gram25_run0 :=
  box27087_8_gram25_run0_eq

def box27087_8_gram25 : Tree 12 := .close 2 0xa065a573
private theorem box27087_8_gram25_checked : box27087_8_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box27087_8_gram25_run (by decide +kernel)

def box27087_8_gram23 : Tree 12 := .split 32 0xa2538043a072a04184a03210a174a253804384a074a021808270a041a1748043a07284a074a03210a25354a1a041a140a530a1305087a17480a3a07274307130 3 7 (142065195606136) box27087_8_gram24 box27087_8_gram25
private theorem box27087_8_gram23_checked : box27087_8_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27087_8_gram23_run box27087_8_gram23_left_eq box27087_8_gram23_right_eq box27087_8_gram24_checked box27087_8_gram25_checked

private def box27087_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_8_gram22_right.bind (run row27087Orientation.signs 10 0x421042a721a7a174a25374313270713074107310))).map Grid.toRows)
private def box27087_8_gram26_run0 : Option (Grid 12) := box27087_8_gram26_run0Rows.map Grid.ofRows
private theorem box27087_8_gram26_run0_eq : (box27087_8_gram22_right.bind (run row27087Orientation.signs 10 0x421042a721a7a174a25374313270713074107310)) = box27087_8_gram26_run0 := by decide +kernel

private theorem box27087_8_gram26_run : box27087_8_gram22_right.bind (run row27087Orientation.signs 10 0x421042a721a7a174a25374313270713074107310) = box27087_8_gram26_run0 :=
  box27087_8_gram26_run0_eq

def box27087_8_gram26 : Tree 12 := .close 10 0x421042a721a7a174a25374313270713074107310
private theorem box27087_8_gram26_checked : box27087_8_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27087_8_gram26_run (by decide +kernel)

def box27087_8_gram22 : Tree 12 := .split 5 0x60727091807197407130 0 7 (155247636020860) box27087_8_gram23 box27087_8_gram26
private theorem box27087_8_gram22_checked : box27087_8_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box27087_8_gram22_run box27087_8_gram22_left_eq box27087_8_gram22_right_eq box27087_8_gram23_checked box27087_8_gram26_checked

def box27087_8_gram14 : Tree 12 := .split 5 0x92414231421021303275 0 7 (120280148175034) box27087_8_gram15 box27087_8_gram22
private theorem box27087_8_gram14_checked : box27087_8_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_8_gram14_run box27087_8_gram14_left_eq box27087_8_gram14_right_eq box27087_8_gram15_checked box27087_8_gram22_checked

def box27087_8_gram0 : Tree 12 := .split 8 0xa253321021505021a043615280919041 3 7 (114671920349500) box27087_8_gram1 box27087_8_gram14
private theorem box27087_8_gram0_checked : box27087_8_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_8_start = true :=
  Tree.checkToFrom_split_eq box27087_8_gram0_run box27087_8_gram0_left_eq box27087_8_gram0_right_eq box27087_8_gram1_checked box27087_8_gram14_checked

def box27087_8 : CoherenceTree 12 := .box box27087_8_gram0

theorem box27087_8_checked : box27087_8.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27087_8_gram0)
    box27087_8_start_eq box27087_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
