module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18887 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18887_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18887Pattern row18887Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box18887_4_start : Option (Grid 12) := box18887_4_startRows.map Grid.ofRows
private theorem box18887_4_start_eq : (some (angleStart row18887Pattern row18887Cuts (205265626766245, 205635062673177))) = box18887_4_start := by decide +kernel

private def box18887_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_4_start.bind (run row18887Orientation.signs 30 0xa374a174215374a154a143512130321064a5a174215374a154a121303210a174215374a121303210a17575a4b583b083215387a13251814021303210))).map Grid.toRows)
private def box18887_4_gram0_run0 : Option (Grid 12) := box18887_4_gram0_run0Rows.map Grid.ofRows
private theorem box18887_4_gram0_run0_eq : (box18887_4_start.bind (run row18887Orientation.signs 30 0xa374a174215374a154a143512130321064a5a174215374a154a121303210a174215374a121303210a17575a4b583b083215387a13251814021303210)) = box18887_4_gram0_run0 := by decide +kernel

private theorem box18887_4_gram0_run : box18887_4_start.bind (run row18887Orientation.signs 30 0xa374a174215374a154a143512130321064a5a174215374a154a121303210a174215374a121303210a17575a4b583b083215387a13251814021303210) = box18887_4_gram0_run0 :=
  box18887_4_gram0_run0_eq

private def box18887_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_4_gram0_run0 0 0 3 10 (-120890482263361) false).map Grid.toRows)
private def box18887_4_gram0_left : Option (Grid 12) := box18887_4_gram0_leftRows.map Grid.ofRows
private theorem box18887_4_gram0_left_eq : splitChild? row18887Orientation.signs box18887_4_gram0_run0 0 0 3 10 (-120890482263361) false = box18887_4_gram0_left := by decide +kernel

private def box18887_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_4_gram0_run0 0 0 3 10 (-120890482263361) true).map Grid.toRows)
private def box18887_4_gram0_right : Option (Grid 12) := box18887_4_gram0_rightRows.map Grid.ofRows
private theorem box18887_4_gram0_right_eq : splitChild? row18887Orientation.signs box18887_4_gram0_run0 0 0 3 10 (-120890482263361) true = box18887_4_gram0_right := by decide +kernel

private def box18887_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_4_gram0_left.bind (run row18887Orientation.signs 10 0x6120605250212130321021303210215321303210))).map Grid.toRows)
private def box18887_4_gram1_run0 : Option (Grid 12) := box18887_4_gram1_run0Rows.map Grid.ofRows
private theorem box18887_4_gram1_run0_eq : (box18887_4_gram0_left.bind (run row18887Orientation.signs 10 0x6120605250212130321021303210215321303210)) = box18887_4_gram1_run0 := by decide +kernel

private theorem box18887_4_gram1_run : box18887_4_gram0_left.bind (run row18887Orientation.signs 10 0x6120605250212130321021303210215321303210) = box18887_4_gram1_run0 :=
  box18887_4_gram1_run0_eq

private def box18887_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_4_gram1_run0 0 0 1 10 (64834261045410) false).map Grid.toRows)
private def box18887_4_gram1_left : Option (Grid 12) := box18887_4_gram1_leftRows.map Grid.ofRows
private theorem box18887_4_gram1_left_eq : splitChild? row18887Orientation.signs box18887_4_gram1_run0 0 0 1 10 (64834261045410) false = box18887_4_gram1_left := by decide +kernel

private def box18887_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_4_gram1_run0 0 0 1 10 (64834261045410) true).map Grid.toRows)
private def box18887_4_gram1_right : Option (Grid 12) := box18887_4_gram1_rightRows.map Grid.ofRows
private theorem box18887_4_gram1_right_eq : splitChild? row18887Orientation.signs box18887_4_gram1_run0 0 0 1 10 (64834261045410) true = box18887_4_gram1_right := by decide +kernel

private def box18887_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_4_gram1_left.bind (run row18887Orientation.signs 2 0x75a174a1))).map Grid.toRows)
private def box18887_4_gram2_run0 : Option (Grid 12) := box18887_4_gram2_run0Rows.map Grid.ofRows
private theorem box18887_4_gram2_run0_eq : (box18887_4_gram1_left.bind (run row18887Orientation.signs 2 0x75a174a1)) = box18887_4_gram2_run0 := by decide +kernel

private theorem box18887_4_gram2_run : box18887_4_gram1_left.bind (run row18887Orientation.signs 2 0x75a174a1) = box18887_4_gram2_run0 :=
  box18887_4_gram2_run0_eq

private def box18887_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_4_gram2_run0 0 0 3 10 (-163262772468269) false).map Grid.toRows)
private def box18887_4_gram2_left : Option (Grid 12) := box18887_4_gram2_leftRows.map Grid.ofRows
private theorem box18887_4_gram2_left_eq : splitChild? row18887Orientation.signs box18887_4_gram2_run0 0 0 3 10 (-163262772468269) false = box18887_4_gram2_left := by decide +kernel

private def box18887_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_4_gram2_run0 0 0 3 10 (-163262772468269) true).map Grid.toRows)
private def box18887_4_gram2_right : Option (Grid 12) := box18887_4_gram2_rightRows.map Grid.ofRows
private theorem box18887_4_gram2_right_eq : splitChild? row18887Orientation.signs box18887_4_gram2_run0 0 0 3 10 (-163262772468269) true = box18887_4_gram2_right := by decide +kernel

private def box18887_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_4_gram2_left.bind (run row18887Orientation.signs 13 0x3160613063a8618761a386736352605263a86587867587a381a3))).map Grid.toRows)
private def box18887_4_gram3_run0 : Option (Grid 12) := box18887_4_gram3_run0Rows.map Grid.ofRows
private theorem box18887_4_gram3_run0_eq : (box18887_4_gram2_left.bind (run row18887Orientation.signs 13 0x3160613063a8618761a386736352605263a86587867587a381a3)) = box18887_4_gram3_run0 := by decide +kernel

private theorem box18887_4_gram3_run : box18887_4_gram2_left.bind (run row18887Orientation.signs 13 0x3160613063a8618761a386736352605263a86587867587a381a3) = box18887_4_gram3_run0 :=
  box18887_4_gram3_run0_eq

def box18887_4_gram3 : Tree 12 := .close 13 0x3160613063a8618761a386736352605263a86587867587a381a3
private theorem box18887_4_gram3_checked : box18887_4_gram3.checkToFrom row18887Orientation.signs (fun _ => false) box18887_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box18887_4_gram3_run (by decide +kernel)

private def box18887_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_4_gram2_right.bind (run row18887Orientation.signs 13 0xb562b26363a1612064a5605264b863a886b743a76587b48787a3))).map Grid.toRows)
private def box18887_4_gram4_run0 : Option (Grid 12) := box18887_4_gram4_run0Rows.map Grid.ofRows
private theorem box18887_4_gram4_run0_eq : (box18887_4_gram2_right.bind (run row18887Orientation.signs 13 0xb562b26363a1612064a5605264b863a886b743a76587b48787a3)) = box18887_4_gram4_run0 := by decide +kernel

private theorem box18887_4_gram4_run : box18887_4_gram2_right.bind (run row18887Orientation.signs 13 0xb562b26363a1612064a5605264b863a886b743a76587b48787a3) = box18887_4_gram4_run0 :=
  box18887_4_gram4_run0_eq

private def box18887_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_4_gram4_run0 0 0 1 10 (41369600486660) false).map Grid.toRows)
private def box18887_4_gram4_left : Option (Grid 12) := box18887_4_gram4_leftRows.map Grid.ofRows
private theorem box18887_4_gram4_left_eq : splitChild? row18887Orientation.signs box18887_4_gram4_run0 0 0 1 10 (41369600486660) false = box18887_4_gram4_left := by decide +kernel

private def box18887_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_4_gram4_run0 0 0 1 10 (41369600486660) true).map Grid.toRows)
private def box18887_4_gram4_right : Option (Grid 12) := box18887_4_gram4_rightRows.map Grid.ofRows
private theorem box18887_4_gram4_right_eq : splitChild? row18887Orientation.signs box18887_4_gram4_run0 0 0 1 10 (41369600486660) true = box18887_4_gram4_right := by decide +kernel

private def box18887_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_4_gram4_left.bind (run row18887Orientation.signs 18 0x5476768586756475876574656574756476547563653264b863a88675647575a174a154a1))).map Grid.toRows)
private def box18887_4_gram5_run0 : Option (Grid 12) := box18887_4_gram5_run0Rows.map Grid.ofRows
private theorem box18887_4_gram5_run0_eq : (box18887_4_gram4_left.bind (run row18887Orientation.signs 18 0x5476768586756475876574656574756476547563653264b863a88675647575a174a154a1)) = box18887_4_gram5_run0 := by decide +kernel

private theorem box18887_4_gram5_run : box18887_4_gram4_left.bind (run row18887Orientation.signs 18 0x5476768586756475876574656574756476547563653264b863a88675647575a174a154a1) = box18887_4_gram5_run0 :=
  box18887_4_gram5_run0_eq

def box18887_4_gram5 : Tree 12 := .close 18 0x5476768586756475876574656574756476547563653264b863a88675647575a174a154a1
private theorem box18887_4_gram5_checked : box18887_4_gram5.checkToFrom row18887Orientation.signs (fun _ => false) box18887_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box18887_4_gram5_run (by decide +kernel)

private def box18887_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_4_gram4_right.bind (run row18887Orientation.signs 23 0x64316340613064b863a860a8438586756475637575a4657461a354838753b45375a174a154a163a143a1a051a041))).map Grid.toRows)
private def box18887_4_gram6_run0 : Option (Grid 12) := box18887_4_gram6_run0Rows.map Grid.ofRows
private theorem box18887_4_gram6_run0_eq : (box18887_4_gram4_right.bind (run row18887Orientation.signs 23 0x64316340613064b863a860a8438586756475637575a4657461a354838753b45375a174a154a163a143a1a051a041)) = box18887_4_gram6_run0 := by decide +kernel

private theorem box18887_4_gram6_run : box18887_4_gram4_right.bind (run row18887Orientation.signs 23 0x64316340613064b863a860a8438586756475637575a4657461a354838753b45375a174a154a163a143a1a051a041) = box18887_4_gram6_run0 :=
  box18887_4_gram6_run0_eq

def box18887_4_gram6 : Tree 12 := .close 23 0x64316340613064b863a860a8438586756475637575a4657461a354838753b45375a174a154a163a143a1a051a041
private theorem box18887_4_gram6_checked : box18887_4_gram6.checkToFrom row18887Orientation.signs (fun _ => false) box18887_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box18887_4_gram6_run (by decide +kernel)

def box18887_4_gram4 : Tree 12 := .split 13 0xb562b26363a1612064a5605264b863a886b743a76587b48787a3 1 10 (41369600486660) box18887_4_gram5 box18887_4_gram6
private theorem box18887_4_gram4_checked : box18887_4_gram4.checkToFrom row18887Orientation.signs (fun _ => false) box18887_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box18887_4_gram4_run box18887_4_gram4_left_eq box18887_4_gram4_right_eq box18887_4_gram5_checked box18887_4_gram6_checked

def box18887_4_gram2 : Tree 12 := .split 2 0x75a174a1 3 10 (-163262772468269) box18887_4_gram3 box18887_4_gram4
private theorem box18887_4_gram2_checked : box18887_4_gram2.checkToFrom row18887Orientation.signs (fun _ => false) box18887_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box18887_4_gram2_run box18887_4_gram2_left_eq box18887_4_gram2_right_eq box18887_4_gram3_checked box18887_4_gram4_checked

private def box18887_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_4_gram1_right.bind (run row18887Orientation.signs 24 0x6431612064b863a860a861a74385867575a465748754b49354838753603275a174a154a163a143a1a471a051a341a041))).map Grid.toRows)
private def box18887_4_gram7_run0 : Option (Grid 12) := box18887_4_gram7_run0Rows.map Grid.ofRows
private theorem box18887_4_gram7_run0_eq : (box18887_4_gram1_right.bind (run row18887Orientation.signs 24 0x6431612064b863a860a861a74385867575a465748754b49354838753603275a174a154a163a143a1a471a051a341a041)) = box18887_4_gram7_run0 := by decide +kernel

private theorem box18887_4_gram7_run : box18887_4_gram1_right.bind (run row18887Orientation.signs 24 0x6431612064b863a860a861a74385867575a465748754b49354838753603275a174a154a163a143a1a471a051a341a041) = box18887_4_gram7_run0 :=
  box18887_4_gram7_run0_eq

def box18887_4_gram7 : Tree 12 := .close 24 0x6431612064b863a860a861a74385867575a465748754b49354838753603275a174a154a163a143a1a471a051a341a041
private theorem box18887_4_gram7_checked : box18887_4_gram7.checkToFrom row18887Orientation.signs (fun _ => false) box18887_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box18887_4_gram7_run (by decide +kernel)

def box18887_4_gram1 : Tree 12 := .split 10 0x6120605250212130321021303210215321303210 1 10 (64834261045410) box18887_4_gram2 box18887_4_gram7
private theorem box18887_4_gram1_checked : box18887_4_gram1.checkToFrom row18887Orientation.signs (fun _ => false) box18887_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box18887_4_gram1_run box18887_4_gram1_left_eq box18887_4_gram1_right_eq box18887_4_gram2_checked box18887_4_gram7_checked

private def box18887_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_4_gram0_right.bind (run row18887Orientation.signs 32 0xb853b543b362b532b230321063a8b5a6b2a6b084a374a2b3b2632153ba435431403163b02130321063a843a886b743a7b487b08487a3b4a3ba7321536052502121303210))).map Grid.toRows)
private def box18887_4_gram8_run0 : Option (Grid 12) := box18887_4_gram8_run0Rows.map Grid.ofRows
private theorem box18887_4_gram8_run0_eq : (box18887_4_gram0_right.bind (run row18887Orientation.signs 32 0xb853b543b362b532b230321063a8b5a6b2a6b084a374a2b3b2632153ba435431403163b02130321063a843a886b743a7b487b08487a3b4a3ba7321536052502121303210)) = box18887_4_gram8_run0 := by decide +kernel

private def box18887_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_4_gram8_run0.bind (run row18887Orientation.signs 2 0xb853b543))).map Grid.toRows)
private def box18887_4_gram8_run32 : Option (Grid 12) := box18887_4_gram8_run32Rows.map Grid.ofRows
private theorem box18887_4_gram8_run32_eq : (box18887_4_gram8_run0.bind (run row18887Orientation.signs 2 0xb853b543)) = box18887_4_gram8_run32 := by decide +kernel

private theorem box18887_4_gram8_run : box18887_4_gram0_right.bind (run row18887Orientation.signs 34 0xb853b543b362b532b230321063a8b5a6b2a6b084a374a2b3b2632153ba435431403163b02130321063a843a886b743a7b487b08487a3b4a3ba7321536052502121303210) = box18887_4_gram8_run32 :=
  run_from_eq row18887Orientation.signs 32 2 0xb853b543b362b532b230321063a8b5a6b2a6b084a374a2b3b2632153ba435431403163b02130321063a843a886b743a7b487b08487a3b4a3ba7321536052502121303210 box18887_4_gram8_run0_eq (box18887_4_gram8_run32_eq)

def box18887_4_gram8 : Tree 12 := .close 34 0xb853b543b362b532b230321063a8b5a6b2a6b084a374a2b3b2632153ba435431403163b02130321063a843a886b743a7b487b08487a3b4a3ba7321536052502121303210
private theorem box18887_4_gram8_checked : box18887_4_gram8.checkToFrom row18887Orientation.signs (fun _ => false) box18887_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box18887_4_gram8_run (by decide +kernel)

def box18887_4_gram0 : Tree 12 := .split 30 0xa374a174215374a154a143512130321064a5a174215374a154a121303210a174215374a121303210a17575a4b583b083215387a13251814021303210 3 10 (-120890482263361) box18887_4_gram1 box18887_4_gram8
private theorem box18887_4_gram0_checked : box18887_4_gram0.checkToFrom row18887Orientation.signs (fun _ => false) box18887_4_start = true :=
  Tree.checkToFrom_split_eq box18887_4_gram0_run box18887_4_gram0_left_eq box18887_4_gram0_right_eq box18887_4_gram1_checked box18887_4_gram8_checked

def box18887_4 : CoherenceTree 12 := .box box18887_4_gram0

theorem box18887_4_checked : box18887_4.withAngles row18887Pattern row18887Orientation.signs row18887Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18887Pattern) (s := row18887Orientation.signs) (cuts := row18887Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box18887_4_gram0)
    box18887_4_start_eq box18887_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
