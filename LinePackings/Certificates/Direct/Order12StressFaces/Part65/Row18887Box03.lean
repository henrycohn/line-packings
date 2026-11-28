module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18887 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18887_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18887Pattern row18887Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box18887_3_start : Option (Grid 12) := box18887_3_startRows.map Grid.ofRows
private theorem box18887_3_start_eq : (some (angleStart row18887Pattern row18887Cuts (204896190859312, 205265626766245))) = box18887_3_start := by decide +kernel

private def box18887_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_3_start.bind (run row18887Orientation.signs 20 0xa374a174215374a154a143513210a174215321304210321074a9b083215387a154a1814021303210))).map Grid.toRows)
private def box18887_3_gram0_run0 : Option (Grid 12) := box18887_3_gram0_run0Rows.map Grid.ofRows
private theorem box18887_3_gram0_run0_eq : (box18887_3_start.bind (run row18887Orientation.signs 20 0xa374a174215374a154a143513210a174215321304210321074a9b083215387a154a1814021303210)) = box18887_3_gram0_run0 := by decide +kernel

private theorem box18887_3_gram0_run : box18887_3_start.bind (run row18887Orientation.signs 20 0xa374a174215374a154a143513210a174215321304210321074a9b083215387a154a1814021303210) = box18887_3_gram0_run0 :=
  box18887_3_gram0_run0_eq

private def box18887_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_3_gram0_run0 0 0 3 10 (-119356451669471) false).map Grid.toRows)
private def box18887_3_gram0_left : Option (Grid 12) := box18887_3_gram0_leftRows.map Grid.ofRows
private theorem box18887_3_gram0_left_eq : splitChild? row18887Orientation.signs box18887_3_gram0_run0 0 0 3 10 (-119356451669471) false = box18887_3_gram0_left := by decide +kernel

private def box18887_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_3_gram0_run0 0 0 3 10 (-119356451669471) true).map Grid.toRows)
private def box18887_3_gram0_right : Option (Grid 12) := box18887_3_gram0_rightRows.map Grid.ofRows
private theorem box18887_3_gram0_right_eq : splitChild? row18887Orientation.signs box18887_3_gram0_run0 0 0 3 10 (-119356451669471) true = box18887_3_gram0_right := by decide +kernel

private def box18887_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_3_gram0_left.bind (run row18887Orientation.signs 9 0x32102153502121303210a17474a121303210))).map Grid.toRows)
private def box18887_3_gram1_run0 : Option (Grid 12) := box18887_3_gram1_run0Rows.map Grid.ofRows
private theorem box18887_3_gram1_run0_eq : (box18887_3_gram0_left.bind (run row18887Orientation.signs 9 0x32102153502121303210a17474a121303210)) = box18887_3_gram1_run0 := by decide +kernel

private theorem box18887_3_gram1_run : box18887_3_gram0_left.bind (run row18887Orientation.signs 9 0x32102153502121303210a17474a121303210) = box18887_3_gram1_run0 :=
  box18887_3_gram1_run0_eq

private def box18887_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_3_gram1_run0 0 0 1 10 (67663346749736) false).map Grid.toRows)
private def box18887_3_gram1_left : Option (Grid 12) := box18887_3_gram1_leftRows.map Grid.ofRows
private theorem box18887_3_gram1_left_eq : splitChild? row18887Orientation.signs box18887_3_gram1_run0 0 0 1 10 (67663346749736) false = box18887_3_gram1_left := by decide +kernel

private def box18887_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_3_gram1_run0 0 0 1 10 (67663346749736) true).map Grid.toRows)
private def box18887_3_gram1_right : Option (Grid 12) := box18887_3_gram1_rightRows.map Grid.ofRows
private theorem box18887_3_gram1_right_eq : splitChild? row18887Orientation.signs box18887_3_gram1_run0 0 0 1 10 (67663346749736) true = box18887_3_gram1_right := by decide +kernel

private def box18887_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_3_gram1_left.bind (run row18887Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box18887_3_gram2_run0 : Option (Grid 12) := box18887_3_gram2_run0Rows.map Grid.ofRows
private theorem box18887_3_gram2_run0_eq : (box18887_3_gram1_left.bind (run row18887Orientation.signs 2 0x75a154a1)) = box18887_3_gram2_run0 := by decide +kernel

private theorem box18887_3_gram2_run : box18887_3_gram1_left.bind (run row18887Orientation.signs 2 0x75a154a1) = box18887_3_gram2_run0 :=
  box18887_3_gram2_run0_eq

private def box18887_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_3_gram2_run0 0 0 3 10 (-162311039217858) false).map Grid.toRows)
private def box18887_3_gram2_left : Option (Grid 12) := box18887_3_gram2_leftRows.map Grid.ofRows
private theorem box18887_3_gram2_left_eq : splitChild? row18887Orientation.signs box18887_3_gram2_run0 0 0 3 10 (-162311039217858) false = box18887_3_gram2_left := by decide +kernel

private def box18887_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_3_gram2_run0 0 0 3 10 (-162311039217858) true).map Grid.toRows)
private def box18887_3_gram2_right : Option (Grid 12) := box18887_3_gram2_rightRows.map Grid.ofRows
private theorem box18887_3_gram2_right_eq : splitChild? row18887Orientation.signs box18887_3_gram2_run0 0 0 3 10 (-162311039217858) true = box18887_3_gram2_right := by decide +kernel

private def box18887_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_3_gram2_left.bind (run row18887Orientation.signs 15 0x6431613064b863a864a561a386736352605263a86587867587a3b49343a1))).map Grid.toRows)
private def box18887_3_gram3_run0 : Option (Grid 12) := box18887_3_gram3_run0Rows.map Grid.ofRows
private theorem box18887_3_gram3_run0_eq : (box18887_3_gram2_left.bind (run row18887Orientation.signs 15 0x6431613064b863a864a561a386736352605263a86587867587a3b49343a1)) = box18887_3_gram3_run0 := by decide +kernel

private theorem box18887_3_gram3_run : box18887_3_gram2_left.bind (run row18887Orientation.signs 15 0x6431613064b863a864a561a386736352605263a86587867587a3b49343a1) = box18887_3_gram3_run0 :=
  box18887_3_gram3_run0_eq

def box18887_3_gram3 : Tree 12 := .close 15 0x6431613064b863a864a561a386736352605263a86587867587a3b49343a1
private theorem box18887_3_gram3_checked : box18887_3_gram3.checkToFrom row18887Orientation.signs (fun _ => false) box18887_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box18887_3_gram3_run (by decide +kernel)

private def box18887_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_3_gram2_right.bind (run row18887Orientation.signs 13 0xb562b26363a1612064a5605264b863a886b743a76587b48787a3))).map Grid.toRows)
private def box18887_3_gram4_run0 : Option (Grid 12) := box18887_3_gram4_run0Rows.map Grid.ofRows
private theorem box18887_3_gram4_run0_eq : (box18887_3_gram2_right.bind (run row18887Orientation.signs 13 0xb562b26363a1612064a5605264b863a886b743a76587b48787a3)) = box18887_3_gram4_run0 := by decide +kernel

private theorem box18887_3_gram4_run : box18887_3_gram2_right.bind (run row18887Orientation.signs 13 0xb562b26363a1612064a5605264b863a886b743a76587b48787a3) = box18887_3_gram4_run0 :=
  box18887_3_gram4_run0_eq

private def box18887_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_3_gram4_run0 0 0 1 10 (42245805953189) false).map Grid.toRows)
private def box18887_3_gram4_left : Option (Grid 12) := box18887_3_gram4_leftRows.map Grid.ofRows
private theorem box18887_3_gram4_left_eq : splitChild? row18887Orientation.signs box18887_3_gram4_run0 0 0 1 10 (42245805953189) false = box18887_3_gram4_left := by decide +kernel

private def box18887_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_3_gram4_run0 0 0 1 10 (42245805953189) true).map Grid.toRows)
private def box18887_3_gram4_right : Option (Grid 12) := box18887_3_gram4_rightRows.map Grid.ofRows
private theorem box18887_3_gram4_right_eq : splitChild? row18887Orientation.signs box18887_3_gram4_run0 0 0 1 10 (42245805953189) true = box18887_3_gram4_right := by decide +kernel

private def box18887_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_3_gram4_left.bind (run row18887Orientation.signs 19 0x408787657465657475647654756386536453653264b863a865878675647575a174a154a163a1))).map Grid.toRows)
private def box18887_3_gram5_run0 : Option (Grid 12) := box18887_3_gram5_run0Rows.map Grid.ofRows
private theorem box18887_3_gram5_run0_eq : (box18887_3_gram4_left.bind (run row18887Orientation.signs 19 0x408787657465657475647654756386536453653264b863a865878675647575a174a154a163a1)) = box18887_3_gram5_run0 := by decide +kernel

private theorem box18887_3_gram5_run : box18887_3_gram4_left.bind (run row18887Orientation.signs 19 0x408787657465657475647654756386536453653264b863a865878675647575a174a154a163a1) = box18887_3_gram5_run0 :=
  box18887_3_gram5_run0_eq

def box18887_3_gram5 : Tree 12 := .close 19 0x408787657465657475647654756386536453653264b863a865878675647575a174a154a163a1
private theorem box18887_3_gram5_checked : box18887_3_gram5.checkToFrom row18887Orientation.signs (fun _ => false) box18887_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box18887_3_gram5_run (by decide +kernel)

private def box18887_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_3_gram4_right.bind (run row18887Orientation.signs 32 0x6432436164314231634021306120321064b863a860a86187217672a561a543858675647575a4657481a361a3548372638753b45375a174a154a163a143a1a251a051a041))).map Grid.toRows)
private def box18887_3_gram6_run0 : Option (Grid 12) := box18887_3_gram6_run0Rows.map Grid.ofRows
private theorem box18887_3_gram6_run0_eq : (box18887_3_gram4_right.bind (run row18887Orientation.signs 32 0x6432436164314231634021306120321064b863a860a86187217672a561a543858675647575a4657481a361a3548372638753b45375a174a154a163a143a1a251a051a041)) = box18887_3_gram6_run0 := by decide +kernel

private def box18887_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_3_gram6_run0.bind (run row18887Orientation.signs 2 0x64324361))).map Grid.toRows)
private def box18887_3_gram6_run32 : Option (Grid 12) := box18887_3_gram6_run32Rows.map Grid.ofRows
private theorem box18887_3_gram6_run32_eq : (box18887_3_gram6_run0.bind (run row18887Orientation.signs 2 0x64324361)) = box18887_3_gram6_run32 := by decide +kernel

private theorem box18887_3_gram6_run : box18887_3_gram4_right.bind (run row18887Orientation.signs 34 0x6432436164314231634021306120321064b863a860a86187217672a561a543858675647575a4657481a361a3548372638753b45375a174a154a163a143a1a251a051a041) = box18887_3_gram6_run32 :=
  run_from_eq row18887Orientation.signs 32 2 0x6432436164314231634021306120321064b863a860a86187217672a561a543858675647575a4657481a361a3548372638753b45375a174a154a163a143a1a251a051a041 box18887_3_gram6_run0_eq (box18887_3_gram6_run32_eq)

def box18887_3_gram6 : Tree 12 := .close 34 0x6432436164314231634021306120321064b863a860a86187217672a561a543858675647575a4657481a361a3548372638753b45375a174a154a163a143a1a251a051a041
private theorem box18887_3_gram6_checked : box18887_3_gram6.checkToFrom row18887Orientation.signs (fun _ => false) box18887_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box18887_3_gram6_run (by decide +kernel)

def box18887_3_gram4 : Tree 12 := .split 13 0xb562b26363a1612064a5605264b863a886b743a76587b48787a3 1 10 (42245805953189) box18887_3_gram5 box18887_3_gram6
private theorem box18887_3_gram4_checked : box18887_3_gram4.checkToFrom row18887Orientation.signs (fun _ => false) box18887_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box18887_3_gram4_run box18887_3_gram4_left_eq box18887_3_gram4_right_eq box18887_3_gram5_checked box18887_3_gram6_checked

def box18887_3_gram2 : Tree 12 := .split 2 0x75a154a1 3 10 (-162311039217858) box18887_3_gram3 box18887_3_gram4
private theorem box18887_3_gram2_checked : box18887_3_gram2.checkToFrom row18887Orientation.signs (fun _ => false) box18887_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box18887_3_gram2_run box18887_3_gram2_left_eq box18887_3_gram2_right_eq box18887_3_gram3_checked box18887_3_gram4_checked

private def box18887_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_3_gram1_right.bind (run row18887Orientation.signs 4 0x438554a143a1a471))).map Grid.toRows)
private def box18887_3_gram7_run0 : Option (Grid 12) := box18887_3_gram7_run0Rows.map Grid.ofRows
private theorem box18887_3_gram7_run0_eq : (box18887_3_gram1_right.bind (run row18887Orientation.signs 4 0x438554a143a1a471)) = box18887_3_gram7_run0 := by decide +kernel

private theorem box18887_3_gram7_run : box18887_3_gram1_right.bind (run row18887Orientation.signs 4 0x438554a143a1a471) = box18887_3_gram7_run0 :=
  box18887_3_gram7_run0_eq

def box18887_3_gram7 : Tree 12 := .close 4 0x438554a143a1a471
private theorem box18887_3_gram7_checked : box18887_3_gram7.checkToFrom row18887Orientation.signs (fun _ => false) box18887_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box18887_3_gram7_run (by decide +kernel)

def box18887_3_gram1 : Tree 12 := .split 9 0x32102153502121303210a17474a121303210 1 10 (67663346749736) box18887_3_gram2 box18887_3_gram7
private theorem box18887_3_gram1_checked : box18887_3_gram1.checkToFrom row18887Orientation.signs (fun _ => false) box18887_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box18887_3_gram1_run box18887_3_gram1_left_eq box18887_3_gram1_right_eq box18887_3_gram2_checked box18887_3_gram7_checked

private def box18887_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_3_gram0_right.bind (run row18887Orientation.signs 32 0xb853b543b362b532b230b5208520b32063a882b6b2a6b084a374a2b3b263ba43502163b0b23082302130321063a843a886b743a7b487b08487a3b4a3ba73215360524351502121303210))).map Grid.toRows)
private def box18887_3_gram8_run0 : Option (Grid 12) := box18887_3_gram8_run0Rows.map Grid.ofRows
private theorem box18887_3_gram8_run0_eq : (box18887_3_gram0_right.bind (run row18887Orientation.signs 32 0xb853b543b362b532b230b5208520b32063a882b6b2a6b084a374a2b3b263ba43502163b0b23082302130321063a843a886b743a7b487b08487a3b4a3ba73215360524351502121303210)) = box18887_3_gram8_run0 := by decide +kernel

private def box18887_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_3_gram8_run0.bind (run row18887Orientation.signs 5 0xb853b543b362b532b230))).map Grid.toRows)
private def box18887_3_gram8_run32 : Option (Grid 12) := box18887_3_gram8_run32Rows.map Grid.ofRows
private theorem box18887_3_gram8_run32_eq : (box18887_3_gram8_run0.bind (run row18887Orientation.signs 5 0xb853b543b362b532b230)) = box18887_3_gram8_run32 := by decide +kernel

private theorem box18887_3_gram8_run : box18887_3_gram0_right.bind (run row18887Orientation.signs 37 0xb853b543b362b532b230b5208520b32063a882b6b2a6b084a374a2b3b263ba43502163b0b23082302130321063a843a886b743a7b487b08487a3b4a3ba73215360524351502121303210) = box18887_3_gram8_run32 :=
  run_from_eq row18887Orientation.signs 32 5 0xb853b543b362b532b230b5208520b32063a882b6b2a6b084a374a2b3b263ba43502163b0b23082302130321063a843a886b743a7b487b08487a3b4a3ba73215360524351502121303210 box18887_3_gram8_run0_eq (box18887_3_gram8_run32_eq)

def box18887_3_gram8 : Tree 12 := .close 37 0xb853b543b362b532b230b5208520b32063a882b6b2a6b084a374a2b3b263ba43502163b0b23082302130321063a843a886b743a7b487b08487a3b4a3ba73215360524351502121303210
private theorem box18887_3_gram8_checked : box18887_3_gram8.checkToFrom row18887Orientation.signs (fun _ => false) box18887_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box18887_3_gram8_run (by decide +kernel)

def box18887_3_gram0 : Tree 12 := .split 20 0xa374a174215374a154a143513210a174215321304210321074a9b083215387a154a1814021303210 3 10 (-119356451669471) box18887_3_gram1 box18887_3_gram8
private theorem box18887_3_gram0_checked : box18887_3_gram0.checkToFrom row18887Orientation.signs (fun _ => false) box18887_3_start = true :=
  Tree.checkToFrom_split_eq box18887_3_gram0_run box18887_3_gram0_left_eq box18887_3_gram0_right_eq box18887_3_gram1_checked box18887_3_gram8_checked

def box18887_3 : CoherenceTree 12 := .box box18887_3_gram0

theorem box18887_3_checked : box18887_3.withAngles row18887Pattern row18887Orientation.signs row18887Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18887Pattern) (s := row18887Orientation.signs) (cuts := row18887Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box18887_3_gram0)
    box18887_3_start_eq box18887_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
