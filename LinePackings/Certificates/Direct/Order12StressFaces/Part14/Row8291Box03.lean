module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8291_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box8291_3_start : Option (Grid 12) := box8291_3_startRows.map Grid.ofRows
private theorem box8291_3_start_eq : (some (angleStart row8291Pattern row8291Cuts (204896190859312, 205265626766245))) = box8291_3_start := by decide +kernel

private def box8291_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_start.bind (run row8291Orientation.signs 11 0x321087a9b4a854a8a864714343718341a04140212140))).map Grid.toRows)
private def box8291_3_gram0_run0 : Option (Grid 12) := box8291_3_gram0_run0Rows.map Grid.ofRows
private theorem box8291_3_gram0_run0_eq : (box8291_3_start.bind (run row8291Orientation.signs 11 0x321087a9b4a854a8a864714343718341a04140212140)) = box8291_3_gram0_run0 := by decide +kernel

private theorem box8291_3_gram0_run : box8291_3_start.bind (run row8291Orientation.signs 11 0x321087a9b4a854a8a864714343718341a04140212140) = box8291_3_gram0_run0 :=
  box8291_3_gram0_run0_eq

private def box8291_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram0_run0 0 0 0 6 (111046945961443) false).map Grid.toRows)
private def box8291_3_gram0_left : Option (Grid 12) := box8291_3_gram0_leftRows.map Grid.ofRows
private theorem box8291_3_gram0_left_eq : splitChild? row8291Orientation.signs box8291_3_gram0_run0 0 0 0 6 (111046945961443) false = box8291_3_gram0_left := by decide +kernel

private def box8291_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram0_run0 0 0 0 6 (111046945961443) true).map Grid.toRows)
private def box8291_3_gram0_right : Option (Grid 12) := box8291_3_gram0_rightRows.map Grid.ofRows
private theorem box8291_3_gram0_right_eq : splitChild? row8291Orientation.signs box8291_3_gram0_run0 0 0 0 6 (111046945961443) true = box8291_3_gram0_right := by decide +kernel

private theorem box8291_3_gram1_run : box8291_3_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_3_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_3_gram0_left

private def box8291_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram0_left 0 0 0 4 (77890455522366) false).map Grid.toRows)
private def box8291_3_gram1_left : Option (Grid 12) := box8291_3_gram1_leftRows.map Grid.ofRows
private theorem box8291_3_gram1_left_eq : splitChild? row8291Orientation.signs box8291_3_gram0_left 0 0 0 4 (77890455522366) false = box8291_3_gram1_left := by decide +kernel

private def box8291_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram0_left 0 0 0 4 (77890455522366) true).map Grid.toRows)
private def box8291_3_gram1_right : Option (Grid 12) := box8291_3_gram1_rightRows.map Grid.ofRows
private theorem box8291_3_gram1_right_eq : splitChild? row8291Orientation.signs box8291_3_gram0_left 0 0 0 4 (77890455522366) true = box8291_3_gram1_right := by decide +kernel

private def box8291_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram1_left.bind (run row8291Orientation.signs 2 0x90418041))).map Grid.toRows)
private def box8291_3_gram2_run0 : Option (Grid 12) := box8291_3_gram2_run0Rows.map Grid.ofRows
private theorem box8291_3_gram2_run0_eq : (box8291_3_gram1_left.bind (run row8291Orientation.signs 2 0x90418041)) = box8291_3_gram2_run0 := by decide +kernel

private theorem box8291_3_gram2_run : box8291_3_gram1_left.bind (run row8291Orientation.signs 2 0x90418041) = box8291_3_gram2_run0 :=
  box8291_3_gram2_run0_eq

private def box8291_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram2_run0 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box8291_3_gram2_left : Option (Grid 12) := box8291_3_gram2_leftRows.map Grid.ofRows
private theorem box8291_3_gram2_left_eq : splitChild? row8291Orientation.signs box8291_3_gram2_run0 0 0 0 6 (63937605559042) false = box8291_3_gram2_left := by decide +kernel

private def box8291_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram2_run0 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box8291_3_gram2_right : Option (Grid 12) := box8291_3_gram2_rightRows.map Grid.ofRows
private theorem box8291_3_gram2_right_eq : splitChild? row8291Orientation.signs box8291_3_gram2_run0 0 0 0 6 (63937605559042) true = box8291_3_gram2_right := by decide +kernel

private def box8291_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064))).map Grid.toRows)
private def box8291_3_gram3_run0 : Option (Grid 12) := box8291_3_gram3_run0Rows.map Grid.ofRows
private theorem box8291_3_gram3_run0_eq : (box8291_3_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064)) = box8291_3_gram3_run0 := by decide +kernel

private theorem box8291_3_gram3_run : box8291_3_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064) = box8291_3_gram3_run0 :=
  box8291_3_gram3_run0_eq

def box8291_3_gram3 : Tree 12 := .close 4 0x40a6a096a0869064
private theorem box8291_3_gram3_checked : box8291_3_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_3_gram3_run (by decide +kernel)

private def box8291_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram2_right.bind (run row8291Orientation.signs 6 0xa09690619064908480a68062))).map Grid.toRows)
private def box8291_3_gram4_run0 : Option (Grid 12) := box8291_3_gram4_run0Rows.map Grid.ofRows
private theorem box8291_3_gram4_run0_eq : (box8291_3_gram2_right.bind (run row8291Orientation.signs 6 0xa09690619064908480a68062)) = box8291_3_gram4_run0 := by decide +kernel

private theorem box8291_3_gram4_run : box8291_3_gram2_right.bind (run row8291Orientation.signs 6 0xa09690619064908480a68062) = box8291_3_gram4_run0 :=
  box8291_3_gram4_run0_eq

private def box8291_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram4_run0 0 0 0 4 (47359360339504) false).map Grid.toRows)
private def box8291_3_gram4_left : Option (Grid 12) := box8291_3_gram4_leftRows.map Grid.ofRows
private theorem box8291_3_gram4_left_eq : splitChild? row8291Orientation.signs box8291_3_gram4_run0 0 0 0 4 (47359360339504) false = box8291_3_gram4_left := by decide +kernel

private def box8291_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram4_run0 0 0 0 4 (47359360339504) true).map Grid.toRows)
private def box8291_3_gram4_right : Option (Grid 12) := box8291_3_gram4_rightRows.map Grid.ofRows
private theorem box8291_3_gram4_right_eq : splitChild? row8291Orientation.signs box8291_3_gram4_run0 0 0 0 4 (47359360339504) true = box8291_3_gram4_right := by decide +kernel

private def box8291_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram4_left.bind (run row8291Orientation.signs 14 0x631063a8a36183a063a0a380a3206320a31060a8a064806480413240))).map Grid.toRows)
private def box8291_3_gram5_run0 : Option (Grid 12) := box8291_3_gram5_run0Rows.map Grid.ofRows
private theorem box8291_3_gram5_run0_eq : (box8291_3_gram4_left.bind (run row8291Orientation.signs 14 0x631063a8a36183a063a0a380a3206320a31060a8a064806480413240)) = box8291_3_gram5_run0 := by decide +kernel

private theorem box8291_3_gram5_run : box8291_3_gram4_left.bind (run row8291Orientation.signs 14 0x631063a8a36183a063a0a380a3206320a31060a8a064806480413240) = box8291_3_gram5_run0 :=
  box8291_3_gram5_run0_eq

def box8291_3_gram5 : Tree 12 := .close 14 0x631063a8a36183a063a0a380a3206320a31060a8a064806480413240
private theorem box8291_3_gram5_checked : box8291_3_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_3_gram5_run (by decide +kernel)

private def box8291_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram4_right.bind (run row8291Orientation.signs 4 0xa064a061a041a140))).map Grid.toRows)
private def box8291_3_gram6_run0 : Option (Grid 12) := box8291_3_gram6_run0Rows.map Grid.ofRows
private theorem box8291_3_gram6_run0_eq : (box8291_3_gram4_right.bind (run row8291Orientation.signs 4 0xa064a061a041a140)) = box8291_3_gram6_run0 := by decide +kernel

private theorem box8291_3_gram6_run : box8291_3_gram4_right.bind (run row8291Orientation.signs 4 0xa064a061a041a140) = box8291_3_gram6_run0 :=
  box8291_3_gram6_run0_eq

def box8291_3_gram6 : Tree 12 := .close 4 0xa064a061a041a140
private theorem box8291_3_gram6_checked : box8291_3_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box8291_3_gram6_run (by decide +kernel)

def box8291_3_gram4 : Tree 12 := .split 6 0xa09690619064908480a68062 0 4 (47359360339504) box8291_3_gram5 box8291_3_gram6
private theorem box8291_3_gram4_checked : box8291_3_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_3_gram4_run box8291_3_gram4_left_eq box8291_3_gram4_right_eq box8291_3_gram5_checked box8291_3_gram6_checked

def box8291_3_gram2 : Tree 12 := .split 2 0x90418041 0 6 (63937605559042) box8291_3_gram3 box8291_3_gram4
private theorem box8291_3_gram2_checked : box8291_3_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_3_gram2_run box8291_3_gram2_left_eq box8291_3_gram2_right_eq box8291_3_gram3_checked box8291_3_gram4_checked

private def box8291_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram1_right.bind (run row8291Orientation.signs 32 0xb052b042b432b271b190219032607240324071407130b487b387b08783a64286b2a542a5b1845074b073b243704354a250a2904292618041403187908290729021904310b387a2868294704390429261906180414031879083402140a3106310431090a860a880a6a086908660a4908470436341a0418041704140314310))).map Grid.toRows)
private def box8291_3_gram7_run0 : Option (Grid 12) := box8291_3_gram7_run0Rows.map Grid.ofRows
private theorem box8291_3_gram7_run0_eq : (box8291_3_gram1_right.bind (run row8291Orientation.signs 32 0xb052b042b432b271b190219032607240324071407130b487b387b08783a64286b2a542a5b1845074b073b243704354a250a2904292618041403187908290729021904310b387a2868294704390429261906180414031879083402140a3106310431090a860a880a6a086908660a4908470436341a0418041704140314310)) = box8291_3_gram7_run0 := by decide +kernel

private def box8291_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram7_run0.bind (run row8291Orientation.signs 31 0xb052b042b432b271b190219032607240324071407130b487b387b08783a64286b2a542a5b1845074b073b243704354a250a2904292618041403187908290))).map Grid.toRows)
private def box8291_3_gram7_run32 : Option (Grid 12) := box8291_3_gram7_run32Rows.map Grid.ofRows
private theorem box8291_3_gram7_run32_eq : (box8291_3_gram7_run0.bind (run row8291Orientation.signs 31 0xb052b042b432b271b190219032607240324071407130b487b387b08783a64286b2a542a5b1845074b073b243704354a250a2904292618041403187908290)) = box8291_3_gram7_run32 := by decide +kernel

private theorem box8291_3_gram7_run : box8291_3_gram1_right.bind (run row8291Orientation.signs 63 0xb052b042b432b271b190219032607240324071407130b487b387b08783a64286b2a542a5b1845074b073b243704354a250a2904292618041403187908290729021904310b387a2868294704390429261906180414031879083402140a3106310431090a860a880a6a086908660a4908470436341a0418041704140314310) = box8291_3_gram7_run32 :=
  run_from_eq row8291Orientation.signs 32 31 0xb052b042b432b271b190219032607240324071407130b487b387b08783a64286b2a542a5b1845074b073b243704354a250a2904292618041403187908290729021904310b387a2868294704390429261906180414031879083402140a3106310431090a860a880a6a086908660a4908470436341a0418041704140314310 box8291_3_gram7_run0_eq (box8291_3_gram7_run32_eq)

def box8291_3_gram7 : Tree 12 := .close 63 0xb052b042b432b271b190219032607240324071407130b487b387b08783a64286b2a542a5b1845074b073b243704354a250a2904292618041403187908290729021904310b387a2868294704390429261906180414031879083402140a3106310431090a860a880a6a086908660a4908470436341a0418041704140314310
private theorem box8291_3_gram7_checked : box8291_3_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box8291_3_gram7_run (by decide +kernel)

def box8291_3_gram1 : Tree 12 := .split 0 0x0 0 4 (77890455522366) box8291_3_gram2 box8291_3_gram7
private theorem box8291_3_gram1_checked : box8291_3_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_3_gram1_run box8291_3_gram1_left_eq box8291_3_gram1_right_eq box8291_3_gram2_checked box8291_3_gram7_checked

private def box8291_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram0_right.bind (run row8291Orientation.signs 1 0x5062))).map Grid.toRows)
private def box8291_3_gram8_run0 : Option (Grid 12) := box8291_3_gram8_run0Rows.map Grid.ofRows
private theorem box8291_3_gram8_run0_eq : (box8291_3_gram0_right.bind (run row8291Orientation.signs 1 0x5062)) = box8291_3_gram8_run0 := by decide +kernel

private theorem box8291_3_gram8_run : box8291_3_gram0_right.bind (run row8291Orientation.signs 1 0x5062) = box8291_3_gram8_run0 :=
  box8291_3_gram8_run0_eq

private def box8291_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram8_run0 0 0 0 4 (76124048873237) false).map Grid.toRows)
private def box8291_3_gram8_left : Option (Grid 12) := box8291_3_gram8_leftRows.map Grid.ofRows
private theorem box8291_3_gram8_left_eq : splitChild? row8291Orientation.signs box8291_3_gram8_run0 0 0 0 4 (76124048873237) false = box8291_3_gram8_left := by decide +kernel

private def box8291_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram8_run0 0 0 0 4 (76124048873237) true).map Grid.toRows)
private def box8291_3_gram8_right : Option (Grid 12) := box8291_3_gram8_rightRows.map Grid.ofRows
private theorem box8291_3_gram8_right_eq : splitChild? row8291Orientation.signs box8291_3_gram8_run0 0 0 0 4 (76124048873237) true = box8291_3_gram8_right := by decide +kernel

private def box8291_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram8_left.bind (run row8291Orientation.signs 1 0x7031))).map Grid.toRows)
private def box8291_3_gram9_run0 : Option (Grid 12) := box8291_3_gram9_run0Rows.map Grid.ofRows
private theorem box8291_3_gram9_run0_eq : (box8291_3_gram8_left.bind (run row8291Orientation.signs 1 0x7031)) = box8291_3_gram9_run0 := by decide +kernel

private theorem box8291_3_gram9_run : box8291_3_gram8_left.bind (run row8291Orientation.signs 1 0x7031) = box8291_3_gram9_run0 :=
  box8291_3_gram9_run0_eq

private def box8291_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram9_run0 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box8291_3_gram9_left : Option (Grid 12) := box8291_3_gram9_leftRows.map Grid.ofRows
private theorem box8291_3_gram9_left_eq : splitChild? row8291Orientation.signs box8291_3_gram9_run0 0 0 0 6 (158156286363844) false = box8291_3_gram9_left := by decide +kernel

private def box8291_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram9_run0 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box8291_3_gram9_right : Option (Grid 12) := box8291_3_gram9_rightRows.map Grid.ofRows
private theorem box8291_3_gram9_right_eq : splitChild? row8291Orientation.signs box8291_3_gram9_run0 0 0 0 6 (158156286363844) true = box8291_3_gram9_right := by decide +kernel

private theorem box8291_3_gram10_run : box8291_3_gram9_left.bind (run row8291Orientation.signs 0 0x0) = box8291_3_gram9_left :=
  run_from_zero row8291Orientation.signs 0 box8291_3_gram9_left

private def box8291_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram9_left 0 0 0 4 (46476157014939) false).map Grid.toRows)
private def box8291_3_gram10_left : Option (Grid 12) := box8291_3_gram10_leftRows.map Grid.ofRows
private theorem box8291_3_gram10_left_eq : splitChild? row8291Orientation.signs box8291_3_gram9_left 0 0 0 4 (46476157014939) false = box8291_3_gram10_left := by decide +kernel

private def box8291_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram9_left 0 0 0 4 (46476157014939) true).map Grid.toRows)
private def box8291_3_gram10_right : Option (Grid 12) := box8291_3_gram10_rightRows.map Grid.ofRows
private theorem box8291_3_gram10_right_eq : splitChild? row8291Orientation.signs box8291_3_gram9_left 0 0 0 4 (46476157014939) true = box8291_3_gram10_right := by decide +kernel

private def box8291_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram10_left.bind (run row8291Orientation.signs 18 0x769854a287a9a286a7928296a28682949261927672407230213090a47043904132404310))).map Grid.toRows)
private def box8291_3_gram11_run0 : Option (Grid 12) := box8291_3_gram11_run0Rows.map Grid.ofRows
private theorem box8291_3_gram11_run0_eq : (box8291_3_gram10_left.bind (run row8291Orientation.signs 18 0x769854a287a9a286a7928296a28682949261927672407230213090a47043904132404310)) = box8291_3_gram11_run0 := by decide +kernel

private theorem box8291_3_gram11_run : box8291_3_gram10_left.bind (run row8291Orientation.signs 18 0x769854a287a9a286a7928296a28682949261927672407230213090a47043904132404310) = box8291_3_gram11_run0 :=
  box8291_3_gram11_run0_eq

private def box8291_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram11_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box8291_3_gram11_left : Option (Grid 12) := box8291_3_gram11_leftRows.map Grid.ofRows
private theorem box8291_3_gram11_left_eq : splitChild? row8291Orientation.signs box8291_3_gram11_run0 0 0 0 6 (134601616162643) false = box8291_3_gram11_left := by decide +kernel

private def box8291_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram11_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box8291_3_gram11_right : Option (Grid 12) := box8291_3_gram11_rightRows.map Grid.ofRows
private theorem box8291_3_gram11_right_eq : splitChild? row8291Orientation.signs box8291_3_gram11_run0 0 0 0 6 (134601616162643) true = box8291_3_gram11_right := by decide +kernel

private def box8291_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram11_left.bind (run row8291Orientation.signs 29 0x605265a850a885b780a6a076754285a054a0a74076407540723087a980a6a076a064706450a27691a7407130a09880a67096a084906480648062))).map Grid.toRows)
private def box8291_3_gram12_run0 : Option (Grid 12) := box8291_3_gram12_run0Rows.map Grid.ofRows
private theorem box8291_3_gram12_run0_eq : (box8291_3_gram11_left.bind (run row8291Orientation.signs 29 0x605265a850a885b780a6a076754285a054a0a74076407540723087a980a6a076a064706450a27691a7407130a09880a67096a084906480648062)) = box8291_3_gram12_run0 := by decide +kernel

private theorem box8291_3_gram12_run : box8291_3_gram11_left.bind (run row8291Orientation.signs 29 0x605265a850a885b780a6a076754285a054a0a74076407540723087a980a6a076a064706450a27691a7407130a09880a67096a084906480648062) = box8291_3_gram12_run0 :=
  box8291_3_gram12_run0_eq

def box8291_3_gram12 : Tree 12 := .close 29 0x605265a850a885b780a6a076754285a054a0a74076407540723087a980a6a076a064706450a27691a7407130a09880a67096a084906480648062
private theorem box8291_3_gram12_checked : box8291_3_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box8291_3_gram12_run (by decide +kernel)

private def box8291_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram11_right.bind (run row8291Orientation.signs 3 0x80a6a0645062))).map Grid.toRows)
private def box8291_3_gram13_run0 : Option (Grid 12) := box8291_3_gram13_run0Rows.map Grid.ofRows
private theorem box8291_3_gram13_run0_eq : (box8291_3_gram11_right.bind (run row8291Orientation.signs 3 0x80a6a0645062)) = box8291_3_gram13_run0 := by decide +kernel

private theorem box8291_3_gram13_run : box8291_3_gram11_right.bind (run row8291Orientation.signs 3 0x80a6a0645062) = box8291_3_gram13_run0 :=
  box8291_3_gram13_run0_eq

private def box8291_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram13_run0 0 0 0 4 (31652211085790) false).map Grid.toRows)
private def box8291_3_gram13_left : Option (Grid 12) := box8291_3_gram13_leftRows.map Grid.ofRows
private theorem box8291_3_gram13_left_eq : splitChild? row8291Orientation.signs box8291_3_gram13_run0 0 0 0 4 (31652211085790) false = box8291_3_gram13_left := by decide +kernel

private def box8291_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram13_run0 0 0 0 4 (31652211085790) true).map Grid.toRows)
private def box8291_3_gram13_right : Option (Grid 12) := box8291_3_gram13_rightRows.map Grid.ofRows
private theorem box8291_3_gram13_right_eq : splitChild? row8291Orientation.signs box8291_3_gram13_run0 0 0 0 4 (31652211085790) true = box8291_3_gram13_right := by decide +kernel

private def box8291_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram13_left.bind (run row8291Orientation.signs 17 0x50a885b77542504254a0724087a972a5a06450a2a780a08480647043806275404310))).map Grid.toRows)
private def box8291_3_gram14_run0 : Option (Grid 12) := box8291_3_gram14_run0Rows.map Grid.ofRows
private theorem box8291_3_gram14_run0_eq : (box8291_3_gram13_left.bind (run row8291Orientation.signs 17 0x50a885b77542504254a0724087a972a5a06450a2a780a08480647043806275404310)) = box8291_3_gram14_run0 := by decide +kernel

private theorem box8291_3_gram14_run : box8291_3_gram13_left.bind (run row8291Orientation.signs 17 0x50a885b77542504254a0724087a972a5a06450a2a780a08480647043806275404310) = box8291_3_gram14_run0 :=
  box8291_3_gram14_run0_eq

def box8291_3_gram14 : Tree 12 := .close 17 0x50a885b77542504254a0724087a972a5a06450a2a780a08480647043806275404310
private theorem box8291_3_gram14_checked : box8291_3_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box8291_3_gram14_run (by decide +kernel)

private def box8291_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram13_right.bind (run row8291Orientation.signs 21 0x72a5a752a78075407240a098a28672b58294b24370438062b34290428291926180417540324021404310))).map Grid.toRows)
private def box8291_3_gram15_run0 : Option (Grid 12) := box8291_3_gram15_run0Rows.map Grid.ofRows
private theorem box8291_3_gram15_run0_eq : (box8291_3_gram13_right.bind (run row8291Orientation.signs 21 0x72a5a752a78075407240a098a28672b58294b24370438062b34290428291926180417540324021404310)) = box8291_3_gram15_run0 := by decide +kernel

private theorem box8291_3_gram15_run : box8291_3_gram13_right.bind (run row8291Orientation.signs 21 0x72a5a752a78075407240a098a28672b58294b24370438062b34290428291926180417540324021404310) = box8291_3_gram15_run0 :=
  box8291_3_gram15_run0_eq

def box8291_3_gram15 : Tree 12 := .close 21 0x72a5a752a78075407240a098a28672b58294b24370438062b34290428291926180417540324021404310
private theorem box8291_3_gram15_checked : box8291_3_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box8291_3_gram15_run (by decide +kernel)

def box8291_3_gram13 : Tree 12 := .split 3 0x80a6a0645062 0 4 (31652211085790) box8291_3_gram14 box8291_3_gram15
private theorem box8291_3_gram13_checked : box8291_3_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_3_gram13_run box8291_3_gram13_left_eq box8291_3_gram13_right_eq box8291_3_gram14_checked box8291_3_gram15_checked

def box8291_3_gram11 : Tree 12 := .split 18 0x769854a287a9a286a7928296a28682949261927672407230213090a47043904132404310 0 6 (134601616162643) box8291_3_gram12 box8291_3_gram13
private theorem box8291_3_gram11_checked : box8291_3_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box8291_3_gram11_run box8291_3_gram11_left_eq box8291_3_gram11_right_eq box8291_3_gram12_checked box8291_3_gram13_checked

private def box8291_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram10_right.bind (run row8291Orientation.signs 25 0xa25454a2547275407240542072b5b2a542a55074b24354a250a2b34275407230b397a2868294704393429261324021404310))).map Grid.toRows)
private def box8291_3_gram16_run0 : Option (Grid 12) := box8291_3_gram16_run0Rows.map Grid.ofRows
private theorem box8291_3_gram16_run0_eq : (box8291_3_gram10_right.bind (run row8291Orientation.signs 25 0xa25454a2547275407240542072b5b2a542a55074b24354a250a2b34275407230b397a2868294704393429261324021404310)) = box8291_3_gram16_run0 := by decide +kernel

private theorem box8291_3_gram16_run : box8291_3_gram10_right.bind (run row8291Orientation.signs 25 0xa25454a2547275407240542072b5b2a542a55074b24354a250a2b34275407230b397a2868294704393429261324021404310) = box8291_3_gram16_run0 :=
  box8291_3_gram16_run0_eq

def box8291_3_gram16 : Tree 12 := .close 25 0xa25454a2547275407240542072b5b2a542a55074b24354a250a2b34275407230b397a2868294704393429261324021404310
private theorem box8291_3_gram16_checked : box8291_3_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box8291_3_gram16_run (by decide +kernel)

def box8291_3_gram10 : Tree 12 := .split 0 0x0 0 4 (46476157014939) box8291_3_gram11 box8291_3_gram16
private theorem box8291_3_gram10_checked : box8291_3_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box8291_3_gram10_run box8291_3_gram10_left_eq box8291_3_gram10_right_eq box8291_3_gram11_checked box8291_3_gram16_checked

private def box8291_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram9_right.bind (run row8291Orientation.signs 32 0x8094906292868290926192868290213092868094906282903240431040969286809490628290926080949062926090849062926080a69084a064806490626320))).map Grid.toRows)
private def box8291_3_gram17_run0 : Option (Grid 12) := box8291_3_gram17_run0Rows.map Grid.ofRows
private theorem box8291_3_gram17_run0_eq : (box8291_3_gram9_right.bind (run row8291Orientation.signs 32 0x8094906292868290926192868290213092868094906282903240431040969286809490628290926080949062926090849062926080a69084a064806490626320)) = box8291_3_gram17_run0 := by decide +kernel

private theorem box8291_3_gram17_run : box8291_3_gram9_right.bind (run row8291Orientation.signs 32 0x8094906292868290926192868290213092868094906282903240431040969286809490628290926080949062926090849062926080a69084a064806490626320) = box8291_3_gram17_run0 :=
  box8291_3_gram17_run0_eq

private def box8291_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram17_run0 0 0 0 4 (44736556534455) false).map Grid.toRows)
private def box8291_3_gram17_left : Option (Grid 12) := box8291_3_gram17_leftRows.map Grid.ofRows
private theorem box8291_3_gram17_left_eq : splitChild? row8291Orientation.signs box8291_3_gram17_run0 0 0 0 4 (44736556534455) false = box8291_3_gram17_left := by decide +kernel

private def box8291_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_3_gram17_run0 0 0 0 4 (44736556534455) true).map Grid.toRows)
private def box8291_3_gram17_right : Option (Grid 12) := box8291_3_gram17_rightRows.map Grid.ofRows
private theorem box8291_3_gram17_right_eq : splitChild? row8291Orientation.signs box8291_3_gram17_run0 0 0 0 4 (44736556534455) true = box8291_3_gram17_right := by decide +kernel

private def box8291_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram17_left.bind (run row8291Orientation.signs 32 0x65a885b785a66532754053403240652087a953b742a55074704354a250a2a792b3426342a04260424321754032402140a286b2a542a5704354a250a2504243218240724021402130a098a2868294809490428240324042a5809490627230a28692867043824032404310))).map Grid.toRows)
private def box8291_3_gram18_run0 : Option (Grid 12) := box8291_3_gram18_run0Rows.map Grid.ofRows
private theorem box8291_3_gram18_run0_eq : (box8291_3_gram17_left.bind (run row8291Orientation.signs 32 0x65a885b785a66532754053403240652087a953b742a55074704354a250a2a792b3426342a04260424321754032402140a286b2a542a5704354a250a2504243218240724021402130a098a2868294809490428240324042a5809490627230a28692867043824032404310)) = box8291_3_gram18_run0 := by decide +kernel

private def box8291_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram18_run0.bind (run row8291Orientation.signs 21 0x65a885b785a66532754053403240652087a953b742a55074704354a250a2a792b3426342a04260424321))).map Grid.toRows)
private def box8291_3_gram18_run32 : Option (Grid 12) := box8291_3_gram18_run32Rows.map Grid.ofRows
private theorem box8291_3_gram18_run32_eq : (box8291_3_gram18_run0.bind (run row8291Orientation.signs 21 0x65a885b785a66532754053403240652087a953b742a55074704354a250a2a792b3426342a04260424321)) = box8291_3_gram18_run32 := by decide +kernel

private theorem box8291_3_gram18_run : box8291_3_gram17_left.bind (run row8291Orientation.signs 53 0x65a885b785a66532754053403240652087a953b742a55074704354a250a2a792b3426342a04260424321754032402140a286b2a542a5704354a250a2504243218240724021402130a098a2868294809490428240324042a5809490627230a28692867043824032404310) = box8291_3_gram18_run32 :=
  run_from_eq row8291Orientation.signs 32 21 0x65a885b785a66532754053403240652087a953b742a55074704354a250a2a792b3426342a04260424321754032402140a286b2a542a5704354a250a2504243218240724021402130a098a2868294809490428240324042a5809490627230a28692867043824032404310 box8291_3_gram18_run0_eq (box8291_3_gram18_run32_eq)

def box8291_3_gram18 : Tree 12 := .close 53 0x65a885b785a66532754053403240652087a953b742a55074704354a250a2a792b3426342a04260424321754032402140a286b2a542a5704354a250a2504243218240724021402130a098a2868294809490428240324042a5809490627230a28692867043824032404310
private theorem box8291_3_gram18_checked : box8291_3_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box8291_3_gram18_run (by decide +kernel)

private def box8291_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram17_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_3_gram19_run0 : Option (Grid 12) := box8291_3_gram19_run0Rows.map Grid.ofRows
private theorem box8291_3_gram19_run0_eq : (box8291_3_gram17_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_3_gram19_run0 := by decide +kernel

private theorem box8291_3_gram19_run : box8291_3_gram17_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_3_gram19_run0 :=
  box8291_3_gram19_run0_eq

def box8291_3_gram19 : Tree 12 := .close 1 0x6140
private theorem box8291_3_gram19_checked : box8291_3_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box8291_3_gram19_run (by decide +kernel)

def box8291_3_gram17 : Tree 12 := .split 32 0x8094906292868290926192868290213092868094906282903240431040969286809490628290926080949062926090849062926080a69084a064806490626320 0 4 (44736556534455) box8291_3_gram18 box8291_3_gram19
private theorem box8291_3_gram17_checked : box8291_3_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box8291_3_gram17_run box8291_3_gram17_left_eq box8291_3_gram17_right_eq box8291_3_gram18_checked box8291_3_gram19_checked

def box8291_3_gram9 : Tree 12 := .split 1 0x7031 0 6 (158156286363844) box8291_3_gram10 box8291_3_gram17
private theorem box8291_3_gram9_checked : box8291_3_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box8291_3_gram9_run box8291_3_gram9_left_eq box8291_3_gram9_right_eq box8291_3_gram10_checked box8291_3_gram17_checked

private def box8291_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram8_right.bind (run row8291Orientation.signs 32 0x82b7b287829672b5b2a58264b2437243b34292618790754032402140b487b387a286b2a542a583745074704354a250a287908290729083404310a2868294908470439261804140312140431080949062604140314310))).map Grid.toRows)
private def box8291_3_gram20_run0 : Option (Grid 12) := box8291_3_gram20_run0Rows.map Grid.ofRows
private theorem box8291_3_gram20_run0_eq : (box8291_3_gram8_right.bind (run row8291Orientation.signs 32 0x82b7b287829672b5b2a58264b2437243b34292618790754032402140b487b387a286b2a542a583745074704354a250a287908290729083404310a2868294908470439261804140312140431080949062604140314310)) = box8291_3_gram20_run0 := by decide +kernel

private def box8291_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_3_gram20_run0.bind (run row8291Orientation.signs 11 0x82b7b287829672b5b2a58264b2437243b34292618790))).map Grid.toRows)
private def box8291_3_gram20_run32 : Option (Grid 12) := box8291_3_gram20_run32Rows.map Grid.ofRows
private theorem box8291_3_gram20_run32_eq : (box8291_3_gram20_run0.bind (run row8291Orientation.signs 11 0x82b7b287829672b5b2a58264b2437243b34292618790)) = box8291_3_gram20_run32 := by decide +kernel

private theorem box8291_3_gram20_run : box8291_3_gram8_right.bind (run row8291Orientation.signs 43 0x82b7b287829672b5b2a58264b2437243b34292618790754032402140b487b387a286b2a542a583745074704354a250a287908290729083404310a2868294908470439261804140312140431080949062604140314310) = box8291_3_gram20_run32 :=
  run_from_eq row8291Orientation.signs 32 11 0x82b7b287829672b5b2a58264b2437243b34292618790754032402140b487b387a286b2a542a583745074704354a250a287908290729083404310a2868294908470439261804140312140431080949062604140314310 box8291_3_gram20_run0_eq (box8291_3_gram20_run32_eq)

def box8291_3_gram20 : Tree 12 := .close 43 0x82b7b287829672b5b2a58264b2437243b34292618790754032402140b487b387a286b2a542a583745074704354a250a287908290729083404310a2868294908470439261804140312140431080949062604140314310
private theorem box8291_3_gram20_checked : box8291_3_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_3_gram20_run (by decide +kernel)

def box8291_3_gram8 : Tree 12 := .split 1 0x5062 0 4 (76124048873237) box8291_3_gram9 box8291_3_gram20
private theorem box8291_3_gram8_checked : box8291_3_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_3_gram8_run box8291_3_gram8_left_eq box8291_3_gram8_right_eq box8291_3_gram9_checked box8291_3_gram20_checked

def box8291_3_gram0 : Tree 12 := .split 11 0x321087a9b4a854a8a864714343718341a04140212140 0 6 (111046945961443) box8291_3_gram1 box8291_3_gram8
private theorem box8291_3_gram0_checked : box8291_3_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_3_start = true :=
  Tree.checkToFrom_split_eq box8291_3_gram0_run box8291_3_gram0_left_eq box8291_3_gram0_right_eq box8291_3_gram1_checked box8291_3_gram8_checked

def box8291_3 : CoherenceTree 12 := .box box8291_3_gram0

theorem box8291_3_checked : box8291_3.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box8291_3_gram0)
    box8291_3_start_eq box8291_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
