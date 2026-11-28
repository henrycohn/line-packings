module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram264_right.bind (run row30328Orientation.signs 4 0x65a772a6a6b5ba75))).map Grid.toRows)
private def box30328_10_gram328_run0 : Option (Grid 12) := box30328_10_gram328_run0Rows.map Grid.ofRows
private theorem box30328_10_gram328_run0_eq : (box30328_10_gram264_right.bind (run row30328Orientation.signs 4 0x65a772a6a6b5ba75)) = box30328_10_gram328_run0 := by decide +kernel

private theorem box30328_10_gram328_run : box30328_10_gram264_right.bind (run row30328Orientation.signs 4 0x65a772a6a6b5ba75) = box30328_10_gram328_run0 :=
  box30328_10_gram328_run0_eq

private def box30328_10_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram328_run0 0 0 0 5 (159110724029403) false).map Grid.toRows)
private def box30328_10_gram328_left : Option (Grid 12) := box30328_10_gram328_leftRows.map Grid.ofRows
private theorem box30328_10_gram328_left_eq : splitChild? row30328Orientation.signs box30328_10_gram328_run0 0 0 0 5 (159110724029403) false = box30328_10_gram328_left := by decide +kernel

private def box30328_10_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram328_run0 0 0 0 5 (159110724029403) true).map Grid.toRows)
private def box30328_10_gram328_right : Option (Grid 12) := box30328_10_gram328_rightRows.map Grid.ofRows
private theorem box30328_10_gram328_right_eq : splitChild? row30328Orientation.signs box30328_10_gram328_run0 0 0 0 5 (159110724029403) true = box30328_10_gram328_right := by decide +kernel

private theorem box30328_10_gram329_run : box30328_10_gram328_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram328_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram328_left

private def box30328_10_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram328_left 0 0 0 7 (159110724029403) false).map Grid.toRows)
private def box30328_10_gram329_left : Option (Grid 12) := box30328_10_gram329_leftRows.map Grid.ofRows
private theorem box30328_10_gram329_left_eq : splitChild? row30328Orientation.signs box30328_10_gram328_left 0 0 0 7 (159110724029403) false = box30328_10_gram329_left := by decide +kernel

private def box30328_10_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram328_left 0 0 0 7 (159110724029403) true).map Grid.toRows)
private def box30328_10_gram329_right : Option (Grid 12) := box30328_10_gram329_rightRows.map Grid.ofRows
private theorem box30328_10_gram329_right_eq : splitChild? row30328Orientation.signs box30328_10_gram328_left 0 0 0 7 (159110724029403) true = box30328_10_gram329_right := by decide +kernel

private theorem box30328_10_gram330_run : box30328_10_gram329_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram329_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram329_left

private def box30328_10_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram329_left 0 0 5 7 (-76093707811681) false).map Grid.toRows)
private def box30328_10_gram330_left : Option (Grid 12) := box30328_10_gram330_leftRows.map Grid.ofRows
private theorem box30328_10_gram330_left_eq : splitChild? row30328Orientation.signs box30328_10_gram329_left 0 0 5 7 (-76093707811681) false = box30328_10_gram330_left := by decide +kernel

private def box30328_10_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram329_left 0 0 5 7 (-76093707811681) true).map Grid.toRows)
private def box30328_10_gram330_right : Option (Grid 12) := box30328_10_gram330_rightRows.map Grid.ofRows
private theorem box30328_10_gram330_right_eq : splitChild? row30328Orientation.signs box30328_10_gram329_left 0 0 5 7 (-76093707811681) true = box30328_10_gram330_right := by decide +kernel

private def box30328_10_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram330_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_10_gram331_run0 : Option (Grid 12) := box30328_10_gram331_run0Rows.map Grid.ofRows
private theorem box30328_10_gram331_run0_eq : (box30328_10_gram330_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75)) = box30328_10_gram331_run0 := by decide +kernel

private theorem box30328_10_gram331_run : box30328_10_gram330_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75) = box30328_10_gram331_run0 :=
  box30328_10_gram331_run0_eq

private def box30328_10_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram331_run0 0 0 0 5 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram331_left : Option (Grid 12) := box30328_10_gram331_leftRows.map Grid.ofRows
private theorem box30328_10_gram331_left_eq : splitChild? row30328Orientation.signs box30328_10_gram331_run0 0 0 0 5 (135756195730783) false = box30328_10_gram331_left := by decide +kernel

private def box30328_10_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram331_run0 0 0 0 5 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram331_right : Option (Grid 12) := box30328_10_gram331_rightRows.map Grid.ofRows
private theorem box30328_10_gram331_right_eq : splitChild? row30328Orientation.signs box30328_10_gram331_run0 0 0 0 5 (135756195730783) true = box30328_10_gram331_right := by decide +kernel

private def box30328_10_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram331_left.bind (run row30328Orientation.signs 26 0x765363526532538032505310321063b853b76587b387867580523180825081508730805282303120321082b63180865081502150))).map Grid.toRows)
private def box30328_10_gram332_run0 : Option (Grid 12) := box30328_10_gram332_run0Rows.map Grid.ofRows
private theorem box30328_10_gram332_run0_eq : (box30328_10_gram331_left.bind (run row30328Orientation.signs 26 0x765363526532538032505310321063b853b76587b387867580523180825081508730805282303120321082b63180865081502150)) = box30328_10_gram332_run0 := by decide +kernel

private theorem box30328_10_gram332_run : box30328_10_gram331_left.bind (run row30328Orientation.signs 26 0x765363526532538032505310321063b853b76587b387867580523180825081508730805282303120321082b63180865081502150) = box30328_10_gram332_run0 :=
  box30328_10_gram332_run0_eq

def box30328_10_gram332 : Tree 12 := .close 26 0x765363526532538032505310321063b853b76587b387867580523180825081508730805282303120321082b63180865081502150
private theorem box30328_10_gram332_checked : box30328_10_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram331_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram332_run (by decide +kernel)

private def box30328_10_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram331_right.bind (run row30328Orientation.signs 17 0x87608730763063b8b387867580528250873082108052821082b66052865081502150))).map Grid.toRows)
private def box30328_10_gram333_run0 : Option (Grid 12) := box30328_10_gram333_run0Rows.map Grid.ofRows
private theorem box30328_10_gram333_run0_eq : (box30328_10_gram331_right.bind (run row30328Orientation.signs 17 0x87608730763063b8b387867580528250873082108052821082b66052865081502150)) = box30328_10_gram333_run0 := by decide +kernel

private theorem box30328_10_gram333_run : box30328_10_gram331_right.bind (run row30328Orientation.signs 17 0x87608730763063b8b387867580528250873082108052821082b66052865081502150) = box30328_10_gram333_run0 :=
  box30328_10_gram333_run0_eq

def box30328_10_gram333 : Tree 12 := .close 17 0x87608730763063b8b387867580528250873082108052821082b66052865081502150
private theorem box30328_10_gram333_checked : box30328_10_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram331_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram333_run (by decide +kernel)

def box30328_10_gram331 : Tree 12 := .split 8 0xb2a680736052a6b765b7b3a787b5ba75 0 5 (135756195730783) box30328_10_gram332 box30328_10_gram333
private theorem box30328_10_gram331_checked : box30328_10_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram330_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram331_run box30328_10_gram331_left_eq box30328_10_gram331_right_eq box30328_10_gram332_checked box30328_10_gram333_checked

private def box30328_10_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram330_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_10_gram334_run0 : Option (Grid 12) := box30328_10_gram334_run0Rows.map Grid.ofRows
private theorem box30328_10_gram334_run0_eq : (box30328_10_gram330_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_10_gram334_run0 := by decide +kernel

private theorem box30328_10_gram334_run : box30328_10_gram330_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_10_gram334_run0 :=
  box30328_10_gram334_run0_eq

def box30328_10_gram334 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_10_gram334_checked : box30328_10_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram330_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram334_run (by decide +kernel)

def box30328_10_gram330 : Tree 12 := .split 0 0x0 5 7 (-76093707811681) box30328_10_gram331 box30328_10_gram334
private theorem box30328_10_gram330_checked : box30328_10_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram329_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram330_run box30328_10_gram330_left_eq box30328_10_gram330_right_eq box30328_10_gram331_checked box30328_10_gram334_checked

private def box30328_10_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram329_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230))).map Grid.toRows)
private def box30328_10_gram335_run0 : Option (Grid 12) := box30328_10_gram335_run0Rows.map Grid.ofRows
private theorem box30328_10_gram335_run0_eq : (box30328_10_gram329_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230)) = box30328_10_gram335_run0 := by decide +kernel

private theorem box30328_10_gram335_run : box30328_10_gram329_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230) = box30328_10_gram335_run0 :=
  box30328_10_gram335_run0_eq

def box30328_10_gram335 : Tree 12 := .close 11 0xa27332707230a32032a7a073a372327072a6a6727230
private theorem box30328_10_gram335_checked : box30328_10_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram329_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram335_run (by decide +kernel)

def box30328_10_gram329 : Tree 12 := .split 0 0x0 0 7 (159110724029403) box30328_10_gram330 box30328_10_gram335
private theorem box30328_10_gram329_checked : box30328_10_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram328_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram329_run box30328_10_gram329_left_eq box30328_10_gram329_right_eq box30328_10_gram330_checked box30328_10_gram335_checked

private def box30328_10_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram328_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_10_gram336_run0 : Option (Grid 12) := box30328_10_gram336_run0Rows.map Grid.ofRows
private theorem box30328_10_gram336_run0_eq : (box30328_10_gram328_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_10_gram336_run0 := by decide +kernel

private theorem box30328_10_gram336_run : box30328_10_gram328_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_10_gram336_run0 :=
  box30328_10_gram336_run0_eq

private def box30328_10_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram336_run0 0 0 0 7 (159110724029403) false).map Grid.toRows)
private def box30328_10_gram336_left : Option (Grid 12) := box30328_10_gram336_leftRows.map Grid.ofRows
private theorem box30328_10_gram336_left_eq : splitChild? row30328Orientation.signs box30328_10_gram336_run0 0 0 0 7 (159110724029403) false = box30328_10_gram336_left := by decide +kernel

private def box30328_10_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram336_run0 0 0 0 7 (159110724029403) true).map Grid.toRows)
private def box30328_10_gram336_right : Option (Grid 12) := box30328_10_gram336_rightRows.map Grid.ofRows
private theorem box30328_10_gram336_right_eq : splitChild? row30328Orientation.signs box30328_10_gram336_run0 0 0 0 7 (159110724029403) true = box30328_10_gram336_right := by decide +kernel

private theorem box30328_10_gram337_run : box30328_10_gram336_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram336_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram336_left

private def box30328_10_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram336_left 0 0 5 7 (-76093707811681) false).map Grid.toRows)
private def box30328_10_gram337_left : Option (Grid 12) := box30328_10_gram337_leftRows.map Grid.ofRows
private theorem box30328_10_gram337_left_eq : splitChild? row30328Orientation.signs box30328_10_gram336_left 0 0 5 7 (-76093707811681) false = box30328_10_gram337_left := by decide +kernel

private def box30328_10_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram336_left 0 0 5 7 (-76093707811681) true).map Grid.toRows)
private def box30328_10_gram337_right : Option (Grid 12) := box30328_10_gram337_rightRows.map Grid.ofRows
private theorem box30328_10_gram337_right_eq : splitChild? row30328Orientation.signs box30328_10_gram336_left 0 0 5 7 (-76093707811681) true = box30328_10_gram337_right := by decide +kernel

private def box30328_10_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram337_left.bind (run row30328Orientation.signs 10 0xb2a672a680736052a6b765b7a3b7b3a787b5ba75))).map Grid.toRows)
private def box30328_10_gram338_run0 : Option (Grid 12) := box30328_10_gram338_run0Rows.map Grid.ofRows
private theorem box30328_10_gram338_run0_eq : (box30328_10_gram337_left.bind (run row30328Orientation.signs 10 0xb2a672a680736052a6b765b7a3b7b3a787b5ba75)) = box30328_10_gram338_run0 := by decide +kernel

private theorem box30328_10_gram338_run : box30328_10_gram337_left.bind (run row30328Orientation.signs 10 0xb2a672a680736052a6b765b7a3b7b3a787b5ba75) = box30328_10_gram338_run0 :=
  box30328_10_gram338_run0_eq

private def box30328_10_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram338_run0 0 0 0 5 (182465252328023) false).map Grid.toRows)
private def box30328_10_gram338_left : Option (Grid 12) := box30328_10_gram338_leftRows.map Grid.ofRows
private theorem box30328_10_gram338_left_eq : splitChild? row30328Orientation.signs box30328_10_gram338_run0 0 0 0 5 (182465252328023) false = box30328_10_gram338_left := by decide +kernel

private def box30328_10_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram338_run0 0 0 0 5 (182465252328023) true).map Grid.toRows)
private def box30328_10_gram338_right : Option (Grid 12) := box30328_10_gram338_rightRows.map Grid.ofRows
private theorem box30328_10_gram338_right_eq : splitChild? row30328Orientation.signs box30328_10_gram338_run0 0 0 0 5 (182465252328023) true = box30328_10_gram338_right := by decide +kernel

private def box30328_10_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram338_left.bind (run row30328Orientation.signs 2 0xb0766052))).map Grid.toRows)
private def box30328_10_gram339_run0 : Option (Grid 12) := box30328_10_gram339_run0Rows.map Grid.ofRows
private theorem box30328_10_gram339_run0_eq : (box30328_10_gram338_left.bind (run row30328Orientation.signs 2 0xb0766052)) = box30328_10_gram339_run0 := by decide +kernel

private theorem box30328_10_gram339_run : box30328_10_gram338_left.bind (run row30328Orientation.signs 2 0xb0766052) = box30328_10_gram339_run0 :=
  box30328_10_gram339_run0_eq

private def box30328_10_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram339_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram339_left : Option (Grid 12) := box30328_10_gram339_leftRows.map Grid.ofRows
private theorem box30328_10_gram339_left_eq : splitChild? row30328Orientation.signs box30328_10_gram339_run0 0 0 0 7 (135756195730783) false = box30328_10_gram339_left := by decide +kernel

private def box30328_10_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram339_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram339_right : Option (Grid 12) := box30328_10_gram339_rightRows.map Grid.ofRows
private theorem box30328_10_gram339_right_eq : splitChild? row30328Orientation.signs box30328_10_gram339_run0 0 0 0 7 (135756195730783) true = box30328_10_gram339_right := by decide +kernel

private def box30328_10_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram339_left.bind (run row30328Orientation.signs 7 0x8560652060b8b0a7807386708760))).map Grid.toRows)
private def box30328_10_gram340_run0 : Option (Grid 12) := box30328_10_gram340_run0Rows.map Grid.ofRows
private theorem box30328_10_gram340_run0_eq : (box30328_10_gram339_left.bind (run row30328Orientation.signs 7 0x8560652060b8b0a7807386708760)) = box30328_10_gram340_run0 := by decide +kernel

private theorem box30328_10_gram340_run : box30328_10_gram339_left.bind (run row30328Orientation.signs 7 0x8560652060b8b0a7807386708760) = box30328_10_gram340_run0 :=
  box30328_10_gram340_run0_eq

def box30328_10_gram340 : Tree 12 := .close 7 0x8560652060b8b0a7807386708760
private theorem box30328_10_gram340_checked : box30328_10_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram339_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram340_run (by decide +kernel)

private def box30328_10_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram339_right.bind (run row30328Orientation.signs 9 0x807380528760823082b68073867032707230))).map Grid.toRows)
private def box30328_10_gram341_run0 : Option (Grid 12) := box30328_10_gram341_run0Rows.map Grid.ofRows
private theorem box30328_10_gram341_run0_eq : (box30328_10_gram339_right.bind (run row30328Orientation.signs 9 0x807380528760823082b68073867032707230)) = box30328_10_gram341_run0 := by decide +kernel

private theorem box30328_10_gram341_run : box30328_10_gram339_right.bind (run row30328Orientation.signs 9 0x807380528760823082b68073867032707230) = box30328_10_gram341_run0 :=
  box30328_10_gram341_run0_eq

def box30328_10_gram341 : Tree 12 := .close 9 0x807380528760823082b68073867032707230
private theorem box30328_10_gram341_checked : box30328_10_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram339_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram341_run (by decide +kernel)

def box30328_10_gram339 : Tree 12 := .split 2 0xb0766052 0 7 (135756195730783) box30328_10_gram340 box30328_10_gram341
private theorem box30328_10_gram339_checked : box30328_10_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram338_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram339_run box30328_10_gram339_left_eq box30328_10_gram339_right_eq box30328_10_gram340_checked box30328_10_gram341_checked

private def box30328_10_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram338_right.bind (run row30328Orientation.signs 32 0x6520658760736372605232a0873063b8a3b76587b38780528250873082b68675807380528250873082b6867587658073805282a082306520a8b782b6867587658073605265208765605232a06520a05260526520))).map Grid.toRows)
private def box30328_10_gram342_run0 : Option (Grid 12) := box30328_10_gram342_run0Rows.map Grid.ofRows
private theorem box30328_10_gram342_run0_eq : (box30328_10_gram338_right.bind (run row30328Orientation.signs 32 0x6520658760736372605232a0873063b8a3b76587b38780528250873082b68675807380528250873082b6867587658073805282a082306520a8b782b6867587658073605265208765605232a06520a05260526520)) = box30328_10_gram342_run0 := by decide +kernel

private def box30328_10_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram342_run0.bind (run row30328Orientation.signs 10 0x6520658760736372605232a0873063b8a3b76587))).map Grid.toRows)
private def box30328_10_gram342_run32 : Option (Grid 12) := box30328_10_gram342_run32Rows.map Grid.ofRows
private theorem box30328_10_gram342_run32_eq : (box30328_10_gram342_run0.bind (run row30328Orientation.signs 10 0x6520658760736372605232a0873063b8a3b76587)) = box30328_10_gram342_run32 := by decide +kernel

private theorem box30328_10_gram342_run : box30328_10_gram338_right.bind (run row30328Orientation.signs 42 0x6520658760736372605232a0873063b8a3b76587b38780528250873082b68675807380528250873082b6867587658073805282a082306520a8b782b6867587658073605265208765605232a06520a05260526520) = box30328_10_gram342_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x6520658760736372605232a0873063b8a3b76587b38780528250873082b68675807380528250873082b6867587658073805282a082306520a8b782b6867587658073605265208765605232a06520a05260526520 box30328_10_gram342_run0_eq (box30328_10_gram342_run32_eq)

def box30328_10_gram342 : Tree 12 := .close 42 0x6520658760736372605232a0873063b8a3b76587b38780528250873082b68675807380528250873082b6867587658073805282a082306520a8b782b6867587658073605265208765605232a06520a05260526520
private theorem box30328_10_gram342_checked : box30328_10_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram338_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram342_run (by decide +kernel)

def box30328_10_gram338 : Tree 12 := .split 10 0xb2a672a680736052a6b765b7a3b7b3a787b5ba75 0 5 (182465252328023) box30328_10_gram339 box30328_10_gram342
private theorem box30328_10_gram338_checked : box30328_10_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram337_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram338_run box30328_10_gram338_left_eq box30328_10_gram338_right_eq box30328_10_gram339_checked box30328_10_gram342_checked

private def box30328_10_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram337_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_10_gram343_run0 : Option (Grid 12) := box30328_10_gram343_run0Rows.map Grid.ofRows
private theorem box30328_10_gram343_run0_eq : (box30328_10_gram337_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_10_gram343_run0 := by decide +kernel

private theorem box30328_10_gram343_run : box30328_10_gram337_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_10_gram343_run0 :=
  box30328_10_gram343_run0_eq

def box30328_10_gram343 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_10_gram343_checked : box30328_10_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram337_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram343_run (by decide +kernel)

def box30328_10_gram337 : Tree 12 := .split 0 0x0 5 7 (-76093707811681) box30328_10_gram338 box30328_10_gram343
private theorem box30328_10_gram337_checked : box30328_10_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram336_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram337_run box30328_10_gram337_left_eq box30328_10_gram337_right_eq box30328_10_gram338_checked box30328_10_gram343_checked

private def box30328_10_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram336_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a073a37272a6a67232707230))).map Grid.toRows)
private def box30328_10_gram344_run0 : Option (Grid 12) := box30328_10_gram344_run0Rows.map Grid.ofRows
private theorem box30328_10_gram344_run0_eq : (box30328_10_gram336_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a073a37272a6a67232707230)) = box30328_10_gram344_run0 := by decide +kernel

private theorem box30328_10_gram344_run : box30328_10_gram336_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a073a37272a6a67232707230) = box30328_10_gram344_run0 :=
  box30328_10_gram344_run0_eq

def box30328_10_gram344 : Tree 12 := .close 9 0xa073a32032a7a073a37272a6a67232707230
private theorem box30328_10_gram344_checked : box30328_10_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram336_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram344_run (by decide +kernel)

def box30328_10_gram336 : Tree 12 := .split 1 0xa052 0 7 (159110724029403) box30328_10_gram337 box30328_10_gram344
private theorem box30328_10_gram336_checked : box30328_10_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram328_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram336_run box30328_10_gram336_left_eq box30328_10_gram336_right_eq box30328_10_gram337_checked box30328_10_gram344_checked

def box30328_10_gram328 : Tree 12 := .split 4 0x65a772a6a6b5ba75 0 5 (159110724029403) box30328_10_gram329 box30328_10_gram336
theorem box30328_10_gram328_checked : box30328_10_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram264_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram328_run box30328_10_gram328_left_eq box30328_10_gram328_right_eq box30328_10_gram329_checked box30328_10_gram336_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
