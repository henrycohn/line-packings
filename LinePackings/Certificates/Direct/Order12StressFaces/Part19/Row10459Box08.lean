module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10459_8_start : Option (Grid 12) := box10459_8_startRows.map Grid.ofRows
private theorem box10459_8_start_eq : (some (angleStart row10459Pattern row10459Cuts (206743370393976, 207112806300908))) = box10459_8_start := by decide +kernel

private def box10459_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_start.bind (run row10459Orientation.signs 4 0x2130b0833270b3a8))).map Grid.toRows)
private def box10459_8_gram0_run0 : Option (Grid 12) := box10459_8_gram0_run0Rows.map Grid.ofRows
private theorem box10459_8_gram0_run0_eq : (box10459_8_start.bind (run row10459Orientation.signs 4 0x2130b0833270b3a8)) = box10459_8_gram0_run0 := by decide +kernel

private theorem box10459_8_gram0_run : box10459_8_start.bind (run row10459Orientation.signs 4 0x2130b0833270b3a8) = box10459_8_gram0_run0 :=
  box10459_8_gram0_run0_eq

private def box10459_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram0_run0 0 0 4 7 (-118197868734204) false).map Grid.toRows)
private def box10459_8_gram0_left : Option (Grid 12) := box10459_8_gram0_leftRows.map Grid.ofRows
private theorem box10459_8_gram0_left_eq : splitChild? row10459Orientation.signs box10459_8_gram0_run0 0 0 4 7 (-118197868734204) false = box10459_8_gram0_left := by decide +kernel

private def box10459_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram0_run0 0 0 4 7 (-118197868734204) true).map Grid.toRows)
private def box10459_8_gram0_right : Option (Grid 12) := box10459_8_gram0_rightRows.map Grid.ofRows
private theorem box10459_8_gram0_right_eq : splitChild? row10459Orientation.signs box10459_8_gram0_run0 0 0 4 7 (-118197868734204) true = box10459_8_gram0_right := by decide +kernel

private def box10459_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7))).map Grid.toRows)
private def box10459_8_gram1_run0 : Option (Grid 12) := box10459_8_gram1_run0Rows.map Grid.ofRows
private theorem box10459_8_gram1_run0_eq : (box10459_8_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7)) = box10459_8_gram1_run0 := by decide +kernel

private theorem box10459_8_gram1_run : box10459_8_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7) = box10459_8_gram1_run0 :=
  box10459_8_gram1_run0_eq

def box10459_8_gram1 : Tree 12 := .close 5 0x75a474a554a774a554a7
private theorem box10459_8_gram1_checked : box10459_8_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_8_gram1_run (by decide +kernel)

private def box10459_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram0_right.bind (run row10459Orientation.signs 32 0x74954031431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10459_8_gram2_run0 : Option (Grid 12) := box10459_8_gram2_run0Rows.map Grid.ofRows
private theorem box10459_8_gram2_run0_eq : (box10459_8_gram0_right.bind (run row10459Orientation.signs 32 0x74954031431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380431040314380431040314380431040314380431040314380)) = box10459_8_gram2_run0 := by decide +kernel

private def box10459_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram2_run0.bind (run row10459Orientation.signs 2 0x74954031))).map Grid.toRows)
private def box10459_8_gram2_run32 : Option (Grid 12) := box10459_8_gram2_run32Rows.map Grid.ofRows
private theorem box10459_8_gram2_run32_eq : (box10459_8_gram2_run0.bind (run row10459Orientation.signs 2 0x74954031)) = box10459_8_gram2_run32 := by decide +kernel

private theorem box10459_8_gram2_run : box10459_8_gram0_right.bind (run row10459Orientation.signs 34 0x74954031431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380431040314380431040314380431040314380431040314380) = box10459_8_gram2_run32 :=
  run_from_eq row10459Orientation.signs 32 2 0x74954031431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380431040314380431040314380431040314380431040314380 box10459_8_gram2_run0_eq (box10459_8_gram2_run32_eq)

private def box10459_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram2_run32 0 0 3 4 (94565615824648) false).map Grid.toRows)
private def box10459_8_gram2_left : Option (Grid 12) := box10459_8_gram2_leftRows.map Grid.ofRows
private theorem box10459_8_gram2_left_eq : splitChild? row10459Orientation.signs box10459_8_gram2_run32 0 0 3 4 (94565615824648) false = box10459_8_gram2_left := by decide +kernel

private def box10459_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram2_run32 0 0 3 4 (94565615824648) true).map Grid.toRows)
private def box10459_8_gram2_right : Option (Grid 12) := box10459_8_gram2_rightRows.map Grid.ofRows
private theorem box10459_8_gram2_right_eq : splitChild? row10459Orientation.signs box10459_8_gram2_run32 0 0 3 4 (94565615824648) true = box10459_8_gram2_right := by decide +kernel

private def box10459_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram2_left.bind (run row10459Orientation.signs 2 0x43804031))).map Grid.toRows)
private def box10459_8_gram3_run0 : Option (Grid 12) := box10459_8_gram3_run0Rows.map Grid.ofRows
private theorem box10459_8_gram3_run0_eq : (box10459_8_gram2_left.bind (run row10459Orientation.signs 2 0x43804031)) = box10459_8_gram3_run0 := by decide +kernel

private theorem box10459_8_gram3_run : box10459_8_gram2_left.bind (run row10459Orientation.signs 2 0x43804031) = box10459_8_gram3_run0 :=
  box10459_8_gram3_run0_eq

private def box10459_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram3_run0 0 0 4 7 (-80319933373402) false).map Grid.toRows)
private def box10459_8_gram3_left : Option (Grid 12) := box10459_8_gram3_leftRows.map Grid.ofRows
private theorem box10459_8_gram3_left_eq : splitChild? row10459Orientation.signs box10459_8_gram3_run0 0 0 4 7 (-80319933373402) false = box10459_8_gram3_left := by decide +kernel

private def box10459_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram3_run0 0 0 4 7 (-80319933373402) true).map Grid.toRows)
private def box10459_8_gram3_right : Option (Grid 12) := box10459_8_gram3_rightRows.map Grid.ofRows
private theorem box10459_8_gram3_right_eq : splitChild? row10459Orientation.signs box10459_8_gram3_run0 0 0 4 7 (-80319933373402) true = box10459_8_gram3_right := by decide +kernel

private def box10459_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram3_left.bind (run row10459Orientation.signs 4 0xa054705454a74271))).map Grid.toRows)
private def box10459_8_gram4_run0 : Option (Grid 12) := box10459_8_gram4_run0Rows.map Grid.ofRows
private theorem box10459_8_gram4_run0_eq : (box10459_8_gram3_left.bind (run row10459Orientation.signs 4 0xa054705454a74271)) = box10459_8_gram4_run0 := by decide +kernel

private theorem box10459_8_gram4_run : box10459_8_gram3_left.bind (run row10459Orientation.signs 4 0xa054705454a74271) = box10459_8_gram4_run0 :=
  box10459_8_gram4_run0_eq

private def box10459_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram4_run0 0 0 3 4 (71353859417947) false).map Grid.toRows)
private def box10459_8_gram4_left : Option (Grid 12) := box10459_8_gram4_leftRows.map Grid.ofRows
private theorem box10459_8_gram4_left_eq : splitChild? row10459Orientation.signs box10459_8_gram4_run0 0 0 3 4 (71353859417947) false = box10459_8_gram4_left := by decide +kernel

private def box10459_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram4_run0 0 0 3 4 (71353859417947) true).map Grid.toRows)
private def box10459_8_gram4_right : Option (Grid 12) := box10459_8_gram4_rightRows.map Grid.ofRows
private theorem box10459_8_gram4_right_eq : splitChild? row10459Orientation.signs box10459_8_gram4_run0 0 0 3 4 (71353859417947) true = box10459_8_gram4_right := by decide +kernel

private def box10459_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram4_left.bind (run row10459Orientation.signs 16 0x5374a04370438231803143808230213081438043438032404210408380435340))).map Grid.toRows)
private def box10459_8_gram5_run0 : Option (Grid 12) := box10459_8_gram5_run0Rows.map Grid.ofRows
private theorem box10459_8_gram5_run0_eq : (box10459_8_gram4_left.bind (run row10459Orientation.signs 16 0x5374a04370438231803143808230213081438043438032404210408380435340)) = box10459_8_gram5_run0 := by decide +kernel

private theorem box10459_8_gram5_run : box10459_8_gram4_left.bind (run row10459Orientation.signs 16 0x5374a04370438231803143808230213081438043438032404210408380435340) = box10459_8_gram5_run0 :=
  box10459_8_gram5_run0_eq

private def box10459_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram5_run0 0 0 4 7 (-99258901053803) false).map Grid.toRows)
private def box10459_8_gram5_left : Option (Grid 12) := box10459_8_gram5_leftRows.map Grid.ofRows
private theorem box10459_8_gram5_left_eq : splitChild? row10459Orientation.signs box10459_8_gram5_run0 0 0 4 7 (-99258901053803) false = box10459_8_gram5_left := by decide +kernel

private def box10459_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram5_run0 0 0 4 7 (-99258901053803) true).map Grid.toRows)
private def box10459_8_gram5_right : Option (Grid 12) := box10459_8_gram5_rightRows.map Grid.ofRows
private theorem box10459_8_gram5_right_eq : splitChild? row10459Orientation.signs box10459_8_gram5_run0 0 0 4 7 (-99258901053803) true = box10459_8_gram5_right := by decide +kernel

private def box10459_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram5_left.bind (run row10459Orientation.signs 30 0x218021303210218782b5b2a3714382718031854032402130b3a854a7a397a974937450749354a254718370834273874381434380a840874032404210))).map Grid.toRows)
private def box10459_8_gram6_run0 : Option (Grid 12) := box10459_8_gram6_run0Rows.map Grid.ofRows
private theorem box10459_8_gram6_run0_eq : (box10459_8_gram5_left.bind (run row10459Orientation.signs 30 0x218021303210218782b5b2a3714382718031854032402130b3a854a7a397a974937450749354a254718370834273874381434380a840874032404210)) = box10459_8_gram6_run0 := by decide +kernel

private theorem box10459_8_gram6_run : box10459_8_gram5_left.bind (run row10459Orientation.signs 30 0x218021303210218782b5b2a3714382718031854032402130b3a854a7a397a974937450749354a254718370834273874381434380a840874032404210) = box10459_8_gram6_run0 :=
  box10459_8_gram6_run0_eq

def box10459_8_gram6 : Tree 12 := .close 30 0x218021303210218782b5b2a3714382718031854032402130b3a854a7a397a974937450749354a254718370834273874381434380a840874032404210
private theorem box10459_8_gram6_checked : box10459_8_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box10459_8_gram6_run (by decide +kernel)

private def box10459_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram5_right.bind (run row10459Orientation.signs 11 0xb052b2808270b0a8a0745074708387437043a8408740))).map Grid.toRows)
private def box10459_8_gram7_run0 : Option (Grid 12) := box10459_8_gram7_run0Rows.map Grid.ofRows
private theorem box10459_8_gram7_run0_eq : (box10459_8_gram5_right.bind (run row10459Orientation.signs 11 0xb052b2808270b0a8a0745074708387437043a8408740)) = box10459_8_gram7_run0 := by decide +kernel

private theorem box10459_8_gram7_run : box10459_8_gram5_right.bind (run row10459Orientation.signs 11 0xb052b2808270b0a8a0745074708387437043a8408740) = box10459_8_gram7_run0 :=
  box10459_8_gram7_run0_eq

def box10459_8_gram7 : Tree 12 := .close 11 0xb052b2808270b0a8a0745074708387437043a8408740
private theorem box10459_8_gram7_checked : box10459_8_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box10459_8_gram7_run (by decide +kernel)

def box10459_8_gram5 : Tree 12 := .split 16 0x5374a04370438231803143808230213081438043438032404210408380435340 4 7 (-99258901053803) box10459_8_gram6 box10459_8_gram7
private theorem box10459_8_gram5_checked : box10459_8_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box10459_8_gram5_run box10459_8_gram5_left_eq box10459_8_gram5_right_eq box10459_8_gram6_checked box10459_8_gram7_checked

private def box10459_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram4_right.bind (run row10459Orientation.signs 6 0x324042104273a04380434031))).map Grid.toRows)
private def box10459_8_gram8_run0 : Option (Grid 12) := box10459_8_gram8_run0Rows.map Grid.ofRows
private theorem box10459_8_gram8_run0_eq : (box10459_8_gram4_right.bind (run row10459Orientation.signs 6 0x324042104273a04380434031)) = box10459_8_gram8_run0 := by decide +kernel

private theorem box10459_8_gram8_run : box10459_8_gram4_right.bind (run row10459Orientation.signs 6 0x324042104273a04380434031) = box10459_8_gram8_run0 :=
  box10459_8_gram8_run0_eq

private def box10459_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram8_run0 0 0 4 7 (-99258901053803) false).map Grid.toRows)
private def box10459_8_gram8_left : Option (Grid 12) := box10459_8_gram8_leftRows.map Grid.ofRows
private theorem box10459_8_gram8_left_eq : splitChild? row10459Orientation.signs box10459_8_gram8_run0 0 0 4 7 (-99258901053803) false = box10459_8_gram8_left := by decide +kernel

private def box10459_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram8_run0 0 0 4 7 (-99258901053803) true).map Grid.toRows)
private def box10459_8_gram8_right : Option (Grid 12) := box10459_8_gram8_rightRows.map Grid.ofRows
private theorem box10459_8_gram8_right_eq : splitChild? row10459Orientation.signs box10459_8_gram8_run0 0 0 4 7 (-99258901053803) true = box10459_8_gram8_right := by decide +kernel

private def box10459_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram8_left.bind (run row10459Orientation.signs 28 0x42314280824021303210218782b5b2a38271423185403240213054a774a55074a2548254423185403240421054a750744273874370432130))).map Grid.toRows)
private def box10459_8_gram9_run0 : Option (Grid 12) := box10459_8_gram9_run0Rows.map Grid.ofRows
private theorem box10459_8_gram9_run0_eq : (box10459_8_gram8_left.bind (run row10459Orientation.signs 28 0x42314280824021303210218782b5b2a38271423185403240213054a774a55074a2548254423185403240421054a750744273874370432130)) = box10459_8_gram9_run0 := by decide +kernel

private theorem box10459_8_gram9_run : box10459_8_gram8_left.bind (run row10459Orientation.signs 28 0x42314280824021303210218782b5b2a38271423185403240213054a774a55074a2548254423185403240421054a750744273874370432130) = box10459_8_gram9_run0 :=
  box10459_8_gram9_run0_eq

def box10459_8_gram9 : Tree 12 := .close 28 0x42314280824021303210218782b5b2a38271423185403240213054a774a55074a2548254423185403240421054a750744273874370432130
private theorem box10459_8_gram9_checked : box10459_8_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box10459_8_gram9_run (by decide +kernel)

private def box10459_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram8_right.bind (run row10459Orientation.signs 19 0xb4a032404210b0a88254b073b05285402130b4a8b7955074a840874095a754a7a974a0747043))).map Grid.toRows)
private def box10459_8_gram10_run0 : Option (Grid 12) := box10459_8_gram10_run0Rows.map Grid.ofRows
private theorem box10459_8_gram10_run0_eq : (box10459_8_gram8_right.bind (run row10459Orientation.signs 19 0xb4a032404210b0a88254b073b05285402130b4a8b7955074a840874095a754a7a974a0747043)) = box10459_8_gram10_run0 := by decide +kernel

private theorem box10459_8_gram10_run : box10459_8_gram8_right.bind (run row10459Orientation.signs 19 0xb4a032404210b0a88254b073b05285402130b4a8b7955074a840874095a754a7a974a0747043) = box10459_8_gram10_run0 :=
  box10459_8_gram10_run0_eq

private def box10459_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram10_run0 0 0 3 4 (82959737621297) false).map Grid.toRows)
private def box10459_8_gram10_left : Option (Grid 12) := box10459_8_gram10_leftRows.map Grid.ofRows
private theorem box10459_8_gram10_left_eq : splitChild? row10459Orientation.signs box10459_8_gram10_run0 0 0 3 4 (82959737621297) false = box10459_8_gram10_left := by decide +kernel

private def box10459_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram10_run0 0 0 3 4 (82959737621297) true).map Grid.toRows)
private def box10459_8_gram10_right : Option (Grid 12) := box10459_8_gram10_rightRows.map Grid.ofRows
private theorem box10459_8_gram10_right_eq : splitChild? row10459Orientation.signs box10459_8_gram10_run0 0 0 3 4 (82959737621297) true = box10459_8_gram10_right := by decide +kernel

private def box10459_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram10_left.bind (run row10459Orientation.signs 19 0x50b8b0a8b052b271a84085402130b785b184a0745074874381437143a0438043704340313240))).map Grid.toRows)
private def box10459_8_gram11_run0 : Option (Grid 12) := box10459_8_gram11_run0Rows.map Grid.ofRows
private theorem box10459_8_gram11_run0_eq : (box10459_8_gram10_left.bind (run row10459Orientation.signs 19 0x50b8b0a8b052b271a84085402130b785b184a0745074874381437143a0438043704340313240)) = box10459_8_gram11_run0 := by decide +kernel

private theorem box10459_8_gram11_run : box10459_8_gram10_left.bind (run row10459Orientation.signs 19 0x50b8b0a8b052b271a84085402130b785b184a0745074874381437143a0438043704340313240) = box10459_8_gram11_run0 :=
  box10459_8_gram11_run0_eq

def box10459_8_gram11 : Tree 12 := .close 19 0x50b8b0a8b052b271a84085402130b785b184a0745074874381437143a0438043704340313240
private theorem box10459_8_gram11_checked : box10459_8_gram11.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box10459_8_gram11_run (by decide +kernel)

private def box10459_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram10_right.bind (run row10459Orientation.signs 22 0x21808240213042103210218782b5b2a382714231854032405074a25471834273874381438043704342314031))).map Grid.toRows)
private def box10459_8_gram12_run0 : Option (Grid 12) := box10459_8_gram12_run0Rows.map Grid.ofRows
private theorem box10459_8_gram12_run0_eq : (box10459_8_gram10_right.bind (run row10459Orientation.signs 22 0x21808240213042103210218782b5b2a382714231854032405074a25471834273874381438043704342314031)) = box10459_8_gram12_run0 := by decide +kernel

private theorem box10459_8_gram12_run : box10459_8_gram10_right.bind (run row10459Orientation.signs 22 0x21808240213042103210218782b5b2a382714231854032405074a25471834273874381438043704342314031) = box10459_8_gram12_run0 :=
  box10459_8_gram12_run0_eq

def box10459_8_gram12 : Tree 12 := .close 22 0x21808240213042103210218782b5b2a382714231854032405074a25471834273874381438043704342314031
private theorem box10459_8_gram12_checked : box10459_8_gram12.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box10459_8_gram12_run (by decide +kernel)

def box10459_8_gram10 : Tree 12 := .split 19 0xb4a032404210b0a88254b073b05285402130b4a8b7955074a840874095a754a7a974a0747043 3 4 (82959737621297) box10459_8_gram11 box10459_8_gram12
private theorem box10459_8_gram10_checked : box10459_8_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box10459_8_gram10_run box10459_8_gram10_left_eq box10459_8_gram10_right_eq box10459_8_gram11_checked box10459_8_gram12_checked

def box10459_8_gram8 : Tree 12 := .split 6 0x324042104273a04380434031 4 7 (-99258901053803) box10459_8_gram9 box10459_8_gram10
private theorem box10459_8_gram8_checked : box10459_8_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_8_gram8_run box10459_8_gram8_left_eq box10459_8_gram8_right_eq box10459_8_gram9_checked box10459_8_gram10_checked

def box10459_8_gram4 : Tree 12 := .split 4 0xa054705454a74271 3 4 (71353859417947) box10459_8_gram5 box10459_8_gram8
private theorem box10459_8_gram4_checked : box10459_8_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_8_gram4_run box10459_8_gram4_left_eq box10459_8_gram4_right_eq box10459_8_gram5_checked box10459_8_gram8_checked

private def box10459_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram3_right.bind (run row10459Orientation.signs 20 0x5397b295b7957495935495a7a97453747495874095a7a97470437495a0547054534095a75497a974))).map Grid.toRows)
private def box10459_8_gram13_run0 : Option (Grid 12) := box10459_8_gram13_run0Rows.map Grid.ofRows
private theorem box10459_8_gram13_run0_eq : (box10459_8_gram3_right.bind (run row10459Orientation.signs 20 0x5397b295b7957495935495a7a97453747495874095a7a97470437495a0547054534095a75497a974)) = box10459_8_gram13_run0 := by decide +kernel

private theorem box10459_8_gram13_run : box10459_8_gram3_right.bind (run row10459Orientation.signs 20 0x5397b295b7957495935495a7a97453747495874095a7a97470437495a0547054534095a75497a974) = box10459_8_gram13_run0 :=
  box10459_8_gram13_run0_eq

private def box10459_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram13_run0 0 0 3 4 (71353859417947) false).map Grid.toRows)
private def box10459_8_gram13_left : Option (Grid 12) := box10459_8_gram13_leftRows.map Grid.ofRows
private theorem box10459_8_gram13_left_eq : splitChild? row10459Orientation.signs box10459_8_gram13_run0 0 0 3 4 (71353859417947) false = box10459_8_gram13_left := by decide +kernel

private def box10459_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_8_gram13_run0 0 0 3 4 (71353859417947) true).map Grid.toRows)
private def box10459_8_gram13_right : Option (Grid 12) := box10459_8_gram13_rightRows.map Grid.ofRows
private theorem box10459_8_gram13_right_eq : splitChild? row10459Orientation.signs box10459_8_gram13_run0 0 0 3 4 (71353859417947) true = box10459_8_gram13_right := by decide +kernel

private def box10459_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram13_left.bind (run row10459Orientation.signs 18 0xb0a8a043b052b27143802170a397b184b08450749354b4a3708340838743814380437043))).map Grid.toRows)
private def box10459_8_gram14_run0 : Option (Grid 12) := box10459_8_gram14_run0Rows.map Grid.ofRows
private theorem box10459_8_gram14_run0_eq : (box10459_8_gram13_left.bind (run row10459Orientation.signs 18 0xb0a8a043b052b27143802170a397b184b08450749354b4a3708340838743814380437043)) = box10459_8_gram14_run0 := by decide +kernel

private theorem box10459_8_gram14_run : box10459_8_gram13_left.bind (run row10459Orientation.signs 18 0xb0a8a043b052b27143802170a397b184b08450749354b4a3708340838743814380437043) = box10459_8_gram14_run0 :=
  box10459_8_gram14_run0_eq

def box10459_8_gram14 : Tree 12 := .close 18 0xb0a8a043b052b27143802170a397b184b08450749354b4a3708340838743814380437043
private theorem box10459_8_gram14_checked : box10459_8_gram14.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box10459_8_gram14_run (by decide +kernel)

private def box10459_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram13_right.bind (run row10459Orientation.signs 32 0xba80a84080baa0b8b0a8b052b271a840a0b8b0a8b184b4535043b0522170a840b3a8a3975397b0845374a074507493547183b073b45387438143a043804370434031))).map Grid.toRows)
private def box10459_8_gram15_run0 : Option (Grid 12) := box10459_8_gram15_run0Rows.map Grid.ofRows
private theorem box10459_8_gram15_run0_eq : (box10459_8_gram13_right.bind (run row10459Orientation.signs 32 0xba80a84080baa0b8b0a8b052b271a840a0b8b0a8b184b4535043b0522170a840b3a8a3975397b0845374a074507493547183b073b45387438143a043804370434031)) = box10459_8_gram15_run0 := by decide +kernel

private def box10459_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram15_run0.bind (run row10459Orientation.signs 1 0xba80))).map Grid.toRows)
private def box10459_8_gram15_run32 : Option (Grid 12) := box10459_8_gram15_run32Rows.map Grid.ofRows
private theorem box10459_8_gram15_run32_eq : (box10459_8_gram15_run0.bind (run row10459Orientation.signs 1 0xba80)) = box10459_8_gram15_run32 := by decide +kernel

private theorem box10459_8_gram15_run : box10459_8_gram13_right.bind (run row10459Orientation.signs 33 0xba80a84080baa0b8b0a8b052b271a840a0b8b0a8b184b4535043b0522170a840b3a8a3975397b0845374a074507493547183b073b45387438143a043804370434031) = box10459_8_gram15_run32 :=
  run_from_eq row10459Orientation.signs 32 1 0xba80a84080baa0b8b0a8b052b271a840a0b8b0a8b184b4535043b0522170a840b3a8a3975397b0845374a074507493547183b073b45387438143a043804370434031 box10459_8_gram15_run0_eq (box10459_8_gram15_run32_eq)

def box10459_8_gram15 : Tree 12 := .close 33 0xba80a84080baa0b8b0a8b052b271a840a0b8b0a8b184b4535043b0522170a840b3a8a3975397b0845374a074507493547183b073b45387438143a043804370434031
private theorem box10459_8_gram15_checked : box10459_8_gram15.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box10459_8_gram15_run (by decide +kernel)

def box10459_8_gram13 : Tree 12 := .split 20 0x5397b295b7957495935495a7a97453747495874095a7a97470437495a0547054534095a75497a974 3 4 (71353859417947) box10459_8_gram14 box10459_8_gram15
private theorem box10459_8_gram13_checked : box10459_8_gram13.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box10459_8_gram13_run box10459_8_gram13_left_eq box10459_8_gram13_right_eq box10459_8_gram14_checked box10459_8_gram15_checked

def box10459_8_gram3 : Tree 12 := .split 2 0x43804031 4 7 (-80319933373402) box10459_8_gram4 box10459_8_gram13
private theorem box10459_8_gram3_checked : box10459_8_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_8_gram3_run box10459_8_gram3_left_eq box10459_8_gram3_right_eq box10459_8_gram4_checked box10459_8_gram13_checked

private def box10459_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram2_right.bind (run row10459Orientation.signs 32 0x821082ba21ba21b9a2b8b2a892a792b682b572a591a4b184a2b3b2a3a243a14381438043b9714231b721b940a8408540b24082403240b140a1402130b4204310b4a8b3a8b1a8b0a854a791a490a4a974b2a342a3a243a1438143a04380435043b062743242314031a2b0a8403240a14021304310b3a8b0a8539793a4b2a3b183a243a04380436072b052823142314031a8403240823021304310a043804370435043a041423140313240213043104210539793a4a183814340313270431042a3704340314310))).map Grid.toRows)
private def box10459_8_gram16_run0 : Option (Grid 12) := box10459_8_gram16_run0Rows.map Grid.ofRows
private theorem box10459_8_gram16_run0_eq : (box10459_8_gram2_right.bind (run row10459Orientation.signs 32 0x821082ba21ba21b9a2b8b2a892a792b682b572a591a4b184a2b3b2a3a243a14381438043b9714231b721b940a8408540b24082403240b140a1402130b4204310b4a8b3a8b1a8b0a854a791a490a4a974b2a342a3a243a1438143a04380435043b062743242314031a2b0a8403240a14021304310b3a8b0a8539793a4b2a3b183a243a04380436072b052823142314031a8403240823021304310a043804370435043a041423140313240213043104210539793a4a183814340313270431042a3704340314310)) = box10459_8_gram16_run0 := by decide +kernel

private def box10459_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram16_run0.bind (run row10459Orientation.signs 32 0x821082ba21ba21b9a2b8b2a892a792b682b572a591a4b184a2b3b2a3a243a14381438043b9714231b721b940a8408540b24082403240b140a1402130b4204310b4a8b3a8b1a8b0a854a791a490a4a974b2a342a3a243a1438143a04380435043b062743242314031a2b0a8403240a14021304310b3a8b0a8539793a4b2a3b183a243a0438043))).map Grid.toRows)
private def box10459_8_gram16_run32 : Option (Grid 12) := box10459_8_gram16_run32Rows.map Grid.ofRows
private theorem box10459_8_gram16_run32_eq : (box10459_8_gram16_run0.bind (run row10459Orientation.signs 32 0x821082ba21ba21b9a2b8b2a892a792b682b572a591a4b184a2b3b2a3a243a14381438043b9714231b721b940a8408540b24082403240b140a1402130b4204310b4a8b3a8b1a8b0a854a791a490a4a974b2a342a3a243a1438143a04380435043b062743242314031a2b0a8403240a14021304310b3a8b0a8539793a4b2a3b183a243a0438043)) = box10459_8_gram16_run32 := by decide +kernel

private def box10459_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram16_run32.bind (run row10459Orientation.signs 32 0x821082ba21ba21b9a2b8b2a892a792b682b572a591a4b184a2b3b2a3a243a14381438043b9714231b721b940a8408540b24082403240b140a1402130b4204310b4a8b3a8b1a8))).map Grid.toRows)
private def box10459_8_gram16_run64 : Option (Grid 12) := box10459_8_gram16_run64Rows.map Grid.ofRows
private theorem box10459_8_gram16_run64_eq : (box10459_8_gram16_run32.bind (run row10459Orientation.signs 32 0x821082ba21ba21b9a2b8b2a892a792b682b572a591a4b184a2b3b2a3a243a14381438043b9714231b721b940a8408540b24082403240b140a1402130b4204310b4a8b3a8b1a8)) = box10459_8_gram16_run64 := by decide +kernel

private def box10459_8_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_8_gram16_run64.bind (run row10459Orientation.signs 3 0x821082ba21ba))).map Grid.toRows)
private def box10459_8_gram16_run96 : Option (Grid 12) := box10459_8_gram16_run96Rows.map Grid.ofRows
private theorem box10459_8_gram16_run96_eq : (box10459_8_gram16_run64.bind (run row10459Orientation.signs 3 0x821082ba21ba)) = box10459_8_gram16_run96 := by decide +kernel

private theorem box10459_8_gram16_run : box10459_8_gram2_right.bind (run row10459Orientation.signs 99 0x821082ba21ba21b9a2b8b2a892a792b682b572a591a4b184a2b3b2a3a243a14381438043b9714231b721b940a8408540b24082403240b140a1402130b4204310b4a8b3a8b1a8b0a854a791a490a4a974b2a342a3a243a1438143a04380435043b062743242314031a2b0a8403240a14021304310b3a8b0a8539793a4b2a3b183a243a04380436072b052823142314031a8403240823021304310a043804370435043a041423140313240213043104210539793a4a183814340313270431042a3704340314310) = box10459_8_gram16_run96 :=
  run_from_eq row10459Orientation.signs 32 67 0x821082ba21ba21b9a2b8b2a892a792b682b572a591a4b184a2b3b2a3a243a14381438043b9714231b721b940a8408540b24082403240b140a1402130b4204310b4a8b3a8b1a8b0a854a791a490a4a974b2a342a3a243a1438143a04380435043b062743242314031a2b0a8403240a14021304310b3a8b0a8539793a4b2a3b183a243a04380436072b052823142314031a8403240823021304310a043804370435043a041423140313240213043104210539793a4a183814340313270431042a3704340314310 box10459_8_gram16_run0_eq (run_from_eq row10459Orientation.signs 32 35 0x821082ba21ba21b9a2b8b2a892a792b682b572a591a4b184a2b3b2a3a243a14381438043b9714231b721b940a8408540b24082403240b140a1402130b4204310b4a8b3a8b1a8b0a854a791a490a4a974b2a342a3a243a1438143a04380435043b062743242314031a2b0a8403240a14021304310b3a8b0a8539793a4b2a3b183a243a0438043 box10459_8_gram16_run32_eq (run_from_eq row10459Orientation.signs 32 3 0x821082ba21ba21b9a2b8b2a892a792b682b572a591a4b184a2b3b2a3a243a14381438043b9714231b721b940a8408540b24082403240b140a1402130b4204310b4a8b3a8b1a8 box10459_8_gram16_run64_eq (box10459_8_gram16_run96_eq)))

def box10459_8_gram16 : Tree 12 := .close 99 0x821082ba21ba21b9a2b8b2a892a792b682b572a591a4b184a2b3b2a3a243a14381438043b9714231b721b940a8408540b24082403240b140a1402130b4204310b4a8b3a8b1a8b0a854a791a490a4a974b2a342a3a243a1438143a04380435043b062743242314031a2b0a8403240a14021304310b3a8b0a8539793a4b2a3b183a243a04380436072b052823142314031a8403240823021304310a043804370435043a041423140313240213043104210539793a4a183814340313270431042a3704340314310
private theorem box10459_8_gram16_checked : box10459_8_gram16.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_8_gram16_run (by decide +kernel)

def box10459_8_gram2 : Tree 12 := .split 34 0x74954031431054a7749540314380431054a7749540314380431054a7749540314380431054a7749540314380431040314380431040314380431040314380431040314380 3 4 (94565615824648) box10459_8_gram3 box10459_8_gram16
private theorem box10459_8_gram2_checked : box10459_8_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_8_gram2_run box10459_8_gram2_left_eq box10459_8_gram2_right_eq box10459_8_gram3_checked box10459_8_gram16_checked

def box10459_8_gram0 : Tree 12 := .split 4 0x2130b0833270b3a8 4 7 (-118197868734204) box10459_8_gram1 box10459_8_gram2
private theorem box10459_8_gram0_checked : box10459_8_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_8_start = true :=
  Tree.checkToFrom_split_eq box10459_8_gram0_run box10459_8_gram0_left_eq box10459_8_gram0_right_eq box10459_8_gram1_checked box10459_8_gram2_checked

def box10459_8 : CoherenceTree 12 := .box box10459_8_gram0

theorem box10459_8_checked : box10459_8.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10459_8_gram0)
    box10459_8_start_eq box10459_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
