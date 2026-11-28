module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box08.Bounds

/-! # Gram checks for row 28422 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box28422_8_gram22_run : box28422_8_gram6_right.bind (run row28422Orientation.signs 0 0x0) = box28422_8_gram6_right :=
  run_from_zero row28422Orientation.signs 0 box28422_8_gram6_right

private def box28422_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram6_right 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box28422_8_gram22_left : Option (Grid 12) := box28422_8_gram22_leftRows.map Grid.ofRows
private theorem box28422_8_gram22_left_eq : splitChild? row28422Orientation.signs box28422_8_gram6_right 0 0 0 7 (160892363325204) false = box28422_8_gram22_left := by decide +kernel

private def box28422_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram6_right 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box28422_8_gram22_right : Option (Grid 12) := box28422_8_gram22_rightRows.map Grid.ofRows
private theorem box28422_8_gram22_right_eq : splitChild? row28422Orientation.signs box28422_8_gram6_right 0 0 0 7 (160892363325204) true = box28422_8_gram22_right := by decide +kernel

private def box28422_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram22_left.bind (run row28422Orientation.signs 13 0xa087a893a9747481719097819783734073907190974097817130))).map Grid.toRows)
private def box28422_8_gram23_run0 : Option (Grid 12) := box28422_8_gram23_run0Rows.map Grid.ofRows
private theorem box28422_8_gram23_run0_eq : (box28422_8_gram22_left.bind (run row28422Orientation.signs 13 0xa087a893a9747481719097819783734073907190974097817130)) = box28422_8_gram23_run0 := by decide +kernel

private theorem box28422_8_gram23_run : box28422_8_gram22_left.bind (run row28422Orientation.signs 13 0xa087a893a9747481719097819783734073907190974097817130) = box28422_8_gram23_run0 :=
  box28422_8_gram23_run0_eq

private def box28422_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram23_run0 0 0 4 7 (-79355542132040) false).map Grid.toRows)
private def box28422_8_gram23_left : Option (Grid 12) := box28422_8_gram23_leftRows.map Grid.ofRows
private theorem box28422_8_gram23_left_eq : splitChild? row28422Orientation.signs box28422_8_gram23_run0 0 0 4 7 (-79355542132040) false = box28422_8_gram23_left := by decide +kernel

private def box28422_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram23_run0 0 0 4 7 (-79355542132040) true).map Grid.toRows)
private def box28422_8_gram23_right : Option (Grid 12) := box28422_8_gram23_rightRows.map Grid.ofRows
private theorem box28422_8_gram23_right_eq : splitChild? row28422Orientation.signs box28422_8_gram23_run0 0 0 4 7 (-79355542132040) true = box28422_8_gram23_right := by decide +kernel

private def box28422_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram23_left.bind (run row28422Orientation.signs 15 0x807484938093987174a0719071a470a4a074a197a09797a471a4a194a974))).map Grid.toRows)
private def box28422_8_gram24_run0 : Option (Grid 12) := box28422_8_gram24_run0Rows.map Grid.ofRows
private theorem box28422_8_gram24_run0_eq : (box28422_8_gram23_left.bind (run row28422Orientation.signs 15 0x807484938093987174a0719071a470a4a074a197a09797a471a4a194a974)) = box28422_8_gram24_run0 := by decide +kernel

private theorem box28422_8_gram24_run : box28422_8_gram23_left.bind (run row28422Orientation.signs 15 0x807484938093987174a0719071a470a4a074a197a09797a471a4a194a974) = box28422_8_gram24_run0 :=
  box28422_8_gram24_run0_eq

def box28422_8_gram24 : Tree 12 := .close 15 0x807484938093987174a0719071a470a4a074a197a09797a471a4a194a974
private theorem box28422_8_gram24_checked : box28422_8_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box28422_8_gram24_run (by decide +kernel)

private def box28422_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram23_right.bind (run row28422Orientation.signs 5 0x80747083748173407140))).map Grid.toRows)
private def box28422_8_gram25_run0 : Option (Grid 12) := box28422_8_gram25_run0Rows.map Grid.ofRows
private theorem box28422_8_gram25_run0_eq : (box28422_8_gram23_right.bind (run row28422Orientation.signs 5 0x80747083748173407140)) = box28422_8_gram25_run0 := by decide +kernel

private theorem box28422_8_gram25_run : box28422_8_gram23_right.bind (run row28422Orientation.signs 5 0x80747083748173407140) = box28422_8_gram25_run0 :=
  box28422_8_gram25_run0_eq

def box28422_8_gram25 : Tree 12 := .close 5 0x80747083748173407140
private theorem box28422_8_gram25_checked : box28422_8_gram25.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box28422_8_gram25_run (by decide +kernel)

def box28422_8_gram23 : Tree 12 := .split 13 0xa087a893a9747481719097819783734073907190974097817130 4 7 (-79355542132040) box28422_8_gram24 box28422_8_gram25
private theorem box28422_8_gram23_checked : box28422_8_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box28422_8_gram23_run box28422_8_gram23_left_eq box28422_8_gram23_right_eq box28422_8_gram24_checked box28422_8_gram25_checked

private def box28422_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram22_right.bind (run row28422Orientation.signs 7 0x9781719097817190978197407120))).map Grid.toRows)
private def box28422_8_gram26_run0 : Option (Grid 12) := box28422_8_gram26_run0Rows.map Grid.ofRows
private theorem box28422_8_gram26_run0_eq : (box28422_8_gram22_right.bind (run row28422Orientation.signs 7 0x9781719097817190978197407120)) = box28422_8_gram26_run0 := by decide +kernel

private theorem box28422_8_gram26_run : box28422_8_gram22_right.bind (run row28422Orientation.signs 7 0x9781719097817190978197407120) = box28422_8_gram26_run0 :=
  box28422_8_gram26_run0_eq

private def box28422_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram26_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box28422_8_gram26_left : Option (Grid 12) := box28422_8_gram26_leftRows.map Grid.ofRows
private theorem box28422_8_gram26_left_eq : splitChild? row28422Orientation.signs box28422_8_gram26_run0 0 0 4 7 (-68451477373796) false = box28422_8_gram26_left := by decide +kernel

private def box28422_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram26_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box28422_8_gram26_right : Option (Grid 12) := box28422_8_gram26_rightRows.map Grid.ofRows
private theorem box28422_8_gram26_right_eq : splitChild? row28422Orientation.signs box28422_8_gram26_run0 0 0 4 7 (-68451477373796) true = box28422_8_gram26_right := by decide +kernel

private def box28422_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram26_left.bind (run row28422Orientation.signs 2 0x42979740))).map Grid.toRows)
private def box28422_8_gram27_run0 : Option (Grid 12) := box28422_8_gram27_run0Rows.map Grid.ofRows
private theorem box28422_8_gram27_run0_eq : (box28422_8_gram26_left.bind (run row28422Orientation.signs 2 0x42979740)) = box28422_8_gram27_run0 := by decide +kernel

private theorem box28422_8_gram27_run : box28422_8_gram26_left.bind (run row28422Orientation.signs 2 0x42979740) = box28422_8_gram27_run0 :=
  box28422_8_gram27_run0_eq

private def box28422_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram27_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box28422_8_gram27_left : Option (Grid 12) := box28422_8_gram27_leftRows.map Grid.ofRows
private theorem box28422_8_gram27_left_eq : splitChild? row28422Orientation.signs box28422_8_gram27_run0 0 0 0 7 (184002584813056) false = box28422_8_gram27_left := by decide +kernel

private def box28422_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram27_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box28422_8_gram27_right : Option (Grid 12) := box28422_8_gram27_rightRows.map Grid.ofRows
private theorem box28422_8_gram27_right_eq : splitChild? row28422Orientation.signs box28422_8_gram27_run0 0 0 0 7 (184002584813056) true = box28422_8_gram27_right := by decide +kernel

private def box28422_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram27_left.bind (run row28422Orientation.signs 32 0x951050a9a09795b665a3a65365435041b921a690a940a640b296b1a5b9a0ba90649063a960a9a697a097b08454a3849364936072b06254a197819871b45121909270a940a340a140762063a960a9a697a0977692607254a1a0919781b481a1907190a940a0979276b1a5a1909270a940a097a094a974769297819871719092709740))).map Grid.toRows)
private def box28422_8_gram28_run0 : Option (Grid 12) := box28422_8_gram28_run0Rows.map Grid.ofRows
private theorem box28422_8_gram28_run0_eq : (box28422_8_gram27_left.bind (run row28422Orientation.signs 32 0x951050a9a09795b665a3a65365435041b921a690a940a640b296b1a5b9a0ba90649063a960a9a697a097b08454a3849364936072b06254a197819871b45121909270a940a340a140762063a960a9a697a0977692607254a1a0919781b481a1907190a940a0979276b1a5a1909270a940a097a094a974769297819871719092709740)) = box28422_8_gram28_run0 := by decide +kernel

private def box28422_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram28_run0.bind (run row28422Orientation.signs 32 0x951050a9a09795b665a3a65365435041b921a690a940a640b296b1a5b9a0ba90649063a960a9a697a097b08454a3849364936072b06254a197819871b45121909270))).map Grid.toRows)
private def box28422_8_gram28_run32 : Option (Grid 12) := box28422_8_gram28_run32Rows.map Grid.ofRows
private theorem box28422_8_gram28_run32_eq : (box28422_8_gram28_run0.bind (run row28422Orientation.signs 32 0x951050a9a09795b665a3a65365435041b921a690a940a640b296b1a5b9a0ba90649063a960a9a697a097b08454a3849364936072b06254a197819871b45121909270)) = box28422_8_gram28_run32 := by decide +kernel

private def box28422_8_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram28_run32.bind (run row28422Orientation.signs 1 0x9510))).map Grid.toRows)
private def box28422_8_gram28_run64 : Option (Grid 12) := box28422_8_gram28_run64Rows.map Grid.ofRows
private theorem box28422_8_gram28_run64_eq : (box28422_8_gram28_run32.bind (run row28422Orientation.signs 1 0x9510)) = box28422_8_gram28_run64 := by decide +kernel

private theorem box28422_8_gram28_run : box28422_8_gram27_left.bind (run row28422Orientation.signs 65 0x951050a9a09795b665a3a65365435041b921a690a940a640b296b1a5b9a0ba90649063a960a9a697a097b08454a3849364936072b06254a197819871b45121909270a940a340a140762063a960a9a697a0977692607254a1a0919781b481a1907190a940a0979276b1a5a1909270a940a097a094a974769297819871719092709740) = box28422_8_gram28_run64 :=
  run_from_eq row28422Orientation.signs 32 33 0x951050a9a09795b665a3a65365435041b921a690a940a640b296b1a5b9a0ba90649063a960a9a697a097b08454a3849364936072b06254a197819871b45121909270a940a340a140762063a960a9a697a0977692607254a1a0919781b481a1907190a940a0979276b1a5a1909270a940a097a094a974769297819871719092709740 box28422_8_gram28_run0_eq (run_from_eq row28422Orientation.signs 32 1 0x951050a9a09795b665a3a65365435041b921a690a940a640b296b1a5b9a0ba90649063a960a9a697a097b08454a3849364936072b06254a197819871b45121909270 box28422_8_gram28_run32_eq (box28422_8_gram28_run64_eq))

def box28422_8_gram28 : Tree 12 := .close 65 0x951050a9a09795b665a3a65365435041b921a690a940a640b296b1a5b9a0ba90649063a960a9a697a097b08454a3849364936072b06254a197819871b45121909270a940a340a140762063a960a9a697a0977692607254a1a0919781b481a1907190a940a0979276b1a5a1909270a940a097a094a974769297819871719092709740
private theorem box28422_8_gram28_checked : box28422_8_gram28.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box28422_8_gram28_run (by decide +kernel)

private def box28422_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram27_right.bind (run row28422Orientation.signs 7 0xa097a940a097a094a97497407320))).map Grid.toRows)
private def box28422_8_gram29_run0 : Option (Grid 12) := box28422_8_gram29_run0Rows.map Grid.ofRows
private theorem box28422_8_gram29_run0_eq : (box28422_8_gram27_right.bind (run row28422Orientation.signs 7 0xa097a940a097a094a97497407320)) = box28422_8_gram29_run0 := by decide +kernel

private theorem box28422_8_gram29_run : box28422_8_gram27_right.bind (run row28422Orientation.signs 7 0xa097a940a097a094a97497407320) = box28422_8_gram29_run0 :=
  box28422_8_gram29_run0_eq

private def box28422_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram29_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box28422_8_gram29_left : Option (Grid 12) := box28422_8_gram29_leftRows.map Grid.ofRows
private theorem box28422_8_gram29_left_eq : splitChild? row28422Orientation.signs box28422_8_gram29_run0 0 0 4 7 (-91561698861648) false = box28422_8_gram29_left := by decide +kernel

private def box28422_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram29_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box28422_8_gram29_right : Option (Grid 12) := box28422_8_gram29_rightRows.map Grid.ofRows
private theorem box28422_8_gram29_right_eq : splitChild? row28422Orientation.signs box28422_8_gram29_run0 0 0 4 7 (-91561698861648) true = box28422_8_gram29_right := by decide +kernel

private def box28422_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram29_left.bind (run row28422Orientation.signs 19 0xa940a097a940a09792767692a940a09742312130b1a5a174a190719092703270a94097407340))).map Grid.toRows)
private def box28422_8_gram30_run0 : Option (Grid 12) := box28422_8_gram30_run0Rows.map Grid.ofRows
private theorem box28422_8_gram30_run0_eq : (box28422_8_gram29_left.bind (run row28422Orientation.signs 19 0xa940a097a940a09792767692a940a09742312130b1a5a174a190719092703270a94097407340)) = box28422_8_gram30_run0 := by decide +kernel

private theorem box28422_8_gram30_run : box28422_8_gram29_left.bind (run row28422Orientation.signs 19 0xa940a097a940a09792767692a940a09742312130b1a5a174a190719092703270a94097407340) = box28422_8_gram30_run0 :=
  box28422_8_gram30_run0_eq

private def box28422_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram30_run0 0 0 0 7 (195557695556982) false).map Grid.toRows)
private def box28422_8_gram30_left : Option (Grid 12) := box28422_8_gram30_leftRows.map Grid.ofRows
private theorem box28422_8_gram30_left_eq : splitChild? row28422Orientation.signs box28422_8_gram30_run0 0 0 0 7 (195557695556982) false = box28422_8_gram30_left := by decide +kernel

private def box28422_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram30_run0 0 0 0 7 (195557695556982) true).map Grid.toRows)
private def box28422_8_gram30_right : Option (Grid 12) := box28422_8_gram30_rightRows.map Grid.ofRows
private theorem box28422_8_gram30_right_eq : splitChild? row28422Orientation.signs box28422_8_gram30_run0 0 0 0 7 (195557695556982) true = box28422_8_gram30_right := by decide +kernel

private def box28422_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram30_left.bind (run row28422Orientation.signs 26 0x61a565a3a65365a1a690651063a9a697619750436072763254a1a190a940a340612063a9a697a097769271909270327097407340))).map Grid.toRows)
private def box28422_8_gram31_run0 : Option (Grid 12) := box28422_8_gram31_run0Rows.map Grid.ofRows
private theorem box28422_8_gram31_run0_eq : (box28422_8_gram30_left.bind (run row28422Orientation.signs 26 0x61a565a3a65365a1a690651063a9a697619750436072763254a1a190a940a340612063a9a697a097769271909270327097407340)) = box28422_8_gram31_run0 := by decide +kernel

private theorem box28422_8_gram31_run : box28422_8_gram30_left.bind (run row28422Orientation.signs 26 0x61a565a3a65365a1a690651063a9a697619750436072763254a1a190a940a340612063a9a697a097769271909270327097407340) = box28422_8_gram31_run0 :=
  box28422_8_gram31_run0_eq

def box28422_8_gram31 : Tree 12 := .close 26 0x61a565a3a65365a1a690651063a9a697619750436072763254a1a190a940a340612063a9a697a097769271909270327097407340
private theorem box28422_8_gram31_checked : box28422_8_gram31.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box28422_8_gram31_run (by decide +kernel)

private def box28422_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram30_right.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5b9a0ba90b062b0616197a0976097b1a5ba90b061b0517690a9406197a097609750a36072763263a9a697764282716190a94021306497a09776927190927042703270974073407320))).map Grid.toRows)
private def box28422_8_gram32_run0 : Option (Grid 12) := box28422_8_gram32_run0Rows.map Grid.ofRows
private theorem box28422_8_gram32_run0_eq : (box28422_8_gram30_right.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5b9a0ba90b062b0616197a0976097b1a5ba90b061b0517690a9406197a097609750a36072763263a9a697764282716190a94021306497a09776927190927042703270974073407320)) = box28422_8_gram32_run0 := by decide +kernel

private def box28422_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram32_run0.bind (run row28422Orientation.signs 8 0x21b821b6b296b1a5b9a0ba90b062b061))).map Grid.toRows)
private def box28422_8_gram32_run32 : Option (Grid 12) := box28422_8_gram32_run32Rows.map Grid.ofRows
private theorem box28422_8_gram32_run32_eq : (box28422_8_gram32_run0.bind (run row28422Orientation.signs 8 0x21b821b6b296b1a5b9a0ba90b062b061)) = box28422_8_gram32_run32 := by decide +kernel

private theorem box28422_8_gram32_run : box28422_8_gram30_right.bind (run row28422Orientation.signs 40 0x21b821b6b296b1a5b9a0ba90b062b0616197a0976097b1a5ba90b061b0517690a9406197a097609750a36072763263a9a697764282716190a94021306497a09776927190927042703270974073407320) = box28422_8_gram32_run32 :=
  run_from_eq row28422Orientation.signs 32 8 0x21b821b6b296b1a5b9a0ba90b062b0616197a0976097b1a5ba90b061b0517690a9406197a097609750a36072763263a9a697764282716190a94021306497a09776927190927042703270974073407320 box28422_8_gram32_run0_eq (box28422_8_gram32_run32_eq)

def box28422_8_gram32 : Tree 12 := .close 40 0x21b821b6b296b1a5b9a0ba90b062b0616197a0976097b1a5ba90b061b0517690a9406197a097609750a36072763263a9a697764282716190a94021306497a09776927190927042703270974073407320
private theorem box28422_8_gram32_checked : box28422_8_gram32.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box28422_8_gram32_run (by decide +kernel)

def box28422_8_gram30 : Tree 12 := .split 19 0xa940a097a940a09792767692a940a09742312130b1a5a174a190719092703270a94097407340 0 7 (195557695556982) box28422_8_gram31 box28422_8_gram32
private theorem box28422_8_gram30_checked : box28422_8_gram30.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box28422_8_gram30_run box28422_8_gram30_left_eq box28422_8_gram30_right_eq box28422_8_gram31_checked box28422_8_gram32_checked

private def box28422_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram29_right.bind (run row28422Orientation.signs 32 0x6290926092766094647260727642428164902190972064979276609476926492647260729781428198719271827142317190219092708130972092768074769297819871719092709740))).map Grid.toRows)
private def box28422_8_gram33_run0 : Option (Grid 12) := box28422_8_gram33_run0Rows.map Grid.ofRows
private theorem box28422_8_gram33_run0_eq : (box28422_8_gram29_right.bind (run row28422Orientation.signs 32 0x6290926092766094647260727642428164902190972064979276609476926492647260729781428198719271827142317190219092708130972092768074769297819871719092709740)) = box28422_8_gram33_run0 := by decide +kernel

private def box28422_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram33_run0.bind (run row28422Orientation.signs 5 0x62909260927660946472))).map Grid.toRows)
private def box28422_8_gram33_run32 : Option (Grid 12) := box28422_8_gram33_run32Rows.map Grid.ofRows
private theorem box28422_8_gram33_run32_eq : (box28422_8_gram33_run0.bind (run row28422Orientation.signs 5 0x62909260927660946472)) = box28422_8_gram33_run32 := by decide +kernel

private theorem box28422_8_gram33_run : box28422_8_gram29_right.bind (run row28422Orientation.signs 37 0x6290926092766094647260727642428164902190972064979276609476926492647260729781428198719271827142317190219092708130972092768074769297819871719092709740) = box28422_8_gram33_run32 :=
  run_from_eq row28422Orientation.signs 32 5 0x6290926092766094647260727642428164902190972064979276609476926492647260729781428198719271827142317190219092708130972092768074769297819871719092709740 box28422_8_gram33_run0_eq (box28422_8_gram33_run32_eq)

def box28422_8_gram33 : Tree 12 := .close 37 0x6290926092766094647260727642428164902190972064979276609476926492647260729781428198719271827142317190219092708130972092768074769297819871719092709740
private theorem box28422_8_gram33_checked : box28422_8_gram33.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box28422_8_gram33_run (by decide +kernel)

def box28422_8_gram29 : Tree 12 := .split 7 0xa097a940a097a094a97497407320 4 7 (-91561698861648) box28422_8_gram30 box28422_8_gram33
private theorem box28422_8_gram29_checked : box28422_8_gram29.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box28422_8_gram29_run box28422_8_gram29_left_eq box28422_8_gram29_right_eq box28422_8_gram30_checked box28422_8_gram33_checked

def box28422_8_gram27 : Tree 12 := .split 2 0x42979740 0 7 (184002584813056) box28422_8_gram28 box28422_8_gram29
private theorem box28422_8_gram27_checked : box28422_8_gram27.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box28422_8_gram27_run box28422_8_gram27_left_eq box28422_8_gram27_right_eq box28422_8_gram28_checked box28422_8_gram29_checked

private def box28422_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram26_right.bind (run row28422Orientation.signs 18 0x827182907190218082708130927671847084817480748493769280919781987171909740))).map Grid.toRows)
private def box28422_8_gram34_run0 : Option (Grid 12) := box28422_8_gram34_run0Rows.map Grid.ofRows
private theorem box28422_8_gram34_run0_eq : (box28422_8_gram26_right.bind (run row28422Orientation.signs 18 0x827182907190218082708130927671847084817480748493769280919781987171909740)) = box28422_8_gram34_run0 := by decide +kernel

private theorem box28422_8_gram34_run : box28422_8_gram26_right.bind (run row28422Orientation.signs 18 0x827182907190218082708130927671847084817480748493769280919781987171909740) = box28422_8_gram34_run0 :=
  box28422_8_gram34_run0_eq

def box28422_8_gram34 : Tree 12 := .close 18 0x827182907190218082708130927671847084817480748493769280919781987171909740
private theorem box28422_8_gram34_checked : box28422_8_gram34.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box28422_8_gram34_run (by decide +kernel)

def box28422_8_gram26 : Tree 12 := .split 7 0x9781719097817190978197407120 4 7 (-68451477373796) box28422_8_gram27 box28422_8_gram34
private theorem box28422_8_gram26_checked : box28422_8_gram26.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box28422_8_gram26_run box28422_8_gram26_left_eq box28422_8_gram26_right_eq box28422_8_gram27_checked box28422_8_gram34_checked

def box28422_8_gram22 : Tree 12 := .split 0 0x0 0 7 (160892363325204) box28422_8_gram23 box28422_8_gram26
theorem box28422_8_gram22_checked : box28422_8_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box28422_8_gram22_run box28422_8_gram22_left_eq box28422_8_gram22_right_eq box28422_8_gram23_checked box28422_8_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
