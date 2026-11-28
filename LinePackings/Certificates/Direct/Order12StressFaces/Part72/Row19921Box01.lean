module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19921_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box19921_1_start : Option (Grid 12) := box19921_1_startRows.map Grid.ofRows
private theorem box19921_1_start_eq : (some (angleStart row19921Pattern row19921Cuts (204157319045446, 204526754952379))) = box19921_1_start := by decide +kernel

private def box19921_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_start.bind (run row19921Orientation.signs 32 0xa5323210b3a7a2b3b253215321303210a3b7b3a7215321303210a3b7b3a72153723021303210a3b7b3a7b26570512130321086b9b3a8a3b7b3a7507421535471))).map Grid.toRows)
private def box19921_1_gram0_run0 : Option (Grid 12) := box19921_1_gram0_run0Rows.map Grid.ofRows
private theorem box19921_1_gram0_run0_eq : (box19921_1_start.bind (run row19921Orientation.signs 32 0xa5323210b3a7a2b3b253215321303210a3b7b3a7215321303210a3b7b3a72153723021303210a3b7b3a7b26570512130321086b9b3a8a3b7b3a7507421535471)) = box19921_1_gram0_run0 := by decide +kernel

private theorem box19921_1_gram0_run : box19921_1_start.bind (run row19921Orientation.signs 32 0xa5323210b3a7a2b3b253215321303210a3b7b3a7215321303210a3b7b3a72153723021303210a3b7b3a7b26570512130321086b9b3a8a3b7b3a7507421535471) = box19921_1_gram0_run0 :=
  box19921_1_gram0_run0_eq

private def box19921_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_1_gram0_run0 0 0 1 11 (116439733828955) false).map Grid.toRows)
private def box19921_1_gram0_left : Option (Grid 12) := box19921_1_gram0_leftRows.map Grid.ofRows
private theorem box19921_1_gram0_left_eq : splitChild? row19921Orientation.signs box19921_1_gram0_run0 0 0 1 11 (116439733828955) false = box19921_1_gram0_left := by decide +kernel

private def box19921_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_1_gram0_run0 0 0 1 11 (116439733828955) true).map Grid.toRows)
private def box19921_1_gram0_right : Option (Grid 12) := box19921_1_gram0_rightRows.map Grid.ofRows
private theorem box19921_1_gram0_right_eq : splitChild? row19921Orientation.signs box19921_1_gram0_run0 0 0 1 11 (116439733828955) true = box19921_1_gram0_right := by decide +kernel

private def box19921_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram0_left.bind (run row19921Orientation.signs 9 0x321021532130321021536052b45150212130))).map Grid.toRows)
private def box19921_1_gram1_run0 : Option (Grid 12) := box19921_1_gram1_run0Rows.map Grid.ofRows
private theorem box19921_1_gram1_run0_eq : (box19921_1_gram0_left.bind (run row19921Orientation.signs 9 0x321021532130321021536052b45150212130)) = box19921_1_gram1_run0 := by decide +kernel

private theorem box19921_1_gram1_run : box19921_1_gram0_left.bind (run row19921Orientation.signs 9 0x321021532130321021536052b45150212130) = box19921_1_gram1_run0 :=
  box19921_1_gram1_run0_eq

private def box19921_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_1_gram1_run0 0 0 1 11 (72396546720519) false).map Grid.toRows)
private def box19921_1_gram1_left : Option (Grid 12) := box19921_1_gram1_leftRows.map Grid.ofRows
private theorem box19921_1_gram1_left_eq : splitChild? row19921Orientation.signs box19921_1_gram1_run0 0 0 1 11 (72396546720519) false = box19921_1_gram1_left := by decide +kernel

private def box19921_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_1_gram1_run0 0 0 1 11 (72396546720519) true).map Grid.toRows)
private def box19921_1_gram1_right : Option (Grid 12) := box19921_1_gram1_rightRows.map Grid.ofRows
private theorem box19921_1_gram1_right_eq : splitChild? row19921Orientation.signs box19921_1_gram1_run0 0 0 1 11 (72396546720519) true = box19921_1_gram1_right := by decide +kernel

private def box19921_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram1_left.bind (run row19921Orientation.signs 6 0x10b3b073b352b05232b1b231))).map Grid.toRows)
private def box19921_1_gram2_run0 : Option (Grid 12) := box19921_1_gram2_run0Rows.map Grid.ofRows
private theorem box19921_1_gram2_run0_eq : (box19921_1_gram1_left.bind (run row19921Orientation.signs 6 0x10b3b073b352b05232b1b231)) = box19921_1_gram2_run0 := by decide +kernel

private theorem box19921_1_gram2_run : box19921_1_gram1_left.bind (run row19921Orientation.signs 6 0x10b3b073b352b05232b1b231) = box19921_1_gram2_run0 :=
  box19921_1_gram2_run0_eq

def box19921_1_gram2 : Tree 12 := .close 6 0x10b3b073b352b05232b1b231
private theorem box19921_1_gram2_checked : box19921_1_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_1_gram2_run (by decide +kernel)

private def box19921_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051))).map Grid.toRows)
private def box19921_1_gram3_run0 : Option (Grid 12) := box19921_1_gram3_run0Rows.map Grid.ofRows
private theorem box19921_1_gram3_run0_eq : (box19921_1_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051)) = box19921_1_gram3_run0 := by decide +kernel

private theorem box19921_1_gram3_run : box19921_1_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051) = box19921_1_gram3_run0 :=
  box19921_1_gram3_run0_eq

private def box19921_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_1_gram3_run0 0 0 3 11 (-78187084792688) false).map Grid.toRows)
private def box19921_1_gram3_left : Option (Grid 12) := box19921_1_gram3_leftRows.map Grid.ofRows
private theorem box19921_1_gram3_left_eq : splitChild? row19921Orientation.signs box19921_1_gram3_run0 0 0 3 11 (-78187084792688) false = box19921_1_gram3_left := by decide +kernel

private def box19921_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_1_gram3_run0 0 0 3 11 (-78187084792688) true).map Grid.toRows)
private def box19921_1_gram3_right : Option (Grid 12) := box19921_1_gram3_rightRows.map Grid.ofRows
private theorem box19921_1_gram3_right_eq : splitChild? row19921Orientation.signs box19921_1_gram3_run0 0 0 3 11 (-78187084792688) true = box19921_1_gram3_right := by decide +kernel

private def box19921_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram3_left.bind (run row19921Orientation.signs 32 0x43212130321021b642a643a561a4a5b3b253a25361b264b021303210a3b7b3a721b6a1b561a4a5b3b073b253615264b0a3b7b3a765b260b2a3b7a1b5a5b3b073b253))).map Grid.toRows)
private def box19921_1_gram4_run0 : Option (Grid 12) := box19921_1_gram4_run0Rows.map Grid.ofRows
private theorem box19921_1_gram4_run0_eq : (box19921_1_gram3_left.bind (run row19921Orientation.signs 32 0x43212130321021b642a643a561a4a5b3b253a25361b264b021303210a3b7b3a721b6a1b561a4a5b3b073b253615264b0a3b7b3a765b260b2a3b7a1b5a5b3b073b253)) = box19921_1_gram4_run0 := by decide +kernel

private def box19921_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram4_run0.bind (run row19921Orientation.signs 1 0x4321))).map Grid.toRows)
private def box19921_1_gram4_run32 : Option (Grid 12) := box19921_1_gram4_run32Rows.map Grid.ofRows
private theorem box19921_1_gram4_run32_eq : (box19921_1_gram4_run0.bind (run row19921Orientation.signs 1 0x4321)) = box19921_1_gram4_run32 := by decide +kernel

private theorem box19921_1_gram4_run : box19921_1_gram3_left.bind (run row19921Orientation.signs 33 0x43212130321021b642a643a561a4a5b3b253a25361b264b021303210a3b7b3a721b6a1b561a4a5b3b073b253615264b0a3b7b3a765b260b2a3b7a1b5a5b3b073b253) = box19921_1_gram4_run32 :=
  run_from_eq row19921Orientation.signs 32 1 0x43212130321021b642a643a561a4a5b3b253a25361b264b021303210a3b7b3a721b6a1b561a4a5b3b073b253615264b0a3b7b3a765b260b2a3b7a1b5a5b3b073b253 box19921_1_gram4_run0_eq (box19921_1_gram4_run32_eq)

def box19921_1_gram4 : Tree 12 := .close 33 0x43212130321021b642a643a561a4a5b3b253a25361b264b021303210a3b7b3a721b6a1b561a4a5b3b073b253615264b0a3b7b3a765b260b2a3b7a1b5a5b3b073b253
private theorem box19921_1_gram4_checked : box19921_1_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box19921_1_gram4_run (by decide +kernel)

private def box19921_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b3b253))).map Grid.toRows)
private def box19921_1_gram5_run0 : Option (Grid 12) := box19921_1_gram5_run0Rows.map Grid.ofRows
private theorem box19921_1_gram5_run0_eq : (box19921_1_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b3b253)) = box19921_1_gram5_run0 := by decide +kernel

private theorem box19921_1_gram5_run : box19921_1_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b3b253) = box19921_1_gram5_run0 :=
  box19921_1_gram5_run0_eq

def box19921_1_gram5 : Tree 12 := .close 6 0xb152b2312130321021b3b253
private theorem box19921_1_gram5_checked : box19921_1_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box19921_1_gram5_run (by decide +kernel)

def box19921_1_gram3 : Tree 12 := .split 2 0xa1b7b051 3 11 (-78187084792688) box19921_1_gram4 box19921_1_gram5
private theorem box19921_1_gram3_checked : box19921_1_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_1_gram3_run box19921_1_gram3_left_eq box19921_1_gram3_right_eq box19921_1_gram4_checked box19921_1_gram5_checked

def box19921_1_gram1 : Tree 12 := .split 9 0x321021532130321021536052b45150212130 1 11 (72396546720519) box19921_1_gram2 box19921_1_gram3
private theorem box19921_1_gram1_checked : box19921_1_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_1_gram1_run box19921_1_gram1_left_eq box19921_1_gram1_right_eq box19921_1_gram2_checked box19921_1_gram3_checked

private def box19921_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram0_right.bind (run row19921Orientation.signs 16 0x72536052213032102153321050212130321021532130321085a3a5b321532130))).map Grid.toRows)
private def box19921_1_gram6_run0 : Option (Grid 12) := box19921_1_gram6_run0Rows.map Grid.ofRows
private theorem box19921_1_gram6_run0_eq : (box19921_1_gram0_right.bind (run row19921Orientation.signs 16 0x72536052213032102153321050212130321021532130321085a3a5b321532130)) = box19921_1_gram6_run0 := by decide +kernel

private theorem box19921_1_gram6_run : box19921_1_gram0_right.bind (run row19921Orientation.signs 16 0x72536052213032102153321050212130321021532130321085a3a5b321532130) = box19921_1_gram6_run0 :=
  box19921_1_gram6_run0_eq

private def box19921_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_1_gram6_run0 0 0 1 11 (160483244390667) false).map Grid.toRows)
private def box19921_1_gram6_left : Option (Grid 12) := box19921_1_gram6_leftRows.map Grid.ofRows
private theorem box19921_1_gram6_left_eq : splitChild? row19921Orientation.signs box19921_1_gram6_run0 0 0 1 11 (160483244390667) false = box19921_1_gram6_left := by decide +kernel

private def box19921_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_1_gram6_run0 0 0 1 11 (160483244390667) true).map Grid.toRows)
private def box19921_1_gram6_right : Option (Grid 12) := box19921_1_gram6_rightRows.map Grid.ofRows
private theorem box19921_1_gram6_right_eq : splitChild? row19921Orientation.signs box19921_1_gram6_run0 0 0 1 11 (160483244390667) true = box19921_1_gram6_right := by decide +kernel

private def box19921_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram6_left.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_1_gram7_run0 : Option (Grid 12) := box19921_1_gram7_run0Rows.map Grid.ofRows
private theorem box19921_1_gram7_run0_eq : (box19921_1_gram6_left.bind (run row19921Orientation.signs 1 0xb051)) = box19921_1_gram7_run0 := by decide +kernel

private theorem box19921_1_gram7_run : box19921_1_gram6_left.bind (run row19921Orientation.signs 1 0xb051) = box19921_1_gram7_run0 :=
  box19921_1_gram7_run0_eq

private def box19921_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_1_gram7_run0 0 0 3 11 (-78187084792688) false).map Grid.toRows)
private def box19921_1_gram7_left : Option (Grid 12) := box19921_1_gram7_leftRows.map Grid.ofRows
private theorem box19921_1_gram7_left_eq : splitChild? row19921Orientation.signs box19921_1_gram7_run0 0 0 3 11 (-78187084792688) false = box19921_1_gram7_left := by decide +kernel

private def box19921_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_1_gram7_run0 0 0 3 11 (-78187084792688) true).map Grid.toRows)
private def box19921_1_gram7_right : Option (Grid 12) := box19921_1_gram7_rightRows.map Grid.ofRows
private theorem box19921_1_gram7_right_eq : splitChild? row19921Orientation.signs box19921_1_gram7_run0 0 0 3 11 (-78187084792688) true = box19921_1_gram7_right := by decide +kernel

private def box19921_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram7_left.bind (run row19921Orientation.signs 32 0x423143212130321042a643a52174a5b372b3b253a2536472714276814231742186b06180724021306120321086b9a3b7b3a742a6b98681b543a561a4217487b3a5b372b3a1b370b376a385a38073b253a253a15363b260b2423164b063b0b480a3b7b3a742a643a587b3a5b3a2b3b073b253a253847186b064b0b48063baa3b7b3a781b5a5b385a3807360b28471a3b781b587b3a5b385b3b073b253))).map Grid.toRows)
private def box19921_1_gram8_run0 : Option (Grid 12) := box19921_1_gram8_run0Rows.map Grid.ofRows
private theorem box19921_1_gram8_run0_eq : (box19921_1_gram7_left.bind (run row19921Orientation.signs 32 0x423143212130321042a643a52174a5b372b3b253a2536472714276814231742186b06180724021306120321086b9a3b7b3a742a6b98681b543a561a4217487b3a5b372b3a1b370b376a385a38073b253a253a15363b260b2423164b063b0b480a3b7b3a742a643a587b3a5b3a2b3b073b253a253847186b064b0b48063baa3b7b3a781b5a5b385a3807360b28471a3b781b587b3a5b385b3b073b253)) = box19921_1_gram8_run0 := by decide +kernel

private def box19921_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram8_run0.bind (run row19921Orientation.signs 32 0x423143212130321042a643a52174a5b372b3b253a2536472714276814231742186b06180724021306120321086b9a3b7b3a742a6b98681b543a561a4217487b3a5b372b3a1b370b376a385a38073b253a253a15363b260b2423164b0))).map Grid.toRows)
private def box19921_1_gram8_run32 : Option (Grid 12) := box19921_1_gram8_run32Rows.map Grid.ofRows
private theorem box19921_1_gram8_run32_eq : (box19921_1_gram8_run0.bind (run row19921Orientation.signs 32 0x423143212130321042a643a52174a5b372b3b253a2536472714276814231742186b06180724021306120321086b9a3b7b3a742a6b98681b543a561a4217487b3a5b372b3a1b370b376a385a38073b253a253a15363b260b2423164b0)) = box19921_1_gram8_run32 := by decide +kernel

private def box19921_1_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram8_run32.bind (run row19921Orientation.signs 14 0x423143212130321042a643a52174a5b372b3b253a253647271427681))).map Grid.toRows)
private def box19921_1_gram8_run64 : Option (Grid 12) := box19921_1_gram8_run64Rows.map Grid.ofRows
private theorem box19921_1_gram8_run64_eq : (box19921_1_gram8_run32.bind (run row19921Orientation.signs 14 0x423143212130321042a643a52174a5b372b3b253a253647271427681)) = box19921_1_gram8_run64 := by decide +kernel

private theorem box19921_1_gram8_run : box19921_1_gram7_left.bind (run row19921Orientation.signs 78 0x423143212130321042a643a52174a5b372b3b253a2536472714276814231742186b06180724021306120321086b9a3b7b3a742a6b98681b543a561a4217487b3a5b372b3a1b370b376a385a38073b253a253a15363b260b2423164b063b0b480a3b7b3a742a643a587b3a5b3a2b3b073b253a253847186b064b0b48063baa3b7b3a781b5a5b385a3807360b28471a3b781b587b3a5b385b3b073b253) = box19921_1_gram8_run64 :=
  run_from_eq row19921Orientation.signs 32 46 0x423143212130321042a643a52174a5b372b3b253a2536472714276814231742186b06180724021306120321086b9a3b7b3a742a6b98681b543a561a4217487b3a5b372b3a1b370b376a385a38073b253a253a15363b260b2423164b063b0b480a3b7b3a742a643a587b3a5b3a2b3b073b253a253847186b064b0b48063baa3b7b3a781b5a5b385a3807360b28471a3b781b587b3a5b385b3b073b253 box19921_1_gram8_run0_eq (run_from_eq row19921Orientation.signs 32 14 0x423143212130321042a643a52174a5b372b3b253a2536472714276814231742186b06180724021306120321086b9a3b7b3a742a6b98681b543a561a4217487b3a5b372b3a1b370b376a385a38073b253a253a15363b260b2423164b0 box19921_1_gram8_run32_eq (box19921_1_gram8_run64_eq))

def box19921_1_gram8 : Tree 12 := .close 78 0x423143212130321042a643a52174a5b372b3b253a2536472714276814231742186b06180724021306120321086b9a3b7b3a742a6b98681b543a561a4217487b3a5b372b3a1b370b376a385a38073b253a253a15363b260b2423164b063b0b480a3b7b3a742a643a587b3a5b3a2b3b073b253a253847186b064b0b48063baa3b7b3a781b5a5b385a3807360b28471a3b781b587b3a5b385b3b073b253
private theorem box19921_1_gram8_checked : box19921_1_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box19921_1_gram8_run (by decide +kernel)

private def box19921_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram7_right.bind (run row19921Orientation.signs 31 0x10525042403143212130321021b642a643a56174647142316180612042a681b561a476a385a364a3a253a15363b260b263b8a3b743a5a175a5b3b083b253))).map Grid.toRows)
private def box19921_1_gram9_run0 : Option (Grid 12) := box19921_1_gram9_run0Rows.map Grid.ofRows
private theorem box19921_1_gram9_run0_eq : (box19921_1_gram7_right.bind (run row19921Orientation.signs 31 0x10525042403143212130321021b642a643a56174647142316180612042a681b561a476a385a364a3a253a15363b260b263b8a3b743a5a175a5b3b083b253)) = box19921_1_gram9_run0 := by decide +kernel

private theorem box19921_1_gram9_run : box19921_1_gram7_right.bind (run row19921Orientation.signs 31 0x10525042403143212130321021b642a643a56174647142316180612042a681b561a476a385a364a3a253a15363b260b263b8a3b743a5a175a5b3b083b253) = box19921_1_gram9_run0 :=
  box19921_1_gram9_run0_eq

def box19921_1_gram9 : Tree 12 := .close 31 0x10525042403143212130321021b642a643a56174647142316180612042a681b561a476a385a364a3a253a15363b260b263b8a3b743a5a175a5b3b083b253
private theorem box19921_1_gram9_checked : box19921_1_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box19921_1_gram9_run (by decide +kernel)

def box19921_1_gram7 : Tree 12 := .split 1 0xb051 3 11 (-78187084792688) box19921_1_gram8 box19921_1_gram9
private theorem box19921_1_gram7_checked : box19921_1_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box19921_1_gram7_run box19921_1_gram7_left_eq box19921_1_gram7_right_eq box19921_1_gram8_checked box19921_1_gram9_checked

private def box19921_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_1_gram6_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_1_gram10_run0 : Option (Grid 12) := box19921_1_gram10_run0Rows.map Grid.ofRows
private theorem box19921_1_gram10_run0_eq : (box19921_1_gram6_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_1_gram10_run0 := by decide +kernel

private theorem box19921_1_gram10_run : box19921_1_gram6_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_1_gram10_run0 :=
  box19921_1_gram10_run0_eq

def box19921_1_gram10 : Tree 12 := .close 1 0xb031
private theorem box19921_1_gram10_checked : box19921_1_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box19921_1_gram10_run (by decide +kernel)

def box19921_1_gram6 : Tree 12 := .split 16 0x72536052213032102153321050212130321021532130321085a3a5b321532130 1 11 (160483244390667) box19921_1_gram7 box19921_1_gram10
private theorem box19921_1_gram6_checked : box19921_1_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_1_gram6_run box19921_1_gram6_left_eq box19921_1_gram6_right_eq box19921_1_gram7_checked box19921_1_gram10_checked

def box19921_1_gram0 : Tree 12 := .split 32 0xa5323210b3a7a2b3b253215321303210a3b7b3a7215321303210a3b7b3a72153723021303210a3b7b3a7b26570512130321086b9b3a8a3b7b3a7507421535471 1 11 (116439733828955) box19921_1_gram1 box19921_1_gram6
private theorem box19921_1_gram0_checked : box19921_1_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_1_start = true :=
  Tree.checkToFrom_split_eq box19921_1_gram0_run box19921_1_gram0_left_eq box19921_1_gram0_right_eq box19921_1_gram1_checked box19921_1_gram6_checked

def box19921_1 : CoherenceTree 12 := .box box19921_1_gram0

theorem box19921_1_checked : box19921_1.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box19921_1_gram0)
    box19921_1_start_eq box19921_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
