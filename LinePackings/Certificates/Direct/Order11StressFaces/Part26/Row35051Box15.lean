module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (200665709920282, 201095574986278)))).map Grid.toRows)
private def box35051_15_start : Option (Grid 11) := box35051_15_startRows.map Grid.ofRows
private theorem box35051_15_start_eq : (some (angleStart row35051Pattern row35051Cuts (200665709920282, 201095574986278))) = box35051_15_start := by decide +kernel

private def box35051_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_start.bind (run row35051Orientation.signs 8 0x32102130321021303210213032102130))).map Grid.toRows)
private def box35051_15_gram0_run0 : Option (Grid 11) := box35051_15_gram0_run0Rows.map Grid.ofRows
private theorem box35051_15_gram0_run0_eq : (box35051_15_start.bind (run row35051Orientation.signs 8 0x32102130321021303210213032102130)) = box35051_15_gram0_run0 := by decide +kernel

private theorem box35051_15_gram0_run : box35051_15_start.bind (run row35051Orientation.signs 8 0x32102130321021303210213032102130) = box35051_15_gram0_run0 :=
  box35051_15_gram0_run0_eq

private def box35051_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram0_run0 0 0 5 9 (-101693196031434) false).map Grid.toRows)
private def box35051_15_gram0_left : Option (Grid 11) := box35051_15_gram0_leftRows.map Grid.ofRows
private theorem box35051_15_gram0_left_eq : splitChild? row35051Orientation.signs box35051_15_gram0_run0 0 0 5 9 (-101693196031434) false = box35051_15_gram0_left := by decide +kernel

private def box35051_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram0_run0 0 0 5 9 (-101693196031434) true).map Grid.toRows)
private def box35051_15_gram0_right : Option (Grid 11) := box35051_15_gram0_rightRows.map Grid.ofRows
private theorem box35051_15_gram0_right_eq : splitChild? row35051Orientation.signs box35051_15_gram0_run0 0 0 5 9 (-101693196031434) true = box35051_15_gram0_right := by decide +kernel

private def box35051_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram0_left.bind (run row35051Orientation.signs 1 0x5296))).map Grid.toRows)
private def box35051_15_gram1_run0 : Option (Grid 11) := box35051_15_gram1_run0Rows.map Grid.ofRows
private theorem box35051_15_gram1_run0_eq : (box35051_15_gram0_left.bind (run row35051Orientation.signs 1 0x5296)) = box35051_15_gram1_run0 := by decide +kernel

private theorem box35051_15_gram1_run : box35051_15_gram0_left.bind (run row35051Orientation.signs 1 0x5296) = box35051_15_gram1_run0 :=
  box35051_15_gram1_run0_eq

private def box35051_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram1_run0 0 0 1 9 (93382210817975) false).map Grid.toRows)
private def box35051_15_gram1_left : Option (Grid 11) := box35051_15_gram1_leftRows.map Grid.ofRows
private theorem box35051_15_gram1_left_eq : splitChild? row35051Orientation.signs box35051_15_gram1_run0 0 0 1 9 (93382210817975) false = box35051_15_gram1_left := by decide +kernel

private def box35051_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram1_run0 0 0 1 9 (93382210817975) true).map Grid.toRows)
private def box35051_15_gram1_right : Option (Grid 11) := box35051_15_gram1_rightRows.map Grid.ofRows
private theorem box35051_15_gram1_right_eq : splitChild? row35051Orientation.signs box35051_15_gram1_run0 0 0 1 9 (93382210817975) true = box35051_15_gram1_right := by decide +kernel

private theorem box35051_15_gram2_run : box35051_15_gram1_left.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram1_left :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram1_left

private def box35051_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram1_left 0 0 5 9 (-150050458923931) false).map Grid.toRows)
private def box35051_15_gram2_left : Option (Grid 11) := box35051_15_gram2_leftRows.map Grid.ofRows
private theorem box35051_15_gram2_left_eq : splitChild? row35051Orientation.signs box35051_15_gram1_left 0 0 5 9 (-150050458923931) false = box35051_15_gram2_left := by decide +kernel

private def box35051_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram1_left 0 0 5 9 (-150050458923931) true).map Grid.toRows)
private def box35051_15_gram2_right : Option (Grid 11) := box35051_15_gram2_rightRows.map Grid.ofRows
private theorem box35051_15_gram2_right_eq : splitChild? row35051Orientation.signs box35051_15_gram1_left 0 0 5 9 (-150050458923931) true = box35051_15_gram2_right := by decide +kernel

private def box35051_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram2_left.bind (run row35051Orientation.signs 1 0xa953))).map Grid.toRows)
private def box35051_15_gram3_run0 : Option (Grid 11) := box35051_15_gram3_run0Rows.map Grid.ofRows
private theorem box35051_15_gram3_run0_eq : (box35051_15_gram2_left.bind (run row35051Orientation.signs 1 0xa953)) = box35051_15_gram3_run0 := by decide +kernel

private theorem box35051_15_gram3_run : box35051_15_gram2_left.bind (run row35051Orientation.signs 1 0xa953) = box35051_15_gram3_run0 :=
  box35051_15_gram3_run0_eq

private def box35051_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram3_run0 0 0 1 9 (65049279824015) false).map Grid.toRows)
private def box35051_15_gram3_left : Option (Grid 11) := box35051_15_gram3_leftRows.map Grid.ofRows
private theorem box35051_15_gram3_left_eq : splitChild? row35051Orientation.signs box35051_15_gram3_run0 0 0 1 9 (65049279824015) false = box35051_15_gram3_left := by decide +kernel

private def box35051_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram3_run0 0 0 1 9 (65049279824015) true).map Grid.toRows)
private def box35051_15_gram3_right : Option (Grid 11) := box35051_15_gram3_rightRows.map Grid.ofRows
private theorem box35051_15_gram3_right_eq : splitChild? row35051Orientation.signs box35051_15_gram3_run0 0 0 1 9 (65049279824015) true = box35051_15_gram3_right := by decide +kernel

private def box35051_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram3_left.bind (run row35051Orientation.signs 8 0x9184849381934391a1989184a983a398))).map Grid.toRows)
private def box35051_15_gram4_run0 : Option (Grid 11) := box35051_15_gram4_run0Rows.map Grid.ofRows
private theorem box35051_15_gram4_run0_eq : (box35051_15_gram3_left.bind (run row35051Orientation.signs 8 0x9184849381934391a1989184a983a398)) = box35051_15_gram4_run0 := by decide +kernel

private theorem box35051_15_gram4_run : box35051_15_gram3_left.bind (run row35051Orientation.signs 8 0x9184849381934391a1989184a983a398) = box35051_15_gram4_run0 :=
  box35051_15_gram4_run0_eq

private def box35051_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram4_run0 0 0 5 9 (-169152852366617) false).map Grid.toRows)
private def box35051_15_gram4_left : Option (Grid 11) := box35051_15_gram4_leftRows.map Grid.ofRows
private theorem box35051_15_gram4_left_eq : splitChild? row35051Orientation.signs box35051_15_gram4_run0 0 0 5 9 (-169152852366617) false = box35051_15_gram4_left := by decide +kernel

private def box35051_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram4_run0 0 0 5 9 (-169152852366617) true).map Grid.toRows)
private def box35051_15_gram4_right : Option (Grid 11) := box35051_15_gram4_rightRows.map Grid.ofRows
private theorem box35051_15_gram4_right_eq : splitChild? row35051Orientation.signs box35051_15_gram4_run0 0 0 5 9 (-169152852366617) true = box35051_15_gram4_right := by decide +kernel

private def box35051_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram4_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_15_gram5_run0 : Option (Grid 11) := box35051_15_gram5_run0Rows.map Grid.ofRows
private theorem box35051_15_gram5_run0_eq : (box35051_15_gram4_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_15_gram5_run0 := by decide +kernel

private theorem box35051_15_gram5_run : box35051_15_gram4_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_15_gram5_run0 :=
  box35051_15_gram5_run0_eq

def box35051_15_gram5 : Tree 11 := .close 1 0x9051
private theorem box35051_15_gram5_checked : box35051_15_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram5_run (by decide +kernel)

private def box35051_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram4_right.bind (run row35051Orientation.signs 3 0x869561958593))).map Grid.toRows)
private def box35051_15_gram6_run0 : Option (Grid 11) := box35051_15_gram6_run0Rows.map Grid.ofRows
private theorem box35051_15_gram6_run0_eq : (box35051_15_gram4_right.bind (run row35051Orientation.signs 3 0x869561958593)) = box35051_15_gram6_run0 := by decide +kernel

private theorem box35051_15_gram6_run : box35051_15_gram4_right.bind (run row35051Orientation.signs 3 0x869561958593) = box35051_15_gram6_run0 :=
  box35051_15_gram6_run0_eq

private def box35051_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram6_run0 0 0 1 9 (52608475965218) false).map Grid.toRows)
private def box35051_15_gram6_left : Option (Grid 11) := box35051_15_gram6_leftRows.map Grid.ofRows
private theorem box35051_15_gram6_left_eq : splitChild? row35051Orientation.signs box35051_15_gram6_run0 0 0 1 9 (52608475965218) false = box35051_15_gram6_left := by decide +kernel

private def box35051_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram6_run0 0 0 1 9 (52608475965218) true).map Grid.toRows)
private def box35051_15_gram6_right : Option (Grid 11) := box35051_15_gram6_rightRows.map Grid.ofRows
private theorem box35051_15_gram6_right_eq : splitChild? row35051Orientation.signs box35051_15_gram6_run0 0 0 1 9 (52608475965218) true = box35051_15_gram6_right := by decide +kernel

private def box35051_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram6_left.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a69561958193a0839143804386914391829182614031a980218082306195819481938093a083914386914391a09180919041))).map Grid.toRows)
private def box35051_15_gram7_run0 : Option (Grid 11) := box35051_15_gram7_run0Rows.map Grid.ofRows
private theorem box35051_15_gram7_run0_eq : (box35051_15_gram6_left.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a69561958193a0839143804386914391829182614031a980218082306195819481938093a083914386914391a09180919041)) = box35051_15_gram7_run0 := by decide +kernel

private def box35051_15_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram7_run0.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a69561958193a0839143804386914391829182614031a98021808230619581948193))).map Grid.toRows)
private def box35051_15_gram7_run8 : Option (Grid 11) := box35051_15_gram7_run8Rows.map Grid.ofRows
private theorem box35051_15_gram7_run8_eq : (box35051_15_gram7_run0.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a69561958193a0839143804386914391829182614031a98021808230619581948193)) = box35051_15_gram7_run8 := by decide +kernel

private def box35051_15_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram7_run8.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a69561958193a08391438043869143918291))).map Grid.toRows)
private def box35051_15_gram7_run16 : Option (Grid 11) := box35051_15_gram7_run16Rows.map Grid.ofRows
private theorem box35051_15_gram7_run16_eq : (box35051_15_gram7_run8.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a69561958193a08391438043869143918291)) = box35051_15_gram7_run16 := by decide +kernel

private def box35051_15_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram7_run16.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a695))).map Grid.toRows)
private def box35051_15_gram7_run24 : Option (Grid 11) := box35051_15_gram7_run24Rows.map Grid.ofRows
private theorem box35051_15_gram7_run24_eq : (box35051_15_gram7_run16.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a695)) = box35051_15_gram7_run24 := by decide +kernel

private def box35051_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram7_run24.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a65391438043869143918291809192818261))).map Grid.toRows)
private def box35051_15_gram7_run32 : Option (Grid 11) := box35051_15_gram7_run32Rows.map Grid.ofRows
private theorem box35051_15_gram7_run32_eq : (box35051_15_gram7_run24.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a65391438043869143918291809192818261)) = box35051_15_gram7_run32 := by decide +kernel

private def box35051_15_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram7_run32.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a653))).map Grid.toRows)
private def box35051_15_gram7_run40 : Option (Grid 11) := box35051_15_gram7_run40Rows.map Grid.ofRows
private theorem box35051_15_gram7_run40_eq : (box35051_15_gram7_run32.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a653)) = box35051_15_gram7_run40 := by decide +kernel

private def box35051_15_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram7_run40.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a4804280))).map Grid.toRows)
private def box35051_15_gram7_run48 : Option (Grid 11) := box35051_15_gram7_run48Rows.map Grid.ofRows
private theorem box35051_15_gram7_run48_eq : (box35051_15_gram7_run40.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a4804280)) = box35051_15_gram7_run48 := by decide +kernel

private def box35051_15_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram7_run48.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274))).map Grid.toRows)
private def box35051_15_gram7_run56 : Option (Grid 11) := box35051_15_gram7_run56Rows.map Grid.ofRows
private theorem box35051_15_gram7_run56_eq : (box35051_15_gram7_run48.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274)) = box35051_15_gram7_run56 := by decide +kernel

private def box35051_15_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram7_run56.bind (run row35051Orientation.signs 4 0xa742a421a2904290))).map Grid.toRows)
private def box35051_15_gram7_run64 : Option (Grid 11) := box35051_15_gram7_run64Rows.map Grid.ofRows
private theorem box35051_15_gram7_run64_eq : (box35051_15_gram7_run56.bind (run row35051Orientation.signs 4 0xa742a421a2904290)) = box35051_15_gram7_run64 := by decide +kernel

private theorem box35051_15_gram7_run : box35051_15_gram6_left.bind (run row35051Orientation.signs 68 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a69561958193a0839143804386914391829182614031a980218082306195819481938093a083914386914391a09180919041) = box35051_15_gram7_run64 :=
  run_from_eq row35051Orientation.signs 8 60 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a69561958193a0839143804386914391829182614031a980218082306195819481938093a083914386914391a09180919041 box35051_15_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 52 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a69561958193a0839143804386914391829182614031a98021808230619581948193 box35051_15_gram7_run8_eq (run_from_eq row35051Orientation.signs 8 44 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a69561958193a08391438043869143918291 box35051_15_gram7_run16_eq (run_from_eq row35051Orientation.signs 8 36 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a695 box35051_15_gram7_run24_eq (run_from_eq row35051Orientation.signs 8 28 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a65391438043869143918291809192818261 box35051_15_gram7_run32_eq (run_from_eq row35051Orientation.signs 8 20 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a653 box35051_15_gram7_run40_eq (run_from_eq row35051Orientation.signs 8 12 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a4804280 box35051_15_gram7_run48_eq (run_from_eq row35051Orientation.signs 8 4 0xa742a421a29042902190a980a4809240a09842a7a186a274 box35051_15_gram7_run56_eq (box35051_15_gram7_run64_eq))))))))

def box35051_15_gram7 : Tree 11 := .close 68 0xa742a421a29042902190a980a4809240a09842a7a186a274a083a263a653a45354918091a48042803210a09842a7a3868193a083a263a6539143804386914391829180919281826190314031a48032802180a098a386a69561958193a0839143804386914391829182614031a980218082306195819481938093a083914386914391a09180919041
private theorem box35051_15_gram7_checked : box35051_15_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram7_run (by decide +kernel)

private def box35051_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram6_right.bind (run row35051Orientation.signs 8 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190a386a186a653928182612180a386a65382612180869180918261403182308695619585948193a0834391809150919031))).map Grid.toRows)
private def box35051_15_gram8_run0 : Option (Grid 11) := box35051_15_gram8_run0Rows.map Grid.ofRows
private theorem box35051_15_gram8_run0_eq : (box35051_15_gram6_right.bind (run row35051Orientation.signs 8 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190a386a186a653928182612180a386a65382612180869180918261403182308695619585948193a0834391809150919031)) = box35051_15_gram8_run0 := by decide +kernel

private def box35051_15_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram8_run0.bind (run row35051Orientation.signs 8 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190a386a186a653928182612180a386a65382612180869180918261403182308695))).map Grid.toRows)
private def box35051_15_gram8_run8 : Option (Grid 11) := box35051_15_gram8_run8Rows.map Grid.ofRows
private theorem box35051_15_gram8_run8_eq : (box35051_15_gram8_run0.bind (run row35051Orientation.signs 8 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190a386a186a653928182612180a386a65382612180869180918261403182308695)) = box35051_15_gram8_run8 := by decide +kernel

private def box35051_15_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram8_run8.bind (run row35051Orientation.signs 8 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190a386a186a653928182612180a386a653))).map Grid.toRows)
private def box35051_15_gram8_run16 : Option (Grid 11) := box35051_15_gram8_run16Rows.map Grid.ofRows
private theorem box35051_15_gram8_run16_eq : (box35051_15_gram8_run8.bind (run row35051Orientation.signs 8 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190a386a186a653928182612180a386a653)) = box35051_15_gram8_run16 := by decide +kernel

private def box35051_15_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram8_run16.bind (run row35051Orientation.signs 8 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190))).map Grid.toRows)
private def box35051_15_gram8_run24 : Option (Grid 11) := box35051_15_gram8_run24Rows.map Grid.ofRows
private theorem box35051_15_gram8_run24_eq : (box35051_15_gram8_run16.bind (run row35051Orientation.signs 8 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190)) = box35051_15_gram8_run24 := by decide +kernel

private def box35051_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram8_run24.bind (run row35051Orientation.signs 8 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a653))).map Grid.toRows)
private def box35051_15_gram8_run32 : Option (Grid 11) := box35051_15_gram8_run32Rows.map Grid.ofRows
private theorem box35051_15_gram8_run32_eq : (box35051_15_gram8_run24.bind (run row35051Orientation.signs 8 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a653)) = box35051_15_gram8_run32 := by decide +kernel

private def box35051_15_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram8_run32.bind (run row35051Orientation.signs 7 0xa074709297424290924042a7a263))).map Grid.toRows)
private def box35051_15_gram8_run40 : Option (Grid 11) := box35051_15_gram8_run40Rows.map Grid.ofRows
private theorem box35051_15_gram8_run40_eq : (box35051_15_gram8_run32.bind (run row35051Orientation.signs 7 0xa074709297424290924042a7a263)) = box35051_15_gram8_run40 := by decide +kernel

private theorem box35051_15_gram8_run : box35051_15_gram6_right.bind (run row35051Orientation.signs 47 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190a386a186a653928182612180a386a65382612180869180918261403182308695619585948193a0834391809150919031) = box35051_15_gram8_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190a386a186a653928182612180a386a65382612180869180918261403182308695619585948193a0834391809150919031 box35051_15_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 31 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190a386a186a653928182612180a386a65382612180869180918261403182308695 box35051_15_gram8_run8_eq (run_from_eq row35051Orientation.signs 8 23 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190a386a186a653928182612180a386a653 box35051_15_gram8_run16_eq (run_from_eq row35051Orientation.signs 8 15 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190 box35051_15_gram8_run24_eq (run_from_eq row35051Orientation.signs 8 7 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a653 box35051_15_gram8_run32_eq (box35051_15_gram8_run40_eq)))))

def box35051_15_gram8 : Tree 11 := .close 47 0xa074709297424290924042a7a263a6534231a4903210a9832190a386a65392612190a386a65392818261a0512190a386a186a653928182612180a386a65382612180869180918261403182308695619585948193a0834391809150919031
private theorem box35051_15_gram8_checked : box35051_15_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram8_run (by decide +kernel)

def box35051_15_gram6 : Tree 11 := .split 3 0x869561958593 1 9 (52608475965218) box35051_15_gram7 box35051_15_gram8
private theorem box35051_15_gram6_checked : box35051_15_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram6_run box35051_15_gram6_left_eq box35051_15_gram6_right_eq box35051_15_gram7_checked box35051_15_gram8_checked

def box35051_15_gram4 : Tree 11 := .split 8 0x9184849381934391a1989184a983a398 5 9 (-169152852366617) box35051_15_gram5 box35051_15_gram6
private theorem box35051_15_gram4_checked : box35051_15_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram4_run box35051_15_gram4_left_eq box35051_15_gram4_right_eq box35051_15_gram5_checked box35051_15_gram6_checked

private def box35051_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram3_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_15_gram9_run0 : Option (Grid 11) := box35051_15_gram9_run0Rows.map Grid.ofRows
private theorem box35051_15_gram9_run0_eq : (box35051_15_gram3_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_15_gram9_run0 := by decide +kernel

private theorem box35051_15_gram9_run : box35051_15_gram3_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_15_gram9_run0 :=
  box35051_15_gram9_run0_eq

def box35051_15_gram9 : Tree 11 := .close 1 0x9051
private theorem box35051_15_gram9_checked : box35051_15_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram9_run (by decide +kernel)

def box35051_15_gram3 : Tree 11 := .split 1 0xa953 1 9 (65049279824015) box35051_15_gram4 box35051_15_gram9
private theorem box35051_15_gram3_checked : box35051_15_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram3_run box35051_15_gram3_left_eq box35051_15_gram3_right_eq box35051_15_gram4_checked box35051_15_gram9_checked

private theorem box35051_15_gram10_run : box35051_15_gram2_right.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram2_right :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram2_right

private def box35051_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram2_right 0 0 1 9 (65049279824015) false).map Grid.toRows)
private def box35051_15_gram10_left : Option (Grid 11) := box35051_15_gram10_leftRows.map Grid.ofRows
private theorem box35051_15_gram10_left_eq : splitChild? row35051Orientation.signs box35051_15_gram2_right 0 0 1 9 (65049279824015) false = box35051_15_gram10_left := by decide +kernel

private def box35051_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram2_right 0 0 1 9 (65049279824015) true).map Grid.toRows)
private def box35051_15_gram10_right : Option (Grid 11) := box35051_15_gram10_rightRows.map Grid.ofRows
private theorem box35051_15_gram10_right_eq : splitChild? row35051Orientation.signs box35051_15_gram2_right 0 0 1 9 (65049279824015) true = box35051_15_gram10_right := by decide +kernel

private def box35051_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram10_left.bind (run row35051Orientation.signs 8 0x8193a083403191848493439180919041))).map Grid.toRows)
private def box35051_15_gram11_run0 : Option (Grid 11) := box35051_15_gram11_run0Rows.map Grid.ofRows
private theorem box35051_15_gram11_run0_eq : (box35051_15_gram10_left.bind (run row35051Orientation.signs 8 0x8193a083403191848493439180919041)) = box35051_15_gram11_run0 := by decide +kernel

private theorem box35051_15_gram11_run : box35051_15_gram10_left.bind (run row35051Orientation.signs 8 0x8193a083403191848493439180919041) = box35051_15_gram11_run0 :=
  box35051_15_gram11_run0_eq

private def box35051_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram11_run0 0 0 5 9 (-125871827477683) false).map Grid.toRows)
private def box35051_15_gram11_left : Option (Grid 11) := box35051_15_gram11_leftRows.map Grid.ofRows
private theorem box35051_15_gram11_left_eq : splitChild? row35051Orientation.signs box35051_15_gram11_run0 0 0 5 9 (-125871827477683) false = box35051_15_gram11_left := by decide +kernel

private def box35051_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram11_run0 0 0 5 9 (-125871827477683) true).map Grid.toRows)
private def box35051_15_gram11_right : Option (Grid 11) := box35051_15_gram11_rightRows.map Grid.ofRows
private theorem box35051_15_gram11_right_eq : splitChild? row35051Orientation.signs box35051_15_gram11_run0 0 0 5 9 (-125871827477683) true = box35051_15_gram11_right := by decide +kernel

private def box35051_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram11_left.bind (run row35051Orientation.signs 1 0x5296))).map Grid.toRows)
private def box35051_15_gram12_run0 : Option (Grid 11) := box35051_15_gram12_run0Rows.map Grid.ofRows
private theorem box35051_15_gram12_run0_eq : (box35051_15_gram11_left.bind (run row35051Orientation.signs 1 0x5296)) = box35051_15_gram12_run0 := by decide +kernel

private theorem box35051_15_gram12_run : box35051_15_gram11_left.bind (run row35051Orientation.signs 1 0x5296) = box35051_15_gram12_run0 :=
  box35051_15_gram12_run0_eq

private def box35051_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram12_run0 0 0 1 9 (52608475965218) false).map Grid.toRows)
private def box35051_15_gram12_left : Option (Grid 11) := box35051_15_gram12_leftRows.map Grid.ofRows
private theorem box35051_15_gram12_left_eq : splitChild? row35051Orientation.signs box35051_15_gram12_run0 0 0 1 9 (52608475965218) false = box35051_15_gram12_left := by decide +kernel

private def box35051_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram12_run0 0 0 1 9 (52608475965218) true).map Grid.toRows)
private def box35051_15_gram12_right : Option (Grid 11) := box35051_15_gram12_rightRows.map Grid.ofRows
private theorem box35051_15_gram12_right_eq : splitChild? row35051Orientation.signs box35051_15_gram12_run0 0 0 1 9 (52608475965218) true = box35051_15_gram12_right := by decide +kernel

private def box35051_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram12_left.bind (run row35051Orientation.signs 8 0x7394a984978484938193a083914380434391914343918531a4808194a05480935093a083914354914391809140919041))).map Grid.toRows)
private def box35051_15_gram13_run0 : Option (Grid 11) := box35051_15_gram13_run0Rows.map Grid.ofRows
private theorem box35051_15_gram13_run0_eq : (box35051_15_gram12_left.bind (run row35051Orientation.signs 8 0x7394a984978484938193a083914380434391914343918531a4808194a05480935093a083914354914391809140919041)) = box35051_15_gram13_run0 := by decide +kernel

private def box35051_15_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram13_run0.bind (run row35051Orientation.signs 8 0x7394a984978484938193a083914380434391914343918531a4808194a0548093))).map Grid.toRows)
private def box35051_15_gram13_run8 : Option (Grid 11) := box35051_15_gram13_run8Rows.map Grid.ofRows
private theorem box35051_15_gram13_run8_eq : (box35051_15_gram13_run0.bind (run row35051Orientation.signs 8 0x7394a984978484938193a083914380434391914343918531a4808194a0548093)) = box35051_15_gram13_run8 := by decide +kernel

private def box35051_15_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram13_run8.bind (run row35051Orientation.signs 8 0x7394a984978484938193a08391438043))).map Grid.toRows)
private def box35051_15_gram13_run16 : Option (Grid 11) := box35051_15_gram13_run16Rows.map Grid.ofRows
private theorem box35051_15_gram13_run16_eq : (box35051_15_gram13_run8.bind (run row35051Orientation.signs 8 0x7394a984978484938193a08391438043)) = box35051_15_gram13_run16 := by decide +kernel

private theorem box35051_15_gram13_run : box35051_15_gram12_left.bind (run row35051Orientation.signs 24 0x7394a984978484938193a083914380434391914343918531a4808194a05480935093a083914354914391809140919041) = box35051_15_gram13_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x7394a984978484938193a083914380434391914343918531a4808194a05480935093a083914354914391809140919041 box35051_15_gram13_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x7394a984978484938193a083914380434391914343918531a4808194a0548093 box35051_15_gram13_run8_eq (box35051_15_gram13_run16_eq))

private def box35051_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram13_run16 0 0 5 9 (-137961143200807) false).map Grid.toRows)
private def box35051_15_gram13_left : Option (Grid 11) := box35051_15_gram13_leftRows.map Grid.ofRows
private theorem box35051_15_gram13_left_eq : splitChild? row35051Orientation.signs box35051_15_gram13_run16 0 0 5 9 (-137961143200807) false = box35051_15_gram13_left := by decide +kernel

private def box35051_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram13_run16 0 0 5 9 (-137961143200807) true).map Grid.toRows)
private def box35051_15_gram13_right : Option (Grid 11) := box35051_15_gram13_rightRows.map Grid.ofRows
private theorem box35051_15_gram13_right_eq : splitChild? row35051Orientation.signs box35051_15_gram13_run16 0 0 5 9 (-137961143200807) true = box35051_15_gram13_right := by decide +kernel

private def box35051_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram13_left.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a083a2638261428032802180a386a69586918291809182619031a980a4802180823086956195a0548193a083a95391438591549143918091509190314031a480))).map Grid.toRows)
private def box35051_15_gram14_run0 : Option (Grid 11) := box35051_15_gram14_run0Rows.map Grid.ofRows
private theorem box35051_15_gram14_run0_eq : (box35051_15_gram13_left.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a083a2638261428032802180a386a69586918291809182619031a980a4802180823086956195a0548193a083a95391438591549143918091509190314031a480)) = box35051_15_gram14_run0 := by decide +kernel

private def box35051_15_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram14_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a083a2638261428032802180a386a69586918291809182619031a980a4802180823086956195a0548193a083a9539143))).map Grid.toRows)
private def box35051_15_gram14_run8 : Option (Grid 11) := box35051_15_gram14_run8Rows.map Grid.ofRows
private theorem box35051_15_gram14_run8_eq : (box35051_15_gram14_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a083a2638261428032802180a386a69586918291809182619031a980a4802180823086956195a0548193a083a9539143)) = box35051_15_gram14_run8 := by decide +kernel

private def box35051_15_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram14_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a083a2638261428032802180a386a69586918291809182619031a980a4802180))).map Grid.toRows)
private def box35051_15_gram14_run16 : Option (Grid 11) := box35051_15_gram14_run16Rows.map Grid.ofRows
private theorem box35051_15_gram14_run16_eq : (box35051_15_gram14_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a083a2638261428032802180a386a69586918291809182619031a980a4802180)) = box35051_15_gram14_run16 := by decide +kernel

private def box35051_15_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram14_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a083a2638261428032802180a386a695))).map Grid.toRows)
private def box35051_15_gram14_run24 : Option (Grid 11) := box35051_15_gram14_run24Rows.map Grid.ofRows
private theorem box35051_15_gram14_run24_eq : (box35051_15_gram14_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a083a2638261428032802180a386a695)) = box35051_15_gram14_run24 := by decide +kernel

private def box35051_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram14_run24.bind (run row35051Orientation.signs 7 0xa0747092a08297429281824042a7))).map Grid.toRows)
private def box35051_15_gram14_run32 : Option (Grid 11) := box35051_15_gram14_run32Rows.map Grid.ofRows
private theorem box35051_15_gram14_run32_eq : (box35051_15_gram14_run24.bind (run row35051Orientation.signs 7 0xa0747092a08297429281824042a7)) = box35051_15_gram14_run32 := by decide +kernel

private theorem box35051_15_gram14_run : box35051_15_gram13_left.bind (run row35051Orientation.signs 39 0xa0747092a08297429281824042a7a083a2638261428032802180a386a69586918291809182619031a980a4802180823086956195a0548193a083a95391438591549143918091509190314031a480) = box35051_15_gram14_run32 :=
  run_from_eq row35051Orientation.signs 8 31 0xa0747092a08297429281824042a7a083a2638261428032802180a386a69586918291809182619031a980a4802180823086956195a0548193a083a95391438591549143918091509190314031a480 box35051_15_gram14_run0_eq (run_from_eq row35051Orientation.signs 8 23 0xa0747092a08297429281824042a7a083a2638261428032802180a386a69586918291809182619031a980a4802180823086956195a0548193a083a9539143 box35051_15_gram14_run8_eq (run_from_eq row35051Orientation.signs 8 15 0xa0747092a08297429281824042a7a083a2638261428032802180a386a69586918291809182619031a980a4802180 box35051_15_gram14_run16_eq (run_from_eq row35051Orientation.signs 8 7 0xa0747092a08297429281824042a7a083a2638261428032802180a386a695 box35051_15_gram14_run24_eq (box35051_15_gram14_run32_eq))))

def box35051_15_gram14 : Tree 11 := .close 39 0xa0747092a08297429281824042a7a083a2638261428032802180a386a69586918291809182619031a980a4802180823086956195a0548193a083a95391438591549143918091509190314031a480
private theorem box35051_15_gram14_checked : box35051_15_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram14_run (by decide +kernel)

private def box35051_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram13_right.bind (run row35051Orientation.signs 8 0x527475a35263549142503250a386a69586956395a98573548593549352638591549153915091))).map Grid.toRows)
private def box35051_15_gram15_run0 : Option (Grid 11) := box35051_15_gram15_run0Rows.map Grid.ofRows
private theorem box35051_15_gram15_run0_eq : (box35051_15_gram13_right.bind (run row35051Orientation.signs 8 0x527475a35263549142503250a386a69586956395a98573548593549352638591549153915091)) = box35051_15_gram15_run0 := by decide +kernel

private def box35051_15_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram15_run0.bind (run row35051Orientation.signs 8 0x527475a35263549142503250a386a69586956395a985))).map Grid.toRows)
private def box35051_15_gram15_run8 : Option (Grid 11) := box35051_15_gram15_run8Rows.map Grid.ofRows
private theorem box35051_15_gram15_run8_eq : (box35051_15_gram15_run0.bind (run row35051Orientation.signs 8 0x527475a35263549142503250a386a69586956395a985)) = box35051_15_gram15_run8 := by decide +kernel

private def box35051_15_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram15_run8.bind (run row35051Orientation.signs 3 0x527475a35263))).map Grid.toRows)
private def box35051_15_gram15_run16 : Option (Grid 11) := box35051_15_gram15_run16Rows.map Grid.ofRows
private theorem box35051_15_gram15_run16_eq : (box35051_15_gram15_run8.bind (run row35051Orientation.signs 3 0x527475a35263)) = box35051_15_gram15_run16 := by decide +kernel

private theorem box35051_15_gram15_run : box35051_15_gram13_right.bind (run row35051Orientation.signs 19 0x527475a35263549142503250a386a69586956395a98573548593549352638591549153915091) = box35051_15_gram15_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x527475a35263549142503250a386a69586956395a98573548593549352638591549153915091 box35051_15_gram15_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x527475a35263549142503250a386a69586956395a985 box35051_15_gram15_run8_eq (box35051_15_gram15_run16_eq))

def box35051_15_gram15 : Tree 11 := .close 19 0x527475a35263549142503250a386a69586956395a98573548593549352638591549153915091
private theorem box35051_15_gram15_checked : box35051_15_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram15_run (by decide +kernel)

def box35051_15_gram13 : Tree 11 := .split 24 0x7394a984978484938193a083914380434391914343918531a4808194a05480935093a083914354914391809140919041 5 9 (-137961143200807) box35051_15_gram14 box35051_15_gram15
private theorem box35051_15_gram13_checked : box35051_15_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram13_run box35051_15_gram13_left_eq box35051_15_gram13_right_eq box35051_15_gram14_checked box35051_15_gram15_checked

private def box35051_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram12_right.bind (run row35051Orientation.signs 1 0x8230))).map Grid.toRows)
private def box35051_15_gram16_run0 : Option (Grid 11) := box35051_15_gram16_run0Rows.map Grid.ofRows
private theorem box35051_15_gram16_run0_eq : (box35051_15_gram12_right.bind (run row35051Orientation.signs 1 0x8230)) = box35051_15_gram16_run0 := by decide +kernel

private theorem box35051_15_gram16_run : box35051_15_gram12_right.bind (run row35051Orientation.signs 1 0x8230) = box35051_15_gram16_run0 :=
  box35051_15_gram16_run0_eq

private def box35051_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram16_run0 0 0 5 9 (-137961143200807) false).map Grid.toRows)
private def box35051_15_gram16_left : Option (Grid 11) := box35051_15_gram16_leftRows.map Grid.ofRows
private theorem box35051_15_gram16_left_eq : splitChild? row35051Orientation.signs box35051_15_gram16_run0 0 0 5 9 (-137961143200807) false = box35051_15_gram16_left := by decide +kernel

private def box35051_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram16_run0 0 0 5 9 (-137961143200807) true).map Grid.toRows)
private def box35051_15_gram16_right : Option (Grid 11) := box35051_15_gram16_rightRows.map Grid.ofRows
private theorem box35051_15_gram16_right_eq : splitChild? row35051Orientation.signs box35051_15_gram16_run0 0 0 5 9 (-137961143200807) true = box35051_15_gram16_right := by decide +kernel

private def box35051_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram16_left.bind (run row35051Orientation.signs 4 0xa39886956195a953))).map Grid.toRows)
private def box35051_15_gram17_run0 : Option (Grid 11) := box35051_15_gram17_run0Rows.map Grid.ofRows
private theorem box35051_15_gram17_run0_eq : (box35051_15_gram16_left.bind (run row35051Orientation.signs 4 0xa39886956195a953)) = box35051_15_gram17_run0 := by decide +kernel

private theorem box35051_15_gram17_run : box35051_15_gram16_left.bind (run row35051Orientation.signs 4 0xa39886956195a953) = box35051_15_gram17_run0 :=
  box35051_15_gram17_run0_eq

private def box35051_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram17_run0 0 0 1 9 (58828877894616) false).map Grid.toRows)
private def box35051_15_gram17_left : Option (Grid 11) := box35051_15_gram17_leftRows.map Grid.ofRows
private theorem box35051_15_gram17_left_eq : splitChild? row35051Orientation.signs box35051_15_gram17_run0 0 0 1 9 (58828877894616) false = box35051_15_gram17_left := by decide +kernel

private def box35051_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram17_run0 0 0 1 9 (58828877894616) true).map Grid.toRows)
private def box35051_15_gram17_right : Option (Grid 11) := box35051_15_gram17_rightRows.map Grid.ofRows
private theorem box35051_15_gram17_right_eq : splitChild? row35051Orientation.signs box35051_15_gram17_run0 0 0 1 9 (58828877894616) true = box35051_15_gram17_right := by decide +kernel

private def box35051_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram17_left.bind (run row35051Orientation.signs 8 0xa98382918261218082612180a386a695809182618193869140919031))).map Grid.toRows)
private def box35051_15_gram18_run0 : Option (Grid 11) := box35051_15_gram18_run0Rows.map Grid.ofRows
private theorem box35051_15_gram18_run0_eq : (box35051_15_gram17_left.bind (run row35051Orientation.signs 8 0xa98382918261218082612180a386a695809182618193869140919031)) = box35051_15_gram18_run0 := by decide +kernel

private def box35051_15_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram18_run0.bind (run row35051Orientation.signs 6 0xa98382918261218082612180))).map Grid.toRows)
private def box35051_15_gram18_run8 : Option (Grid 11) := box35051_15_gram18_run8Rows.map Grid.ofRows
private theorem box35051_15_gram18_run8_eq : (box35051_15_gram18_run0.bind (run row35051Orientation.signs 6 0xa98382918261218082612180)) = box35051_15_gram18_run8 := by decide +kernel

private theorem box35051_15_gram18_run : box35051_15_gram17_left.bind (run row35051Orientation.signs 14 0xa98382918261218082612180a386a695809182618193869140919031) = box35051_15_gram18_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0xa98382918261218082612180a386a695809182618193869140919031 box35051_15_gram18_run0_eq (box35051_15_gram18_run8_eq)

private def box35051_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram18_run8 0 0 5 9 (-144005801062369) false).map Grid.toRows)
private def box35051_15_gram18_left : Option (Grid 11) := box35051_15_gram18_leftRows.map Grid.ofRows
private theorem box35051_15_gram18_left_eq : splitChild? row35051Orientation.signs box35051_15_gram18_run8 0 0 5 9 (-144005801062369) false = box35051_15_gram18_left := by decide +kernel

private def box35051_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram18_run8 0 0 5 9 (-144005801062369) true).map Grid.toRows)
private def box35051_15_gram18_right : Option (Grid 11) := box35051_15_gram18_rightRows.map Grid.ofRows
private theorem box35051_15_gram18_right_eq : splitChild? row35051Orientation.signs box35051_15_gram18_run8 0 0 5 9 (-144005801062369) true = box35051_15_gram18_right := by decide +kernel

private def box35051_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram18_left.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7a386a695a983a263a653a4538261a0512190a386a186a695a983869192818261a386a6956195a9535491509121803210))).map Grid.toRows)
private def box35051_15_gram19_run0 : Option (Grid 11) := box35051_15_gram19_run0Rows.map Grid.ofRows
private theorem box35051_15_gram19_run0_eq : (box35051_15_gram18_left.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7a386a695a983a263a653a4538261a0512190a386a186a695a983869192818261a386a6956195a9535491509121803210)) = box35051_15_gram19_run0 := by decide +kernel

private def box35051_15_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram19_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7a386a695a983a263a653a4538261a0512190a386a186a695a983869192818261))).map Grid.toRows)
private def box35051_15_gram19_run8 : Option (Grid 11) := box35051_15_gram19_run8Rows.map Grid.ofRows
private theorem box35051_15_gram19_run8_eq : (box35051_15_gram19_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7a386a695a983a263a653a4538261a0512190a386a186a695a983869192818261)) = box35051_15_gram19_run8 := by decide +kernel

private def box35051_15_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram19_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7a386a695a983a263a653a4538261a051))).map Grid.toRows)
private def box35051_15_gram19_run16 : Option (Grid 11) := box35051_15_gram19_run16Rows.map Grid.ofRows
private theorem box35051_15_gram19_run16_eq : (box35051_15_gram19_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7a386a695a983a263a653a4538261a051)) = box35051_15_gram19_run16 := by decide +kernel

private def box35051_15_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram19_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7))).map Grid.toRows)
private def box35051_15_gram19_run24 : Option (Grid 11) := box35051_15_gram19_run24Rows.map Grid.ofRows
private theorem box35051_15_gram19_run24_eq : (box35051_15_gram19_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7)) = box35051_15_gram19_run24 := by decide +kernel

private def box35051_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram19_run24.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453))).map Grid.toRows)
private def box35051_15_gram19_run32 : Option (Grid 11) := box35051_15_gram19_run32Rows.map Grid.ofRows
private theorem box35051_15_gram19_run32_eq : (box35051_15_gram19_run24.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453)) = box35051_15_gram19_run32 := by decide +kernel

private def box35051_15_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram19_run32.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321))).map Grid.toRows)
private def box35051_15_gram19_run40 : Option (Grid 11) := box35051_15_gram19_run40Rows.map Grid.ofRows
private theorem box35051_15_gram19_run40_eq : (box35051_15_gram19_run32.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974242315321)) = box35051_15_gram19_run40 := by decide +kernel

private theorem box35051_15_gram19_run : box35051_15_gram18_left.bind (run row35051Orientation.signs 48 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7a386a695a983a263a653a4538261a0512190a386a186a695a983869192818261a386a6956195a9535491509121803210) = box35051_15_gram19_run40 :=
  run_from_eq row35051Orientation.signs 8 40 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7a386a695a983a263a653a4538261a0512190a386a186a695a983869192818261a386a6956195a9535491509121803210 box35051_15_gram19_run0_eq (run_from_eq row35051Orientation.signs 8 32 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7a386a695a983a263a653a4538261a0512190a386a186a695a983869192818261 box35051_15_gram19_run8_eq (run_from_eq row35051Orientation.signs 8 24 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7a386a695a983a263a653a4538261a051 box35051_15_gram19_run16_eq (run_from_eq row35051Orientation.signs 8 16 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7 box35051_15_gram19_run24_eq (run_from_eq row35051Orientation.signs 8 8 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453 box35051_15_gram19_run32_eq (box35051_15_gram19_run40_eq)))))

def box35051_15_gram19 : Tree 11 := .close 48 0xa074a054a4537092a472974242315321a290329021909240321042a7a263a453928132812190928042808240321042a7a386a695a983a263a653a4538261a0512190a386a186a695a983869192818261a386a6956195a9535491509121803210
private theorem box35051_15_gram19_checked : box35051_15_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram19_run (by decide +kernel)

private def box35051_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram18_right.bind (run row35051Orientation.signs 8 0x21803210a695a983829182612180a386a186a695a98386918261a386a69561952180))).map Grid.toRows)
private def box35051_15_gram20_run0 : Option (Grid 11) := box35051_15_gram20_run0Rows.map Grid.ofRows
private theorem box35051_15_gram20_run0_eq : (box35051_15_gram18_right.bind (run row35051Orientation.signs 8 0x21803210a695a983829182612180a386a186a695a98386918261a386a69561952180)) = box35051_15_gram20_run0 := by decide +kernel

private def box35051_15_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram20_run0.bind (run row35051Orientation.signs 8 0x21803210a695a983829182612180a386a186))).map Grid.toRows)
private def box35051_15_gram20_run8 : Option (Grid 11) := box35051_15_gram20_run8Rows.map Grid.ofRows
private theorem box35051_15_gram20_run8_eq : (box35051_15_gram20_run0.bind (run row35051Orientation.signs 8 0x21803210a695a983829182612180a386a186)) = box35051_15_gram20_run8 := by decide +kernel

private def box35051_15_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram20_run8.bind (run row35051Orientation.signs 1 0x2180))).map Grid.toRows)
private def box35051_15_gram20_run16 : Option (Grid 11) := box35051_15_gram20_run16Rows.map Grid.ofRows
private theorem box35051_15_gram20_run16_eq : (box35051_15_gram20_run8.bind (run row35051Orientation.signs 1 0x2180)) = box35051_15_gram20_run16 := by decide +kernel

private theorem box35051_15_gram20_run : box35051_15_gram18_right.bind (run row35051Orientation.signs 17 0x21803210a695a983829182612180a386a186a695a98386918261a386a69561952180) = box35051_15_gram20_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x21803210a695a983829182612180a386a186a695a98386918261a386a69561952180 box35051_15_gram20_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x21803210a695a983829182612180a386a186 box35051_15_gram20_run8_eq (box35051_15_gram20_run16_eq))

private def box35051_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram20_run16 0 0 1 9 (55718676929917) false).map Grid.toRows)
private def box35051_15_gram20_left : Option (Grid 11) := box35051_15_gram20_leftRows.map Grid.ofRows
private theorem box35051_15_gram20_left_eq : splitChild? row35051Orientation.signs box35051_15_gram20_run16 0 0 1 9 (55718676929917) false = box35051_15_gram20_left := by decide +kernel

private def box35051_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram20_run16 0 0 1 9 (55718676929917) true).map Grid.toRows)
private def box35051_15_gram20_right : Option (Grid 11) := box35051_15_gram20_rightRows.map Grid.ofRows
private theorem box35051_15_gram20_right_eq : splitChild? row35051Orientation.signs box35051_15_gram20_run16 0 0 1 9 (55718676929917) true = box35051_15_gram20_right := by decide +kernel

private def box35051_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram20_left.bind (run row35051Orientation.signs 8 0x5420509842a78593a4935493a2635263a953a653539143915091))).map Grid.toRows)
private def box35051_15_gram21_run0 : Option (Grid 11) := box35051_15_gram21_run0Rows.map Grid.ofRows
private theorem box35051_15_gram21_run0_eq : (box35051_15_gram20_left.bind (run row35051Orientation.signs 8 0x5420509842a78593a4935493a2635263a953a653539143915091)) = box35051_15_gram21_run0 := by decide +kernel

private def box35051_15_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram21_run0.bind (run row35051Orientation.signs 5 0x5420509842a78593a493))).map Grid.toRows)
private def box35051_15_gram21_run8 : Option (Grid 11) := box35051_15_gram21_run8Rows.map Grid.ofRows
private theorem box35051_15_gram21_run8_eq : (box35051_15_gram21_run0.bind (run row35051Orientation.signs 5 0x5420509842a78593a493)) = box35051_15_gram21_run8 := by decide +kernel

private theorem box35051_15_gram21_run : box35051_15_gram20_left.bind (run row35051Orientation.signs 13 0x5420509842a78593a4935493a2635263a953a653539143915091) = box35051_15_gram21_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x5420509842a78593a4935493a2635263a953a653539143915091 box35051_15_gram21_run0_eq (box35051_15_gram21_run8_eq)

def box35051_15_gram21 : Tree 11 := .close 13 0x5420509842a78593a4935493a2635263a953a653539143915091
private theorem box35051_15_gram21_checked : box35051_15_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram21_run (by decide +kernel)

private def box35051_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram20_right.bind (run row35051Orientation.signs 8 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386a083a26386918491829180918261a0514031a480428021803210a386a18661958193a08343918291a091809150919031))).map Grid.toRows)
private def box35051_15_gram22_run0 : Option (Grid 11) := box35051_15_gram22_run0Rows.map Grid.ofRows
private theorem box35051_15_gram22_run0_eq : (box35051_15_gram20_right.bind (run row35051Orientation.signs 8 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386a083a26386918491829180918261a0514031a480428021803210a386a18661958193a08343918291a091809150919031)) = box35051_15_gram22_run0 := by decide +kernel

private def box35051_15_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram22_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386a083a26386918491829180918261a0514031a480428021803210a386a1866195))).map Grid.toRows)
private def box35051_15_gram22_run8 : Option (Grid 11) := box35051_15_gram22_run8Rows.map Grid.ofRows
private theorem box35051_15_gram22_run8_eq : (box35051_15_gram22_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386a083a26386918491829180918261a0514031a480428021803210a386a1866195)) = box35051_15_gram22_run8 := by decide +kernel

private def box35051_15_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram22_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386a083a26386918491829180918261a051))).map Grid.toRows)
private def box35051_15_gram22_run16 : Option (Grid 11) := box35051_15_gram22_run16Rows.map Grid.ofRows
private theorem box35051_15_gram22_run16_eq : (box35051_15_gram22_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386a083a26386918491829180918261a051)) = box35051_15_gram22_run16 := by decide +kernel

private def box35051_15_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram22_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386))).map Grid.toRows)
private def box35051_15_gram22_run24 : Option (Grid 11) := box35051_15_gram22_run24Rows.map Grid.ofRows
private theorem box35051_15_gram22_run24_eq : (box35051_15_gram22_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386)) = box35051_15_gram22_run24 := by decide +kernel

private def box35051_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram22_run24.bind (run row35051Orientation.signs 8 0xa0747092a08297429240824042a7a263))).map Grid.toRows)
private def box35051_15_gram22_run32 : Option (Grid 11) := box35051_15_gram22_run32Rows.map Grid.ofRows
private theorem box35051_15_gram22_run32_eq : (box35051_15_gram22_run24.bind (run row35051Orientation.signs 8 0xa0747092a08297429240824042a7a263)) = box35051_15_gram22_run32 := by decide +kernel

private theorem box35051_15_gram22_run : box35051_15_gram20_right.bind (run row35051Orientation.signs 40 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386a083a26386918491829180918261a0514031a480428021803210a386a18661958193a08343918291a091809150919031) = box35051_15_gram22_run32 :=
  run_from_eq row35051Orientation.signs 8 32 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386a083a26386918491829180918261a0514031a480428021803210a386a18661958193a08343918291a091809150919031 box35051_15_gram22_run0_eq (run_from_eq row35051Orientation.signs 8 24 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386a083a26386918491829180918261a0514031a480428021803210a386a1866195 box35051_15_gram22_run8_eq (run_from_eq row35051Orientation.signs 8 16 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386a083a26386918491829180918261a051 box35051_15_gram22_run16_eq (run_from_eq row35051Orientation.signs 8 8 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386 box35051_15_gram22_run24_eq (box35051_15_gram22_run32_eq))))

def box35051_15_gram22 : Tree 11 := .close 40 0xa0747092a08297429240824042a7a2639281a480428032808240321042a7a386a083a26386918491829180918261a0514031a480428021803210a386a18661958193a08343918291a091809150919031
private theorem box35051_15_gram22_checked : box35051_15_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram22_run (by decide +kernel)

def box35051_15_gram20 : Tree 11 := .split 17 0x21803210a695a983829182612180a386a186a695a98386918261a386a69561952180 1 9 (55718676929917) box35051_15_gram21 box35051_15_gram22
private theorem box35051_15_gram20_checked : box35051_15_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram20_run box35051_15_gram20_left_eq box35051_15_gram20_right_eq box35051_15_gram21_checked box35051_15_gram22_checked

def box35051_15_gram18 : Tree 11 := .split 14 0xa98382918261218082612180a386a695809182618193869140919031 5 9 (-144005801062369) box35051_15_gram19 box35051_15_gram20
private theorem box35051_15_gram18_checked : box35051_15_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram18_run box35051_15_gram18_left_eq box35051_15_gram18_right_eq box35051_15_gram19_checked box35051_15_gram20_checked

private def box35051_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram17_right.bind (run row35051Orientation.signs 8 0x219042803210a98392812190a386a695a983a65392818261218082612180a386a6958691829180918261403161958193a083869154914391809150919031))).map Grid.toRows)
private def box35051_15_gram23_run0 : Option (Grid 11) := box35051_15_gram23_run0Rows.map Grid.ofRows
private theorem box35051_15_gram23_run0_eq : (box35051_15_gram17_right.bind (run row35051Orientation.signs 8 0x219042803210a98392812190a386a695a983a65392818261218082612180a386a6958691829180918261403161958193a083869154914391809150919031)) = box35051_15_gram23_run0 := by decide +kernel

private def box35051_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram23_run0.bind (run row35051Orientation.signs 8 0x219042803210a98392812190a386a695a983a65392818261218082612180a386a695869182918091826140316195))).map Grid.toRows)
private def box35051_15_gram23_run8 : Option (Grid 11) := box35051_15_gram23_run8Rows.map Grid.ofRows
private theorem box35051_15_gram23_run8_eq : (box35051_15_gram23_run0.bind (run row35051Orientation.signs 8 0x219042803210a98392812190a386a695a983a65392818261218082612180a386a695869182918091826140316195)) = box35051_15_gram23_run8 := by decide +kernel

private def box35051_15_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram23_run8.bind (run row35051Orientation.signs 8 0x219042803210a98392812190a386a695a983a65392818261218082612180))).map Grid.toRows)
private def box35051_15_gram23_run16 : Option (Grid 11) := box35051_15_gram23_run16Rows.map Grid.ofRows
private theorem box35051_15_gram23_run16_eq : (box35051_15_gram23_run8.bind (run row35051Orientation.signs 8 0x219042803210a98392812190a386a695a983a65392818261218082612180)) = box35051_15_gram23_run16 := by decide +kernel

private def box35051_15_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram23_run16.bind (run row35051Orientation.signs 7 0x219042803210a98392812190a386))).map Grid.toRows)
private def box35051_15_gram23_run24 : Option (Grid 11) := box35051_15_gram23_run24Rows.map Grid.ofRows
private theorem box35051_15_gram23_run24_eq : (box35051_15_gram23_run16.bind (run row35051Orientation.signs 7 0x219042803210a98392812190a386)) = box35051_15_gram23_run24 := by decide +kernel

private theorem box35051_15_gram23_run : box35051_15_gram17_right.bind (run row35051Orientation.signs 31 0x219042803210a98392812190a386a695a983a65392818261218082612180a386a6958691829180918261403161958193a083869154914391809150919031) = box35051_15_gram23_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0x219042803210a98392812190a386a695a983a65392818261218082612180a386a6958691829180918261403161958193a083869154914391809150919031 box35051_15_gram23_run0_eq (run_from_eq row35051Orientation.signs 8 15 0x219042803210a98392812190a386a695a983a65392818261218082612180a386a695869182918091826140316195 box35051_15_gram23_run8_eq (run_from_eq row35051Orientation.signs 8 7 0x219042803210a98392812190a386a695a983a65392818261218082612180 box35051_15_gram23_run16_eq (box35051_15_gram23_run24_eq)))

private def box35051_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram23_run24 0 0 5 9 (-144005801062369) false).map Grid.toRows)
private def box35051_15_gram23_left : Option (Grid 11) := box35051_15_gram23_leftRows.map Grid.ofRows
private theorem box35051_15_gram23_left_eq : splitChild? row35051Orientation.signs box35051_15_gram23_run24 0 0 5 9 (-144005801062369) false = box35051_15_gram23_left := by decide +kernel

private def box35051_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram23_run24 0 0 5 9 (-144005801062369) true).map Grid.toRows)
private def box35051_15_gram23_right : Option (Grid 11) := box35051_15_gram23_rightRows.map Grid.ofRows
private theorem box35051_15_gram23_right_eq : splitChild? row35051Orientation.signs box35051_15_gram23_run24 0 0 5 9 (-144005801062369) true = box35051_15_gram23_right := by decide +kernel

private def box35051_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram23_left.bind (run row35051Orientation.signs 8 0xa074a453709297424290924042a7a386a263a453869132919261a051a386a186a6956195a9535491))).map Grid.toRows)
private def box35051_15_gram24_run0 : Option (Grid 11) := box35051_15_gram24_run0Rows.map Grid.ofRows
private theorem box35051_15_gram24_run0_eq : (box35051_15_gram23_left.bind (run row35051Orientation.signs 8 0xa074a453709297424290924042a7a386a263a453869132919261a051a386a186a6956195a9535491)) = box35051_15_gram24_run0 := by decide +kernel

private def box35051_15_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram24_run0.bind (run row35051Orientation.signs 8 0xa074a453709297424290924042a7a386a263a45386913291))).map Grid.toRows)
private def box35051_15_gram24_run8 : Option (Grid 11) := box35051_15_gram24_run8Rows.map Grid.ofRows
private theorem box35051_15_gram24_run8_eq : (box35051_15_gram24_run0.bind (run row35051Orientation.signs 8 0xa074a453709297424290924042a7a386a263a45386913291)) = box35051_15_gram24_run8 := by decide +kernel

private def box35051_15_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram24_run8.bind (run row35051Orientation.signs 4 0xa074a45370929742))).map Grid.toRows)
private def box35051_15_gram24_run16 : Option (Grid 11) := box35051_15_gram24_run16Rows.map Grid.ofRows
private theorem box35051_15_gram24_run16_eq : (box35051_15_gram24_run8.bind (run row35051Orientation.signs 4 0xa074a45370929742)) = box35051_15_gram24_run16 := by decide +kernel

private theorem box35051_15_gram24_run : box35051_15_gram23_left.bind (run row35051Orientation.signs 20 0xa074a453709297424290924042a7a386a263a453869132919261a051a386a186a6956195a9535491) = box35051_15_gram24_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0xa074a453709297424290924042a7a386a263a453869132919261a051a386a186a6956195a9535491 box35051_15_gram24_run0_eq (run_from_eq row35051Orientation.signs 8 4 0xa074a453709297424290924042a7a386a263a45386913291 box35051_15_gram24_run8_eq (box35051_15_gram24_run16_eq))

def box35051_15_gram24 : Tree 11 := .close 20 0xa074a453709297424290924042a7a386a263a453869132919261a051a386a186a6956195a9535491
private theorem box35051_15_gram24_checked : box35051_15_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram24_run (by decide +kernel)

private def box35051_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram23_right.bind (run row35051Orientation.signs 8 0x40a7a48585a47092a4729742923142318521a290219092408240321042a7a983a2635263a4539281a05121903280824042a7a386a186a695a983a263a45386919261a386a695619585938591))).map Grid.toRows)
private def box35051_15_gram25_run0 : Option (Grid 11) := box35051_15_gram25_run0Rows.map Grid.ofRows
private theorem box35051_15_gram25_run0_eq : (box35051_15_gram23_right.bind (run row35051Orientation.signs 8 0x40a7a48585a47092a4729742923142318521a290219092408240321042a7a983a2635263a4539281a05121903280824042a7a386a186a695a983a263a45386919261a386a695619585938591)) = box35051_15_gram25_run0 := by decide +kernel

private def box35051_15_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram25_run0.bind (run row35051Orientation.signs 8 0x40a7a48585a47092a4729742923142318521a290219092408240321042a7a983a2635263a4539281a05121903280824042a7a386a186a695a983a263))).map Grid.toRows)
private def box35051_15_gram25_run8 : Option (Grid 11) := box35051_15_gram25_run8Rows.map Grid.ofRows
private theorem box35051_15_gram25_run8_eq : (box35051_15_gram25_run0.bind (run row35051Orientation.signs 8 0x40a7a48585a47092a4729742923142318521a290219092408240321042a7a983a2635263a4539281a05121903280824042a7a386a186a695a983a263)) = box35051_15_gram25_run8 := by decide +kernel

private def box35051_15_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram25_run8.bind (run row35051Orientation.signs 8 0x40a7a48585a47092a4729742923142318521a290219092408240321042a7a983a2635263a4539281a0512190))).map Grid.toRows)
private def box35051_15_gram25_run16 : Option (Grid 11) := box35051_15_gram25_run16Rows.map Grid.ofRows
private theorem box35051_15_gram25_run16_eq : (box35051_15_gram25_run8.bind (run row35051Orientation.signs 8 0x40a7a48585a47092a4729742923142318521a290219092408240321042a7a983a2635263a4539281a0512190)) = box35051_15_gram25_run16 := by decide +kernel

private def box35051_15_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram25_run16.bind (run row35051Orientation.signs 8 0x40a7a48585a47092a4729742923142318521a2902190924082403210))).map Grid.toRows)
private def box35051_15_gram25_run24 : Option (Grid 11) := box35051_15_gram25_run24Rows.map Grid.ofRows
private theorem box35051_15_gram25_run24_eq : (box35051_15_gram25_run16.bind (run row35051Orientation.signs 8 0x40a7a48585a47092a4729742923142318521a2902190924082403210)) = box35051_15_gram25_run24 := by decide +kernel

private def box35051_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram25_run24.bind (run row35051Orientation.signs 6 0x40a7a48585a47092a4729742))).map Grid.toRows)
private def box35051_15_gram25_run32 : Option (Grid 11) := box35051_15_gram25_run32Rows.map Grid.ofRows
private theorem box35051_15_gram25_run32_eq : (box35051_15_gram25_run24.bind (run row35051Orientation.signs 6 0x40a7a48585a47092a4729742)) = box35051_15_gram25_run32 := by decide +kernel

private theorem box35051_15_gram25_run : box35051_15_gram23_right.bind (run row35051Orientation.signs 38 0x40a7a48585a47092a4729742923142318521a290219092408240321042a7a983a2635263a4539281a05121903280824042a7a386a186a695a983a263a45386919261a386a695619585938591) = box35051_15_gram25_run32 :=
  run_from_eq row35051Orientation.signs 8 30 0x40a7a48585a47092a4729742923142318521a290219092408240321042a7a983a2635263a4539281a05121903280824042a7a386a186a695a983a263a45386919261a386a695619585938591 box35051_15_gram25_run0_eq (run_from_eq row35051Orientation.signs 8 22 0x40a7a48585a47092a4729742923142318521a290219092408240321042a7a983a2635263a4539281a05121903280824042a7a386a186a695a983a263 box35051_15_gram25_run8_eq (run_from_eq row35051Orientation.signs 8 14 0x40a7a48585a47092a4729742923142318521a290219092408240321042a7a983a2635263a4539281a0512190 box35051_15_gram25_run16_eq (run_from_eq row35051Orientation.signs 8 6 0x40a7a48585a47092a4729742923142318521a2902190924082403210 box35051_15_gram25_run24_eq (box35051_15_gram25_run32_eq))))

def box35051_15_gram25 : Tree 11 := .close 38 0x40a7a48585a47092a4729742923142318521a290219092408240321042a7a983a2635263a4539281a05121903280824042a7a386a186a695a983a263a45386919261a386a695619585938591
private theorem box35051_15_gram25_checked : box35051_15_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram25_run (by decide +kernel)

def box35051_15_gram23 : Tree 11 := .split 31 0x219042803210a98392812190a386a695a983a65392818261218082612180a386a6958691829180918261403161958193a083869154914391809150919031 5 9 (-144005801062369) box35051_15_gram24 box35051_15_gram25
private theorem box35051_15_gram23_checked : box35051_15_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram23_run box35051_15_gram23_left_eq box35051_15_gram23_right_eq box35051_15_gram24_checked box35051_15_gram25_checked

def box35051_15_gram17 : Tree 11 := .split 4 0xa39886956195a953 1 9 (58828877894616) box35051_15_gram18 box35051_15_gram23
private theorem box35051_15_gram17_checked : box35051_15_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram17_run box35051_15_gram17_left_eq box35051_15_gram17_right_eq box35051_15_gram18_checked box35051_15_gram23_checked

private def box35051_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram16_right.bind (run row35051Orientation.signs 2 0xa6958695))).map Grid.toRows)
private def box35051_15_gram26_run0 : Option (Grid 11) := box35051_15_gram26_run0Rows.map Grid.ofRows
private theorem box35051_15_gram26_run0_eq : (box35051_15_gram16_right.bind (run row35051Orientation.signs 2 0xa6958695)) = box35051_15_gram26_run0 := by decide +kernel

private theorem box35051_15_gram26_run : box35051_15_gram16_right.bind (run row35051Orientation.signs 2 0xa6958695) = box35051_15_gram26_run0 :=
  box35051_15_gram26_run0_eq

private def box35051_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram26_run0 0 0 1 9 (58828877894616) false).map Grid.toRows)
private def box35051_15_gram26_left : Option (Grid 11) := box35051_15_gram26_leftRows.map Grid.ofRows
private theorem box35051_15_gram26_left_eq : splitChild? row35051Orientation.signs box35051_15_gram26_run0 0 0 1 9 (58828877894616) false = box35051_15_gram26_left := by decide +kernel

private def box35051_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram26_run0 0 0 1 9 (58828877894616) true).map Grid.toRows)
private def box35051_15_gram26_right : Option (Grid 11) := box35051_15_gram26_rightRows.map Grid.ofRows
private theorem box35051_15_gram26_right_eq : splitChild? row35051Orientation.signs box35051_15_gram26_run0 0 0 1 9 (58828877894616) true = box35051_15_gram26_right := by decide +kernel

private def box35051_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram26_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a48042503250a3956395a095a9858593549352635391809150919031))).map Grid.toRows)
private def box35051_15_gram27_run0 : Option (Grid 11) := box35051_15_gram27_run0Rows.map Grid.ofRows
private theorem box35051_15_gram27_run0_eq : (box35051_15_gram26_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a48042503250a3956395a095a9858593549352635391809150919031)) = box35051_15_gram27_run0 := by decide +kernel

private def box35051_15_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram27_run0.bind (run row35051Orientation.signs 8 0x42a7a263a653a48042503250a3956395a095))).map Grid.toRows)
private def box35051_15_gram27_run8 : Option (Grid 11) := box35051_15_gram27_run8Rows.map Grid.ofRows
private theorem box35051_15_gram27_run8_eq : (box35051_15_gram27_run0.bind (run row35051Orientation.signs 8 0x42a7a263a653a48042503250a3956395a095)) = box35051_15_gram27_run8 := by decide +kernel

private def box35051_15_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram27_run8.bind (run row35051Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box35051_15_gram27_run16 : Option (Grid 11) := box35051_15_gram27_run16Rows.map Grid.ofRows
private theorem box35051_15_gram27_run16_eq : (box35051_15_gram27_run8.bind (run row35051Orientation.signs 1 0x42a7)) = box35051_15_gram27_run16 := by decide +kernel

private theorem box35051_15_gram27_run : box35051_15_gram26_left.bind (run row35051Orientation.signs 17 0x42a7a263a653a48042503250a3956395a095a9858593549352635391809150919031) = box35051_15_gram27_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x42a7a263a653a48042503250a3956395a095a9858593549352635391809150919031 box35051_15_gram27_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x42a7a263a653a48042503250a3956395a095 box35051_15_gram27_run8_eq (box35051_15_gram27_run16_eq))

def box35051_15_gram27 : Tree 11 := .close 17 0x42a7a263a653a48042503250a3956395a095a9858593549352635391809150919031
private theorem box35051_15_gram27_checked : box35051_15_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram27_run (by decide +kernel)

private def box35051_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram26_right.bind (run row35051Orientation.signs 8 0x218082612180a386a695a983829182612180a386a695a38182612180a940a186a695a983a3818261a480a1868691809140316195a0548193a08354914391809150919031))).map Grid.toRows)
private def box35051_15_gram28_run0 : Option (Grid 11) := box35051_15_gram28_run0Rows.map Grid.ofRows
private theorem box35051_15_gram28_run0_eq : (box35051_15_gram26_right.bind (run row35051Orientation.signs 8 0x218082612180a386a695a983829182612180a386a695a38182612180a940a186a695a983a3818261a480a1868691809140316195a0548193a08354914391809150919031)) = box35051_15_gram28_run0 := by decide +kernel

private def box35051_15_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram28_run0.bind (run row35051Orientation.signs 8 0x218082612180a386a695a983829182612180a386a695a38182612180a940a186a695a983a3818261a480a1868691809140316195))).map Grid.toRows)
private def box35051_15_gram28_run8 : Option (Grid 11) := box35051_15_gram28_run8Rows.map Grid.ofRows
private theorem box35051_15_gram28_run8_eq : (box35051_15_gram28_run0.bind (run row35051Orientation.signs 8 0x218082612180a386a695a983829182612180a386a695a38182612180a940a186a695a983a3818261a480a1868691809140316195)) = box35051_15_gram28_run8 := by decide +kernel

private def box35051_15_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram28_run8.bind (run row35051Orientation.signs 8 0x218082612180a386a695a983829182612180a386a695a38182612180a940a186a695a983))).map Grid.toRows)
private def box35051_15_gram28_run16 : Option (Grid 11) := box35051_15_gram28_run16Rows.map Grid.ofRows
private theorem box35051_15_gram28_run16_eq : (box35051_15_gram28_run8.bind (run row35051Orientation.signs 8 0x218082612180a386a695a983829182612180a386a695a38182612180a940a186a695a983)) = box35051_15_gram28_run16 := by decide +kernel

private def box35051_15_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram28_run16.bind (run row35051Orientation.signs 8 0x218082612180a386a695a983829182612180a386))).map Grid.toRows)
private def box35051_15_gram28_run24 : Option (Grid 11) := box35051_15_gram28_run24Rows.map Grid.ofRows
private theorem box35051_15_gram28_run24_eq : (box35051_15_gram28_run16.bind (run row35051Orientation.signs 8 0x218082612180a386a695a983829182612180a386)) = box35051_15_gram28_run24 := by decide +kernel

private def box35051_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram28_run24.bind (run row35051Orientation.signs 2 0x21808261))).map Grid.toRows)
private def box35051_15_gram28_run32 : Option (Grid 11) := box35051_15_gram28_run32Rows.map Grid.ofRows
private theorem box35051_15_gram28_run32_eq : (box35051_15_gram28_run24.bind (run row35051Orientation.signs 2 0x21808261)) = box35051_15_gram28_run32 := by decide +kernel

private theorem box35051_15_gram28_run : box35051_15_gram26_right.bind (run row35051Orientation.signs 34 0x218082612180a386a695a983829182612180a386a695a38182612180a940a186a695a983a3818261a480a1868691809140316195a0548193a08354914391809150919031) = box35051_15_gram28_run32 :=
  run_from_eq row35051Orientation.signs 8 26 0x218082612180a386a695a983829182612180a386a695a38182612180a940a186a695a983a3818261a480a1868691809140316195a0548193a08354914391809150919031 box35051_15_gram28_run0_eq (run_from_eq row35051Orientation.signs 8 18 0x218082612180a386a695a983829182612180a386a695a38182612180a940a186a695a983a3818261a480a1868691809140316195 box35051_15_gram28_run8_eq (run_from_eq row35051Orientation.signs 8 10 0x218082612180a386a695a983829182612180a386a695a38182612180a940a186a695a983 box35051_15_gram28_run16_eq (run_from_eq row35051Orientation.signs 8 2 0x218082612180a386a695a983829182612180a386 box35051_15_gram28_run24_eq (box35051_15_gram28_run32_eq))))

private def box35051_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram28_run32 0 0 5 9 (-131916485339245) false).map Grid.toRows)
private def box35051_15_gram28_left : Option (Grid 11) := box35051_15_gram28_leftRows.map Grid.ofRows
private theorem box35051_15_gram28_left_eq : splitChild? row35051Orientation.signs box35051_15_gram28_run32 0 0 5 9 (-131916485339245) false = box35051_15_gram28_left := by decide +kernel

private def box35051_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram28_run32 0 0 5 9 (-131916485339245) true).map Grid.toRows)
private def box35051_15_gram28_right : Option (Grid 11) := box35051_15_gram28_rightRows.map Grid.ofRows
private theorem box35051_15_gram28_right_eq : splitChild? row35051Orientation.signs box35051_15_gram28_run32 0 0 5 9 (-131916485339245) true = box35051_15_gram28_right := by decide +kernel

private def box35051_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram28_left.bind (run row35051Orientation.signs 5 0x3210a386a69586916195))).map Grid.toRows)
private def box35051_15_gram29_run0 : Option (Grid 11) := box35051_15_gram29_run0Rows.map Grid.ofRows
private theorem box35051_15_gram29_run0_eq : (box35051_15_gram28_left.bind (run row35051Orientation.signs 5 0x3210a386a69586916195)) = box35051_15_gram29_run0 := by decide +kernel

private theorem box35051_15_gram29_run : box35051_15_gram28_left.bind (run row35051Orientation.signs 5 0x3210a386a69586916195) = box35051_15_gram29_run0 :=
  box35051_15_gram29_run0_eq

private def box35051_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram29_run0 0 0 1 9 (61939078859315) false).map Grid.toRows)
private def box35051_15_gram29_left : Option (Grid 11) := box35051_15_gram29_leftRows.map Grid.ofRows
private theorem box35051_15_gram29_left_eq : splitChild? row35051Orientation.signs box35051_15_gram29_run0 0 0 1 9 (61939078859315) false = box35051_15_gram29_left := by decide +kernel

private def box35051_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram29_run0 0 0 1 9 (61939078859315) true).map Grid.toRows)
private def box35051_15_gram29_right : Option (Grid 11) := box35051_15_gram29_rightRows.map Grid.ofRows
private theorem box35051_15_gram29_right_eq : splitChild? row35051Orientation.signs box35051_15_gram29_run0 0 0 1 9 (61939078859315) true = box35051_15_gram29_right := by decide +kernel

private def box35051_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram29_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a45353915091))).map Grid.toRows)
private def box35051_15_gram30_run0 : Option (Grid 11) := box35051_15_gram30_run0Rows.map Grid.ofRows
private theorem box35051_15_gram30_run0_eq : (box35051_15_gram29_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a45353915091)) = box35051_15_gram30_run0 := by decide +kernel

private theorem box35051_15_gram30_run : box35051_15_gram29_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a45353915091) = box35051_15_gram30_run0 :=
  box35051_15_gram30_run0_eq

def box35051_15_gram30 : Tree 11 := .close 8 0x542042a7a2635263a653a45353915091
private theorem box35051_15_gram30_checked : box35051_15_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram30_run (by decide +kernel)

private def box35051_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram29_right.bind (run row35051Orientation.signs 8 0x5420509842a7a485859384935493a2635263a65385915491539143918091509140919031))).map Grid.toRows)
private def box35051_15_gram31_run0 : Option (Grid 11) := box35051_15_gram31_run0Rows.map Grid.ofRows
private theorem box35051_15_gram31_run0_eq : (box35051_15_gram29_right.bind (run row35051Orientation.signs 8 0x5420509842a7a485859384935493a2635263a65385915491539143918091509140919031)) = box35051_15_gram31_run0 := by decide +kernel

private def box35051_15_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram31_run0.bind (run row35051Orientation.signs 8 0x5420509842a7a485859384935493a2635263a653))).map Grid.toRows)
private def box35051_15_gram31_run8 : Option (Grid 11) := box35051_15_gram31_run8Rows.map Grid.ofRows
private theorem box35051_15_gram31_run8_eq : (box35051_15_gram31_run0.bind (run row35051Orientation.signs 8 0x5420509842a7a485859384935493a2635263a653)) = box35051_15_gram31_run8 := by decide +kernel

private def box35051_15_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram31_run8.bind (run row35051Orientation.signs 2 0x54205098))).map Grid.toRows)
private def box35051_15_gram31_run16 : Option (Grid 11) := box35051_15_gram31_run16Rows.map Grid.ofRows
private theorem box35051_15_gram31_run16_eq : (box35051_15_gram31_run8.bind (run row35051Orientation.signs 2 0x54205098)) = box35051_15_gram31_run16 := by decide +kernel

private theorem box35051_15_gram31_run : box35051_15_gram29_right.bind (run row35051Orientation.signs 18 0x5420509842a7a485859384935493a2635263a65385915491539143918091509140919031) = box35051_15_gram31_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x5420509842a7a485859384935493a2635263a65385915491539143918091509140919031 box35051_15_gram31_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x5420509842a7a485859384935493a2635263a653 box35051_15_gram31_run8_eq (box35051_15_gram31_run16_eq))

def box35051_15_gram31 : Tree 11 := .close 18 0x5420509842a7a485859384935493a2635263a65385915491539143918091509140919031
private theorem box35051_15_gram31_checked : box35051_15_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram31_run (by decide +kernel)

def box35051_15_gram29 : Tree 11 := .split 5 0x3210a386a69586916195 1 9 (61939078859315) box35051_15_gram30 box35051_15_gram31
private theorem box35051_15_gram29_checked : box35051_15_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram29_run box35051_15_gram29_left_eq box35051_15_gram29_right_eq box35051_15_gram30_checked box35051_15_gram31_checked

private def box35051_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram28_right.bind (run row35051Orientation.signs 8 0x52605240542042a76095a48585935493a2635263a6535391509142803210))).map Grid.toRows)
private def box35051_15_gram32_run0 : Option (Grid 11) := box35051_15_gram32_run0Rows.map Grid.ofRows
private theorem box35051_15_gram32_run0_eq : (box35051_15_gram28_right.bind (run row35051Orientation.signs 8 0x52605240542042a76095a48585935493a2635263a6535391509142803210)) = box35051_15_gram32_run0 := by decide +kernel

private def box35051_15_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram32_run0.bind (run row35051Orientation.signs 7 0x52605240542042a76095a4858593))).map Grid.toRows)
private def box35051_15_gram32_run8 : Option (Grid 11) := box35051_15_gram32_run8Rows.map Grid.ofRows
private theorem box35051_15_gram32_run8_eq : (box35051_15_gram32_run0.bind (run row35051Orientation.signs 7 0x52605240542042a76095a4858593)) = box35051_15_gram32_run8 := by decide +kernel

private theorem box35051_15_gram32_run : box35051_15_gram28_right.bind (run row35051Orientation.signs 15 0x52605240542042a76095a48585935493a2635263a6535391509142803210) = box35051_15_gram32_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x52605240542042a76095a48585935493a2635263a6535391509142803210 box35051_15_gram32_run0_eq (box35051_15_gram32_run8_eq)

def box35051_15_gram32 : Tree 11 := .close 15 0x52605240542042a76095a48585935493a2635263a6535391509142803210
private theorem box35051_15_gram32_checked : box35051_15_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram32_run (by decide +kernel)

def box35051_15_gram28 : Tree 11 := .split 34 0x218082612180a386a695a983829182612180a386a695a38182612180a940a186a695a983a3818261a480a1868691809140316195a0548193a08354914391809150919031 5 9 (-131916485339245) box35051_15_gram29 box35051_15_gram32
private theorem box35051_15_gram28_checked : box35051_15_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram28_run box35051_15_gram28_left_eq box35051_15_gram28_right_eq box35051_15_gram29_checked box35051_15_gram32_checked

def box35051_15_gram26 : Tree 11 := .split 2 0xa6958695 1 9 (58828877894616) box35051_15_gram27 box35051_15_gram28
private theorem box35051_15_gram26_checked : box35051_15_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram26_run box35051_15_gram26_left_eq box35051_15_gram26_right_eq box35051_15_gram27_checked box35051_15_gram28_checked

def box35051_15_gram16 : Tree 11 := .split 1 0x8230 5 9 (-137961143200807) box35051_15_gram17 box35051_15_gram26
private theorem box35051_15_gram16_checked : box35051_15_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram16_run box35051_15_gram16_left_eq box35051_15_gram16_right_eq box35051_15_gram17_checked box35051_15_gram26_checked

def box35051_15_gram12 : Tree 11 := .split 1 0x5296 1 9 (52608475965218) box35051_15_gram13 box35051_15_gram16
private theorem box35051_15_gram12_checked : box35051_15_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram12_run box35051_15_gram12_left_eq box35051_15_gram12_right_eq box35051_15_gram13_checked box35051_15_gram16_checked

private def box35051_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram11_right.bind (run row35051Orientation.signs 8 0x325052969250526385415341504154903250549150415490509150315391))).map Grid.toRows)
private def box35051_15_gram33_run0 : Option (Grid 11) := box35051_15_gram33_run0Rows.map Grid.ofRows
private theorem box35051_15_gram33_run0_eq : (box35051_15_gram11_right.bind (run row35051Orientation.signs 8 0x325052969250526385415341504154903250549150415490509150315391)) = box35051_15_gram33_run0 := by decide +kernel

private def box35051_15_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram33_run0.bind (run row35051Orientation.signs 7 0x3250529692505263854153415041))).map Grid.toRows)
private def box35051_15_gram33_run8 : Option (Grid 11) := box35051_15_gram33_run8Rows.map Grid.ofRows
private theorem box35051_15_gram33_run8_eq : (box35051_15_gram33_run0.bind (run row35051Orientation.signs 7 0x3250529692505263854153415041)) = box35051_15_gram33_run8 := by decide +kernel

private theorem box35051_15_gram33_run : box35051_15_gram11_right.bind (run row35051Orientation.signs 15 0x325052969250526385415341504154903250549150415490509150315391) = box35051_15_gram33_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x325052969250526385415341504154903250549150415490509150315391 box35051_15_gram33_run0_eq (box35051_15_gram33_run8_eq)

private def box35051_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram33_run8 0 0 1 9 (52608475965218) false).map Grid.toRows)
private def box35051_15_gram33_left : Option (Grid 11) := box35051_15_gram33_leftRows.map Grid.ofRows
private theorem box35051_15_gram33_left_eq : splitChild? row35051Orientation.signs box35051_15_gram33_run8 0 0 1 9 (52608475965218) false = box35051_15_gram33_left := by decide +kernel

private def box35051_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram33_run8 0 0 1 9 (52608475965218) true).map Grid.toRows)
private def box35051_15_gram33_right : Option (Grid 11) := box35051_15_gram33_rightRows.map Grid.ofRows
private theorem box35051_15_gram33_right_eq : splitChild? row35051Orientation.signs box35051_15_gram33_run8 0 0 1 9 (52608475965218) true = box35051_15_gram33_right := by decide +kernel

private def box35051_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram33_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a980a48092504250a095a9858093809150919041))).map Grid.toRows)
private def box35051_15_gram34_run0 : Option (Grid 11) := box35051_15_gram34_run0Rows.map Grid.ofRows
private theorem box35051_15_gram34_run0_eq : (box35051_15_gram33_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a980a48092504250a095a9858093809150919041)) = box35051_15_gram34_run0 := by decide +kernel

private def box35051_15_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram34_run0.bind (run row35051Orientation.signs 5 0x42a7a296a695a980a480))).map Grid.toRows)
private def box35051_15_gram34_run8 : Option (Grid 11) := box35051_15_gram34_run8Rows.map Grid.ofRows
private theorem box35051_15_gram34_run8_eq : (box35051_15_gram34_run0.bind (run row35051Orientation.signs 5 0x42a7a296a695a980a480)) = box35051_15_gram34_run8 := by decide +kernel

private theorem box35051_15_gram34_run : box35051_15_gram33_left.bind (run row35051Orientation.signs 13 0x42a7a296a695a980a48092504250a095a9858093809150919041) = box35051_15_gram34_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x42a7a296a695a980a48092504250a095a9858093809150919041 box35051_15_gram34_run0_eq (box35051_15_gram34_run8_eq)

def box35051_15_gram34 : Tree 11 := .close 13 0x42a7a296a695a980a48092504250a095a9858093809150919041
private theorem box35051_15_gram34_checked : box35051_15_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram34_run (by decide +kernel)

private def box35051_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram33_right.bind (run row35051Orientation.signs 8 0x542042a75296a2534031a48092503250a3985296a095a98592538591549153914391809150919031))).map Grid.toRows)
private def box35051_15_gram35_run0 : Option (Grid 11) := box35051_15_gram35_run0Rows.map Grid.ofRows
private theorem box35051_15_gram35_run0_eq : (box35051_15_gram33_right.bind (run row35051Orientation.signs 8 0x542042a75296a2534031a48092503250a3985296a095a98592538591549153914391809150919031)) = box35051_15_gram35_run0 := by decide +kernel

private def box35051_15_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram35_run0.bind (run row35051Orientation.signs 8 0x542042a75296a2534031a48092503250a3985296a095a985))).map Grid.toRows)
private def box35051_15_gram35_run8 : Option (Grid 11) := box35051_15_gram35_run8Rows.map Grid.ofRows
private theorem box35051_15_gram35_run8_eq : (box35051_15_gram35_run0.bind (run row35051Orientation.signs 8 0x542042a75296a2534031a48092503250a3985296a095a985)) = box35051_15_gram35_run8 := by decide +kernel

private def box35051_15_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram35_run8.bind (run row35051Orientation.signs 4 0x542042a75296a253))).map Grid.toRows)
private def box35051_15_gram35_run16 : Option (Grid 11) := box35051_15_gram35_run16Rows.map Grid.ofRows
private theorem box35051_15_gram35_run16_eq : (box35051_15_gram35_run8.bind (run row35051Orientation.signs 4 0x542042a75296a253)) = box35051_15_gram35_run16 := by decide +kernel

private theorem box35051_15_gram35_run : box35051_15_gram33_right.bind (run row35051Orientation.signs 20 0x542042a75296a2534031a48092503250a3985296a095a98592538591549153914391809150919031) = box35051_15_gram35_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x542042a75296a2534031a48092503250a3985296a095a98592538591549153914391809150919031 box35051_15_gram35_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x542042a75296a2534031a48092503250a3985296a095a985 box35051_15_gram35_run8_eq (box35051_15_gram35_run16_eq))

def box35051_15_gram35 : Tree 11 := .close 20 0x542042a75296a2534031a48092503250a3985296a095a98592538591549153914391809150919031
private theorem box35051_15_gram35_checked : box35051_15_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram35_run (by decide +kernel)

def box35051_15_gram33 : Tree 11 := .split 15 0x325052969250526385415341504154903250549150415490509150315391 1 9 (52608475965218) box35051_15_gram34 box35051_15_gram35
private theorem box35051_15_gram33_checked : box35051_15_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram33_run box35051_15_gram33_left_eq box35051_15_gram33_right_eq box35051_15_gram34_checked box35051_15_gram35_checked

def box35051_15_gram11 : Tree 11 := .split 8 0x8193a083403191848493439180919041 5 9 (-125871827477683) box35051_15_gram12 box35051_15_gram33
private theorem box35051_15_gram11_checked : box35051_15_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram11_run box35051_15_gram11_left_eq box35051_15_gram11_right_eq box35051_15_gram12_checked box35051_15_gram33_checked

private theorem box35051_15_gram36_run : box35051_15_gram10_right.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram10_right :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram10_right

private def box35051_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram10_right 0 0 5 9 (-125871827477683) false).map Grid.toRows)
private def box35051_15_gram36_left : Option (Grid 11) := box35051_15_gram36_leftRows.map Grid.ofRows
private theorem box35051_15_gram36_left_eq : splitChild? row35051Orientation.signs box35051_15_gram10_right 0 0 5 9 (-125871827477683) false = box35051_15_gram36_left := by decide +kernel

private def box35051_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram10_right 0 0 5 9 (-125871827477683) true).map Grid.toRows)
private def box35051_15_gram36_right : Option (Grid 11) := box35051_15_gram36_rightRows.map Grid.ofRows
private theorem box35051_15_gram36_right_eq : splitChild? row35051Orientation.signs box35051_15_gram10_right 0 0 5 9 (-125871827477683) true = box35051_15_gram36_right := by decide +kernel

private theorem box35051_15_gram37_run : box35051_15_gram36_left.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram36_left :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram36_left

private def box35051_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram36_left 0 0 1 9 (79215745320995) false).map Grid.toRows)
private def box35051_15_gram37_left : Option (Grid 11) := box35051_15_gram37_leftRows.map Grid.ofRows
private theorem box35051_15_gram37_left_eq : splitChild? row35051Orientation.signs box35051_15_gram36_left 0 0 1 9 (79215745320995) false = box35051_15_gram37_left := by decide +kernel

private def box35051_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram36_left 0 0 1 9 (79215745320995) true).map Grid.toRows)
private def box35051_15_gram37_right : Option (Grid 11) := box35051_15_gram37_rightRows.map Grid.ofRows
private theorem box35051_15_gram37_right_eq : splitChild? row35051Orientation.signs box35051_15_gram36_left 0 0 1 9 (79215745320995) true = box35051_15_gram37_right := by decide +kernel

private def box35051_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram37_left.bind (run row35051Orientation.signs 8 0x84918091403182308193a083439180919031))).map Grid.toRows)
private def box35051_15_gram38_run0 : Option (Grid 11) := box35051_15_gram38_run0Rows.map Grid.ofRows
private theorem box35051_15_gram38_run0_eq : (box35051_15_gram37_left.bind (run row35051Orientation.signs 8 0x84918091403182308193a083439180919031)) = box35051_15_gram38_run0 := by decide +kernel

private def box35051_15_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram38_run0.bind (run row35051Orientation.signs 1 0x8491))).map Grid.toRows)
private def box35051_15_gram38_run8 : Option (Grid 11) := box35051_15_gram38_run8Rows.map Grid.ofRows
private theorem box35051_15_gram38_run8_eq : (box35051_15_gram38_run0.bind (run row35051Orientation.signs 1 0x8491)) = box35051_15_gram38_run8 := by decide +kernel

private theorem box35051_15_gram38_run : box35051_15_gram37_left.bind (run row35051Orientation.signs 9 0x84918091403182308193a083439180919031) = box35051_15_gram38_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0x84918091403182308193a083439180919031 box35051_15_gram38_run0_eq (box35051_15_gram38_run8_eq)

private def box35051_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram38_run8 0 0 5 9 (-137961143200807) false).map Grid.toRows)
private def box35051_15_gram38_left : Option (Grid 11) := box35051_15_gram38_leftRows.map Grid.ofRows
private theorem box35051_15_gram38_left_eq : splitChild? row35051Orientation.signs box35051_15_gram38_run8 0 0 5 9 (-137961143200807) false = box35051_15_gram38_left := by decide +kernel

private def box35051_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram38_run8 0 0 5 9 (-137961143200807) true).map Grid.toRows)
private def box35051_15_gram38_right : Option (Grid 11) := box35051_15_gram38_rightRows.map Grid.ofRows
private theorem box35051_15_gram38_right_eq : splitChild? row35051Orientation.signs box35051_15_gram38_run8 0 0 5 9 (-137961143200807) true = box35051_15_gram38_right := by decide +kernel

private def box35051_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram38_left.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261219092818261a0512190a386a186a695a983a653928182612180a3868691a38182618741a69586956195a95385915091))).map Grid.toRows)
private def box35051_15_gram39_run0 : Option (Grid 11) := box35051_15_gram39_run0Rows.map Grid.ofRows
private theorem box35051_15_gram39_run0_eq : (box35051_15_gram38_left.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261219092818261a0512190a386a186a695a983a653928182612180a3868691a38182618741a69586956195a95385915091)) = box35051_15_gram39_run0 := by decide +kernel

private def box35051_15_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram39_run0.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261219092818261a0512190a386a186a695a983a653928182612180a3868691a381))).map Grid.toRows)
private def box35051_15_gram39_run8 : Option (Grid 11) := box35051_15_gram39_run8Rows.map Grid.ofRows
private theorem box35051_15_gram39_run8_eq : (box35051_15_gram39_run0.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261219092818261a0512190a386a186a695a983a653928182612180a3868691a381)) = box35051_15_gram39_run8 := by decide +kernel

private def box35051_15_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram39_run8.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261219092818261a0512190a386a186a695))).map Grid.toRows)
private def box35051_15_gram39_run16 : Option (Grid 11) := box35051_15_gram39_run16Rows.map Grid.ofRows
private theorem box35051_15_gram39_run16_eq : (box35051_15_gram39_run8.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261219092818261a0512190a386a186a695)) = box35051_15_gram39_run16 := by decide +kernel

private def box35051_15_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram39_run16.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261))).map Grid.toRows)
private def box35051_15_gram39_run24 : Option (Grid 11) := box35051_15_gram39_run24Rows.map Grid.ofRows
private theorem box35051_15_gram39_run24_eq : (box35051_15_gram39_run16.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261)) = box35051_15_gram39_run24 := by decide +kernel

private def box35051_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram39_run24.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a983))).map Grid.toRows)
private def box35051_15_gram39_run32 : Option (Grid 11) := box35051_15_gram39_run32Rows.map Grid.ofRows
private theorem box35051_15_gram39_run32_eq : (box35051_15_gram39_run24.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a983)) = box35051_15_gram39_run32 := by decide +kernel

private def box35051_15_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram39_run32.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7))).map Grid.toRows)
private def box35051_15_gram39_run40 : Option (Grid 11) := box35051_15_gram39_run40Rows.map Grid.ofRows
private theorem box35051_15_gram39_run40_eq : (box35051_15_gram39_run32.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7)) = box35051_15_gram39_run40 := by decide +kernel

private def box35051_15_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram39_run40.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190))).map Grid.toRows)
private def box35051_15_gram39_run48 : Option (Grid 11) := box35051_15_gram39_run48Rows.map Grid.ofRows
private theorem box35051_15_gram39_run48_eq : (box35051_15_gram39_run40.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190)) = box35051_15_gram39_run48 := by decide +kernel

private def box35051_15_gram39_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram39_run48.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a26370829742))).map Grid.toRows)
private def box35051_15_gram39_run56 : Option (Grid 11) := box35051_15_gram39_run56Rows.map Grid.ofRows
private theorem box35051_15_gram39_run56_eq : (box35051_15_gram39_run48.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231219097408240321042a7a26370829742)) = box35051_15_gram39_run56 := by decide +kernel

private def box35051_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram39_run56.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231))).map Grid.toRows)
private def box35051_15_gram39_run64 : Option (Grid 11) := box35051_15_gram39_run64Rows.map Grid.ofRows
private theorem box35051_15_gram39_run64_eq : (box35051_15_gram39_run56.bind (run row35051Orientation.signs 8 0x42a75296a274a2637092329192819231)) = box35051_15_gram39_run64 := by decide +kernel

private theorem box35051_15_gram39_run : box35051_15_gram38_left.bind (run row35051Orientation.signs 72 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261219092818261a0512190a386a186a695a983a653928182612180a3868691a38182618741a69586956195a95385915091) = box35051_15_gram39_run64 :=
  run_from_eq row35051Orientation.signs 8 64 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261219092818261a0512190a386a186a695a983a653928182612180a3868691a38182618741a69586956195a95385915091 box35051_15_gram39_run0_eq (run_from_eq row35051Orientation.signs 8 56 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261219092818261a0512190a386a186a695a983a653928182612180a3868691a381 box35051_15_gram39_run8_eq (run_from_eq row35051Orientation.signs 8 48 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261219092818261a0512190a386a186a695 box35051_15_gram39_run16_eq (run_from_eq row35051Orientation.signs 8 40 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261 box35051_15_gram39_run24_eq (run_from_eq row35051Orientation.signs 8 32 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a983 box35051_15_gram39_run32_eq (run_from_eq row35051Orientation.signs 8 24 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7 box35051_15_gram39_run40_eq (run_from_eq row35051Orientation.signs 8 16 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190 box35051_15_gram39_run48_eq (run_from_eq row35051Orientation.signs 8 8 0x42a75296a274a2637092329192819231219097408240321042a7a26370829742 box35051_15_gram39_run56_eq (box35051_15_gram39_run64_eq))))))))

private def box35051_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram39_run64 0 0 1 9 (72132512572505) false).map Grid.toRows)
private def box35051_15_gram39_left : Option (Grid 11) := box35051_15_gram39_leftRows.map Grid.ofRows
private theorem box35051_15_gram39_left_eq : splitChild? row35051Orientation.signs box35051_15_gram39_run64 0 0 1 9 (72132512572505) false = box35051_15_gram39_left := by decide +kernel

private def box35051_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram39_run64 0 0 1 9 (72132512572505) true).map Grid.toRows)
private def box35051_15_gram39_right : Option (Grid 11) := box35051_15_gram39_rightRows.map Grid.ofRows
private theorem box35051_15_gram39_right_eq : splitChild? row35051Orientation.signs box35051_15_gram39_run64 0 0 1 9 (72132512572505) true = box35051_15_gram39_right := by decide +kernel

private def box35051_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram39_left.bind (run row35051Orientation.signs 8 0x754075a885a787a5507475a37592739270928591549140918741734132419231903171902190974092403210))).map Grid.toRows)
private def box35051_15_gram40_run0 : Option (Grid 11) := box35051_15_gram40_run0Rows.map Grid.ofRows
private theorem box35051_15_gram40_run0_eq : (box35051_15_gram39_left.bind (run row35051Orientation.signs 8 0x754075a885a787a5507475a37592739270928591549140918741734132419231903171902190974092403210)) = box35051_15_gram40_run0 := by decide +kernel

private def box35051_15_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram40_run0.bind (run row35051Orientation.signs 8 0x754075a885a787a5507475a375927392709285915491409187417341))).map Grid.toRows)
private def box35051_15_gram40_run8 : Option (Grid 11) := box35051_15_gram40_run8Rows.map Grid.ofRows
private theorem box35051_15_gram40_run8_eq : (box35051_15_gram40_run0.bind (run row35051Orientation.signs 8 0x754075a885a787a5507475a375927392709285915491409187417341)) = box35051_15_gram40_run8 := by decide +kernel

private def box35051_15_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram40_run8.bind (run row35051Orientation.signs 6 0x754075a885a787a5507475a3))).map Grid.toRows)
private def box35051_15_gram40_run16 : Option (Grid 11) := box35051_15_gram40_run16Rows.map Grid.ofRows
private theorem box35051_15_gram40_run16_eq : (box35051_15_gram40_run8.bind (run row35051Orientation.signs 6 0x754075a885a787a5507475a3)) = box35051_15_gram40_run16 := by decide +kernel

private theorem box35051_15_gram40_run : box35051_15_gram39_left.bind (run row35051Orientation.signs 22 0x754075a885a787a5507475a37592739270928591549140918741734132419231903171902190974092403210) = box35051_15_gram40_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x754075a885a787a5507475a37592739270928591549140918741734132419231903171902190974092403210 box35051_15_gram40_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x754075a885a787a5507475a375927392709285915491409187417341 box35051_15_gram40_run8_eq (box35051_15_gram40_run16_eq))

def box35051_15_gram40 : Tree 11 := .close 22 0x754075a885a787a5507475a37592739270928591549140918741734132419231903171902190974092403210
private theorem box35051_15_gram40_checked : box35051_15_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram40_run (by decide +kernel)

private def box35051_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram39_right.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47254915391439142915091409192319031219097409240))).map Grid.toRows)
private def box35051_15_gram41_run0 : Option (Grid 11) := box35051_15_gram41_run0Rows.map Grid.ofRows
private theorem box35051_15_gram41_run0_eq : (box35051_15_gram39_right.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47254915391439142915091409192319031219097409240)) = box35051_15_gram41_run0 := by decide +kernel

private def box35051_15_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram41_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472549153914391))).map Grid.toRows)
private def box35051_15_gram41_run8 : Option (Grid 11) := box35051_15_gram41_run8Rows.map Grid.ofRows
private theorem box35051_15_gram41_run8_eq : (box35051_15_gram41_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472549153914391)) = box35051_15_gram41_run8 := by decide +kernel

private theorem box35051_15_gram41_run : box35051_15_gram39_right.bind (run row35051Orientation.signs 16 0xa074a054a4537092a47254915391439142915091409192319031219097409240) = box35051_15_gram41_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0xa074a054a4537092a47254915391439142915091409192319031219097409240 box35051_15_gram41_run0_eq (box35051_15_gram41_run8_eq)

def box35051_15_gram41 : Tree 11 := .close 16 0xa074a054a4537092a47254915391439142915091409192319031219097409240
private theorem box35051_15_gram41_checked : box35051_15_gram41.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram41_run (by decide +kernel)

def box35051_15_gram39 : Tree 11 := .split 72 0x42a75296a274a2637092329192819231219097408240321042a7a2637082974282919231423121903210928192312190824042a7a26332919281a490824042a7a695a983a263a4903210a386a695a9832190a386a695a9839261219092818261219092818261a0512190a386a186a695a983a653928182612180a3868691a38182618741a69586956195a95385915091 1 9 (72132512572505) box35051_15_gram40 box35051_15_gram41
private theorem box35051_15_gram39_checked : box35051_15_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram39_run box35051_15_gram39_left_eq box35051_15_gram39_right_eq box35051_15_gram40_checked box35051_15_gram41_checked

private def box35051_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram38_right.bind (run row35051Orientation.signs 3 0xa69586956195))).map Grid.toRows)
private def box35051_15_gram42_run0 : Option (Grid 11) := box35051_15_gram42_run0Rows.map Grid.ofRows
private theorem box35051_15_gram42_run0_eq : (box35051_15_gram38_right.bind (run row35051Orientation.signs 3 0xa69586956195)) = box35051_15_gram42_run0 := by decide +kernel

private theorem box35051_15_gram42_run : box35051_15_gram38_right.bind (run row35051Orientation.signs 3 0xa69586956195) = box35051_15_gram42_run0 :=
  box35051_15_gram42_run0_eq

private def box35051_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram42_run0 0 0 1 9 (72132512572505) false).map Grid.toRows)
private def box35051_15_gram42_left : Option (Grid 11) := box35051_15_gram42_leftRows.map Grid.ofRows
private theorem box35051_15_gram42_left_eq : splitChild? row35051Orientation.signs box35051_15_gram42_run0 0 0 1 9 (72132512572505) false = box35051_15_gram42_left := by decide +kernel

private def box35051_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram42_run0 0 0 1 9 (72132512572505) true).map Grid.toRows)
private def box35051_15_gram42_right : Option (Grid 11) := box35051_15_gram42_rightRows.map Grid.ofRows
private theorem box35051_15_gram42_right_eq : splitChild? row35051Orientation.signs box35051_15_gram42_run0 0 0 1 9 (72132512572505) true = box35051_15_gram42_right := by decide +kernel

private def box35051_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram42_left.bind (run row35051Orientation.signs 8 0x321042802180a386a6958261a9802180a98382918261a0512180a386a186a695a983869184918091a381826140318230a1868193a083869154914391809150919031))).map Grid.toRows)
private def box35051_15_gram43_run0 : Option (Grid 11) := box35051_15_gram43_run0Rows.map Grid.ofRows
private theorem box35051_15_gram43_run0_eq : (box35051_15_gram42_left.bind (run row35051Orientation.signs 8 0x321042802180a386a6958261a9802180a98382918261a0512180a386a186a695a983869184918091a381826140318230a1868193a083869154914391809150919031)) = box35051_15_gram43_run0 := by decide +kernel

private def box35051_15_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram43_run0.bind (run row35051Orientation.signs 8 0x321042802180a386a6958261a9802180a98382918261a0512180a386a186a695a983869184918091a381826140318230a186))).map Grid.toRows)
private def box35051_15_gram43_run8 : Option (Grid 11) := box35051_15_gram43_run8Rows.map Grid.ofRows
private theorem box35051_15_gram43_run8_eq : (box35051_15_gram43_run0.bind (run row35051Orientation.signs 8 0x321042802180a386a6958261a9802180a98382918261a0512180a386a186a695a983869184918091a381826140318230a186)) = box35051_15_gram43_run8 := by decide +kernel

private def box35051_15_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram43_run8.bind (run row35051Orientation.signs 8 0x321042802180a386a6958261a9802180a98382918261a0512180a386a186a695a983))).map Grid.toRows)
private def box35051_15_gram43_run16 : Option (Grid 11) := box35051_15_gram43_run16Rows.map Grid.ofRows
private theorem box35051_15_gram43_run16_eq : (box35051_15_gram43_run8.bind (run row35051Orientation.signs 8 0x321042802180a386a6958261a9802180a98382918261a0512180a386a186a695a983)) = box35051_15_gram43_run16 := by decide +kernel

private def box35051_15_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram43_run16.bind (run row35051Orientation.signs 8 0x321042802180a386a6958261a9802180a983))).map Grid.toRows)
private def box35051_15_gram43_run24 : Option (Grid 11) := box35051_15_gram43_run24Rows.map Grid.ofRows
private theorem box35051_15_gram43_run24_eq : (box35051_15_gram43_run16.bind (run row35051Orientation.signs 8 0x321042802180a386a6958261a9802180a983)) = box35051_15_gram43_run24 := by decide +kernel

private def box35051_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram43_run24.bind (run row35051Orientation.signs 1 0x3210))).map Grid.toRows)
private def box35051_15_gram43_run32 : Option (Grid 11) := box35051_15_gram43_run32Rows.map Grid.ofRows
private theorem box35051_15_gram43_run32_eq : (box35051_15_gram43_run24.bind (run row35051Orientation.signs 1 0x3210)) = box35051_15_gram43_run32 := by decide +kernel

private theorem box35051_15_gram43_run : box35051_15_gram42_left.bind (run row35051Orientation.signs 33 0x321042802180a386a6958261a9802180a98382918261a0512180a386a186a695a983869184918091a381826140318230a1868193a083869154914391809150919031) = box35051_15_gram43_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x321042802180a386a6958261a9802180a98382918261a0512180a386a186a695a983869184918091a381826140318230a1868193a083869154914391809150919031 box35051_15_gram43_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x321042802180a386a6958261a9802180a98382918261a0512180a386a186a695a983869184918091a381826140318230a186 box35051_15_gram43_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x321042802180a386a6958261a9802180a98382918261a0512180a386a186a695a983 box35051_15_gram43_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x321042802180a386a6958261a9802180a983 box35051_15_gram43_run24_eq (box35051_15_gram43_run32_eq))))

private def box35051_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram43_run32 0 0 5 9 (-131916485339245) false).map Grid.toRows)
private def box35051_15_gram43_left : Option (Grid 11) := box35051_15_gram43_leftRows.map Grid.ofRows
private theorem box35051_15_gram43_left_eq : splitChild? row35051Orientation.signs box35051_15_gram43_run32 0 0 5 9 (-131916485339245) false = box35051_15_gram43_left := by decide +kernel

private def box35051_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram43_run32 0 0 5 9 (-131916485339245) true).map Grid.toRows)
private def box35051_15_gram43_right : Option (Grid 11) := box35051_15_gram43_rightRows.map Grid.ofRows
private theorem box35051_15_gram43_right_eq : splitChild? row35051Orientation.signs box35051_15_gram43_run32 0 0 5 9 (-131916485339245) true = box35051_15_gram43_right := by decide +kernel

private def box35051_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram43_left.bind (run row35051Orientation.signs 8 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7a695a983a263a453926121903210a386a695a98392818261a0512180a386a186a6958691826186956195859385915491))).map Grid.toRows)
private def box35051_15_gram44_run0 : Option (Grid 11) := box35051_15_gram44_run0Rows.map Grid.ofRows
private theorem box35051_15_gram44_run0_eq : (box35051_15_gram43_left.bind (run row35051Orientation.signs 8 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7a695a983a263a453926121903210a386a695a98392818261a0512180a386a186a6958691826186956195859385915491)) = box35051_15_gram44_run0 := by decide +kernel

private def box35051_15_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram44_run0.bind (run row35051Orientation.signs 8 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7a695a983a263a453926121903210a386a695a98392818261a0512180a386a186))).map Grid.toRows)
private def box35051_15_gram44_run8 : Option (Grid 11) := box35051_15_gram44_run8Rows.map Grid.ofRows
private theorem box35051_15_gram44_run8_eq : (box35051_15_gram44_run0.bind (run row35051Orientation.signs 8 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7a695a983a263a453926121903210a386a695a98392818261a0512180a386a186)) = box35051_15_gram44_run8 := by decide +kernel

private def box35051_15_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram44_run8.bind (run row35051Orientation.signs 8 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7a695a983a263a453926121903210a386))).map Grid.toRows)
private def box35051_15_gram44_run16 : Option (Grid 11) := box35051_15_gram44_run16Rows.map Grid.ofRows
private theorem box35051_15_gram44_run16_eq : (box35051_15_gram44_run8.bind (run row35051Orientation.signs 8 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7a695a983a263a453926121903210a386)) = box35051_15_gram44_run16 := by decide +kernel

private def box35051_15_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram44_run16.bind (run row35051Orientation.signs 8 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7))).map Grid.toRows)
private def box35051_15_gram44_run24 : Option (Grid 11) := box35051_15_gram44_run24Rows.map Grid.ofRows
private theorem box35051_15_gram44_run24_eq : (box35051_15_gram44_run16.bind (run row35051Orientation.signs 8 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7)) = box35051_15_gram44_run24 := by decide +kernel

private def box35051_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram44_run24.bind (run row35051Orientation.signs 8 0xa470a45050a4a0747092a472974292314231a29021909240321042a7))).map Grid.toRows)
private def box35051_15_gram44_run32 : Option (Grid 11) := box35051_15_gram44_run32Rows.map Grid.ofRows
private theorem box35051_15_gram44_run32_eq : (box35051_15_gram44_run24.bind (run row35051Orientation.signs 8 0xa470a45050a4a0747092a472974292314231a29021909240321042a7)) = box35051_15_gram44_run32 := by decide +kernel

private def box35051_15_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram44_run32.bind (run row35051Orientation.signs 6 0xa470a45050a4a0747092a472))).map Grid.toRows)
private def box35051_15_gram44_run40 : Option (Grid 11) := box35051_15_gram44_run40Rows.map Grid.ofRows
private theorem box35051_15_gram44_run40_eq : (box35051_15_gram44_run32.bind (run row35051Orientation.signs 6 0xa470a45050a4a0747092a472)) = box35051_15_gram44_run40 := by decide +kernel

private theorem box35051_15_gram44_run : box35051_15_gram43_left.bind (run row35051Orientation.signs 46 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7a695a983a263a453926121903210a386a695a98392818261a0512180a386a186a6958691826186956195859385915491) = box35051_15_gram44_run40 :=
  run_from_eq row35051Orientation.signs 8 38 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7a695a983a263a453926121903210a386a695a98392818261a0512180a386a186a6958691826186956195859385915491 box35051_15_gram44_run0_eq (run_from_eq row35051Orientation.signs 8 30 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7a695a983a263a453926121903210a386a695a98392818261a0512180a386a186 box35051_15_gram44_run8_eq (run_from_eq row35051Orientation.signs 8 22 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7a695a983a263a453926121903210a386 box35051_15_gram44_run16_eq (run_from_eq row35051Orientation.signs 8 14 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7 box35051_15_gram44_run24_eq (run_from_eq row35051Orientation.signs 8 6 0xa470a45050a4a0747092a472974292314231a29021909240321042a7 box35051_15_gram44_run32_eq (box35051_15_gram44_run40_eq)))))

def box35051_15_gram44 : Tree 11 := .close 46 0xa470a45050a4a0747092a472974292314231a29021909240321042a7a26392814231219032808240321042a7a695a983a263a453926121903210a386a695a98392818261a0512180a386a186a6958691826186956195859385915491
private theorem box35051_15_gram44_checked : box35051_15_gram44.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram44_run (by decide +kernel)

private def box35051_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram43_right.bind (run row35051Orientation.signs 8 0xa074a453a053709270829742549142915091928192612190928082406198509842a7a3868695a095a985a48585935493a263a6535391))).map Grid.toRows)
private def box35051_15_gram45_run0 : Option (Grid 11) := box35051_15_gram45_run0Rows.map Grid.ofRows
private theorem box35051_15_gram45_run0_eq : (box35051_15_gram43_right.bind (run row35051Orientation.signs 8 0xa074a453a053709270829742549142915091928192612190928082406198509842a7a3868695a095a985a48585935493a263a6535391)) = box35051_15_gram45_run0 := by decide +kernel

private def box35051_15_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram45_run0.bind (run row35051Orientation.signs 8 0xa074a453a053709270829742549142915091928192612190928082406198509842a7a3868695))).map Grid.toRows)
private def box35051_15_gram45_run8 : Option (Grid 11) := box35051_15_gram45_run8Rows.map Grid.ofRows
private theorem box35051_15_gram45_run8_eq : (box35051_15_gram45_run0.bind (run row35051Orientation.signs 8 0xa074a453a053709270829742549142915091928192612190928082406198509842a7a3868695)) = box35051_15_gram45_run8 := by decide +kernel

private def box35051_15_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram45_run8.bind (run row35051Orientation.signs 8 0xa074a453a05370927082974254914291509192819261))).map Grid.toRows)
private def box35051_15_gram45_run16 : Option (Grid 11) := box35051_15_gram45_run16Rows.map Grid.ofRows
private theorem box35051_15_gram45_run16_eq : (box35051_15_gram45_run8.bind (run row35051Orientation.signs 8 0xa074a453a05370927082974254914291509192819261)) = box35051_15_gram45_run16 := by decide +kernel

private def box35051_15_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram45_run16.bind (run row35051Orientation.signs 3 0xa074a453a053))).map Grid.toRows)
private def box35051_15_gram45_run24 : Option (Grid 11) := box35051_15_gram45_run24Rows.map Grid.ofRows
private theorem box35051_15_gram45_run24_eq : (box35051_15_gram45_run16.bind (run row35051Orientation.signs 3 0xa074a453a053)) = box35051_15_gram45_run24 := by decide +kernel

private theorem box35051_15_gram45_run : box35051_15_gram43_right.bind (run row35051Orientation.signs 27 0xa074a453a053709270829742549142915091928192612190928082406198509842a7a3868695a095a985a48585935493a263a6535391) = box35051_15_gram45_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0xa074a453a053709270829742549142915091928192612190928082406198509842a7a3868695a095a985a48585935493a263a6535391 box35051_15_gram45_run0_eq (run_from_eq row35051Orientation.signs 8 11 0xa074a453a053709270829742549142915091928192612190928082406198509842a7a3868695 box35051_15_gram45_run8_eq (run_from_eq row35051Orientation.signs 8 3 0xa074a453a05370927082974254914291509192819261 box35051_15_gram45_run16_eq (box35051_15_gram45_run24_eq)))

def box35051_15_gram45 : Tree 11 := .close 27 0xa074a453a053709270829742549142915091928192612190928082406198509842a7a3868695a095a985a48585935493a263a6535391
private theorem box35051_15_gram45_checked : box35051_15_gram45.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram45_run (by decide +kernel)

def box35051_15_gram43 : Tree 11 := .split 33 0x321042802180a386a6958261a9802180a98382918261a0512180a386a186a695a983869184918091a381826140318230a1868193a083869154914391809150919031 5 9 (-131916485339245) box35051_15_gram44 box35051_15_gram45
private theorem box35051_15_gram43_checked : box35051_15_gram43.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram43_run box35051_15_gram43_left_eq box35051_15_gram43_right_eq box35051_15_gram44_checked box35051_15_gram45_checked

private def box35051_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram42_right.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983a6538291826187412180a3868691849182918091a38182614031a186869561958193a083859154914391809150919031))).map Grid.toRows)
private def box35051_15_gram46_run0 : Option (Grid 11) := box35051_15_gram46_run0Rows.map Grid.ofRows
private theorem box35051_15_gram46_run0_eq : (box35051_15_gram42_right.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983a6538291826187412180a3868691849182918091a38182614031a186869561958193a083859154914391809150919031)) = box35051_15_gram46_run0 := by decide +kernel

private def box35051_15_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram46_run0.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983a6538291826187412180a3868691849182918091a38182614031a18686956195))).map Grid.toRows)
private def box35051_15_gram46_run8 : Option (Grid 11) := box35051_15_gram46_run8Rows.map Grid.ofRows
private theorem box35051_15_gram46_run8_eq : (box35051_15_gram46_run0.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983a6538291826187412180a3868691849182918091a38182614031a18686956195)) = box35051_15_gram46_run8 := by decide +kernel

private def box35051_15_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram46_run8.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983a6538291826187412180a38686918491))).map Grid.toRows)
private def box35051_15_gram46_run16 : Option (Grid 11) := box35051_15_gram46_run16Rows.map Grid.ofRows
private theorem box35051_15_gram46_run16_eq : (box35051_15_gram46_run8.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983a6538291826187412180a38686918491)) = box35051_15_gram46_run16 := by decide +kernel

private def box35051_15_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram46_run16.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983))).map Grid.toRows)
private def box35051_15_gram46_run24 : Option (Grid 11) := box35051_15_gram46_run24Rows.map Grid.ofRows
private theorem box35051_15_gram46_run24_eq : (box35051_15_gram46_run16.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983)) = box35051_15_gram46_run24 := by decide +kernel

private def box35051_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram46_run24.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180))).map Grid.toRows)
private def box35051_15_gram46_run32 : Option (Grid 11) := box35051_15_gram46_run32Rows.map Grid.ofRows
private theorem box35051_15_gram46_run32_eq : (box35051_15_gram46_run24.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180)) = box35051_15_gram46_run32 := by decide +kernel

private def box35051_15_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram46_run32.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263))).map Grid.toRows)
private def box35051_15_gram46_run40 : Option (Grid 11) := box35051_15_gram46_run40Rows.map Grid.ofRows
private theorem box35051_15_gram46_run40_eq : (box35051_15_gram46_run32.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263)) = box35051_15_gram46_run40 := by decide +kernel

private def box35051_15_gram46_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram46_run40.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a26370829281))).map Grid.toRows)
private def box35051_15_gram46_run48 : Option (Grid 11) := box35051_15_gram46_run48Rows.map Grid.ofRows
private theorem box35051_15_gram46_run48_eq : (box35051_15_gram46_run40.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a26370829281)) = box35051_15_gram46_run48 := by decide +kernel

private def box35051_15_gram46_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram46_run48.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a47292314231))).map Grid.toRows)
private def box35051_15_gram46_run56 : Option (Grid 11) := box35051_15_gram46_run56Rows.map Grid.ofRows
private theorem box35051_15_gram46_run56_eq : (box35051_15_gram46_run48.bind (run row35051Orientation.signs 8 0xa074a0547092a470924042a7a2637092a47292314231)) = box35051_15_gram46_run56 := by decide +kernel

private def box35051_15_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram46_run56.bind (run row35051Orientation.signs 3 0xa074a0547092))).map Grid.toRows)
private def box35051_15_gram46_run64 : Option (Grid 11) := box35051_15_gram46_run64Rows.map Grid.ofRows
private theorem box35051_15_gram46_run64_eq : (box35051_15_gram46_run56.bind (run row35051Orientation.signs 3 0xa074a0547092)) = box35051_15_gram46_run64 := by decide +kernel

private theorem box35051_15_gram46_run : box35051_15_gram42_right.bind (run row35051Orientation.signs 67 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983a6538291826187412180a3868691849182918091a38182614031a186869561958193a083859154914391809150919031) = box35051_15_gram46_run64 :=
  run_from_eq row35051Orientation.signs 8 59 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983a6538291826187412180a3868691849182918091a38182614031a186869561958193a083859154914391809150919031 box35051_15_gram46_run0_eq (run_from_eq row35051Orientation.signs 8 51 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983a6538291826187412180a3868691849182918091a38182614031a18686956195 box35051_15_gram46_run8_eq (run_from_eq row35051Orientation.signs 8 43 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983a6538291826187412180a38686918491 box35051_15_gram46_run16_eq (run_from_eq row35051Orientation.signs 8 35 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983 box35051_15_gram46_run24_eq (run_from_eq row35051Orientation.signs 8 27 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180 box35051_15_gram46_run32_eq (run_from_eq row35051Orientation.signs 8 19 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263 box35051_15_gram46_run40_eq (run_from_eq row35051Orientation.signs 8 11 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a26370829281 box35051_15_gram46_run48_eq (run_from_eq row35051Orientation.signs 8 3 0xa074a0547092a470924042a7a2637092a47292314231 box35051_15_gram46_run56_eq (box35051_15_gram46_run64_eq))))))))

def box35051_15_gram46 : Tree 11 := .close 67 0xa074a0547092a470924042a7a2637092a4729231423121909740321042a7a274a2637082928142312190928032808240321042a7a263218082303210a386a695a980a4802180823032108261a0512180a186a695a983a6538291826187412180a3868691849182918091a38182614031a186869561958193a083859154914391809150919031
private theorem box35051_15_gram46_checked : box35051_15_gram46.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram46_run (by decide +kernel)

def box35051_15_gram42 : Tree 11 := .split 3 0xa69586956195 1 9 (72132512572505) box35051_15_gram43 box35051_15_gram46
private theorem box35051_15_gram42_checked : box35051_15_gram42.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram42_run box35051_15_gram42_left_eq box35051_15_gram42_right_eq box35051_15_gram43_checked box35051_15_gram46_checked

def box35051_15_gram38 : Tree 11 := .split 9 0x84918091403182308193a083439180919031 5 9 (-137961143200807) box35051_15_gram39 box35051_15_gram42
private theorem box35051_15_gram38_checked : box35051_15_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram38_run box35051_15_gram38_left_eq box35051_15_gram38_right_eq box35051_15_gram39_checked box35051_15_gram42_checked

private def box35051_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram37_right.bind (run row35051Orientation.signs 8 0xa381a186a69586918091823086956195819380919031))).map Grid.toRows)
private def box35051_15_gram47_run0 : Option (Grid 11) := box35051_15_gram47_run0Rows.map Grid.ofRows
private theorem box35051_15_gram47_run0_eq : (box35051_15_gram37_right.bind (run row35051Orientation.signs 8 0xa381a186a69586918091823086956195819380919031)) = box35051_15_gram47_run0 := by decide +kernel

private def box35051_15_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram47_run0.bind (run row35051Orientation.signs 3 0xa381a186a695))).map Grid.toRows)
private def box35051_15_gram47_run8 : Option (Grid 11) := box35051_15_gram47_run8Rows.map Grid.ofRows
private theorem box35051_15_gram47_run8_eq : (box35051_15_gram47_run0.bind (run row35051Orientation.signs 3 0xa381a186a695)) = box35051_15_gram47_run8 := by decide +kernel

private theorem box35051_15_gram47_run : box35051_15_gram37_right.bind (run row35051Orientation.signs 11 0xa381a186a69586918091823086956195819380919031) = box35051_15_gram47_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0xa381a186a69586918091823086956195819380919031 box35051_15_gram47_run0_eq (box35051_15_gram47_run8_eq)

private def box35051_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram47_run8 0 0 5 9 (-137961143200807) false).map Grid.toRows)
private def box35051_15_gram47_left : Option (Grid 11) := box35051_15_gram47_leftRows.map Grid.ofRows
private theorem box35051_15_gram47_left_eq : splitChild? row35051Orientation.signs box35051_15_gram47_run8 0 0 5 9 (-137961143200807) false = box35051_15_gram47_left := by decide +kernel

private def box35051_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram47_run8 0 0 5 9 (-137961143200807) true).map Grid.toRows)
private def box35051_15_gram47_right : Option (Grid 11) := box35051_15_gram47_rightRows.map Grid.ofRows
private theorem box35051_15_gram47_right_eq : splitChild? row35051Orientation.signs box35051_15_gram47_run8 0 0 5 9 (-137961143200807) true = box35051_15_gram47_right := by decide +kernel

private def box35051_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram47_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_15_gram48_run0 : Option (Grid 11) := box35051_15_gram48_run0Rows.map Grid.ofRows
private theorem box35051_15_gram48_run0_eq : (box35051_15_gram47_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_15_gram48_run0 := by decide +kernel

private theorem box35051_15_gram48_run : box35051_15_gram47_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_15_gram48_run0 :=
  box35051_15_gram48_run0_eq

def box35051_15_gram48 : Tree 11 := .close 1 0x9051
private theorem box35051_15_gram48_checked : box35051_15_gram48.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram48_run (by decide +kernel)

private def box35051_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram47_right.bind (run row35051Orientation.signs 8 0x2190928182612190928182612190928182612190a695a98392818261a386a695a9832180a386a695a98386918261a386a695869561958591))).map Grid.toRows)
private def box35051_15_gram49_run0 : Option (Grid 11) := box35051_15_gram49_run0Rows.map Grid.ofRows
private theorem box35051_15_gram49_run0_eq : (box35051_15_gram47_right.bind (run row35051Orientation.signs 8 0x2190928182612190928182612190928182612190a695a98392818261a386a695a9832180a386a695a98386918261a386a695869561958591)) = box35051_15_gram49_run0 := by decide +kernel

private def box35051_15_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram49_run0.bind (run row35051Orientation.signs 8 0x2190928182612190928182612190928182612190a695a98392818261a386a695a9832180a386a695))).map Grid.toRows)
private def box35051_15_gram49_run8 : Option (Grid 11) := box35051_15_gram49_run8Rows.map Grid.ofRows
private theorem box35051_15_gram49_run8_eq : (box35051_15_gram49_run0.bind (run row35051Orientation.signs 8 0x2190928182612190928182612190928182612190a695a98392818261a386a695a9832180a386a695)) = box35051_15_gram49_run8 := by decide +kernel

private def box35051_15_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram49_run8.bind (run row35051Orientation.signs 8 0x2190928182612190928182612190928182612190a695a983))).map Grid.toRows)
private def box35051_15_gram49_run16 : Option (Grid 11) := box35051_15_gram49_run16Rows.map Grid.ofRows
private theorem box35051_15_gram49_run16_eq : (box35051_15_gram49_run8.bind (run row35051Orientation.signs 8 0x2190928182612190928182612190928182612190a695a983)) = box35051_15_gram49_run16 := by decide +kernel

private def box35051_15_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram49_run16.bind (run row35051Orientation.signs 4 0x2190928182612190))).map Grid.toRows)
private def box35051_15_gram49_run24 : Option (Grid 11) := box35051_15_gram49_run24Rows.map Grid.ofRows
private theorem box35051_15_gram49_run24_eq : (box35051_15_gram49_run16.bind (run row35051Orientation.signs 4 0x2190928182612190)) = box35051_15_gram49_run24 := by decide +kernel

private theorem box35051_15_gram49_run : box35051_15_gram47_right.bind (run row35051Orientation.signs 28 0x2190928182612190928182612190928182612190a695a98392818261a386a695a9832180a386a695a98386918261a386a695869561958591) = box35051_15_gram49_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x2190928182612190928182612190928182612190a695a98392818261a386a695a9832180a386a695a98386918261a386a695869561958591 box35051_15_gram49_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x2190928182612190928182612190928182612190a695a98392818261a386a695a9832180a386a695 box35051_15_gram49_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x2190928182612190928182612190928182612190a695a983 box35051_15_gram49_run16_eq (box35051_15_gram49_run24_eq)))

private def box35051_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram49_run24 0 0 1 9 (86298978069485) false).map Grid.toRows)
private def box35051_15_gram49_left : Option (Grid 11) := box35051_15_gram49_leftRows.map Grid.ofRows
private theorem box35051_15_gram49_left_eq : splitChild? row35051Orientation.signs box35051_15_gram49_run24 0 0 1 9 (86298978069485) false = box35051_15_gram49_left := by decide +kernel

private def box35051_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram49_run24 0 0 1 9 (86298978069485) true).map Grid.toRows)
private def box35051_15_gram49_right : Option (Grid 11) := box35051_15_gram49_rightRows.map Grid.ofRows
private theorem box35051_15_gram49_right_eq : splitChild? row35051Orientation.signs box35051_15_gram49_run24 0 0 1 9 (86298978069485) true = box35051_15_gram49_right := by decide +kernel

private def box35051_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram49_left.bind (run row35051Orientation.signs 8 0xa074a054a453709297429231423121909240321042a7a386a263a653a45392314231403121903210a386a08386915491439132918091509192619031))).map Grid.toRows)
private def box35051_15_gram50_run0 : Option (Grid 11) := box35051_15_gram50_run0Rows.map Grid.ofRows
private theorem box35051_15_gram50_run0_eq : (box35051_15_gram49_left.bind (run row35051Orientation.signs 8 0xa074a054a453709297429231423121909240321042a7a386a263a653a45392314231403121903210a386a08386915491439132918091509192619031)) = box35051_15_gram50_run0 := by decide +kernel

private def box35051_15_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram50_run0.bind (run row35051Orientation.signs 8 0xa074a054a453709297429231423121909240321042a7a386a263a653a45392314231403121903210a386a083))).map Grid.toRows)
private def box35051_15_gram50_run8 : Option (Grid 11) := box35051_15_gram50_run8Rows.map Grid.ofRows
private theorem box35051_15_gram50_run8_eq : (box35051_15_gram50_run0.bind (run row35051Orientation.signs 8 0xa074a054a453709297429231423121909240321042a7a386a263a653a45392314231403121903210a386a083)) = box35051_15_gram50_run8 := by decide +kernel

private def box35051_15_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram50_run8.bind (run row35051Orientation.signs 8 0xa074a054a453709297429231423121909240321042a7a386a263a653))).map Grid.toRows)
private def box35051_15_gram50_run16 : Option (Grid 11) := box35051_15_gram50_run16Rows.map Grid.ofRows
private theorem box35051_15_gram50_run16_eq : (box35051_15_gram50_run8.bind (run row35051Orientation.signs 8 0xa074a054a453709297429231423121909240321042a7a386a263a653)) = box35051_15_gram50_run16 := by decide +kernel

private def box35051_15_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram50_run16.bind (run row35051Orientation.signs 6 0xa074a054a453709297429231))).map Grid.toRows)
private def box35051_15_gram50_run24 : Option (Grid 11) := box35051_15_gram50_run24Rows.map Grid.ofRows
private theorem box35051_15_gram50_run24_eq : (box35051_15_gram50_run16.bind (run row35051Orientation.signs 6 0xa074a054a453709297429231)) = box35051_15_gram50_run24 := by decide +kernel

private theorem box35051_15_gram50_run : box35051_15_gram49_left.bind (run row35051Orientation.signs 30 0xa074a054a453709297429231423121909240321042a7a386a263a653a45392314231403121903210a386a08386915491439132918091509192619031) = box35051_15_gram50_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0xa074a054a453709297429231423121909240321042a7a386a263a653a45392314231403121903210a386a08386915491439132918091509192619031 box35051_15_gram50_run0_eq (run_from_eq row35051Orientation.signs 8 14 0xa074a054a453709297429231423121909240321042a7a386a263a653a45392314231403121903210a386a083 box35051_15_gram50_run8_eq (run_from_eq row35051Orientation.signs 8 6 0xa074a054a453709297429231423121909240321042a7a386a263a653 box35051_15_gram50_run16_eq (box35051_15_gram50_run24_eq)))

def box35051_15_gram50 : Tree 11 := .close 30 0xa074a054a453709297429231423121909240321042a7a386a263a653a45392314231403121903210a386a08386915491439132918091509192619031
private theorem box35051_15_gram50_checked : box35051_15_gram50.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram50_run (by decide +kernel)

private def box35051_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram49_right.bind (run row35051Orientation.signs 8 0x328082403240321042a7a4858493a26385915491439180914091903121903210))).map Grid.toRows)
private def box35051_15_gram51_run0 : Option (Grid 11) := box35051_15_gram51_run0Rows.map Grid.ofRows
private theorem box35051_15_gram51_run0_eq : (box35051_15_gram49_right.bind (run row35051Orientation.signs 8 0x328082403240321042a7a4858493a26385915491439180914091903121903210)) = box35051_15_gram51_run0 := by decide +kernel

private def box35051_15_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram51_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a4858493a263))).map Grid.toRows)
private def box35051_15_gram51_run8 : Option (Grid 11) := box35051_15_gram51_run8Rows.map Grid.ofRows
private theorem box35051_15_gram51_run8_eq : (box35051_15_gram51_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a4858493a263)) = box35051_15_gram51_run8 := by decide +kernel

private theorem box35051_15_gram51_run : box35051_15_gram49_right.bind (run row35051Orientation.signs 16 0x328082403240321042a7a4858493a26385915491439180914091903121903210) = box35051_15_gram51_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x328082403240321042a7a4858493a26385915491439180914091903121903210 box35051_15_gram51_run0_eq (box35051_15_gram51_run8_eq)

def box35051_15_gram51 : Tree 11 := .close 16 0x328082403240321042a7a4858493a26385915491439180914091903121903210
private theorem box35051_15_gram51_checked : box35051_15_gram51.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram51_run (by decide +kernel)

def box35051_15_gram49 : Tree 11 := .split 28 0x2190928182612190928182612190928182612190a695a98392818261a386a695a9832180a386a695a98386918261a386a695869561958591 1 9 (86298978069485) box35051_15_gram50 box35051_15_gram51
private theorem box35051_15_gram49_checked : box35051_15_gram49.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram49_run box35051_15_gram49_left_eq box35051_15_gram49_right_eq box35051_15_gram50_checked box35051_15_gram51_checked

def box35051_15_gram47 : Tree 11 := .split 11 0xa381a186a69586918091823086956195819380919031 5 9 (-137961143200807) box35051_15_gram48 box35051_15_gram49
private theorem box35051_15_gram47_checked : box35051_15_gram47.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram47_run box35051_15_gram47_left_eq box35051_15_gram47_right_eq box35051_15_gram48_checked box35051_15_gram49_checked

def box35051_15_gram37 : Tree 11 := .split 0 0x0 1 9 (79215745320995) box35051_15_gram38 box35051_15_gram47
private theorem box35051_15_gram37_checked : box35051_15_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram37_run box35051_15_gram37_left_eq box35051_15_gram37_right_eq box35051_15_gram38_checked box35051_15_gram47_checked

private theorem box35051_15_gram52_run : box35051_15_gram36_right.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram36_right :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram36_right

private def box35051_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram36_right 0 0 1 9 (79215745320995) false).map Grid.toRows)
private def box35051_15_gram52_left : Option (Grid 11) := box35051_15_gram52_leftRows.map Grid.ofRows
private theorem box35051_15_gram52_left_eq : splitChild? row35051Orientation.signs box35051_15_gram36_right 0 0 1 9 (79215745320995) false = box35051_15_gram52_left := by decide +kernel

private def box35051_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram36_right 0 0 1 9 (79215745320995) true).map Grid.toRows)
private def box35051_15_gram52_right : Option (Grid 11) := box35051_15_gram52_rightRows.map Grid.ofRows
private theorem box35051_15_gram52_right_eq : splitChild? row35051Orientation.signs box35051_15_gram36_right 0 0 1 9 (79215745320995) true = box35051_15_gram52_right := by decide +kernel

private def box35051_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram52_left.bind (run row35051Orientation.signs 8 0xa39842a7a695a263a980a48042505296a695a095a980925032505296a0955263a9809250a3985296a095a9809250a095a9858591809150915031403185938193a08354915391439180919031))).map Grid.toRows)
private def box35051_15_gram53_run0 : Option (Grid 11) := box35051_15_gram53_run0Rows.map Grid.ofRows
private theorem box35051_15_gram53_run0_eq : (box35051_15_gram52_left.bind (run row35051Orientation.signs 8 0xa39842a7a695a263a980a48042505296a695a095a980925032505296a0955263a9809250a3985296a095a9809250a095a9858591809150915031403185938193a08354915391439180919031)) = box35051_15_gram53_run0 := by decide +kernel

private def box35051_15_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram53_run0.bind (run row35051Orientation.signs 8 0xa39842a7a695a263a980a48042505296a695a095a980925032505296a0955263a9809250a3985296a095a9809250a095a98585918091509150314031))).map Grid.toRows)
private def box35051_15_gram53_run8 : Option (Grid 11) := box35051_15_gram53_run8Rows.map Grid.ofRows
private theorem box35051_15_gram53_run8_eq : (box35051_15_gram53_run0.bind (run row35051Orientation.signs 8 0xa39842a7a695a263a980a48042505296a695a095a980925032505296a0955263a9809250a3985296a095a9809250a095a98585918091509150314031)) = box35051_15_gram53_run8 := by decide +kernel

private def box35051_15_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram53_run8.bind (run row35051Orientation.signs 8 0xa39842a7a695a263a980a48042505296a695a095a980925032505296a0955263a9809250a3985296a095a980))).map Grid.toRows)
private def box35051_15_gram53_run16 : Option (Grid 11) := box35051_15_gram53_run16Rows.map Grid.ofRows
private theorem box35051_15_gram53_run16_eq : (box35051_15_gram53_run8.bind (run row35051Orientation.signs 8 0xa39842a7a695a263a980a48042505296a695a095a980925032505296a0955263a9809250a3985296a095a980)) = box35051_15_gram53_run16 := by decide +kernel

private def box35051_15_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram53_run16.bind (run row35051Orientation.signs 8 0xa39842a7a695a263a980a48042505296a695a095a980925032505296))).map Grid.toRows)
private def box35051_15_gram53_run24 : Option (Grid 11) := box35051_15_gram53_run24Rows.map Grid.ofRows
private theorem box35051_15_gram53_run24_eq : (box35051_15_gram53_run16.bind (run row35051Orientation.signs 8 0xa39842a7a695a263a980a48042505296a695a095a980925032505296)) = box35051_15_gram53_run24 := by decide +kernel

private def box35051_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram53_run24.bind (run row35051Orientation.signs 6 0xa39842a7a695a263a980a480))).map Grid.toRows)
private def box35051_15_gram53_run32 : Option (Grid 11) := box35051_15_gram53_run32Rows.map Grid.ofRows
private theorem box35051_15_gram53_run32_eq : (box35051_15_gram53_run24.bind (run row35051Orientation.signs 6 0xa39842a7a695a263a980a480)) = box35051_15_gram53_run32 := by decide +kernel

private theorem box35051_15_gram53_run : box35051_15_gram52_left.bind (run row35051Orientation.signs 38 0xa39842a7a695a263a980a48042505296a695a095a980925032505296a0955263a9809250a3985296a095a9809250a095a9858591809150915031403185938193a08354915391439180919031) = box35051_15_gram53_run32 :=
  run_from_eq row35051Orientation.signs 8 30 0xa39842a7a695a263a980a48042505296a695a095a980925032505296a0955263a9809250a3985296a095a9809250a095a9858591809150915031403185938193a08354915391439180919031 box35051_15_gram53_run0_eq (run_from_eq row35051Orientation.signs 8 22 0xa39842a7a695a263a980a48042505296a695a095a980925032505296a0955263a9809250a3985296a095a9809250a095a98585918091509150314031 box35051_15_gram53_run8_eq (run_from_eq row35051Orientation.signs 8 14 0xa39842a7a695a263a980a48042505296a695a095a980925032505296a0955263a9809250a3985296a095a980 box35051_15_gram53_run16_eq (run_from_eq row35051Orientation.signs 8 6 0xa39842a7a695a263a980a48042505296a695a095a980925032505296 box35051_15_gram53_run24_eq (box35051_15_gram53_run32_eq))))

private def box35051_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram53_run32 0 0 5 9 (-113782511754559) false).map Grid.toRows)
private def box35051_15_gram53_left : Option (Grid 11) := box35051_15_gram53_leftRows.map Grid.ofRows
private theorem box35051_15_gram53_left_eq : splitChild? row35051Orientation.signs box35051_15_gram53_run32 0 0 5 9 (-113782511754559) false = box35051_15_gram53_left := by decide +kernel

private def box35051_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram53_run32 0 0 5 9 (-113782511754559) true).map Grid.toRows)
private def box35051_15_gram53_right : Option (Grid 11) := box35051_15_gram53_rightRows.map Grid.ofRows
private theorem box35051_15_gram53_right_eq : splitChild? row35051Orientation.signs box35051_15_gram53_run32 0 0 5 9 (-113782511754559) true = box35051_15_gram53_right := by decide +kernel

private def box35051_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram53_left.bind (run row35051Orientation.signs 8 0x5042504142505240542042a75296a2635042549150915490))).map Grid.toRows)
private def box35051_15_gram54_run0 : Option (Grid 11) := box35051_15_gram54_run0Rows.map Grid.ofRows
private theorem box35051_15_gram54_run0_eq : (box35051_15_gram53_left.bind (run row35051Orientation.signs 8 0x5042504142505240542042a75296a2635042549150915490)) = box35051_15_gram54_run0 := by decide +kernel

private def box35051_15_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram54_run0.bind (run row35051Orientation.signs 4 0x5042504142505240))).map Grid.toRows)
private def box35051_15_gram54_run8 : Option (Grid 11) := box35051_15_gram54_run8Rows.map Grid.ofRows
private theorem box35051_15_gram54_run8_eq : (box35051_15_gram54_run0.bind (run row35051Orientation.signs 4 0x5042504142505240)) = box35051_15_gram54_run8 := by decide +kernel

private theorem box35051_15_gram54_run : box35051_15_gram53_left.bind (run row35051Orientation.signs 12 0x5042504142505240542042a75296a2635042549150915490) = box35051_15_gram54_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x5042504142505240542042a75296a2635042549150915490 box35051_15_gram54_run0_eq (box35051_15_gram54_run8_eq)

def box35051_15_gram54 : Tree 11 := .close 12 0x5042504142505240542042a75296a2635042549150915490
private theorem box35051_15_gram54_checked : box35051_15_gram54.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram54_run (by decide +kernel)

private def box35051_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram53_right.bind (run row35051Orientation.signs 8 0x5240542042a7a2965296a695a98585919250))).map Grid.toRows)
private def box35051_15_gram55_run0 : Option (Grid 11) := box35051_15_gram55_run0Rows.map Grid.ofRows
private theorem box35051_15_gram55_run0_eq : (box35051_15_gram53_right.bind (run row35051Orientation.signs 8 0x5240542042a7a2965296a695a98585919250)) = box35051_15_gram55_run0 := by decide +kernel

private def box35051_15_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram55_run0.bind (run row35051Orientation.signs 1 0x5240))).map Grid.toRows)
private def box35051_15_gram55_run8 : Option (Grid 11) := box35051_15_gram55_run8Rows.map Grid.ofRows
private theorem box35051_15_gram55_run8_eq : (box35051_15_gram55_run0.bind (run row35051Orientation.signs 1 0x5240)) = box35051_15_gram55_run8 := by decide +kernel

private theorem box35051_15_gram55_run : box35051_15_gram53_right.bind (run row35051Orientation.signs 9 0x5240542042a7a2965296a695a98585919250) = box35051_15_gram55_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0x5240542042a7a2965296a695a98585919250 box35051_15_gram55_run0_eq (box35051_15_gram55_run8_eq)

def box35051_15_gram55 : Tree 11 := .close 9 0x5240542042a7a2965296a695a98585919250
private theorem box35051_15_gram55_checked : box35051_15_gram55.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram55_run (by decide +kernel)

def box35051_15_gram53 : Tree 11 := .split 38 0xa39842a7a695a263a980a48042505296a695a095a980925032505296a0955263a9809250a3985296a095a9809250a095a9858591809150915031403185938193a08354915391439180919031 5 9 (-113782511754559) box35051_15_gram54 box35051_15_gram55
private theorem box35051_15_gram53_checked : box35051_15_gram53.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram53_run box35051_15_gram53_left_eq box35051_15_gram53_right_eq box35051_15_gram54_checked box35051_15_gram55_checked

private def box35051_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram52_right.bind (run row35051Orientation.signs 7 0x809140318193a083439180919031))).map Grid.toRows)
private def box35051_15_gram56_run0 : Option (Grid 11) := box35051_15_gram56_run0Rows.map Grid.ofRows
private theorem box35051_15_gram56_run0_eq : (box35051_15_gram52_right.bind (run row35051Orientation.signs 7 0x809140318193a083439180919031)) = box35051_15_gram56_run0 := by decide +kernel

private theorem box35051_15_gram56_run : box35051_15_gram52_right.bind (run row35051Orientation.signs 7 0x809140318193a083439180919031) = box35051_15_gram56_run0 :=
  box35051_15_gram56_run0_eq

private def box35051_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram56_run0 0 0 5 9 (-113782511754559) false).map Grid.toRows)
private def box35051_15_gram56_left : Option (Grid 11) := box35051_15_gram56_leftRows.map Grid.ofRows
private theorem box35051_15_gram56_left_eq : splitChild? row35051Orientation.signs box35051_15_gram56_run0 0 0 5 9 (-113782511754559) false = box35051_15_gram56_left := by decide +kernel

private def box35051_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram56_run0 0 0 5 9 (-113782511754559) true).map Grid.toRows)
private def box35051_15_gram56_right : Option (Grid 11) := box35051_15_gram56_rightRows.map Grid.ofRows
private theorem box35051_15_gram56_right_eq : splitChild? row35051Orientation.signs box35051_15_gram56_run0 0 0 5 9 (-113782511754559) true = box35051_15_gram56_right := by decide +kernel

private def box35051_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram56_left.bind (run row35051Orientation.signs 3 0x869561958593))).map Grid.toRows)
private def box35051_15_gram57_run0 : Option (Grid 11) := box35051_15_gram57_run0Rows.map Grid.ofRows
private theorem box35051_15_gram57_run0_eq : (box35051_15_gram56_left.bind (run row35051Orientation.signs 3 0x869561958593)) = box35051_15_gram57_run0 := by decide +kernel

private theorem box35051_15_gram57_run : box35051_15_gram56_left.bind (run row35051Orientation.signs 3 0x869561958593) = box35051_15_gram57_run0 :=
  box35051_15_gram57_run0_eq

private def box35051_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram57_run0 0 0 1 9 (86298978069485) false).map Grid.toRows)
private def box35051_15_gram57_left : Option (Grid 11) := box35051_15_gram57_leftRows.map Grid.ofRows
private theorem box35051_15_gram57_left_eq : splitChild? row35051Orientation.signs box35051_15_gram57_run0 0 0 1 9 (86298978069485) false = box35051_15_gram57_left := by decide +kernel

private def box35051_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram57_run0 0 0 1 9 (86298978069485) true).map Grid.toRows)
private def box35051_15_gram57_right : Option (Grid 11) := box35051_15_gram57_rightRows.map Grid.ofRows
private theorem box35051_15_gram57_right_eq : splitChild? row35051Orientation.signs box35051_15_gram57_run0 0 0 1 9 (86298978069485) true = box35051_15_gram57_right := by decide +kernel

private def box35051_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram57_left.bind (run row35051Orientation.signs 8 0x52632180823032108261218082303210a381826121808091826140312180823084938193a08386915491439180919031))).map Grid.toRows)
private def box35051_15_gram58_run0 : Option (Grid 11) := box35051_15_gram58_run0Rows.map Grid.ofRows
private theorem box35051_15_gram58_run0_eq : (box35051_15_gram57_left.bind (run row35051Orientation.signs 8 0x52632180823032108261218082303210a381826121808091826140312180823084938193a08386915491439180919031)) = box35051_15_gram58_run0 := by decide +kernel

private def box35051_15_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram58_run0.bind (run row35051Orientation.signs 8 0x52632180823032108261218082303210a3818261218080918261403121808230))).map Grid.toRows)
private def box35051_15_gram58_run8 : Option (Grid 11) := box35051_15_gram58_run8Rows.map Grid.ofRows
private theorem box35051_15_gram58_run8_eq : (box35051_15_gram58_run0.bind (run row35051Orientation.signs 8 0x52632180823032108261218082303210a3818261218080918261403121808230)) = box35051_15_gram58_run8 := by decide +kernel

private def box35051_15_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram58_run8.bind (run row35051Orientation.signs 8 0x52632180823032108261218082303210))).map Grid.toRows)
private def box35051_15_gram58_run16 : Option (Grid 11) := box35051_15_gram58_run16Rows.map Grid.ofRows
private theorem box35051_15_gram58_run16_eq : (box35051_15_gram58_run8.bind (run row35051Orientation.signs 8 0x52632180823032108261218082303210)) = box35051_15_gram58_run16 := by decide +kernel

private theorem box35051_15_gram58_run : box35051_15_gram57_left.bind (run row35051Orientation.signs 24 0x52632180823032108261218082303210a381826121808091826140312180823084938193a08386915491439180919031) = box35051_15_gram58_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x52632180823032108261218082303210a381826121808091826140312180823084938193a08386915491439180919031 box35051_15_gram58_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x52632180823032108261218082303210a3818261218080918261403121808230 box35051_15_gram58_run8_eq (box35051_15_gram58_run16_eq))

private def box35051_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram58_run16 0 0 5 9 (-119827169616121) false).map Grid.toRows)
private def box35051_15_gram58_left : Option (Grid 11) := box35051_15_gram58_leftRows.map Grid.ofRows
private theorem box35051_15_gram58_left_eq : splitChild? row35051Orientation.signs box35051_15_gram58_run16 0 0 5 9 (-119827169616121) false = box35051_15_gram58_left := by decide +kernel

private def box35051_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram58_run16 0 0 5 9 (-119827169616121) true).map Grid.toRows)
private def box35051_15_gram58_right : Option (Grid 11) := box35051_15_gram58_rightRows.map Grid.ofRows
private theorem box35051_15_gram58_right_eq : splitChild? row35051Orientation.signs box35051_15_gram58_run16 0 0 5 9 (-119827169616121) true = box35051_15_gram58_right := by decide +kernel

private def box35051_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram58_left.bind (run row35051Orientation.signs 8 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051a48032803210a386a186a695a09586918261a980218082303210869563956195a095a985859385915091218082303210))).map Grid.toRows)
private def box35051_15_gram59_run0 : Option (Grid 11) := box35051_15_gram59_run0Rows.map Grid.ofRows
private theorem box35051_15_gram59_run0_eq : (box35051_15_gram58_left.bind (run row35051Orientation.signs 8 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051a48032803210a386a186a695a09586918261a980218082303210869563956195a095a985859385915091218082303210)) = box35051_15_gram59_run0 := by decide +kernel

private def box35051_15_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram59_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051a48032803210a386a186a695a09586918261a980218082303210869563956195))).map Grid.toRows)
private def box35051_15_gram59_run8 : Option (Grid 11) := box35051_15_gram59_run8Rows.map Grid.ofRows
private theorem box35051_15_gram59_run8_eq : (box35051_15_gram59_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051a48032803210a386a186a695a09586918261a980218082303210869563956195)) = box35051_15_gram59_run8 := by decide +kernel

private def box35051_15_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram59_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051a48032803210a386a186a695a0958691))).map Grid.toRows)
private def box35051_15_gram59_run16 : Option (Grid 11) := box35051_15_gram59_run16Rows.map Grid.ofRows
private theorem box35051_15_gram59_run16_eq : (box35051_15_gram59_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051a48032803210a386a186a695a0958691)) = box35051_15_gram59_run16 := by decide +kernel

private def box35051_15_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram59_run16.bind (run row35051Orientation.signs 8 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051))).map Grid.toRows)
private def box35051_15_gram59_run24 : Option (Grid 11) := box35051_15_gram59_run24Rows.map Grid.ofRows
private theorem box35051_15_gram59_run24_eq : (box35051_15_gram59_run16.bind (run row35051Orientation.signs 8 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051)) = box35051_15_gram59_run24 := by decide +kernel

private def box35051_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram59_run24.bind (run row35051Orientation.signs 8 0x32404230321042a7a29552633291928192315290))).map Grid.toRows)
private def box35051_15_gram59_run32 : Option (Grid 11) := box35051_15_gram59_run32Rows.map Grid.ofRows
private theorem box35051_15_gram59_run32_eq : (box35051_15_gram59_run24.bind (run row35051Orientation.signs 8 0x32404230321042a7a29552633291928192315290)) = box35051_15_gram59_run32 := by decide +kernel

private def box35051_15_gram59_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram59_run32.bind (run row35051Orientation.signs 2 0x32404230))).map Grid.toRows)
private def box35051_15_gram59_run40 : Option (Grid 11) := box35051_15_gram59_run40Rows.map Grid.ofRows
private theorem box35051_15_gram59_run40_eq : (box35051_15_gram59_run32.bind (run row35051Orientation.signs 2 0x32404230)) = box35051_15_gram59_run40 := by decide +kernel

private theorem box35051_15_gram59_run : box35051_15_gram58_left.bind (run row35051Orientation.signs 42 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051a48032803210a386a186a695a09586918261a980218082303210869563956195a095a985859385915091218082303210) = box35051_15_gram59_run40 :=
  run_from_eq row35051Orientation.signs 8 34 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051a48032803210a386a186a695a09586918261a980218082303210869563956195a095a985859385915091218082303210 box35051_15_gram59_run0_eq (run_from_eq row35051Orientation.signs 8 26 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051a48032803210a386a186a695a09586918261a980218082303210869563956195 box35051_15_gram59_run8_eq (run_from_eq row35051Orientation.signs 8 18 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051a48032803210a386a186a695a0958691 box35051_15_gram59_run16_eq (run_from_eq row35051Orientation.signs 8 10 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051 box35051_15_gram59_run24_eq (run_from_eq row35051Orientation.signs 8 2 0x32404230321042a7a29552633291928192315290 box35051_15_gram59_run32_eq (box35051_15_gram59_run40_eq)))))

def box35051_15_gram59 : Tree 11 := .close 42 0x32404230321042a7a295526332919281923152902190a980a4809280824042a7a263a051a48032803210a386a186a695a09586918261a980218082303210869563956195a095a985859385915091218082303210
private theorem box35051_15_gram59_checked : box35051_15_gram59.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram59_run (by decide +kernel)

private def box35051_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram58_right.bind (run row35051Orientation.signs 8 0xa472a490a2904290a9809280824042a7a295a095a985a485859354935263925385915391509192813210))).map Grid.toRows)
private def box35051_15_gram60_run0 : Option (Grid 11) := box35051_15_gram60_run0Rows.map Grid.ofRows
private theorem box35051_15_gram60_run0_eq : (box35051_15_gram58_right.bind (run row35051Orientation.signs 8 0xa472a490a2904290a9809280824042a7a295a095a985a485859354935263925385915391509192813210)) = box35051_15_gram60_run0 := by decide +kernel

private def box35051_15_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram60_run0.bind (run row35051Orientation.signs 8 0xa472a490a2904290a9809280824042a7a295a095a985a4858593))).map Grid.toRows)
private def box35051_15_gram60_run8 : Option (Grid 11) := box35051_15_gram60_run8Rows.map Grid.ofRows
private theorem box35051_15_gram60_run8_eq : (box35051_15_gram60_run0.bind (run row35051Orientation.signs 8 0xa472a490a2904290a9809280824042a7a295a095a985a4858593)) = box35051_15_gram60_run8 := by decide +kernel

private def box35051_15_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram60_run8.bind (run row35051Orientation.signs 5 0xa472a490a2904290a980))).map Grid.toRows)
private def box35051_15_gram60_run16 : Option (Grid 11) := box35051_15_gram60_run16Rows.map Grid.ofRows
private theorem box35051_15_gram60_run16_eq : (box35051_15_gram60_run8.bind (run row35051Orientation.signs 5 0xa472a490a2904290a980)) = box35051_15_gram60_run16 := by decide +kernel

private theorem box35051_15_gram60_run : box35051_15_gram58_right.bind (run row35051Orientation.signs 21 0xa472a490a2904290a9809280824042a7a295a095a985a485859354935263925385915391509192813210) = box35051_15_gram60_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0xa472a490a2904290a9809280824042a7a295a095a985a485859354935263925385915391509192813210 box35051_15_gram60_run0_eq (run_from_eq row35051Orientation.signs 8 5 0xa472a490a2904290a9809280824042a7a295a095a985a4858593 box35051_15_gram60_run8_eq (box35051_15_gram60_run16_eq))

def box35051_15_gram60 : Tree 11 := .close 21 0xa472a490a2904290a9809280824042a7a295a095a985a485859354935263925385915391509192813210
private theorem box35051_15_gram60_checked : box35051_15_gram60.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram60_run (by decide +kernel)

def box35051_15_gram58 : Tree 11 := .split 24 0x52632180823032108261218082303210a381826121808091826140312180823084938193a08386915491439180919031 5 9 (-119827169616121) box35051_15_gram59 box35051_15_gram60
private theorem box35051_15_gram58_checked : box35051_15_gram58.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram58_run box35051_15_gram58_left_eq box35051_15_gram58_right_eq box35051_15_gram59_checked box35051_15_gram60_checked

private def box35051_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram57_right.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180a386a186a695a98386918091a3818261403121808230a186a69586956195849381938691859143918291809150919031))).map Grid.toRows)
private def box35051_15_gram61_run0 : Option (Grid 11) := box35051_15_gram61_run0Rows.map Grid.ofRows
private theorem box35051_15_gram61_run0_eq : (box35051_15_gram57_right.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180a386a186a695a98386918091a3818261403121808230a186a69586956195849381938691859143918291809150919031)) = box35051_15_gram61_run0 := by decide +kernel

private def box35051_15_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram61_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180a386a186a695a98386918091a3818261403121808230a186a695869561958493))).map Grid.toRows)
private def box35051_15_gram61_run8 : Option (Grid 11) := box35051_15_gram61_run8Rows.map Grid.ofRows
private theorem box35051_15_gram61_run8_eq : (box35051_15_gram61_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180a386a186a695a98386918091a3818261403121808230a186a695869561958493)) = box35051_15_gram61_run8 := by decide +kernel

private def box35051_15_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram61_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180a386a186a695a98386918091a3818261))).map Grid.toRows)
private def box35051_15_gram61_run16 : Option (Grid 11) := box35051_15_gram61_run16Rows.map Grid.ofRows
private theorem box35051_15_gram61_run16_eq : (box35051_15_gram61_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180a386a186a695a98386918091a3818261)) = box35051_15_gram61_run16 := by decide +kernel

private def box35051_15_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram61_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180))).map Grid.toRows)
private def box35051_15_gram61_run24 : Option (Grid 11) := box35051_15_gram61_run24Rows.map Grid.ofRows
private theorem box35051_15_gram61_run24_eq : (box35051_15_gram61_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180)) = box35051_15_gram61_run24 := by decide +kernel

private def box35051_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram61_run24.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980))).map Grid.toRows)
private def box35051_15_gram61_run32 : Option (Grid 11) := box35051_15_gram61_run32Rows.map Grid.ofRows
private theorem box35051_15_gram61_run32_eq : (box35051_15_gram61_run24.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980)) = box35051_15_gram61_run32 := by decide +kernel

private def box35051_15_gram61_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram61_run32.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280))).map Grid.toRows)
private def box35051_15_gram61_run40 : Option (Grid 11) := box35051_15_gram61_run40Rows.map Grid.ofRows
private theorem box35051_15_gram61_run40_eq : (box35051_15_gram61_run32.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a48042803280)) = box35051_15_gram61_run40 := by decide +kernel

private def box35051_15_gram61_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram61_run40.bind (run row35051Orientation.signs 1 0x3280))).map Grid.toRows)
private def box35051_15_gram61_run48 : Option (Grid 11) := box35051_15_gram61_run48Rows.map Grid.ofRows
private theorem box35051_15_gram61_run48_eq : (box35051_15_gram61_run40.bind (run row35051Orientation.signs 1 0x3280)) = box35051_15_gram61_run48 := by decide +kernel

private theorem box35051_15_gram61_run : box35051_15_gram57_right.bind (run row35051Orientation.signs 49 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180a386a186a695a98386918091a3818261403121808230a186a69586956195849381938691859143918291809150919031) = box35051_15_gram61_run48 :=
  run_from_eq row35051Orientation.signs 8 41 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180a386a186a695a98386918091a3818261403121808230a186a69586956195849381938691859143918291809150919031 box35051_15_gram61_run0_eq (run_from_eq row35051Orientation.signs 8 33 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180a386a186a695a98386918091a3818261403121808230a186a695869561958493 box35051_15_gram61_run8_eq (run_from_eq row35051Orientation.signs 8 25 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180a386a186a695a98386918091a3818261 box35051_15_gram61_run16_eq (run_from_eq row35051Orientation.signs 8 17 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180 box35051_15_gram61_run24_eq (run_from_eq row35051Orientation.signs 8 9 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980 box35051_15_gram61_run32_eq (run_from_eq row35051Orientation.signs 8 1 0x328082403240321042a7a263a48042803280 box35051_15_gram61_run40_eq (box35051_15_gram61_run48_eq))))))

def box35051_15_gram61 : Tree 11 := .close 49 0x328082403240321042a7a263a48042803280218082303210a386a695a0958261a980218082303210a095a9838261a0512180a386a186a695a98386918091a3818261403121808230a186a69586956195849381938691859143918291809150919031
private theorem box35051_15_gram61_checked : box35051_15_gram61.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram61_run (by decide +kernel)

def box35051_15_gram57 : Tree 11 := .split 3 0x869561958593 1 9 (86298978069485) box35051_15_gram58 box35051_15_gram61
private theorem box35051_15_gram57_checked : box35051_15_gram57.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram57_run box35051_15_gram57_left_eq box35051_15_gram57_right_eq box35051_15_gram58_checked box35051_15_gram61_checked

private def box35051_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram56_right.bind (run row35051Orientation.signs 8 0x5240542042a75296a2635490a480925042503250a398a695a095a98552638591509150316395859354935391))).map Grid.toRows)
private def box35051_15_gram62_run0 : Option (Grid 11) := box35051_15_gram62_run0Rows.map Grid.ofRows
private theorem box35051_15_gram62_run0_eq : (box35051_15_gram56_right.bind (run row35051Orientation.signs 8 0x5240542042a75296a2635490a480925042503250a398a695a095a98552638591509150316395859354935391)) = box35051_15_gram62_run0 := by decide +kernel

private def box35051_15_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram62_run0.bind (run row35051Orientation.signs 8 0x5240542042a75296a2635490a480925042503250a398a695a095a985))).map Grid.toRows)
private def box35051_15_gram62_run8 : Option (Grid 11) := box35051_15_gram62_run8Rows.map Grid.ofRows
private theorem box35051_15_gram62_run8_eq : (box35051_15_gram62_run0.bind (run row35051Orientation.signs 8 0x5240542042a75296a2635490a480925042503250a398a695a095a985)) = box35051_15_gram62_run8 := by decide +kernel

private def box35051_15_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram62_run8.bind (run row35051Orientation.signs 6 0x5240542042a75296a2635490))).map Grid.toRows)
private def box35051_15_gram62_run16 : Option (Grid 11) := box35051_15_gram62_run16Rows.map Grid.ofRows
private theorem box35051_15_gram62_run16_eq : (box35051_15_gram62_run8.bind (run row35051Orientation.signs 6 0x5240542042a75296a2635490)) = box35051_15_gram62_run16 := by decide +kernel

private theorem box35051_15_gram62_run : box35051_15_gram56_right.bind (run row35051Orientation.signs 22 0x5240542042a75296a2635490a480925042503250a398a695a095a98552638591509150316395859354935391) = box35051_15_gram62_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x5240542042a75296a2635490a480925042503250a398a695a095a98552638591509150316395859354935391 box35051_15_gram62_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x5240542042a75296a2635490a480925042503250a398a695a095a985 box35051_15_gram62_run8_eq (box35051_15_gram62_run16_eq))

def box35051_15_gram62 : Tree 11 := .close 22 0x5240542042a75296a2635490a480925042503250a398a695a095a98552638591509150316395859354935391
private theorem box35051_15_gram62_checked : box35051_15_gram62.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram62_run (by decide +kernel)

def box35051_15_gram56 : Tree 11 := .split 7 0x809140318193a083439180919031 5 9 (-113782511754559) box35051_15_gram57 box35051_15_gram62
private theorem box35051_15_gram56_checked : box35051_15_gram56.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram56_run box35051_15_gram56_left_eq box35051_15_gram56_right_eq box35051_15_gram57_checked box35051_15_gram62_checked

def box35051_15_gram52 : Tree 11 := .split 0 0x0 1 9 (79215745320995) box35051_15_gram53 box35051_15_gram56
private theorem box35051_15_gram52_checked : box35051_15_gram52.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram52_run box35051_15_gram52_left_eq box35051_15_gram52_right_eq box35051_15_gram53_checked box35051_15_gram56_checked

def box35051_15_gram36 : Tree 11 := .split 0 0x0 5 9 (-125871827477683) box35051_15_gram37 box35051_15_gram52
private theorem box35051_15_gram36_checked : box35051_15_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram36_run box35051_15_gram36_left_eq box35051_15_gram36_right_eq box35051_15_gram37_checked box35051_15_gram52_checked

def box35051_15_gram10 : Tree 11 := .split 0 0x0 1 9 (65049279824015) box35051_15_gram11 box35051_15_gram36
private theorem box35051_15_gram10_checked : box35051_15_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram10_run box35051_15_gram10_left_eq box35051_15_gram10_right_eq box35051_15_gram11_checked box35051_15_gram36_checked

def box35051_15_gram2 : Tree 11 := .split 0 0x0 5 9 (-150050458923931) box35051_15_gram3 box35051_15_gram10
private theorem box35051_15_gram2_checked : box35051_15_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram2_run box35051_15_gram2_left_eq box35051_15_gram2_right_eq box35051_15_gram3_checked box35051_15_gram10_checked

private theorem box35051_15_gram63_run : box35051_15_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram1_right

private def box35051_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram1_right 0 0 5 9 (-130925966132048) false).map Grid.toRows)
private def box35051_15_gram63_left : Option (Grid 11) := box35051_15_gram63_leftRows.map Grid.ofRows
private theorem box35051_15_gram63_left_eq : splitChild? row35051Orientation.signs box35051_15_gram1_right 0 0 5 9 (-130925966132048) false = box35051_15_gram63_left := by decide +kernel

private def box35051_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram1_right 0 0 5 9 (-130925966132048) true).map Grid.toRows)
private def box35051_15_gram63_right : Option (Grid 11) := box35051_15_gram63_rightRows.map Grid.ofRows
private theorem box35051_15_gram63_right_eq : splitChild? row35051Orientation.signs box35051_15_gram1_right 0 0 5 9 (-130925966132048) true = box35051_15_gram63_right := by decide +kernel

private def box35051_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram63_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_15_gram64_run0 : Option (Grid 11) := box35051_15_gram64_run0Rows.map Grid.ofRows
private theorem box35051_15_gram64_run0_eq : (box35051_15_gram63_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_15_gram64_run0 := by decide +kernel

private theorem box35051_15_gram64_run : box35051_15_gram63_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_15_gram64_run0 :=
  box35051_15_gram64_run0_eq

def box35051_15_gram64 : Tree 11 := .close 1 0x9051
private theorem box35051_15_gram64_checked : box35051_15_gram64.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram64_run (by decide +kernel)

private theorem box35051_15_gram65_run : box35051_15_gram63_right.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram63_right :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram63_right

private def box35051_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram63_right 0 0 1 9 (121715141811935) false).map Grid.toRows)
private def box35051_15_gram65_left : Option (Grid 11) := box35051_15_gram65_leftRows.map Grid.ofRows
private theorem box35051_15_gram65_left_eq : splitChild? row35051Orientation.signs box35051_15_gram63_right 0 0 1 9 (121715141811935) false = box35051_15_gram65_left := by decide +kernel

private def box35051_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram63_right 0 0 1 9 (121715141811935) true).map Grid.toRows)
private def box35051_15_gram65_right : Option (Grid 11) := box35051_15_gram65_rightRows.map Grid.ofRows
private theorem box35051_15_gram65_right_eq : splitChild? row35051Orientation.signs box35051_15_gram63_right 0 0 1 9 (121715141811935) true = box35051_15_gram65_right := by decide +kernel

private def box35051_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram65_left.bind (run row35051Orientation.signs 3 0x403181934391))).map Grid.toRows)
private def box35051_15_gram66_run0 : Option (Grid 11) := box35051_15_gram66_run0Rows.map Grid.ofRows
private theorem box35051_15_gram66_run0_eq : (box35051_15_gram65_left.bind (run row35051Orientation.signs 3 0x403181934391)) = box35051_15_gram66_run0 := by decide +kernel

private theorem box35051_15_gram66_run : box35051_15_gram65_left.bind (run row35051Orientation.signs 3 0x403181934391) = box35051_15_gram66_run0 :=
  box35051_15_gram66_run0_eq

private def box35051_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram66_run0 0 0 5 9 (-116309581081741) false).map Grid.toRows)
private def box35051_15_gram66_left : Option (Grid 11) := box35051_15_gram66_leftRows.map Grid.ofRows
private theorem box35051_15_gram66_left_eq : splitChild? row35051Orientation.signs box35051_15_gram66_run0 0 0 5 9 (-116309581081741) false = box35051_15_gram66_left := by decide +kernel

private def box35051_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram66_run0 0 0 5 9 (-116309581081741) true).map Grid.toRows)
private def box35051_15_gram66_right : Option (Grid 11) := box35051_15_gram66_rightRows.map Grid.ofRows
private theorem box35051_15_gram66_right_eq : splitChild? row35051Orientation.signs box35051_15_gram66_run0 0 0 5 9 (-116309581081741) true = box35051_15_gram66_right := by decide +kernel

private def box35051_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram66_left.bind (run row35051Orientation.signs 2 0xa3986195))).map Grid.toRows)
private def box35051_15_gram67_run0 : Option (Grid 11) := box35051_15_gram67_run0Rows.map Grid.ofRows
private theorem box35051_15_gram67_run0_eq : (box35051_15_gram66_left.bind (run row35051Orientation.signs 2 0xa3986195)) = box35051_15_gram67_run0 := by decide +kernel

private theorem box35051_15_gram67_run : box35051_15_gram66_left.bind (run row35051Orientation.signs 2 0xa3986195) = box35051_15_gram67_run0 :=
  box35051_15_gram67_run0_eq

private def box35051_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram67_run0 0 0 1 9 (107548676314955) false).map Grid.toRows)
private def box35051_15_gram67_left : Option (Grid 11) := box35051_15_gram67_leftRows.map Grid.ofRows
private theorem box35051_15_gram67_left_eq : splitChild? row35051Orientation.signs box35051_15_gram67_run0 0 0 1 9 (107548676314955) false = box35051_15_gram67_left := by decide +kernel

private def box35051_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram67_run0 0 0 1 9 (107548676314955) true).map Grid.toRows)
private def box35051_15_gram67_right : Option (Grid 11) := box35051_15_gram67_rightRows.map Grid.ofRows
private theorem box35051_15_gram67_right_eq : splitChild? row35051Orientation.signs box35051_15_gram67_run0 0 0 1 9 (107548676314955) true = box35051_15_gram67_right := by decide +kernel

private def box35051_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram67_left.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a6538691809192818261534164315431403121608230a386a6956195a9856094819364538691859154914391809150919031))).map Grid.toRows)
private def box35051_15_gram68_run0 : Option (Grid 11) := box35051_15_gram68_run0Rows.map Grid.ofRows
private theorem box35051_15_gram68_run0_eq : (box35051_15_gram67_left.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a6538691809192818261534164315431403121608230a386a6956195a9856094819364538691859154914391809150919031)) = box35051_15_gram68_run0 := by decide +kernel

private def box35051_15_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram68_run0.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a6538691809192818261534164315431403121608230a386a6956195a98560948193))).map Grid.toRows)
private def box35051_15_gram68_run8 : Option (Grid 11) := box35051_15_gram68_run8Rows.map Grid.ofRows
private theorem box35051_15_gram68_run8_eq : (box35051_15_gram68_run0.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a6538691809192818261534164315431403121608230a386a6956195a98560948193)) = box35051_15_gram68_run8 := by decide +kernel

private def box35051_15_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram68_run8.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a65386918091928182615341643154314031))).map Grid.toRows)
private def box35051_15_gram68_run16 : Option (Grid 11) := box35051_15_gram68_run16Rows.map Grid.ofRows
private theorem box35051_15_gram68_run16_eq : (box35051_15_gram68_run8.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a65386918091928182615341643154314031)) = box35051_15_gram68_run16 := by decide +kernel

private def box35051_15_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram68_run16.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a653))).map Grid.toRows)
private def box35051_15_gram68_run24 : Option (Grid 11) := box35051_15_gram68_run24Rows.map Grid.ofRows
private theorem box35051_15_gram68_run24_eq : (box35051_15_gram68_run16.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a653)) = box35051_15_gram68_run24 := by decide +kernel

private def box35051_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram68_run24.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190))).map Grid.toRows)
private def box35051_15_gram68_run32 : Option (Grid 11) := box35051_15_gram68_run32Rows.map Grid.ofRows
private theorem box35051_15_gram68_run32_eq : (box35051_15_gram68_run24.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190)) = box35051_15_gram68_run32 := by decide +kernel

private def box35051_15_gram68_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram68_run32.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291))).map Grid.toRows)
private def box35051_15_gram68_run40 : Option (Grid 11) := box35051_15_gram68_run40Rows.map Grid.ofRows
private theorem box35051_15_gram68_run40_eq : (box35051_15_gram68_run32.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291)) = box35051_15_gram68_run40 := by decide +kernel

private def box35051_15_gram68_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram68_run40.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a263709270629742))).map Grid.toRows)
private def box35051_15_gram68_run48 : Option (Grid 11) := box35051_15_gram68_run48Rows.map Grid.ofRows
private theorem box35051_15_gram68_run48_eq : (box35051_15_gram68_run40.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740924042a75296a274a263709270629742)) = box35051_15_gram68_run48 := by decide +kernel

private def box35051_15_gram68_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram68_run48.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740))).map Grid.toRows)
private def box35051_15_gram68_run56 : Option (Grid 11) := box35051_15_gram68_run56Rows.map Grid.ofRows
private theorem box35051_15_gram68_run56_eq : (box35051_15_gram68_run48.bind (run row35051Orientation.signs 8 0xa074a0547092a472a251429021909740)) = box35051_15_gram68_run56 := by decide +kernel

private theorem box35051_15_gram68_run : box35051_15_gram67_left.bind (run row35051Orientation.signs 64 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a6538691809192818261534164315431403121608230a386a6956195a9856094819364538691859154914391809150919031) = box35051_15_gram68_run56 :=
  run_from_eq row35051Orientation.signs 8 56 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a6538691809192818261534164315431403121608230a386a6956195a9856094819364538691859154914391809150919031 box35051_15_gram68_run0_eq (run_from_eq row35051Orientation.signs 8 48 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a6538691809192818261534164315431403121608230a386a6956195a98560948193 box35051_15_gram68_run8_eq (run_from_eq row35051Orientation.signs 8 40 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a65386918091928182615341643154314031 box35051_15_gram68_run16_eq (run_from_eq row35051Orientation.signs 8 32 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a653 box35051_15_gram68_run24_eq (run_from_eq row35051Orientation.signs 8 24 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190 box35051_15_gram68_run32_eq (run_from_eq row35051Orientation.signs 8 16 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291 box35051_15_gram68_run40_eq (run_from_eq row35051Orientation.signs 8 8 0xa074a0547092a472a251429021909740924042a75296a274a263709270629742 box35051_15_gram68_run48_eq (box35051_15_gram68_run56_eq)))))))

def box35051_15_gram68 : Tree 11 := .close 64 0xa074a0547092a472a251429021909740924042a75296a274a2637092706297427642923142312190321042a7a2633291923121903210a386a6959261a4902190a98092818261a0512190a186a983a6538691809192818261534164315431403121608230a386a6956195a9856094819364538691859154914391809150919031
private theorem box35051_15_gram68_checked : box35051_15_gram68.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram68_run (by decide +kernel)

private def box35051_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram67_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_15_gram69_run0 : Option (Grid 11) := box35051_15_gram69_run0Rows.map Grid.ofRows
private theorem box35051_15_gram69_run0_eq : (box35051_15_gram67_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_15_gram69_run0 := by decide +kernel

private theorem box35051_15_gram69_run : box35051_15_gram67_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_15_gram69_run0 :=
  box35051_15_gram69_run0_eq

def box35051_15_gram69 : Tree 11 := .close 1 0x9051
private theorem box35051_15_gram69_checked : box35051_15_gram69.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram69_run (by decide +kernel)

def box35051_15_gram67 : Tree 11 := .split 2 0xa3986195 1 9 (107548676314955) box35051_15_gram68 box35051_15_gram69
private theorem box35051_15_gram67_checked : box35051_15_gram67.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram67_run box35051_15_gram67_left_eq box35051_15_gram67_right_eq box35051_15_gram68_checked box35051_15_gram69_checked

private theorem box35051_15_gram70_run : box35051_15_gram66_right.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram66_right :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram66_right

private def box35051_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram66_right 0 0 1 9 (107548676314955) false).map Grid.toRows)
private def box35051_15_gram70_left : Option (Grid 11) := box35051_15_gram70_leftRows.map Grid.ofRows
private theorem box35051_15_gram70_left_eq : splitChild? row35051Orientation.signs box35051_15_gram66_right 0 0 1 9 (107548676314955) false = box35051_15_gram70_left := by decide +kernel

private def box35051_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram66_right 0 0 1 9 (107548676314955) true).map Grid.toRows)
private def box35051_15_gram70_right : Option (Grid 11) := box35051_15_gram70_rightRows.map Grid.ofRows
private theorem box35051_15_gram70_right_eq : splitChild? row35051Orientation.signs box35051_15_gram66_right 0 0 1 9 (107548676314955) true = box35051_15_gram70_right := by decide +kernel

private def box35051_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram70_left.bind (run row35051Orientation.signs 7 0x40318193a0838491439180919031))).map Grid.toRows)
private def box35051_15_gram71_run0 : Option (Grid 11) := box35051_15_gram71_run0Rows.map Grid.ofRows
private theorem box35051_15_gram71_run0_eq : (box35051_15_gram70_left.bind (run row35051Orientation.signs 7 0x40318193a0838491439180919031)) = box35051_15_gram71_run0 := by decide +kernel

private theorem box35051_15_gram71_run : box35051_15_gram70_left.bind (run row35051Orientation.signs 7 0x40318193a0838491439180919031) = box35051_15_gram71_run0 :=
  box35051_15_gram71_run0_eq

private def box35051_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram71_run0 0 0 5 9 (-109001388556588) false).map Grid.toRows)
private def box35051_15_gram71_left : Option (Grid 11) := box35051_15_gram71_leftRows.map Grid.ofRows
private theorem box35051_15_gram71_left_eq : splitChild? row35051Orientation.signs box35051_15_gram71_run0 0 0 5 9 (-109001388556588) false = box35051_15_gram71_left := by decide +kernel

private def box35051_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram71_run0 0 0 5 9 (-109001388556588) true).map Grid.toRows)
private def box35051_15_gram71_right : Option (Grid 11) := box35051_15_gram71_rightRows.map Grid.ofRows
private theorem box35051_15_gram71_right_eq : splitChild? row35051Orientation.signs box35051_15_gram71_run0 0 0 5 9 (-109001388556588) true = box35051_15_gram71_right := by decide +kernel

private def box35051_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram71_left.bind (run row35051Orientation.signs 8 0x6481a381a98086956195a095a98585935091))).map Grid.toRows)
private def box35051_15_gram72_run0 : Option (Grid 11) := box35051_15_gram72_run0Rows.map Grid.ofRows
private theorem box35051_15_gram72_run0_eq : (box35051_15_gram71_left.bind (run row35051Orientation.signs 8 0x6481a381a98086956195a095a98585935091)) = box35051_15_gram72_run0 := by decide +kernel

private def box35051_15_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram72_run0.bind (run row35051Orientation.signs 1 0x6481))).map Grid.toRows)
private def box35051_15_gram72_run8 : Option (Grid 11) := box35051_15_gram72_run8Rows.map Grid.ofRows
private theorem box35051_15_gram72_run8_eq : (box35051_15_gram72_run0.bind (run row35051Orientation.signs 1 0x6481)) = box35051_15_gram72_run8 := by decide +kernel

private theorem box35051_15_gram72_run : box35051_15_gram71_left.bind (run row35051Orientation.signs 9 0x6481a381a98086956195a095a98585935091) = box35051_15_gram72_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0x6481a381a98086956195a095a98585935091 box35051_15_gram72_run0_eq (box35051_15_gram72_run8_eq)

private def box35051_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram72_run8 0 0 1 9 (100465443566465) false).map Grid.toRows)
private def box35051_15_gram72_left : Option (Grid 11) := box35051_15_gram72_leftRows.map Grid.ofRows
private theorem box35051_15_gram72_left_eq : splitChild? row35051Orientation.signs box35051_15_gram72_run8 0 0 1 9 (100465443566465) false = box35051_15_gram72_left := by decide +kernel

private def box35051_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram72_run8 0 0 1 9 (100465443566465) true).map Grid.toRows)
private def box35051_15_gram72_right : Option (Grid 11) := box35051_15_gram72_rightRows.map Grid.ofRows
private theorem box35051_15_gram72_right_eq : splitChild? row35051Orientation.signs box35051_15_gram72_run8 0 0 1 9 (100465443566465) true = box35051_15_gram72_right := by decide +kernel

private def box35051_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram72_left.bind (run row35051Orientation.signs 8 0x82408230321042a7a2633261a4908490a980218082303210a386a6956395a095a653869180918261534154314031a980216082306195a09560948193869154914391809150919031))).map Grid.toRows)
private def box35051_15_gram73_run0 : Option (Grid 11) := box35051_15_gram73_run0Rows.map Grid.ofRows
private theorem box35051_15_gram73_run0_eq : (box35051_15_gram72_left.bind (run row35051Orientation.signs 8 0x82408230321042a7a2633261a4908490a980218082303210a386a6956395a095a653869180918261534154314031a980216082306195a09560948193869154914391809150919031)) = box35051_15_gram73_run0 := by decide +kernel

private def box35051_15_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram73_run0.bind (run row35051Orientation.signs 8 0x82408230321042a7a2633261a4908490a980218082303210a386a6956395a095a653869180918261534154314031a980216082306195a095))).map Grid.toRows)
private def box35051_15_gram73_run8 : Option (Grid 11) := box35051_15_gram73_run8Rows.map Grid.ofRows
private theorem box35051_15_gram73_run8_eq : (box35051_15_gram73_run0.bind (run row35051Orientation.signs 8 0x82408230321042a7a2633261a4908490a980218082303210a386a6956395a095a653869180918261534154314031a980216082306195a095)) = box35051_15_gram73_run8 := by decide +kernel

private def box35051_15_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram73_run8.bind (run row35051Orientation.signs 8 0x82408230321042a7a2633261a4908490a980218082303210a386a6956395a095a653869180918261))).map Grid.toRows)
private def box35051_15_gram73_run16 : Option (Grid 11) := box35051_15_gram73_run16Rows.map Grid.ofRows
private theorem box35051_15_gram73_run16_eq : (box35051_15_gram73_run8.bind (run row35051Orientation.signs 8 0x82408230321042a7a2633261a4908490a980218082303210a386a6956395a095a653869180918261)) = box35051_15_gram73_run16 := by decide +kernel

private def box35051_15_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram73_run16.bind (run row35051Orientation.signs 8 0x82408230321042a7a2633261a4908490a980218082303210))).map Grid.toRows)
private def box35051_15_gram73_run24 : Option (Grid 11) := box35051_15_gram73_run24Rows.map Grid.ofRows
private theorem box35051_15_gram73_run24_eq : (box35051_15_gram73_run16.bind (run row35051Orientation.signs 8 0x82408230321042a7a2633261a4908490a980218082303210)) = box35051_15_gram73_run24 := by decide +kernel

private def box35051_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram73_run24.bind (run row35051Orientation.signs 4 0x82408230321042a7))).map Grid.toRows)
private def box35051_15_gram73_run32 : Option (Grid 11) := box35051_15_gram73_run32Rows.map Grid.ofRows
private theorem box35051_15_gram73_run32_eq : (box35051_15_gram73_run24.bind (run row35051Orientation.signs 4 0x82408230321042a7)) = box35051_15_gram73_run32 := by decide +kernel

private theorem box35051_15_gram73_run : box35051_15_gram72_left.bind (run row35051Orientation.signs 36 0x82408230321042a7a2633261a4908490a980218082303210a386a6956395a095a653869180918261534154314031a980216082306195a09560948193869154914391809150919031) = box35051_15_gram73_run32 :=
  run_from_eq row35051Orientation.signs 8 28 0x82408230321042a7a2633261a4908490a980218082303210a386a6956395a095a653869180918261534154314031a980216082306195a09560948193869154914391809150919031 box35051_15_gram73_run0_eq (run_from_eq row35051Orientation.signs 8 20 0x82408230321042a7a2633261a4908490a980218082303210a386a6956395a095a653869180918261534154314031a980216082306195a095 box35051_15_gram73_run8_eq (run_from_eq row35051Orientation.signs 8 12 0x82408230321042a7a2633261a4908490a980218082303210a386a6956395a095a653869180918261 box35051_15_gram73_run16_eq (run_from_eq row35051Orientation.signs 8 4 0x82408230321042a7a2633261a4908490a980218082303210 box35051_15_gram73_run24_eq (box35051_15_gram73_run32_eq))))

def box35051_15_gram73 : Tree 11 := .close 36 0x82408230321042a7a2633261a4908490a980218082303210a386a6956395a095a653869180918261534154314031a980216082306195a09560948193869154914391809150919031
private theorem box35051_15_gram73_checked : box35051_15_gram73.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram73_run (by decide +kernel)

private def box35051_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram72_right.bind (run row35051Orientation.signs 8 0x92404230321042a7a26392814281826132614031a4908490a98021608230a386a695869563956195a095a985609485938193859153914391809150919031))).map Grid.toRows)
private def box35051_15_gram74_run0 : Option (Grid 11) := box35051_15_gram74_run0Rows.map Grid.ofRows
private theorem box35051_15_gram74_run0_eq : (box35051_15_gram72_right.bind (run row35051Orientation.signs 8 0x92404230321042a7a26392814281826132614031a4908490a98021608230a386a695869563956195a095a985609485938193859153914391809150919031)) = box35051_15_gram74_run0 := by decide +kernel

private def box35051_15_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram74_run0.bind (run row35051Orientation.signs 8 0x92404230321042a7a26392814281826132614031a4908490a98021608230a386a695869563956195a095a9856094))).map Grid.toRows)
private def box35051_15_gram74_run8 : Option (Grid 11) := box35051_15_gram74_run8Rows.map Grid.ofRows
private theorem box35051_15_gram74_run8_eq : (box35051_15_gram74_run0.bind (run row35051Orientation.signs 8 0x92404230321042a7a26392814281826132614031a4908490a98021608230a386a695869563956195a095a9856094)) = box35051_15_gram74_run8 := by decide +kernel

private def box35051_15_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram74_run8.bind (run row35051Orientation.signs 8 0x92404230321042a7a26392814281826132614031a4908490a98021608230))).map Grid.toRows)
private def box35051_15_gram74_run16 : Option (Grid 11) := box35051_15_gram74_run16Rows.map Grid.ofRows
private theorem box35051_15_gram74_run16_eq : (box35051_15_gram74_run8.bind (run row35051Orientation.signs 8 0x92404230321042a7a26392814281826132614031a4908490a98021608230)) = box35051_15_gram74_run16 := by decide +kernel

private def box35051_15_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram74_run16.bind (run row35051Orientation.signs 7 0x92404230321042a7a26392814281))).map Grid.toRows)
private def box35051_15_gram74_run24 : Option (Grid 11) := box35051_15_gram74_run24Rows.map Grid.ofRows
private theorem box35051_15_gram74_run24_eq : (box35051_15_gram74_run16.bind (run row35051Orientation.signs 7 0x92404230321042a7a26392814281)) = box35051_15_gram74_run24 := by decide +kernel

private theorem box35051_15_gram74_run : box35051_15_gram72_right.bind (run row35051Orientation.signs 31 0x92404230321042a7a26392814281826132614031a4908490a98021608230a386a695869563956195a095a985609485938193859153914391809150919031) = box35051_15_gram74_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0x92404230321042a7a26392814281826132614031a4908490a98021608230a386a695869563956195a095a985609485938193859153914391809150919031 box35051_15_gram74_run0_eq (run_from_eq row35051Orientation.signs 8 15 0x92404230321042a7a26392814281826132614031a4908490a98021608230a386a695869563956195a095a9856094 box35051_15_gram74_run8_eq (run_from_eq row35051Orientation.signs 8 7 0x92404230321042a7a26392814281826132614031a4908490a98021608230 box35051_15_gram74_run16_eq (box35051_15_gram74_run24_eq)))

def box35051_15_gram74 : Tree 11 := .close 31 0x92404230321042a7a26392814281826132614031a4908490a98021608230a386a695869563956195a095a985609485938193859153914391809150919031
private theorem box35051_15_gram74_checked : box35051_15_gram74.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram74_run (by decide +kernel)

def box35051_15_gram72 : Tree 11 := .split 9 0x6481a381a98086956195a095a98585935091 1 9 (100465443566465) box35051_15_gram73 box35051_15_gram74
private theorem box35051_15_gram72_checked : box35051_15_gram72.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram72_run box35051_15_gram72_left_eq box35051_15_gram72_right_eq box35051_15_gram73_checked box35051_15_gram74_checked

private def box35051_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram71_right.bind (run row35051Orientation.signs 3 0x6395a9858593))).map Grid.toRows)
private def box35051_15_gram75_run0 : Option (Grid 11) := box35051_15_gram75_run0Rows.map Grid.ofRows
private theorem box35051_15_gram75_run0_eq : (box35051_15_gram71_right.bind (run row35051Orientation.signs 3 0x6395a9858593)) = box35051_15_gram75_run0 := by decide +kernel

private theorem box35051_15_gram75_run : box35051_15_gram71_right.bind (run row35051Orientation.signs 3 0x6395a9858593) = box35051_15_gram75_run0 :=
  box35051_15_gram75_run0_eq

private def box35051_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram75_run0 0 0 1 9 (100465443566465) false).map Grid.toRows)
private def box35051_15_gram75_left : Option (Grid 11) := box35051_15_gram75_leftRows.map Grid.ofRows
private theorem box35051_15_gram75_left_eq : splitChild? row35051Orientation.signs box35051_15_gram75_run0 0 0 1 9 (100465443566465) false = box35051_15_gram75_left := by decide +kernel

private def box35051_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram75_run0 0 0 1 9 (100465443566465) true).map Grid.toRows)
private def box35051_15_gram75_right : Option (Grid 11) := box35051_15_gram75_rightRows.map Grid.ofRows
private theorem box35051_15_gram75_right_eq : splitChild? row35051Orientation.signs box35051_15_gram75_run0 0 0 1 9 (100465443566465) true = box35051_15_gram75_right := by decide +kernel

private def box35051_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram75_left.bind (run row35051Orientation.signs 8 0x542042a7a2965296a69554914031a490a9809250a09552634391809150919031))).map Grid.toRows)
private def box35051_15_gram76_run0 : Option (Grid 11) := box35051_15_gram76_run0Rows.map Grid.ofRows
private theorem box35051_15_gram76_run0_eq : (box35051_15_gram75_left.bind (run row35051Orientation.signs 8 0x542042a7a2965296a69554914031a490a9809250a09552634391809150919031)) = box35051_15_gram76_run0 := by decide +kernel

private def box35051_15_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram76_run0.bind (run row35051Orientation.signs 8 0x542042a7a2965296a69554914031a490))).map Grid.toRows)
private def box35051_15_gram76_run8 : Option (Grid 11) := box35051_15_gram76_run8Rows.map Grid.ofRows
private theorem box35051_15_gram76_run8_eq : (box35051_15_gram76_run0.bind (run row35051Orientation.signs 8 0x542042a7a2965296a69554914031a490)) = box35051_15_gram76_run8 := by decide +kernel

private theorem box35051_15_gram76_run : box35051_15_gram75_left.bind (run row35051Orientation.signs 16 0x542042a7a2965296a69554914031a490a9809250a09552634391809150919031) = box35051_15_gram76_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x542042a7a2965296a69554914031a490a9809250a09552634391809150919031 box35051_15_gram76_run0_eq (box35051_15_gram76_run8_eq)

def box35051_15_gram76 : Tree 11 := .close 16 0x542042a7a2965296a69554914031a490a9809250a09552634391809150919031
private theorem box35051_15_gram76_checked : box35051_15_gram76.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram76_run (by decide +kernel)

private def box35051_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram75_right.bind (run row35051Orientation.signs 8 0x42a7a274a263a3813261a490a9804280218082303210a6956395a195a0958091826153414031a9802160823086956195a0956094849381936453549153914391809150919031))).map Grid.toRows)
private def box35051_15_gram77_run0 : Option (Grid 11) := box35051_15_gram77_run0Rows.map Grid.ofRows
private theorem box35051_15_gram77_run0_eq : (box35051_15_gram75_right.bind (run row35051Orientation.signs 8 0x42a7a274a263a3813261a490a9804280218082303210a6956395a195a0958091826153414031a9802160823086956195a0956094849381936453549153914391809150919031)) = box35051_15_gram77_run0 := by decide +kernel

private def box35051_15_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram77_run0.bind (run row35051Orientation.signs 8 0x42a7a274a263a3813261a490a9804280218082303210a6956395a195a0958091826153414031a9802160823086956195a09560948493))).map Grid.toRows)
private def box35051_15_gram77_run8 : Option (Grid 11) := box35051_15_gram77_run8Rows.map Grid.ofRows
private theorem box35051_15_gram77_run8_eq : (box35051_15_gram77_run0.bind (run row35051Orientation.signs 8 0x42a7a274a263a3813261a490a9804280218082303210a6956395a195a0958091826153414031a9802160823086956195a09560948493)) = box35051_15_gram77_run8 := by decide +kernel

private def box35051_15_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram77_run8.bind (run row35051Orientation.signs 8 0x42a7a274a263a3813261a490a9804280218082303210a6956395a195a0958091826153414031))).map Grid.toRows)
private def box35051_15_gram77_run16 : Option (Grid 11) := box35051_15_gram77_run16Rows.map Grid.ofRows
private theorem box35051_15_gram77_run16_eq : (box35051_15_gram77_run8.bind (run row35051Orientation.signs 8 0x42a7a274a263a3813261a490a9804280218082303210a6956395a195a0958091826153414031)) = box35051_15_gram77_run16 := by decide +kernel

private def box35051_15_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram77_run16.bind (run row35051Orientation.signs 8 0x42a7a274a263a3813261a490a9804280218082303210))).map Grid.toRows)
private def box35051_15_gram77_run24 : Option (Grid 11) := box35051_15_gram77_run24Rows.map Grid.ofRows
private theorem box35051_15_gram77_run24_eq : (box35051_15_gram77_run16.bind (run row35051Orientation.signs 8 0x42a7a274a263a3813261a490a9804280218082303210)) = box35051_15_gram77_run24 := by decide +kernel

private def box35051_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram77_run24.bind (run row35051Orientation.signs 3 0x42a7a274a263))).map Grid.toRows)
private def box35051_15_gram77_run32 : Option (Grid 11) := box35051_15_gram77_run32Rows.map Grid.ofRows
private theorem box35051_15_gram77_run32_eq : (box35051_15_gram77_run24.bind (run row35051Orientation.signs 3 0x42a7a274a263)) = box35051_15_gram77_run32 := by decide +kernel

private theorem box35051_15_gram77_run : box35051_15_gram75_right.bind (run row35051Orientation.signs 35 0x42a7a274a263a3813261a490a9804280218082303210a6956395a195a0958091826153414031a9802160823086956195a0956094849381936453549153914391809150919031) = box35051_15_gram77_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x42a7a274a263a3813261a490a9804280218082303210a6956395a195a0958091826153414031a9802160823086956195a0956094849381936453549153914391809150919031 box35051_15_gram77_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x42a7a274a263a3813261a490a9804280218082303210a6956395a195a0958091826153414031a9802160823086956195a09560948493 box35051_15_gram77_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x42a7a274a263a3813261a490a9804280218082303210a6956395a195a0958091826153414031 box35051_15_gram77_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x42a7a274a263a3813261a490a9804280218082303210 box35051_15_gram77_run24_eq (box35051_15_gram77_run32_eq))))

def box35051_15_gram77 : Tree 11 := .close 35 0x42a7a274a263a3813261a490a9804280218082303210a6956395a195a0958091826153414031a9802160823086956195a0956094849381936453549153914391809150919031
private theorem box35051_15_gram77_checked : box35051_15_gram77.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram75_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram77_run (by decide +kernel)

def box35051_15_gram75 : Tree 11 := .split 3 0x6395a9858593 1 9 (100465443566465) box35051_15_gram76 box35051_15_gram77
private theorem box35051_15_gram75_checked : box35051_15_gram75.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram71_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram75_run box35051_15_gram75_left_eq box35051_15_gram75_right_eq box35051_15_gram76_checked box35051_15_gram77_checked

def box35051_15_gram71 : Tree 11 := .split 7 0x40318193a0838491439180919031 5 9 (-109001388556588) box35051_15_gram72 box35051_15_gram75
private theorem box35051_15_gram71_checked : box35051_15_gram71.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram71_run box35051_15_gram71_left_eq box35051_15_gram71_right_eq box35051_15_gram72_checked box35051_15_gram75_checked

private def box35051_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram70_right.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a98021508695a095526332106395809153414031a980215052106195a095a985859384938193a083549153914391809150919031))).map Grid.toRows)
private def box35051_15_gram78_run0 : Option (Grid 11) := box35051_15_gram78_run0Rows.map Grid.ofRows
private theorem box35051_15_gram78_run0_eq : (box35051_15_gram70_right.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a98021508695a095526332106395809153414031a980215052106195a095a985859384938193a083549153914391809150919031)) = box35051_15_gram78_run0 := by decide +kernel

private def box35051_15_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram78_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a98021508695a095526332106395809153414031a980215052106195a095a98585938493))).map Grid.toRows)
private def box35051_15_gram78_run8 : Option (Grid 11) := box35051_15_gram78_run8Rows.map Grid.ofRows
private theorem box35051_15_gram78_run8_eq : (box35051_15_gram78_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a98021508695a095526332106395809153414031a980215052106195a095a98585938493)) = box35051_15_gram78_run8 := by decide +kernel

private def box35051_15_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram78_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a98021508695a095526332106395809153414031))).map Grid.toRows)
private def box35051_15_gram78_run16 : Option (Grid 11) := box35051_15_gram78_run16Rows.map Grid.ofRows
private theorem box35051_15_gram78_run16_eq : (box35051_15_gram78_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a98021508695a095526332106395809153414031)) = box35051_15_gram78_run16 := by decide +kernel

private def box35051_15_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram78_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a9802150))).map Grid.toRows)
private def box35051_15_gram78_run24 : Option (Grid 11) := box35051_15_gram78_run24Rows.map Grid.ofRows
private theorem box35051_15_gram78_run24_eq : (box35051_15_gram78_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a9802150)) = box35051_15_gram78_run24 := by decide +kernel

private def box35051_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram78_run24.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a38182613261a49082302130))).map Grid.toRows)
private def box35051_15_gram78_run32 : Option (Grid 11) := box35051_15_gram78_run32Rows.map Grid.ofRows
private theorem box35051_15_gram78_run32_eq : (box35051_15_gram78_run24.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a38182613261a49082302130)) = box35051_15_gram78_run32 := by decide +kernel

private def box35051_15_gram78_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram78_run32.bind (run row35051Orientation.signs 4 0x3280824032403210))).map Grid.toRows)
private def box35051_15_gram78_run40 : Option (Grid 11) := box35051_15_gram78_run40Rows.map Grid.ofRows
private theorem box35051_15_gram78_run40_eq : (box35051_15_gram78_run32.bind (run row35051Orientation.signs 4 0x3280824032403210)) = box35051_15_gram78_run40 := by decide +kernel

private theorem box35051_15_gram78_run : box35051_15_gram70_right.bind (run row35051Orientation.signs 44 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a98021508695a095526332106395809153414031a980215052106195a095a985859384938193a083549153914391809150919031) = box35051_15_gram78_run40 :=
  run_from_eq row35051Orientation.signs 8 36 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a98021508695a095526332106395809153414031a980215052106195a095a985859384938193a083549153914391809150919031 box35051_15_gram78_run0_eq (run_from_eq row35051Orientation.signs 8 28 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a98021508695a095526332106395809153414031a980215052106195a095a98585938493 box35051_15_gram78_run8_eq (run_from_eq row35051Orientation.signs 8 20 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a98021508695a095526332106395809153414031 box35051_15_gram78_run16_eq (run_from_eq row35051Orientation.signs 8 12 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a9802150 box35051_15_gram78_run24_eq (run_from_eq row35051Orientation.signs 8 4 0x328082403240321042a7a263a38182613261a49082302130 box35051_15_gram78_run32_eq (box35051_15_gram78_run40_eq)))))

def box35051_15_gram78 : Tree 11 := .close 44 0x328082403240321042a7a263a38182613261a490823021303210a695a195a09542533261a98021508695a095526332106395809153414031a980215052106195a095a985859384938193a083549153914391809150919031
private theorem box35051_15_gram78_checked : box35051_15_gram78.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram78_run (by decide +kernel)

def box35051_15_gram70 : Tree 11 := .split 0 0x0 1 9 (107548676314955) box35051_15_gram71 box35051_15_gram78
private theorem box35051_15_gram70_checked : box35051_15_gram70.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram70_run box35051_15_gram70_left_eq box35051_15_gram70_right_eq box35051_15_gram71_checked box35051_15_gram78_checked

def box35051_15_gram66 : Tree 11 := .split 3 0x403181934391 5 9 (-116309581081741) box35051_15_gram67 box35051_15_gram70
private theorem box35051_15_gram66_checked : box35051_15_gram66.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram66_run box35051_15_gram66_left_eq box35051_15_gram66_right_eq box35051_15_gram67_checked box35051_15_gram70_checked

private def box35051_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram65_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_15_gram79_run0 : Option (Grid 11) := box35051_15_gram79_run0Rows.map Grid.ofRows
private theorem box35051_15_gram79_run0_eq : (box35051_15_gram65_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_15_gram79_run0 := by decide +kernel

private theorem box35051_15_gram79_run : box35051_15_gram65_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_15_gram79_run0 :=
  box35051_15_gram79_run0_eq

def box35051_15_gram79 : Tree 11 := .close 1 0x9051
private theorem box35051_15_gram79_checked : box35051_15_gram79.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram79_run (by decide +kernel)

def box35051_15_gram65 : Tree 11 := .split 0 0x0 1 9 (121715141811935) box35051_15_gram66 box35051_15_gram79
private theorem box35051_15_gram65_checked : box35051_15_gram65.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram65_run box35051_15_gram65_left_eq box35051_15_gram65_right_eq box35051_15_gram66_checked box35051_15_gram79_checked

def box35051_15_gram63 : Tree 11 := .split 0 0x0 5 9 (-130925966132048) box35051_15_gram64 box35051_15_gram65
private theorem box35051_15_gram63_checked : box35051_15_gram63.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram63_run box35051_15_gram63_left_eq box35051_15_gram63_right_eq box35051_15_gram64_checked box35051_15_gram65_checked

def box35051_15_gram1 : Tree 11 := .split 1 0x5296 1 9 (93382210817975) box35051_15_gram2 box35051_15_gram63
private theorem box35051_15_gram1_checked : box35051_15_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram1_run box35051_15_gram1_left_eq box35051_15_gram1_right_eq box35051_15_gram2_checked box35051_15_gram63_checked

private theorem box35051_15_gram80_run : box35051_15_gram0_right.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram0_right :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram0_right

private def box35051_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram0_right 0 0 1 9 (118905961908166) false).map Grid.toRows)
private def box35051_15_gram80_left : Option (Grid 11) := box35051_15_gram80_leftRows.map Grid.ofRows
private theorem box35051_15_gram80_left_eq : splitChild? row35051Orientation.signs box35051_15_gram0_right 0 0 1 9 (118905961908166) false = box35051_15_gram80_left := by decide +kernel

private def box35051_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram0_right 0 0 1 9 (118905961908166) true).map Grid.toRows)
private def box35051_15_gram80_right : Option (Grid 11) := box35051_15_gram80_rightRows.map Grid.ofRows
private theorem box35051_15_gram80_right_eq : splitChild? row35051Orientation.signs box35051_15_gram0_right 0 0 1 9 (118905961908166) true = box35051_15_gram80_right := by decide +kernel

private theorem box35051_15_gram81_run : box35051_15_gram80_left.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram80_left :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram80_left

private def box35051_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram80_left 0 0 5 9 (-53165261963416) false).map Grid.toRows)
private def box35051_15_gram81_left : Option (Grid 11) := box35051_15_gram81_leftRows.map Grid.ofRows
private theorem box35051_15_gram81_left_eq : splitChild? row35051Orientation.signs box35051_15_gram80_left 0 0 5 9 (-53165261963416) false = box35051_15_gram81_left := by decide +kernel

private def box35051_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram80_left 0 0 5 9 (-53165261963416) true).map Grid.toRows)
private def box35051_15_gram81_right : Option (Grid 11) := box35051_15_gram81_rightRows.map Grid.ofRows
private theorem box35051_15_gram81_right_eq : splitChild? row35051Orientation.signs box35051_15_gram80_left 0 0 5 9 (-53165261963416) true = box35051_15_gram81_right := by decide +kernel

private theorem box35051_15_gram82_run : box35051_15_gram81_left.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram81_left :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram81_left

private def box35051_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram81_left 0 0 1 9 (77811155369110) false).map Grid.toRows)
private def box35051_15_gram82_left : Option (Grid 11) := box35051_15_gram82_leftRows.map Grid.ofRows
private theorem box35051_15_gram82_left_eq : splitChild? row35051Orientation.signs box35051_15_gram81_left 0 0 1 9 (77811155369110) false = box35051_15_gram82_left := by decide +kernel

private def box35051_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram81_left 0 0 1 9 (77811155369110) true).map Grid.toRows)
private def box35051_15_gram82_right : Option (Grid 11) := box35051_15_gram82_rightRows.map Grid.ofRows
private theorem box35051_15_gram82_right_eq : splitChild? row35051Orientation.signs box35051_15_gram81_left 0 0 1 9 (77811155369110) true = box35051_15_gram82_right := by decide +kernel

private def box35051_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram82_left.bind (run row35051Orientation.signs 8 0x9184a0838491439180919184819384919184819384919184))).map Grid.toRows)
private def box35051_15_gram83_run0 : Option (Grid 11) := box35051_15_gram83_run0Rows.map Grid.ofRows
private theorem box35051_15_gram83_run0_eq : (box35051_15_gram82_left.bind (run row35051Orientation.signs 8 0x9184a0838491439180919184819384919184819384919184)) = box35051_15_gram83_run0 := by decide +kernel

private def box35051_15_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram83_run0.bind (run row35051Orientation.signs 4 0x9184a08384914391))).map Grid.toRows)
private def box35051_15_gram83_run8 : Option (Grid 11) := box35051_15_gram83_run8Rows.map Grid.ofRows
private theorem box35051_15_gram83_run8_eq : (box35051_15_gram83_run0.bind (run row35051Orientation.signs 4 0x9184a08384914391)) = box35051_15_gram83_run8 := by decide +kernel

private theorem box35051_15_gram83_run : box35051_15_gram82_left.bind (run row35051Orientation.signs 12 0x9184a0838491439180919184819384919184819384919184) = box35051_15_gram83_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x9184a0838491439180919184819384919184819384919184 box35051_15_gram83_run0_eq (box35051_15_gram83_run8_eq)

private def box35051_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram83_run8 0 0 5 9 (-77429228997425) false).map Grid.toRows)
private def box35051_15_gram83_left : Option (Grid 11) := box35051_15_gram83_leftRows.map Grid.ofRows
private theorem box35051_15_gram83_left_eq : splitChild? row35051Orientation.signs box35051_15_gram83_run8 0 0 5 9 (-77429228997425) false = box35051_15_gram83_left := by decide +kernel

private def box35051_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram83_run8 0 0 5 9 (-77429228997425) true).map Grid.toRows)
private def box35051_15_gram83_right : Option (Grid 11) := box35051_15_gram83_rightRows.map Grid.ofRows
private theorem box35051_15_gram83_right_eq : splitChild? row35051Orientation.signs box35051_15_gram83_run8 0 0 5 9 (-77429228997425) true = box35051_15_gram83_right := by decide +kernel

private def box35051_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram83_left.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_15_gram84_run0 : Option (Grid 11) := box35051_15_gram84_run0Rows.map Grid.ofRows
private theorem box35051_15_gram84_run0_eq : (box35051_15_gram83_left.bind (run row35051Orientation.signs 1 0x8593)) = box35051_15_gram84_run0 := by decide +kernel

private theorem box35051_15_gram84_run : box35051_15_gram83_left.bind (run row35051Orientation.signs 1 0x8593) = box35051_15_gram84_run0 :=
  box35051_15_gram84_run0_eq

private def box35051_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram84_run0 0 0 1 9 (57602252097263) false).map Grid.toRows)
private def box35051_15_gram84_left : Option (Grid 11) := box35051_15_gram84_leftRows.map Grid.ofRows
private theorem box35051_15_gram84_left_eq : splitChild? row35051Orientation.signs box35051_15_gram84_run0 0 0 1 9 (57602252097263) false = box35051_15_gram84_left := by decide +kernel

private def box35051_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram84_run0 0 0 1 9 (57602252097263) true).map Grid.toRows)
private def box35051_15_gram84_right : Option (Grid 11) := box35051_15_gram84_rightRows.map Grid.ofRows
private theorem box35051_15_gram84_right_eq : splitChild? row35051Orientation.signs box35051_15_gram84_run0 0 0 1 9 (57602252097263) true = box35051_15_gram84_right := by decide +kernel

private def box35051_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram84_left.bind (run row35051Orientation.signs 8 0x5240542042a7a296a695526354915091a981a4815341504140315490a190925032505210a095a985819491848493859153914391a091509140919041))).map Grid.toRows)
private def box35051_15_gram85_run0 : Option (Grid 11) := box35051_15_gram85_run0Rows.map Grid.ofRows
private theorem box35051_15_gram85_run0_eq : (box35051_15_gram84_left.bind (run row35051Orientation.signs 8 0x5240542042a7a296a695526354915091a981a4815341504140315490a190925032505210a095a985819491848493859153914391a091509140919041)) = box35051_15_gram85_run0 := by decide +kernel

private def box35051_15_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram85_run0.bind (run row35051Orientation.signs 8 0x5240542042a7a296a695526354915091a981a4815341504140315490a190925032505210a095a98581949184))).map Grid.toRows)
private def box35051_15_gram85_run8 : Option (Grid 11) := box35051_15_gram85_run8Rows.map Grid.ofRows
private theorem box35051_15_gram85_run8_eq : (box35051_15_gram85_run0.bind (run row35051Orientation.signs 8 0x5240542042a7a296a695526354915091a981a4815341504140315490a190925032505210a095a98581949184)) = box35051_15_gram85_run8 := by decide +kernel

private def box35051_15_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram85_run8.bind (run row35051Orientation.signs 8 0x5240542042a7a296a695526354915091a981a4815341504140315490))).map Grid.toRows)
private def box35051_15_gram85_run16 : Option (Grid 11) := box35051_15_gram85_run16Rows.map Grid.ofRows
private theorem box35051_15_gram85_run16_eq : (box35051_15_gram85_run8.bind (run row35051Orientation.signs 8 0x5240542042a7a296a695526354915091a981a4815341504140315490)) = box35051_15_gram85_run16 := by decide +kernel

private def box35051_15_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram85_run16.bind (run row35051Orientation.signs 6 0x5240542042a7a296a6955263))).map Grid.toRows)
private def box35051_15_gram85_run24 : Option (Grid 11) := box35051_15_gram85_run24Rows.map Grid.ofRows
private theorem box35051_15_gram85_run24_eq : (box35051_15_gram85_run16.bind (run row35051Orientation.signs 6 0x5240542042a7a296a6955263)) = box35051_15_gram85_run24 := by decide +kernel

private theorem box35051_15_gram85_run : box35051_15_gram84_left.bind (run row35051Orientation.signs 30 0x5240542042a7a296a695526354915091a981a4815341504140315490a190925032505210a095a985819491848493859153914391a091509140919041) = box35051_15_gram85_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0x5240542042a7a296a695526354915091a981a4815341504140315490a190925032505210a095a985819491848493859153914391a091509140919041 box35051_15_gram85_run0_eq (run_from_eq row35051Orientation.signs 8 14 0x5240542042a7a296a695526354915091a981a4815341504140315490a190925032505210a095a98581949184 box35051_15_gram85_run8_eq (run_from_eq row35051Orientation.signs 8 6 0x5240542042a7a296a695526354915091a981a4815341504140315490 box35051_15_gram85_run16_eq (box35051_15_gram85_run24_eq)))

def box35051_15_gram85 : Tree 11 := .close 30 0x5240542042a7a296a695526354915091a981a4815341504140315490a190925032505210a095a985819491848493859153914391a091509140919041
private theorem box35051_15_gram85_checked : box35051_15_gram85.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram85_run (by decide +kernel)

private def box35051_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram84_right.bind (run row35051Orientation.signs 8 0x64326451425032505240642042a7a2635263a4813250a398a695a195a981526161988695a19561955491a981854153415490a19061988695a0956095a98585938193539150919031))).map Grid.toRows)
private def box35051_15_gram86_run0 : Option (Grid 11) := box35051_15_gram86_run0Rows.map Grid.ofRows
private theorem box35051_15_gram86_run0_eq : (box35051_15_gram84_right.bind (run row35051Orientation.signs 8 0x64326451425032505240642042a7a2635263a4813250a398a695a195a981526161988695a19561955491a981854153415490a19061988695a0956095a98585938193539150919031)) = box35051_15_gram86_run0 := by decide +kernel

private def box35051_15_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram86_run0.bind (run row35051Orientation.signs 8 0x64326451425032505240642042a7a2635263a4813250a398a695a195a981526161988695a19561955491a981854153415490a19061988695))).map Grid.toRows)
private def box35051_15_gram86_run8 : Option (Grid 11) := box35051_15_gram86_run8Rows.map Grid.ofRows
private theorem box35051_15_gram86_run8_eq : (box35051_15_gram86_run0.bind (run row35051Orientation.signs 8 0x64326451425032505240642042a7a2635263a4813250a398a695a195a981526161988695a19561955491a981854153415490a19061988695)) = box35051_15_gram86_run8 := by decide +kernel

private def box35051_15_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram86_run8.bind (run row35051Orientation.signs 8 0x64326451425032505240642042a7a2635263a4813250a398a695a195a981526161988695a1956195))).map Grid.toRows)
private def box35051_15_gram86_run16 : Option (Grid 11) := box35051_15_gram86_run16Rows.map Grid.ofRows
private theorem box35051_15_gram86_run16_eq : (box35051_15_gram86_run8.bind (run row35051Orientation.signs 8 0x64326451425032505240642042a7a2635263a4813250a398a695a195a981526161988695a1956195)) = box35051_15_gram86_run16 := by decide +kernel

private def box35051_15_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram86_run16.bind (run row35051Orientation.signs 8 0x64326451425032505240642042a7a2635263a4813250a398))).map Grid.toRows)
private def box35051_15_gram86_run24 : Option (Grid 11) := box35051_15_gram86_run24Rows.map Grid.ofRows
private theorem box35051_15_gram86_run24_eq : (box35051_15_gram86_run16.bind (run row35051Orientation.signs 8 0x64326451425032505240642042a7a2635263a4813250a398)) = box35051_15_gram86_run24 := by decide +kernel

private def box35051_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram86_run24.bind (run row35051Orientation.signs 4 0x6432645142503250))).map Grid.toRows)
private def box35051_15_gram86_run32 : Option (Grid 11) := box35051_15_gram86_run32Rows.map Grid.ofRows
private theorem box35051_15_gram86_run32_eq : (box35051_15_gram86_run24.bind (run row35051Orientation.signs 4 0x6432645142503250)) = box35051_15_gram86_run32 := by decide +kernel

private theorem box35051_15_gram86_run : box35051_15_gram84_right.bind (run row35051Orientation.signs 36 0x64326451425032505240642042a7a2635263a4813250a398a695a195a981526161988695a19561955491a981854153415490a19061988695a0956095a98585938193539150919031) = box35051_15_gram86_run32 :=
  run_from_eq row35051Orientation.signs 8 28 0x64326451425032505240642042a7a2635263a4813250a398a695a195a981526161988695a19561955491a981854153415490a19061988695a0956095a98585938193539150919031 box35051_15_gram86_run0_eq (run_from_eq row35051Orientation.signs 8 20 0x64326451425032505240642042a7a2635263a4813250a398a695a195a981526161988695a19561955491a981854153415490a19061988695 box35051_15_gram86_run8_eq (run_from_eq row35051Orientation.signs 8 12 0x64326451425032505240642042a7a2635263a4813250a398a695a195a981526161988695a1956195 box35051_15_gram86_run16_eq (run_from_eq row35051Orientation.signs 8 4 0x64326451425032505240642042a7a2635263a4813250a398 box35051_15_gram86_run24_eq (box35051_15_gram86_run32_eq))))

def box35051_15_gram86 : Tree 11 := .close 36 0x64326451425032505240642042a7a2635263a4813250a398a695a195a981526161988695a19561955491a981854153415490a19061988695a0956095a98585938193539150919031
private theorem box35051_15_gram86_checked : box35051_15_gram86.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram86_run (by decide +kernel)

def box35051_15_gram84 : Tree 11 := .split 1 0x8593 1 9 (57602252097263) box35051_15_gram85 box35051_15_gram86
private theorem box35051_15_gram84_checked : box35051_15_gram84.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram84_run box35051_15_gram84_left_eq box35051_15_gram84_right_eq box35051_15_gram85_checked box35051_15_gram86_checked

private def box35051_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram83_right.bind (run row35051Orientation.signs 8 0x642042a7a296a695426392536053a981a48164513250a19561955263a98153415490a1903250521061988695a095a98585935091))).map Grid.toRows)
private def box35051_15_gram87_run0 : Option (Grid 11) := box35051_15_gram87_run0Rows.map Grid.ofRows
private theorem box35051_15_gram87_run0_eq : (box35051_15_gram83_right.bind (run row35051Orientation.signs 8 0x642042a7a296a695426392536053a981a48164513250a19561955263a98153415490a1903250521061988695a095a98585935091)) = box35051_15_gram87_run0 := by decide +kernel

private def box35051_15_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram87_run0.bind (run row35051Orientation.signs 8 0x642042a7a296a695426392536053a981a48164513250a19561955263a98153415490a190))).map Grid.toRows)
private def box35051_15_gram87_run8 : Option (Grid 11) := box35051_15_gram87_run8Rows.map Grid.ofRows
private theorem box35051_15_gram87_run8_eq : (box35051_15_gram87_run0.bind (run row35051Orientation.signs 8 0x642042a7a296a695426392536053a981a48164513250a19561955263a98153415490a190)) = box35051_15_gram87_run8 := by decide +kernel

private def box35051_15_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram87_run8.bind (run row35051Orientation.signs 8 0x642042a7a296a695426392536053a981a4816451))).map Grid.toRows)
private def box35051_15_gram87_run16 : Option (Grid 11) := box35051_15_gram87_run16Rows.map Grid.ofRows
private theorem box35051_15_gram87_run16_eq : (box35051_15_gram87_run8.bind (run row35051Orientation.signs 8 0x642042a7a296a695426392536053a981a4816451)) = box35051_15_gram87_run16 := by decide +kernel

private def box35051_15_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram87_run16.bind (run row35051Orientation.signs 2 0x642042a7))).map Grid.toRows)
private def box35051_15_gram87_run24 : Option (Grid 11) := box35051_15_gram87_run24Rows.map Grid.ofRows
private theorem box35051_15_gram87_run24_eq : (box35051_15_gram87_run16.bind (run row35051Orientation.signs 2 0x642042a7)) = box35051_15_gram87_run24 := by decide +kernel

private theorem box35051_15_gram87_run : box35051_15_gram83_right.bind (run row35051Orientation.signs 26 0x642042a7a296a695426392536053a981a48164513250a19561955263a98153415490a1903250521061988695a095a98585935091) = box35051_15_gram87_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x642042a7a296a695426392536053a981a48164513250a19561955263a98153415490a1903250521061988695a095a98585935091 box35051_15_gram87_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x642042a7a296a695426392536053a981a48164513250a19561955263a98153415490a190 box35051_15_gram87_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x642042a7a296a695426392536053a981a4816451 box35051_15_gram87_run16_eq (box35051_15_gram87_run24_eq)))

def box35051_15_gram87 : Tree 11 := .close 26 0x642042a7a296a695426392536053a981a48164513250a19561955263a98153415490a1903250521061988695a095a98585935091
private theorem box35051_15_gram87_checked : box35051_15_gram87.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram87_run (by decide +kernel)

def box35051_15_gram83 : Tree 11 := .split 12 0x9184a0838491439180919184819384919184819384919184 5 9 (-77429228997425) box35051_15_gram84 box35051_15_gram87
private theorem box35051_15_gram83_checked : box35051_15_gram83.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram83_run box35051_15_gram83_left_eq box35051_15_gram83_right_eq box35051_15_gram84_checked box35051_15_gram87_checked

private theorem box35051_15_gram88_run : box35051_15_gram82_right.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram82_right :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram82_right

private def box35051_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram82_right 0 0 5 9 (-77429228997425) false).map Grid.toRows)
private def box35051_15_gram88_left : Option (Grid 11) := box35051_15_gram88_leftRows.map Grid.ofRows
private theorem box35051_15_gram88_left_eq : splitChild? row35051Orientation.signs box35051_15_gram82_right 0 0 5 9 (-77429228997425) false = box35051_15_gram88_left := by decide +kernel

private def box35051_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram82_right 0 0 5 9 (-77429228997425) true).map Grid.toRows)
private def box35051_15_gram88_right : Option (Grid 11) := box35051_15_gram88_rightRows.map Grid.ofRows
private theorem box35051_15_gram88_right_eq : splitChild? row35051Orientation.signs box35051_15_gram82_right 0 0 5 9 (-77429228997425) true = box35051_15_gram88_right := by decide +kernel

private theorem box35051_15_gram89_run : box35051_15_gram88_left.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram88_left :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram88_left

private def box35051_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram88_left 0 0 1 9 (98358558638638) false).map Grid.toRows)
private def box35051_15_gram89_left : Option (Grid 11) := box35051_15_gram89_leftRows.map Grid.ofRows
private theorem box35051_15_gram89_left_eq : splitChild? row35051Orientation.signs box35051_15_gram88_left 0 0 1 9 (98358558638638) false = box35051_15_gram89_left := by decide +kernel

private def box35051_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram88_left 0 0 1 9 (98358558638638) true).map Grid.toRows)
private def box35051_15_gram89_right : Option (Grid 11) := box35051_15_gram89_rightRows.map Grid.ofRows
private theorem box35051_15_gram89_right_eq : splitChild? row35051Orientation.signs box35051_15_gram88_left 0 0 1 9 (98358558638638) true = box35051_15_gram89_right := by decide +kernel

private def box35051_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram89_left.bind (run row35051Orientation.signs 8 0xa190a095a98585415341849154918091403154908193a0834391809150919031))).map Grid.toRows)
private def box35051_15_gram90_run0 : Option (Grid 11) := box35051_15_gram90_run0Rows.map Grid.ofRows
private theorem box35051_15_gram90_run0_eq : (box35051_15_gram89_left.bind (run row35051Orientation.signs 8 0xa190a095a98585415341849154918091403154908193a0834391809150919031)) = box35051_15_gram90_run0 := by decide +kernel

private def box35051_15_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram90_run0.bind (run row35051Orientation.signs 8 0xa190a095a98585415341849154918091))).map Grid.toRows)
private def box35051_15_gram90_run8 : Option (Grid 11) := box35051_15_gram90_run8Rows.map Grid.ofRows
private theorem box35051_15_gram90_run8_eq : (box35051_15_gram90_run0.bind (run row35051Orientation.signs 8 0xa190a095a98585415341849154918091)) = box35051_15_gram90_run8 := by decide +kernel

private theorem box35051_15_gram90_run : box35051_15_gram89_left.bind (run row35051Orientation.signs 16 0xa190a095a98585415341849154918091403154908193a0834391809150919031) = box35051_15_gram90_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0xa190a095a98585415341849154918091403154908193a0834391809150919031 box35051_15_gram90_run0_eq (box35051_15_gram90_run8_eq)

private def box35051_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram90_run8 0 0 5 9 (-89561212514430) false).map Grid.toRows)
private def box35051_15_gram90_left : Option (Grid 11) := box35051_15_gram90_leftRows.map Grid.ofRows
private theorem box35051_15_gram90_left_eq : splitChild? row35051Orientation.signs box35051_15_gram90_run8 0 0 5 9 (-89561212514430) false = box35051_15_gram90_left := by decide +kernel

private def box35051_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram90_run8 0 0 5 9 (-89561212514430) true).map Grid.toRows)
private def box35051_15_gram90_right : Option (Grid 11) := box35051_15_gram90_rightRows.map Grid.ofRows
private theorem box35051_15_gram90_right_eq : splitChild? row35051Orientation.signs box35051_15_gram90_run8 0 0 5 9 (-89561212514430) true = box35051_15_gram90_right := by decide +kernel

private def box35051_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram90_left.bind (run row35051Orientation.signs 8 0x542042a75296a263925032505263a480a3985296a6956395a095a98554915091))).map Grid.toRows)
private def box35051_15_gram91_run0 : Option (Grid 11) := box35051_15_gram91_run0Rows.map Grid.ofRows
private theorem box35051_15_gram91_run0_eq : (box35051_15_gram90_left.bind (run row35051Orientation.signs 8 0x542042a75296a263925032505263a480a3985296a6956395a095a98554915091)) = box35051_15_gram91_run0 := by decide +kernel

private def box35051_15_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram91_run0.bind (run row35051Orientation.signs 8 0x542042a75296a263925032505263a480))).map Grid.toRows)
private def box35051_15_gram91_run8 : Option (Grid 11) := box35051_15_gram91_run8Rows.map Grid.ofRows
private theorem box35051_15_gram91_run8_eq : (box35051_15_gram91_run0.bind (run row35051Orientation.signs 8 0x542042a75296a263925032505263a480)) = box35051_15_gram91_run8 := by decide +kernel

private theorem box35051_15_gram91_run : box35051_15_gram90_left.bind (run row35051Orientation.signs 16 0x542042a75296a263925032505263a480a3985296a6956395a095a98554915091) = box35051_15_gram91_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x542042a75296a263925032505263a480a3985296a6956395a095a98554915091 box35051_15_gram91_run0_eq (box35051_15_gram91_run8_eq)

def box35051_15_gram91 : Tree 11 := .close 16 0x542042a75296a263925032505263a480a3985296a6956395a095a98554915091
private theorem box35051_15_gram91_checked : box35051_15_gram91.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram91_run (by decide +kernel)

private def box35051_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram90_right.bind (run row35051Orientation.signs 8 0x42a7a296a2749250425042a7a2635263a981a4815260a398a6956395a1956095a9858593509153415490))).map Grid.toRows)
private def box35051_15_gram92_run0 : Option (Grid 11) := box35051_15_gram92_run0Rows.map Grid.ofRows
private theorem box35051_15_gram92_run0_eq : (box35051_15_gram90_right.bind (run row35051Orientation.signs 8 0x42a7a296a2749250425042a7a2635263a981a4815260a398a6956395a1956095a9858593509153415490)) = box35051_15_gram92_run0 := by decide +kernel

private def box35051_15_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram92_run0.bind (run row35051Orientation.signs 8 0x42a7a296a2749250425042a7a2635263a981a4815260a398a695))).map Grid.toRows)
private def box35051_15_gram92_run8 : Option (Grid 11) := box35051_15_gram92_run8Rows.map Grid.ofRows
private theorem box35051_15_gram92_run8_eq : (box35051_15_gram92_run0.bind (run row35051Orientation.signs 8 0x42a7a296a2749250425042a7a2635263a981a4815260a398a695)) = box35051_15_gram92_run8 := by decide +kernel

private def box35051_15_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram92_run8.bind (run row35051Orientation.signs 5 0x42a7a296a27492504250))).map Grid.toRows)
private def box35051_15_gram92_run16 : Option (Grid 11) := box35051_15_gram92_run16Rows.map Grid.ofRows
private theorem box35051_15_gram92_run16_eq : (box35051_15_gram92_run8.bind (run row35051Orientation.signs 5 0x42a7a296a27492504250)) = box35051_15_gram92_run16 := by decide +kernel

private theorem box35051_15_gram92_run : box35051_15_gram90_right.bind (run row35051Orientation.signs 21 0x42a7a296a2749250425042a7a2635263a981a4815260a398a6956395a1956095a9858593509153415490) = box35051_15_gram92_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x42a7a296a2749250425042a7a2635263a981a4815260a398a6956395a1956095a9858593509153415490 box35051_15_gram92_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x42a7a296a2749250425042a7a2635263a981a4815260a398a695 box35051_15_gram92_run8_eq (box35051_15_gram92_run16_eq))

def box35051_15_gram92 : Tree 11 := .close 21 0x42a7a296a2749250425042a7a2635263a981a4815260a398a6956395a1956095a9858593509153415490
private theorem box35051_15_gram92_checked : box35051_15_gram92.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram92_run (by decide +kernel)

def box35051_15_gram90 : Tree 11 := .split 16 0xa190a095a98585415341849154918091403154908193a0834391809150919031 5 9 (-89561212514430) box35051_15_gram91 box35051_15_gram92
private theorem box35051_15_gram90_checked : box35051_15_gram90.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram90_run box35051_15_gram90_left_eq box35051_15_gram90_right_eq box35051_15_gram91_checked box35051_15_gram92_checked

private def box35051_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram89_right.bind (run row35051Orientation.signs 5 0x8193a083809140919031))).map Grid.toRows)
private def box35051_15_gram93_run0 : Option (Grid 11) := box35051_15_gram93_run0Rows.map Grid.ofRows
private theorem box35051_15_gram93_run0_eq : (box35051_15_gram89_right.bind (run row35051Orientation.signs 5 0x8193a083809140919031)) = box35051_15_gram93_run0 := by decide +kernel

private theorem box35051_15_gram93_run : box35051_15_gram89_right.bind (run row35051Orientation.signs 5 0x8193a083809140919031) = box35051_15_gram93_run0 :=
  box35051_15_gram93_run0_eq

private def box35051_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram93_run0 0 0 5 9 (-89561212514430) false).map Grid.toRows)
private def box35051_15_gram93_left : Option (Grid 11) := box35051_15_gram93_leftRows.map Grid.ofRows
private theorem box35051_15_gram93_left_eq : splitChild? row35051Orientation.signs box35051_15_gram93_run0 0 0 5 9 (-89561212514430) false = box35051_15_gram93_left := by decide +kernel

private def box35051_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram93_run0 0 0 5 9 (-89561212514430) true).map Grid.toRows)
private def box35051_15_gram93_right : Option (Grid 11) := box35051_15_gram93_rightRows.map Grid.ofRows
private theorem box35051_15_gram93_right_eq : splitChild? row35051Orientation.signs box35051_15_gram93_run0 0 0 5 9 (-89561212514430) true = box35051_15_gram93_right := by decide +kernel

private def box35051_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram93_left.bind (run row35051Orientation.signs 3 0x6195a9858593))).map Grid.toRows)
private def box35051_15_gram94_run0 : Option (Grid 11) := box35051_15_gram94_run0Rows.map Grid.ofRows
private theorem box35051_15_gram94_run0_eq : (box35051_15_gram93_left.bind (run row35051Orientation.signs 3 0x6195a9858593)) = box35051_15_gram94_run0 := by decide +kernel

private theorem box35051_15_gram94_run : box35051_15_gram93_left.bind (run row35051Orientation.signs 3 0x6195a9858593) = box35051_15_gram94_run0 :=
  box35051_15_gram94_run0_eq

private def box35051_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram94_run0 0 0 1 9 (108632260273402) false).map Grid.toRows)
private def box35051_15_gram94_left : Option (Grid 11) := box35051_15_gram94_leftRows.map Grid.ofRows
private theorem box35051_15_gram94_left_eq : splitChild? row35051Orientation.signs box35051_15_gram94_run0 0 0 1 9 (108632260273402) false = box35051_15_gram94_left := by decide +kernel

private def box35051_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram94_run0 0 0 1 9 (108632260273402) true).map Grid.toRows)
private def box35051_15_gram94_right : Option (Grid 11) := box35051_15_gram94_rightRows.map Grid.ofRows
private theorem box35051_15_gram94_right_eq : splitChild? row35051Orientation.signs box35051_15_gram94_run0 0 0 1 9 (108632260273402) true = box35051_15_gram94_right := by decide +kernel

private def box35051_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram94_left.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062549184905490a980a4805260216061988695a09560956094859180915091503140316395859384938193539143919031))).map Grid.toRows)
private def box35051_15_gram95_run0 : Option (Grid 11) := box35051_15_gram95_run0Rows.map Grid.ofRows
private theorem box35051_15_gram95_run0_eq : (box35051_15_gram94_left.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062549184905490a980a4805260216061988695a09560956094859180915091503140316395859384938193539143919031)) = box35051_15_gram95_run0 := by decide +kernel

private def box35051_15_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram95_run0.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062549184905490a980a4805260216061988695a095609560948591809150915031))).map Grid.toRows)
private def box35051_15_gram95_run8 : Option (Grid 11) := box35051_15_gram95_run8Rows.map Grid.ofRows
private theorem box35051_15_gram95_run8_eq : (box35051_15_gram95_run0.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062549184905490a980a4805260216061988695a095609560948591809150915031)) = box35051_15_gram95_run8 := by decide +kernel

private def box35051_15_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram95_run8.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062549184905490a980a480526021606198))).map Grid.toRows)
private def box35051_15_gram95_run16 : Option (Grid 11) := box35051_15_gram95_run16Rows.map Grid.ofRows
private theorem box35051_15_gram95_run16_eq : (box35051_15_gram95_run8.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062549184905490a980a480526021606198)) = box35051_15_gram95_run16 := by decide +kernel

private def box35051_15_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram95_run16.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062))).map Grid.toRows)
private def box35051_15_gram95_run24 : Option (Grid 11) := box35051_15_gram95_run24Rows.map Grid.ofRows
private theorem box35051_15_gram95_run24_eq : (box35051_15_gram95_run16.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062)) = box35051_15_gram95_run24 := by decide +kernel

private def box35051_15_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram95_run24.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a76395a263648182615341216042508740))).map Grid.toRows)
private def box35051_15_gram95_run32 : Option (Grid 11) := box35051_15_gram95_run32Rows.map Grid.ofRows
private theorem box35051_15_gram95_run32_eq : (box35051_15_gram95_run24.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a76395a263648182615341216042508740)) = box35051_15_gram95_run32 := by decide +kernel

private def box35051_15_gram95_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram95_run32.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a7))).map Grid.toRows)
private def box35051_15_gram95_run40 : Option (Grid 11) := box35051_15_gram95_run40Rows.map Grid.ofRows
private theorem box35051_15_gram95_run40_eq : (box35051_15_gram95_run32.bind (run row35051Orientation.signs 8 0x64324281829021809240324082a742a7)) = box35051_15_gram95_run40 := by decide +kernel

private theorem box35051_15_gram95_run : box35051_15_gram94_left.bind (run row35051Orientation.signs 48 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062549184905490a980a4805260216061988695a09560956094859180915091503140316395859384938193539143919031) = box35051_15_gram95_run40 :=
  run_from_eq row35051Orientation.signs 8 40 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062549184905490a980a4805260216061988695a09560956094859180915091503140316395859384938193539143919031 box35051_15_gram95_run0_eq (run_from_eq row35051Orientation.signs 8 32 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062549184905490a980a4805260216061988695a095609560948591809150915031 box35051_15_gram95_run8_eq (run_from_eq row35051Orientation.signs 8 24 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062549184905490a980a480526021606198 box35051_15_gram95_run16_eq (run_from_eq row35051Orientation.signs 8 16 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062 box35051_15_gram95_run24_eq (run_from_eq row35051Orientation.signs 8 8 0x64324281829021809240324082a742a76395a263648182615341216042508740 box35051_15_gram95_run32_eq (box35051_15_gram95_run40_eq)))))

def box35051_15_gram95 : Tree 11 := .close 48 0x64324281829021809240324082a742a76395a263648182615341216042508740321060a9a398a6956495a09552637062549184905490a980a4805260216061988695a09560956094859180915091503140316395859384938193539143919031
private theorem box35051_15_gram95_checked : box35051_15_gram95.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram94_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram95_run (by decide +kernel)

private def box35051_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram94_right.bind (run row35051Orientation.signs 8 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a473949784a4908490a98087406395a09570628091534154314031a980a095609560948193645354914391809150919031))).map Grid.toRows)
private def box35051_15_gram96_run0 : Option (Grid 11) := box35051_15_gram96_run0Rows.map Grid.ofRows
private theorem box35051_15_gram96_run0_eq : (box35051_15_gram94_right.bind (run row35051Orientation.signs 8 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a473949784a4908490a98087406395a09570628091534154314031a980a095609560948193645354914391809150919031)) = box35051_15_gram96_run0 := by decide +kernel

private def box35051_15_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram96_run0.bind (run row35051Orientation.signs 8 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a473949784a4908490a98087406395a09570628091534154314031a980a0956095))).map Grid.toRows)
private def box35051_15_gram96_run8 : Option (Grid 11) := box35051_15_gram96_run8Rows.map Grid.ofRows
private theorem box35051_15_gram96_run8_eq : (box35051_15_gram96_run0.bind (run row35051Orientation.signs 8 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a473949784a4908490a98087406395a09570628091534154314031a980a0956095)) = box35051_15_gram96_run8 := by decide +kernel

private def box35051_15_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram96_run8.bind (run row35051Orientation.signs 8 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a473949784a4908490a98087406395a095))).map Grid.toRows)
private def box35051_15_gram96_run16 : Option (Grid 11) := box35051_15_gram96_run16Rows.map Grid.ofRows
private theorem box35051_15_gram96_run16_eq : (box35051_15_gram96_run8.bind (run row35051Orientation.signs 8 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a473949784a4908490a98087406395a095)) = box35051_15_gram96_run16 := by decide +kernel

private def box35051_15_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram96_run16.bind (run row35051Orientation.signs 8 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a4))).map Grid.toRows)
private def box35051_15_gram96_run24 : Option (Grid 11) := box35051_15_gram96_run24Rows.map Grid.ofRows
private theorem box35051_15_gram96_run24_eq : (box35051_15_gram96_run16.bind (run row35051Orientation.signs 8 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a4)) = box35051_15_gram96_run24 := by decide +kernel

private def box35051_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram96_run24.bind (run row35051Orientation.signs 8 0xa970a9509740a0747062a490762070a960a9a07476a370627620))).map Grid.toRows)
private def box35051_15_gram96_run32 : Option (Grid 11) := box35051_15_gram96_run32Rows.map Grid.ofRows
private theorem box35051_15_gram96_run32_eq : (box35051_15_gram96_run24.bind (run row35051Orientation.signs 8 0xa970a9509740a0747062a490762070a960a9a07476a370627620)) = box35051_15_gram96_run32 := by decide +kernel

private def box35051_15_gram96_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram96_run32.bind (run row35051Orientation.signs 5 0xa970a9509740a0747062))).map Grid.toRows)
private def box35051_15_gram96_run40 : Option (Grid 11) := box35051_15_gram96_run40Rows.map Grid.ofRows
private theorem box35051_15_gram96_run40_eq : (box35051_15_gram96_run32.bind (run row35051Orientation.signs 5 0xa970a9509740a0747062)) = box35051_15_gram96_run40 := by decide +kernel

private theorem box35051_15_gram96_run : box35051_15_gram94_right.bind (run row35051Orientation.signs 45 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a473949784a4908490a98087406395a09570628091534154314031a980a095609560948193645354914391809150919031) = box35051_15_gram96_run40 :=
  run_from_eq row35051Orientation.signs 8 37 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a473949784a4908490a98087406395a09570628091534154314031a980a095609560948193645354914391809150919031 box35051_15_gram96_run0_eq (run_from_eq row35051Orientation.signs 8 29 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a473949784a4908490a98087406395a09570628091534154314031a980a0956095 box35051_15_gram96_run8_eq (run_from_eq row35051Orientation.signs 8 21 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a473949784a4908490a98087406395a095 box35051_15_gram96_run16_eq (run_from_eq row35051Orientation.signs 8 13 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a4 box35051_15_gram96_run24_eq (run_from_eq row35051Orientation.signs 8 5 0xa970a9509740a0747062a490762070a960a9a07476a370627620 box35051_15_gram96_run32_eq (box35051_15_gram96_run40_eq)))))

def box35051_15_gram96 : Tree 11 := .close 45 0xa970a9509740a0747062a490762070a960a9a07476a37062762070a97354974060a9a398a695a09575a473949784a4908490a98087406395a09570628091534154314031a980a095609560948193645354914391809150919031
private theorem box35051_15_gram96_checked : box35051_15_gram96.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram96_run (by decide +kernel)

def box35051_15_gram94 : Tree 11 := .split 3 0x6195a9858593 1 9 (108632260273402) box35051_15_gram95 box35051_15_gram96
private theorem box35051_15_gram94_checked : box35051_15_gram94.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram94_run box35051_15_gram94_left_eq box35051_15_gram94_right_eq box35051_15_gram95_checked box35051_15_gram96_checked

private def box35051_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram93_right.bind (run row35051Orientation.signs 3 0x609886958593))).map Grid.toRows)
private def box35051_15_gram97_run0 : Option (Grid 11) := box35051_15_gram97_run0Rows.map Grid.ofRows
private theorem box35051_15_gram97_run0_eq : (box35051_15_gram93_right.bind (run row35051Orientation.signs 3 0x609886958593)) = box35051_15_gram97_run0 := by decide +kernel

private theorem box35051_15_gram97_run : box35051_15_gram93_right.bind (run row35051Orientation.signs 3 0x609886958593) = box35051_15_gram97_run0 :=
  box35051_15_gram97_run0_eq

private def box35051_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram97_run0 0 0 1 9 (108632260273402) false).map Grid.toRows)
private def box35051_15_gram97_left : Option (Grid 11) := box35051_15_gram97_leftRows.map Grid.ofRows
private theorem box35051_15_gram97_left_eq : splitChild? row35051Orientation.signs box35051_15_gram97_run0 0 0 1 9 (108632260273402) false = box35051_15_gram97_left := by decide +kernel

private def box35051_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram97_run0 0 0 1 9 (108632260273402) true).map Grid.toRows)
private def box35051_15_gram97_right : Option (Grid 11) := box35051_15_gram97_rightRows.map Grid.ofRows
private theorem box35051_15_gram97_right_eq : splitChild? row35051Orientation.signs box35051_15_gram97_run0 0 0 1 9 (108632260273402) true = box35051_15_gram97_right := by decide +kernel

private def box35051_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram97_left.bind (run row35051Orientation.signs 8 0x542042a7a296a69552634031a490a980526092506395a0956095a9858593549153914391809150919031))).map Grid.toRows)
private def box35051_15_gram98_run0 : Option (Grid 11) := box35051_15_gram98_run0Rows.map Grid.ofRows
private theorem box35051_15_gram98_run0_eq : (box35051_15_gram97_left.bind (run row35051Orientation.signs 8 0x542042a7a296a69552634031a490a980526092506395a0956095a9858593549153914391809150919031)) = box35051_15_gram98_run0 := by decide +kernel

private def box35051_15_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram98_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a69552634031a490a980526092506395a0956095))).map Grid.toRows)
private def box35051_15_gram98_run8 : Option (Grid 11) := box35051_15_gram98_run8Rows.map Grid.ofRows
private theorem box35051_15_gram98_run8_eq : (box35051_15_gram98_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a69552634031a490a980526092506395a0956095)) = box35051_15_gram98_run8 := by decide +kernel

private def box35051_15_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram98_run8.bind (run row35051Orientation.signs 5 0x542042a7a296a6955263))).map Grid.toRows)
private def box35051_15_gram98_run16 : Option (Grid 11) := box35051_15_gram98_run16Rows.map Grid.ofRows
private theorem box35051_15_gram98_run16_eq : (box35051_15_gram98_run8.bind (run row35051Orientation.signs 5 0x542042a7a296a6955263)) = box35051_15_gram98_run16 := by decide +kernel

private theorem box35051_15_gram98_run : box35051_15_gram97_left.bind (run row35051Orientation.signs 21 0x542042a7a296a69552634031a490a980526092506395a0956095a9858593549153914391809150919031) = box35051_15_gram98_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x542042a7a296a69552634031a490a980526092506395a0956095a9858593549153914391809150919031 box35051_15_gram98_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x542042a7a296a69552634031a490a980526092506395a0956095 box35051_15_gram98_run8_eq (box35051_15_gram98_run16_eq))

def box35051_15_gram98 : Tree 11 := .close 21 0x542042a7a296a69552634031a490a980526092506395a0956095a9858593549153914391809150919031
private theorem box35051_15_gram98_checked : box35051_15_gram98.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram98_run (by decide +kernel)

private def box35051_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram97_right.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a095706280918541534140315490a980a4802160823061988695a3956195a0956095a985849381938591549153914391809150919031))).map Grid.toRows)
private def box35051_15_gram99_run0 : Option (Grid 11) := box35051_15_gram99_run0Rows.map Grid.ofRows
private theorem box35051_15_gram99_run0_eq : (box35051_15_gram97_right.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a095706280918541534140315490a980a4802160823061988695a3956195a0956095a985849381938591549153914391809150919031)) = box35051_15_gram99_run0 := by decide +kernel

private def box35051_15_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram99_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a095706280918541534140315490a980a4802160823061988695a3956195a0956095a9858493))).map Grid.toRows)
private def box35051_15_gram99_run8 : Option (Grid 11) := box35051_15_gram99_run8Rows.map Grid.ofRows
private theorem box35051_15_gram99_run8_eq : (box35051_15_gram99_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a095706280918541534140315490a980a4802160823061988695a3956195a0956095a9858493)) = box35051_15_gram99_run8 := by decide +kernel

private def box35051_15_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram99_run8.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a095706280918541534140315490a980a48021608230))).map Grid.toRows)
private def box35051_15_gram99_run16 : Option (Grid 11) := box35051_15_gram99_run16Rows.map Grid.ofRows
private theorem box35051_15_gram99_run16_eq : (box35051_15_gram99_run8.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a095706280918541534140315490a980a48021608230)) = box35051_15_gram99_run16 := by decide +kernel

private def box35051_15_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram99_run16.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a09570628091))).map Grid.toRows)
private def box35051_15_gram99_run24 : Option (Grid 11) := box35051_15_gram99_run24Rows.map Grid.ofRows
private theorem box35051_15_gram99_run24_eq : (box35051_15_gram99_run16.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a09570628091)) = box35051_15_gram99_run24 := by decide +kernel

private def box35051_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram99_run24.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398))).map Grid.toRows)
private def box35051_15_gram99_run32 : Option (Grid 11) := box35051_15_gram99_run32Rows.map Grid.ofRows
private theorem box35051_15_gram99_run32_eq : (box35051_15_gram99_run24.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398)) = box35051_15_gram99_run32 := by decide +kernel

private def box35051_15_gram99_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram99_run32.bind (run row35051Orientation.signs 7 0x842082a742a7a274a26342818261))).map Grid.toRows)
private def box35051_15_gram99_run40 : Option (Grid 11) := box35051_15_gram99_run40Rows.map Grid.ofRows
private theorem box35051_15_gram99_run40_eq : (box35051_15_gram99_run32.bind (run row35051Orientation.signs 7 0x842082a742a7a274a26342818261)) = box35051_15_gram99_run40 := by decide +kernel

private theorem box35051_15_gram99_run : box35051_15_gram97_right.bind (run row35051Orientation.signs 47 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a095706280918541534140315490a980a4802160823061988695a3956195a0956095a985849381938591549153914391809150919031) = box35051_15_gram99_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a095706280918541534140315490a980a4802160823061988695a3956195a0956095a985849381938591549153914391809150919031 box35051_15_gram99_run0_eq (run_from_eq row35051Orientation.signs 8 31 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a095706280918541534140315490a980a4802160823061988695a3956195a0956095a9858493 box35051_15_gram99_run8_eq (run_from_eq row35051Orientation.signs 8 23 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a095706280918541534140315490a980a48021608230 box35051_15_gram99_run16_eq (run_from_eq row35051Orientation.signs 8 15 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a09570628091 box35051_15_gram99_run24_eq (run_from_eq row35051Orientation.signs 8 7 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398 box35051_15_gram99_run32_eq (box35051_15_gram99_run40_eq)))))

def box35051_15_gram99 : Tree 11 := .close 47 0x842082a742a7a274a26342818261a4908490a48021608740321060a9a398619842a7a69586956395a095706280918541534140315490a980a4802160823061988695a3956195a0956095a985849381938591549153914391809150919031
private theorem box35051_15_gram99_checked : box35051_15_gram99.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram99_run (by decide +kernel)

def box35051_15_gram97 : Tree 11 := .split 3 0x609886958593 1 9 (108632260273402) box35051_15_gram98 box35051_15_gram99
private theorem box35051_15_gram97_checked : box35051_15_gram97.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram97_run box35051_15_gram97_left_eq box35051_15_gram97_right_eq box35051_15_gram98_checked box35051_15_gram99_checked

def box35051_15_gram93 : Tree 11 := .split 5 0x8193a083809140919031 5 9 (-89561212514430) box35051_15_gram94 box35051_15_gram97
private theorem box35051_15_gram93_checked : box35051_15_gram93.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram89_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram93_run box35051_15_gram93_left_eq box35051_15_gram93_right_eq box35051_15_gram94_checked box35051_15_gram97_checked

def box35051_15_gram89 : Tree 11 := .split 0 0x0 1 9 (98358558638638) box35051_15_gram90 box35051_15_gram93
private theorem box35051_15_gram89_checked : box35051_15_gram89.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram89_run box35051_15_gram89_left_eq box35051_15_gram89_right_eq box35051_15_gram90_checked box35051_15_gram93_checked

private theorem box35051_15_gram100_run : box35051_15_gram88_right.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram88_right :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram88_right

private def box35051_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram88_right 0 0 1 9 (98358558638638) false).map Grid.toRows)
private def box35051_15_gram100_left : Option (Grid 11) := box35051_15_gram100_leftRows.map Grid.ofRows
private theorem box35051_15_gram100_left_eq : splitChild? row35051Orientation.signs box35051_15_gram88_right 0 0 1 9 (98358558638638) false = box35051_15_gram100_left := by decide +kernel

private def box35051_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram88_right 0 0 1 9 (98358558638638) true).map Grid.toRows)
private def box35051_15_gram100_right : Option (Grid 11) := box35051_15_gram100_rightRows.map Grid.ofRows
private theorem box35051_15_gram100_right_eq : splitChild? row35051Orientation.signs box35051_15_gram88_right 0 0 1 9 (98358558638638) true = box35051_15_gram100_right := by decide +kernel

private def box35051_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram100_left.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a493a2635263a6536053a9813250a3985296a395a1956453a98153414031a4905490a1909250a095a985a0658593819354915391439150919031))).map Grid.toRows)
private def box35051_15_gram101_run0 : Option (Grid 11) := box35051_15_gram101_run0Rows.map Grid.ofRows
private theorem box35051_15_gram101_run0_eq : (box35051_15_gram100_left.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a493a2635263a6536053a9813250a3985296a395a1956453a98153414031a4905490a1909250a095a985a0658593819354915391439150919031)) = box35051_15_gram101_run0 := by decide +kernel

private def box35051_15_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram101_run0.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a493a2635263a6536053a9813250a3985296a395a1956453a98153414031a4905490a1909250a095a985))).map Grid.toRows)
private def box35051_15_gram101_run8 : Option (Grid 11) := box35051_15_gram101_run8Rows.map Grid.ofRows
private theorem box35051_15_gram101_run8_eq : (box35051_15_gram101_run0.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a493a2635263a6536053a9813250a3985296a395a1956453a98153414031a4905490a1909250a095a985)) = box35051_15_gram101_run8 := by decide +kernel

private def box35051_15_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram101_run8.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a493a2635263a6536053a9813250a3985296a395a1956453a981))).map Grid.toRows)
private def box35051_15_gram101_run16 : Option (Grid 11) := box35051_15_gram101_run16Rows.map Grid.ofRows
private theorem box35051_15_gram101_run16_eq : (box35051_15_gram101_run8.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a493a2635263a6536053a9813250a3985296a395a1956453a981)) = box35051_15_gram101_run16 := by decide +kernel

private def box35051_15_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram101_run16.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a493a2635263a6536053))).map Grid.toRows)
private def box35051_15_gram101_run24 : Option (Grid 11) := box35051_15_gram101_run24Rows.map Grid.ofRows
private theorem box35051_15_gram101_run24_eq : (box35051_15_gram101_run16.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a493a2635263a6536053)) = box35051_15_gram101_run24 := by decide +kernel

private def box35051_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram101_run24.bind (run row35051Orientation.signs 3 0x643242503250))).map Grid.toRows)
private def box35051_15_gram101_run32 : Option (Grid 11) := box35051_15_gram101_run32Rows.map Grid.ofRows
private theorem box35051_15_gram101_run32_eq : (box35051_15_gram101_run24.bind (run row35051Orientation.signs 3 0x643242503250)) = box35051_15_gram101_run32 := by decide +kernel

private theorem box35051_15_gram101_run : box35051_15_gram100_left.bind (run row35051Orientation.signs 35 0x6432425032505240642042a7a493a2635263a6536053a9813250a3985296a395a1956453a98153414031a4905490a1909250a095a985a0658593819354915391439150919031) = box35051_15_gram101_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x6432425032505240642042a7a493a2635263a6536053a9813250a3985296a395a1956453a98153414031a4905490a1909250a095a985a0658593819354915391439150919031 box35051_15_gram101_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x6432425032505240642042a7a493a2635263a6536053a9813250a3985296a395a1956453a98153414031a4905490a1909250a095a985 box35051_15_gram101_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x6432425032505240642042a7a493a2635263a6536053a9813250a3985296a395a1956453a981 box35051_15_gram101_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x6432425032505240642042a7a493a2635263a6536053 box35051_15_gram101_run24_eq (box35051_15_gram101_run32_eq))))

def box35051_15_gram101 : Tree 11 := .close 35 0x6432425032505240642042a7a493a2635263a6536053a9813250a3985296a395a1956453a98153414031a4905490a1909250a095a985a0658593819354915391439150919031
private theorem box35051_15_gram101_checked : box35051_15_gram101.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram101_run (by decide +kernel)

private def box35051_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram100_right.bind (run row35051Orientation.signs 8 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193a9538541534184905490a190a398a095a985809185414031549061956095849381936093a08343918091509140919031))).map Grid.toRows)
private def box35051_15_gram102_run0 : Option (Grid 11) := box35051_15_gram102_run0Rows.map Grid.ofRows
private theorem box35051_15_gram102_run0_eq : (box35051_15_gram100_right.bind (run row35051Orientation.signs 8 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193a9538541534184905490a190a398a095a985809185414031549061956095849381936093a08343918091509140919031)) = box35051_15_gram102_run0 := by decide +kernel

private def box35051_15_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram102_run0.bind (run row35051Orientation.signs 8 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193a9538541534184905490a190a398a095a9858091854140315490619560958493))).map Grid.toRows)
private def box35051_15_gram102_run8 : Option (Grid 11) := box35051_15_gram102_run8Rows.map Grid.ofRows
private theorem box35051_15_gram102_run8_eq : (box35051_15_gram102_run0.bind (run row35051Orientation.signs 8 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193a9538541534184905490a190a398a095a9858091854140315490619560958493)) = box35051_15_gram102_run8 := by decide +kernel

private def box35051_15_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram102_run8.bind (run row35051Orientation.signs 8 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193a9538541534184905490a190a398a095))).map Grid.toRows)
private def box35051_15_gram102_run16 : Option (Grid 11) := box35051_15_gram102_run16Rows.map Grid.ofRows
private theorem box35051_15_gram102_run16_eq : (box35051_15_gram102_run8.bind (run row35051Orientation.signs 8 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193a9538541534184905490a190a398a095)) = box35051_15_gram102_run16 := by decide +kernel

private def box35051_15_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram102_run16.bind (run row35051Orientation.signs 8 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193))).map Grid.toRows)
private def box35051_15_gram102_run24 : Option (Grid 11) := box35051_15_gram102_run24Rows.map Grid.ofRows
private theorem box35051_15_gram102_run24_eq : (box35051_15_gram102_run16.bind (run row35051Orientation.signs 8 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193)) = box35051_15_gram102_run24 := by decide +kernel

private def box35051_15_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram102_run24.bind (run row35051Orientation.signs 8 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a981))).map Grid.toRows)
private def box35051_15_gram102_run32 : Option (Grid 11) := box35051_15_gram102_run32Rows.map Grid.ofRows
private theorem box35051_15_gram102_run32_eq : (box35051_15_gram102_run24.bind (run row35051Orientation.signs 8 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a981)) = box35051_15_gram102_run32 := by decide +kernel

private def box35051_15_gram102_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram102_run32.bind (run row35051Orientation.signs 7 0x8074706287a176a187417194a193))).map Grid.toRows)
private def box35051_15_gram102_run40 : Option (Grid 11) := box35051_15_gram102_run40Rows.map Grid.ofRows
private theorem box35051_15_gram102_run40_eq : (box35051_15_gram102_run32.bind (run row35051Orientation.signs 7 0x8074706287a176a187417194a193)) = box35051_15_gram102_run40 := by decide +kernel

private theorem box35051_15_gram102_run : box35051_15_gram100_right.bind (run row35051Orientation.signs 47 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193a9538541534184905490a190a398a095a985809185414031549061956095849381936093a08343918091509140919031) = box35051_15_gram102_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193a9538541534184905490a190a398a095a985809185414031549061956095849381936093a08343918091509140919031 box35051_15_gram102_run0_eq (run_from_eq row35051Orientation.signs 8 31 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193a9538541534184905490a190a398a095a9858091854140315490619560958493 box35051_15_gram102_run8_eq (run_from_eq row35051Orientation.signs 8 23 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193a9538541534184905490a190a398a095 box35051_15_gram102_run16_eq (run_from_eq row35051Orientation.signs 8 15 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193 box35051_15_gram102_run24_eq (run_from_eq row35051Orientation.signs 8 7 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a981 box35051_15_gram102_run32_eq (box35051_15_gram102_run40_eq)))))

def box35051_15_gram102 : Tree 11 := .close 47 0x8074706287a176a187417194a193a65397a1a39861988695719497a1a98171a4a193a490a398a095a981a195a193a9538541534184905490a190a398a095a985809185414031549061956095849381936093a08343918091509140919031
private theorem box35051_15_gram102_checked : box35051_15_gram102.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram102_run (by decide +kernel)

def box35051_15_gram100 : Tree 11 := .split 0 0x0 1 9 (98358558638638) box35051_15_gram101 box35051_15_gram102
private theorem box35051_15_gram100_checked : box35051_15_gram100.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram100_run box35051_15_gram100_left_eq box35051_15_gram100_right_eq box35051_15_gram101_checked box35051_15_gram102_checked

def box35051_15_gram88 : Tree 11 := .split 0 0x0 5 9 (-77429228997425) box35051_15_gram89 box35051_15_gram100
private theorem box35051_15_gram88_checked : box35051_15_gram88.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram82_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram88_run box35051_15_gram88_left_eq box35051_15_gram88_right_eq box35051_15_gram89_checked box35051_15_gram100_checked

def box35051_15_gram82 : Tree 11 := .split 0 0x0 1 9 (77811155369110) box35051_15_gram83 box35051_15_gram88
private theorem box35051_15_gram82_checked : box35051_15_gram82.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram82_run box35051_15_gram82_left_eq box35051_15_gram82_right_eq box35051_15_gram83_checked box35051_15_gram88_checked

private def box35051_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram81_right.bind (run row35051Orientation.signs 1 0xa695))).map Grid.toRows)
private def box35051_15_gram103_run0 : Option (Grid 11) := box35051_15_gram103_run0Rows.map Grid.ofRows
private theorem box35051_15_gram103_run0_eq : (box35051_15_gram81_right.bind (run row35051Orientation.signs 1 0xa695)) = box35051_15_gram103_run0 := by decide +kernel

private theorem box35051_15_gram103_run : box35051_15_gram81_right.bind (run row35051Orientation.signs 1 0xa695) = box35051_15_gram103_run0 :=
  box35051_15_gram103_run0_eq

private def box35051_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram103_run0 0 0 1 9 (77811155369110) false).map Grid.toRows)
private def box35051_15_gram103_left : Option (Grid 11) := box35051_15_gram103_leftRows.map Grid.ofRows
private theorem box35051_15_gram103_left_eq : splitChild? row35051Orientation.signs box35051_15_gram103_run0 0 0 1 9 (77811155369110) false = box35051_15_gram103_left := by decide +kernel

private def box35051_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram103_run0 0 0 1 9 (77811155369110) true).map Grid.toRows)
private def box35051_15_gram103_right : Option (Grid 11) := box35051_15_gram103_rightRows.map Grid.ofRows
private theorem box35051_15_gram103_right_eq : splitChild? row35051Orientation.signs box35051_15_gram103_run0 0 0 1 9 (77811155369110) true = box35051_15_gram103_right := by decide +kernel

private def box35051_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram103_left.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a1657394819397627642613284916451423142503250213091848193526392539053403153213250213052636132849153215490325021502130918481935263849143915091325091848193526390538491325091845263325052105091))).map Grid.toRows)
private def box35051_15_gram104_run0 : Option (Grid 11) := box35051_15_gram104_run0Rows.map Grid.ofRows
private theorem box35051_15_gram104_run0_eq : (box35051_15_gram103_left.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a1657394819397627642613284916451423142503250213091848193526392539053403153213250213052636132849153215490325021502130918481935263849143915091325091848193526390538491325091845263325052105091)) = box35051_15_gram104_run0 := by decide +kernel

private def box35051_15_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram104_run0.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a16573948193976276426132849164514231425032502130918481935263925390534031532132502130526361328491532154903250215021309184819352638491439150913250918481935263))).map Grid.toRows)
private def box35051_15_gram104_run8 : Option (Grid 11) := box35051_15_gram104_run8Rows.map Grid.ofRows
private theorem box35051_15_gram104_run8_eq : (box35051_15_gram104_run0.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a16573948193976276426132849164514231425032502130918481935263925390534031532132502130526361328491532154903250215021309184819352638491439150913250918481935263)) = box35051_15_gram104_run8 := by decide +kernel

private def box35051_15_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram104_run8.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a165739481939762764261328491645142314250325021309184819352639253905340315321325021305263613284915321549032502150213091848193))).map Grid.toRows)
private def box35051_15_gram104_run16 : Option (Grid 11) := box35051_15_gram104_run16Rows.map Grid.ofRows
private theorem box35051_15_gram104_run16_eq : (box35051_15_gram104_run8.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a165739481939762764261328491645142314250325021309184819352639253905340315321325021305263613284915321549032502150213091848193)) = box35051_15_gram104_run16 := by decide +kernel

private def box35051_15_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram104_run16.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a1657394819397627642613284916451423142503250213091848193526392539053403153213250213052636132))).map Grid.toRows)
private def box35051_15_gram104_run24 : Option (Grid 11) := box35051_15_gram104_run24Rows.map Grid.ofRows
private theorem box35051_15_gram104_run24_eq : (box35051_15_gram104_run16.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a1657394819397627642613284916451423142503250213091848193526392539053403153213250213052636132)) = box35051_15_gram104_run24 := by decide +kernel

private def box35051_15_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram104_run24.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a16573948193976276426132849164514231425032502130918481935263))).map Grid.toRows)
private def box35051_15_gram104_run32 : Option (Grid 11) := box35051_15_gram104_run32Rows.map Grid.ofRows
private theorem box35051_15_gram104_run32_eq : (box35051_15_gram104_run24.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a16573948193976276426132849164514231425032502130918481935263)) = box35051_15_gram104_run32 := by decide +kernel

private def box35051_15_gram104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram104_run32.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a165739481939762764261328491))).map Grid.toRows)
private def box35051_15_gram104_run40 : Option (Grid 11) := box35051_15_gram104_run40Rows.map Grid.ofRows
private theorem box35051_15_gram104_run40_eq : (box35051_15_gram104_run32.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a165739481939762764261328491)) = box35051_15_gram104_run40 := by decide +kernel

private def box35051_15_gram104_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram104_run40.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a051))).map Grid.toRows)
private def box35051_15_gram104_run48 : Option (Grid 11) := box35051_15_gram104_run48Rows.map Grid.ofRows
private theorem box35051_15_gram104_run48_eq : (box35051_15_gram104_run40.bind (run row35051Orientation.signs 8 0x754175a871a887a5a195876476327532a981a94073647632a4816451a051)) = box35051_15_gram104_run48 := by decide +kernel

private def box35051_15_gram104_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram104_run48.bind (run row35051Orientation.signs 7 0x754175a871a887a5a19587647632))).map Grid.toRows)
private def box35051_15_gram104_run56 : Option (Grid 11) := box35051_15_gram104_run56Rows.map Grid.ofRows
private theorem box35051_15_gram104_run56_eq : (box35051_15_gram104_run48.bind (run row35051Orientation.signs 7 0x754175a871a887a5a19587647632)) = box35051_15_gram104_run56 := by decide +kernel

private theorem box35051_15_gram104_run : box35051_15_gram103_left.bind (run row35051Orientation.signs 63 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a1657394819397627642613284916451423142503250213091848193526392539053403153213250213052636132849153215490325021502130918481935263849143915091325091848193526390538491325091845263325052105091) = box35051_15_gram104_run56 :=
  run_from_eq row35051Orientation.signs 8 55 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a1657394819397627642613284916451423142503250213091848193526392539053403153213250213052636132849153215490325021502130918481935263849143915091325091848193526390538491325091845263325052105091 box35051_15_gram104_run0_eq (run_from_eq row35051Orientation.signs 8 47 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a16573948193976276426132849164514231425032502130918481935263925390534031532132502130526361328491532154903250215021309184819352638491439150913250918481935263 box35051_15_gram104_run8_eq (run_from_eq row35051Orientation.signs 8 39 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a165739481939762764261328491645142314250325021309184819352639253905340315321325021305263613284915321549032502150213091848193 box35051_15_gram104_run16_eq (run_from_eq row35051Orientation.signs 8 31 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a1657394819397627642613284916451423142503250213091848193526392539053403153213250213052636132 box35051_15_gram104_run24_eq (run_from_eq row35051Orientation.signs 8 23 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a16573948193976276426132849164514231425032502130918481935263 box35051_15_gram104_run32_eq (run_from_eq row35051Orientation.signs 8 15 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a165739481939762764261328491 box35051_15_gram104_run40_eq (run_from_eq row35051Orientation.signs 8 7 0x754175a871a887a5a195876476327532a981a94073647632a4816451a051 box35051_15_gram104_run48_eq (box35051_15_gram104_run56_eq)))))))

def box35051_15_gram104 : Tree 11 := .close 63 0x754175a871a887a5a195876476327532a981a94073647632a4816451a0518541a1657394819397627642613284916451423142503250213091848193526392539053403153213250213052636132849153215490325021502130918481935263849143915091325091848193526390538491325091845263325052105091
private theorem box35051_15_gram104_checked : box35051_15_gram104.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram104_run (by decide +kernel)

private def box35051_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram103_right.bind (run row35051Orientation.signs 8 0x403182308193a0834391809150919031))).map Grid.toRows)
private def box35051_15_gram105_run0 : Option (Grid 11) := box35051_15_gram105_run0Rows.map Grid.ofRows
private theorem box35051_15_gram105_run0_eq : (box35051_15_gram103_right.bind (run row35051Orientation.signs 8 0x403182308193a0834391809150919031)) = box35051_15_gram105_run0 := by decide +kernel

private theorem box35051_15_gram105_run : box35051_15_gram103_right.bind (run row35051Orientation.signs 8 0x403182308193a0834391809150919031) = box35051_15_gram105_run0 :=
  box35051_15_gram105_run0_eq

private def box35051_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram105_run0 0 0 5 9 (-28901294929407) false).map Grid.toRows)
private def box35051_15_gram105_left : Option (Grid 11) := box35051_15_gram105_leftRows.map Grid.ofRows
private theorem box35051_15_gram105_left_eq : splitChild? row35051Orientation.signs box35051_15_gram105_run0 0 0 5 9 (-28901294929407) false = box35051_15_gram105_left := by decide +kernel

private def box35051_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram105_run0 0 0 5 9 (-28901294929407) true).map Grid.toRows)
private def box35051_15_gram105_right : Option (Grid 11) := box35051_15_gram105_rightRows.map Grid.ofRows
private theorem box35051_15_gram105_right_eq : splitChild? row35051Orientation.signs box35051_15_gram105_run0 0 0 5 9 (-28901294929407) true = box35051_15_gram105_right := by decide +kernel

private def box35051_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram105_left.bind (run row35051Orientation.signs 8 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9a39871a4a493a193a983a653a39882968695a395a195a983a398a3956395a983a398a3956195a9858593509153415490))).map Grid.toRows)
private def box35051_15_gram106_run0 : Option (Grid 11) := box35051_15_gram106_run0Rows.map Grid.ofRows
private theorem box35051_15_gram106_run0_eq : (box35051_15_gram105_left.bind (run row35051Orientation.signs 8 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9a39871a4a493a193a983a653a39882968695a395a195a983a398a3956395a983a398a3956195a9858593509153415490)) = box35051_15_gram106_run0 := by decide +kernel

private def box35051_15_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram106_run0.bind (run row35051Orientation.signs 8 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9a39871a4a493a193a983a653a39882968695a395a195a983a398a3956395a983))).map Grid.toRows)
private def box35051_15_gram106_run8 : Option (Grid 11) := box35051_15_gram106_run8Rows.map Grid.ofRows
private theorem box35051_15_gram106_run8_eq : (box35051_15_gram106_run0.bind (run row35051Orientation.signs 8 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9a39871a4a493a193a983a653a39882968695a395a195a983a398a3956395a983)) = box35051_15_gram106_run8 := by decide +kernel

private def box35051_15_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram106_run8.bind (run row35051Orientation.signs 8 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9a39871a4a493a193a983a653a3988296))).map Grid.toRows)
private def box35051_15_gram106_run16 : Option (Grid 11) := box35051_15_gram106_run16Rows.map Grid.ofRows
private theorem box35051_15_gram106_run16_eq : (box35051_15_gram106_run8.bind (run row35051Orientation.signs 8 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9a39871a4a493a193a983a653a3988296)) = box35051_15_gram106_run16 := by decide +kernel

private def box35051_15_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram106_run16.bind (run row35051Orientation.signs 8 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9))).map Grid.toRows)
private def box35051_15_gram106_run24 : Option (Grid 11) := box35051_15_gram106_run24Rows.map Grid.ofRows
private theorem box35051_15_gram106_run24_eq : (box35051_15_gram106_run16.bind (run row35051Orientation.signs 8 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9)) = box35051_15_gram106_run24 := by decide +kernel

private def box35051_15_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram106_run24.bind (run row35051Orientation.signs 8 0xa271a270a230213032102187a0957094718450636072706297a187a176a1))).map Grid.toRows)
private def box35051_15_gram106_run32 : Option (Grid 11) := box35051_15_gram106_run32Rows.map Grid.ofRows
private theorem box35051_15_gram106_run32_eq : (box35051_15_gram106_run24.bind (run row35051Orientation.signs 8 0xa271a270a230213032102187a0957094718450636072706297a187a176a1)) = box35051_15_gram106_run32 := by decide +kernel

private def box35051_15_gram106_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram106_run32.bind (run row35051Orientation.signs 7 0xa271a270a230213032102187a095))).map Grid.toRows)
private def box35051_15_gram106_run40 : Option (Grid 11) := box35051_15_gram106_run40Rows.map Grid.ofRows
private theorem box35051_15_gram106_run40_eq : (box35051_15_gram106_run32.bind (run row35051Orientation.signs 7 0xa271a270a230213032102187a095)) = box35051_15_gram106_run40 := by decide +kernel

private theorem box35051_15_gram106_run : box35051_15_gram105_left.bind (run row35051Orientation.signs 47 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9a39871a4a493a193a983a653a39882968695a395a195a983a398a3956395a983a398a3956195a9858593509153415490) = box35051_15_gram106_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9a39871a4a493a193a983a653a39882968695a395a195a983a398a3956395a983a398a3956195a9858593509153415490 box35051_15_gram106_run0_eq (run_from_eq row35051Orientation.signs 8 31 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9a39871a4a493a193a983a653a39882968695a395a195a983a398a3956395a983 box35051_15_gram106_run8_eq (run_from_eq row35051Orientation.signs 8 23 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9a39871a4a493a193a983a653a3988296 box35051_15_gram106_run16_eq (run_from_eq row35051Orientation.signs 8 15 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9 box35051_15_gram106_run24_eq (run_from_eq row35051Orientation.signs 8 7 0xa271a270a230213032102187a0957094718450636072706297a187a176a1 box35051_15_gram106_run32_eq (box35051_15_gram106_run40_eq)))))

def box35051_15_gram106 : Tree 11 := .close 47 0xa271a270a230213032102187a0957094718450636072706297a187a176a171947094a193a653605397a153a961a9a39871a4a493a193a983a653a39882968695a395a195a983a398a3956395a983a398a3956195a9858593509153415490
private theorem box35051_15_gram106_checked : box35051_15_gram106.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram105_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram106_run (by decide +kernel)

private def box35051_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram105_right.bind (run row35051Orientation.signs 2 0x95315396))).map Grid.toRows)
private def box35051_15_gram107_run0 : Option (Grid 11) := box35051_15_gram107_run0Rows.map Grid.ofRows
private theorem box35051_15_gram107_run0_eq : (box35051_15_gram105_right.bind (run row35051Orientation.signs 2 0x95315396)) = box35051_15_gram107_run0 := by decide +kernel

private theorem box35051_15_gram107_run : box35051_15_gram105_right.bind (run row35051Orientation.signs 2 0x95315396) = box35051_15_gram107_run0 :=
  box35051_15_gram107_run0_eq

def box35051_15_gram107 : Tree 11 := .close 2 0x95315396
private theorem box35051_15_gram107_checked : box35051_15_gram107.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram105_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram107_run (by decide +kernel)

def box35051_15_gram105 : Tree 11 := .split 8 0x403182308193a0834391809150919031 5 9 (-28901294929407) box35051_15_gram106 box35051_15_gram107
private theorem box35051_15_gram105_checked : box35051_15_gram105.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram105_run box35051_15_gram105_left_eq box35051_15_gram105_right_eq box35051_15_gram106_checked box35051_15_gram107_checked

def box35051_15_gram103 : Tree 11 := .split 1 0xa695 1 9 (77811155369110) box35051_15_gram104 box35051_15_gram105
private theorem box35051_15_gram103_checked : box35051_15_gram103.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram103_run box35051_15_gram103_left_eq box35051_15_gram103_right_eq box35051_15_gram104_checked box35051_15_gram105_checked

def box35051_15_gram81 : Tree 11 := .split 0 0x0 5 9 (-53165261963416) box35051_15_gram82 box35051_15_gram103
private theorem box35051_15_gram81_checked : box35051_15_gram81.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram81_run box35051_15_gram81_left_eq box35051_15_gram81_right_eq box35051_15_gram82_checked box35051_15_gram103_checked

private def box35051_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram80_right.bind (run row35051Orientation.signs 1 0x7194))).map Grid.toRows)
private def box35051_15_gram108_run0 : Option (Grid 11) := box35051_15_gram108_run0Rows.map Grid.ofRows
private theorem box35051_15_gram108_run0_eq : (box35051_15_gram80_right.bind (run row35051Orientation.signs 1 0x7194)) = box35051_15_gram108_run0 := by decide +kernel

private theorem box35051_15_gram108_run : box35051_15_gram80_right.bind (run row35051Orientation.signs 1 0x7194) = box35051_15_gram108_run0 :=
  box35051_15_gram108_run0_eq

private def box35051_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram108_run0 0 0 5 9 (-53165261963416) false).map Grid.toRows)
private def box35051_15_gram108_left : Option (Grid 11) := box35051_15_gram108_leftRows.map Grid.ofRows
private theorem box35051_15_gram108_left_eq : splitChild? row35051Orientation.signs box35051_15_gram108_run0 0 0 5 9 (-53165261963416) false = box35051_15_gram108_left := by decide +kernel

private def box35051_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram108_run0 0 0 5 9 (-53165261963416) true).map Grid.toRows)
private def box35051_15_gram108_right : Option (Grid 11) := box35051_15_gram108_rightRows.map Grid.ofRows
private theorem box35051_15_gram108_right_eq : splitChild? row35051Orientation.signs box35051_15_gram108_run0 0 0 5 9 (-53165261963416) true = box35051_15_gram108_right := by decide +kernel

private def box35051_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram108_left.bind (run row35051Orientation.signs 1 0x9153))).map Grid.toRows)
private def box35051_15_gram109_run0 : Option (Grid 11) := box35051_15_gram109_run0Rows.map Grid.ofRows
private theorem box35051_15_gram109_run0_eq : (box35051_15_gram108_left.bind (run row35051Orientation.signs 1 0x9153)) = box35051_15_gram109_run0 := by decide +kernel

private theorem box35051_15_gram109_run : box35051_15_gram108_left.bind (run row35051Orientation.signs 1 0x9153) = box35051_15_gram109_run0 :=
  box35051_15_gram109_run0_eq

private def box35051_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram109_run0 0 0 1 9 (153549900253156) false).map Grid.toRows)
private def box35051_15_gram109_left : Option (Grid 11) := box35051_15_gram109_leftRows.map Grid.ofRows
private theorem box35051_15_gram109_left_eq : splitChild? row35051Orientation.signs box35051_15_gram109_run0 0 0 1 9 (153549900253156) false = box35051_15_gram109_left := by decide +kernel

private def box35051_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram109_run0 0 0 1 9 (153549900253156) true).map Grid.toRows)
private def box35051_15_gram109_right : Option (Grid 11) := box35051_15_gram109_rightRows.map Grid.ofRows
private theorem box35051_15_gram109_right_eq : splitChild? row35051Orientation.signs box35051_15_gram109_run0 0 0 1 9 (153549900253156) true = box35051_15_gram109_right := by decide +kernel

private def box35051_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram109_left.bind (run row35051Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box35051_15_gram110_run0 : Option (Grid 11) := box35051_15_gram110_run0Rows.map Grid.ofRows
private theorem box35051_15_gram110_run0_eq : (box35051_15_gram109_left.bind (run row35051Orientation.signs 2 0x40314391)) = box35051_15_gram110_run0 := by decide +kernel

private theorem box35051_15_gram110_run : box35051_15_gram109_left.bind (run row35051Orientation.signs 2 0x40314391) = box35051_15_gram110_run0 :=
  box35051_15_gram110_run0_eq

private def box35051_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram110_run0 0 0 5 9 (-77429228997425) false).map Grid.toRows)
private def box35051_15_gram110_left : Option (Grid 11) := box35051_15_gram110_leftRows.map Grid.ofRows
private theorem box35051_15_gram110_left_eq : splitChild? row35051Orientation.signs box35051_15_gram110_run0 0 0 5 9 (-77429228997425) false = box35051_15_gram110_left := by decide +kernel

private def box35051_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram110_run0 0 0 5 9 (-77429228997425) true).map Grid.toRows)
private def box35051_15_gram110_right : Option (Grid 11) := box35051_15_gram110_rightRows.map Grid.ofRows
private theorem box35051_15_gram110_right_eq : splitChild? row35051Orientation.signs box35051_15_gram110_run0 0 0 5 9 (-77429228997425) true = box35051_15_gram110_right := by decide +kernel

private theorem box35051_15_gram111_run : box35051_15_gram110_left.bind (run row35051Orientation.signs 0 0x0) = box35051_15_gram110_left :=
  run_from_zero row35051Orientation.signs 0 box35051_15_gram110_left

private def box35051_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram110_left 0 0 1 9 (136227931080661) false).map Grid.toRows)
private def box35051_15_gram111_left : Option (Grid 11) := box35051_15_gram111_leftRows.map Grid.ofRows
private theorem box35051_15_gram111_left_eq : splitChild? row35051Orientation.signs box35051_15_gram110_left 0 0 1 9 (136227931080661) false = box35051_15_gram111_left := by decide +kernel

private def box35051_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram110_left 0 0 1 9 (136227931080661) true).map Grid.toRows)
private def box35051_15_gram111_right : Option (Grid 11) := box35051_15_gram111_rightRows.map Grid.ofRows
private theorem box35051_15_gram111_right_eq : splitChild? row35051Orientation.signs box35051_15_gram110_left 0 0 1 9 (136227931080661) true = box35051_15_gram111_right := by decide +kernel

private def box35051_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram111_left.bind (run row35051Orientation.signs 8 0x84904031a0838043438180318193439150919031))).map Grid.toRows)
private def box35051_15_gram112_run0 : Option (Grid 11) := box35051_15_gram112_run0Rows.map Grid.ofRows
private theorem box35051_15_gram112_run0_eq : (box35051_15_gram111_left.bind (run row35051Orientation.signs 8 0x84904031a0838043438180318193439150919031)) = box35051_15_gram112_run0 := by decide +kernel

private def box35051_15_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram112_run0.bind (run row35051Orientation.signs 2 0x84904031))).map Grid.toRows)
private def box35051_15_gram112_run8 : Option (Grid 11) := box35051_15_gram112_run8Rows.map Grid.ofRows
private theorem box35051_15_gram112_run8_eq : (box35051_15_gram112_run0.bind (run row35051Orientation.signs 2 0x84904031)) = box35051_15_gram112_run8 := by decide +kernel

private theorem box35051_15_gram112_run : box35051_15_gram111_left.bind (run row35051Orientation.signs 10 0x84904031a0838043438180318193439150919031) = box35051_15_gram112_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x84904031a0838043438180318193439150919031 box35051_15_gram112_run0_eq (box35051_15_gram112_run8_eq)

private def box35051_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram112_run8 0 0 5 9 (-89561212514430) false).map Grid.toRows)
private def box35051_15_gram112_left : Option (Grid 11) := box35051_15_gram112_leftRows.map Grid.ofRows
private theorem box35051_15_gram112_left_eq : splitChild? row35051Orientation.signs box35051_15_gram112_run8 0 0 5 9 (-89561212514430) false = box35051_15_gram112_left := by decide +kernel

private def box35051_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram112_run8 0 0 5 9 (-89561212514430) true).map Grid.toRows)
private def box35051_15_gram112_right : Option (Grid 11) := box35051_15_gram112_rightRows.map Grid.ofRows
private theorem box35051_15_gram112_right_eq : splitChild? row35051Orientation.signs box35051_15_gram112_run8 0 0 5 9 (-89561212514430) true = box35051_15_gram112_right := by decide +kernel

private def box35051_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram112_left.bind (run row35051Orientation.signs 8 0x8421829021909240213082a742a79265a263526342533261a490a980215087403210a398a6956395a095526370625341a98052602160521063956195a0956095a9856094859364535491509153415490))).map Grid.toRows)
private def box35051_15_gram113_run0 : Option (Grid 11) := box35051_15_gram113_run0Rows.map Grid.ofRows
private theorem box35051_15_gram113_run0_eq : (box35051_15_gram112_left.bind (run row35051Orientation.signs 8 0x8421829021909240213082a742a79265a263526342533261a490a980215087403210a398a6956395a095526370625341a98052602160521063956195a0956095a9856094859364535491509153415490)) = box35051_15_gram113_run0 := by decide +kernel

private def box35051_15_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram113_run0.bind (run row35051Orientation.signs 8 0x8421829021909240213082a742a79265a263526342533261a490a980215087403210a398a6956395a095526370625341a98052602160521063956195a0956095))).map Grid.toRows)
private def box35051_15_gram113_run8 : Option (Grid 11) := box35051_15_gram113_run8Rows.map Grid.ofRows
private theorem box35051_15_gram113_run8_eq : (box35051_15_gram113_run0.bind (run row35051Orientation.signs 8 0x8421829021909240213082a742a79265a263526342533261a490a980215087403210a398a6956395a095526370625341a98052602160521063956195a0956095)) = box35051_15_gram113_run8 := by decide +kernel

private def box35051_15_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram113_run8.bind (run row35051Orientation.signs 8 0x8421829021909240213082a742a79265a263526342533261a490a980215087403210a398a6956395a095526370625341))).map Grid.toRows)
private def box35051_15_gram113_run16 : Option (Grid 11) := box35051_15_gram113_run16Rows.map Grid.ofRows
private theorem box35051_15_gram113_run16_eq : (box35051_15_gram113_run8.bind (run row35051Orientation.signs 8 0x8421829021909240213082a742a79265a263526342533261a490a980215087403210a398a6956395a095526370625341)) = box35051_15_gram113_run16 := by decide +kernel

private def box35051_15_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram113_run16.bind (run row35051Orientation.signs 8 0x8421829021909240213082a742a79265a263526342533261a490a98021508740))).map Grid.toRows)
private def box35051_15_gram113_run24 : Option (Grid 11) := box35051_15_gram113_run24Rows.map Grid.ofRows
private theorem box35051_15_gram113_run24_eq : (box35051_15_gram113_run16.bind (run row35051Orientation.signs 8 0x8421829021909240213082a742a79265a263526342533261a490a98021508740)) = box35051_15_gram113_run24 := by decide +kernel

private def box35051_15_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram113_run24.bind (run row35051Orientation.signs 8 0x8421829021909240213082a742a79265))).map Grid.toRows)
private def box35051_15_gram113_run32 : Option (Grid 11) := box35051_15_gram113_run32Rows.map Grid.ofRows
private theorem box35051_15_gram113_run32_eq : (box35051_15_gram113_run24.bind (run row35051Orientation.signs 8 0x8421829021909240213082a742a79265)) = box35051_15_gram113_run32 := by decide +kernel

private theorem box35051_15_gram113_run : box35051_15_gram112_left.bind (run row35051Orientation.signs 40 0x8421829021909240213082a742a79265a263526342533261a490a980215087403210a398a6956395a095526370625341a98052602160521063956195a0956095a9856094859364535491509153415490) = box35051_15_gram113_run32 :=
  run_from_eq row35051Orientation.signs 8 32 0x8421829021909240213082a742a79265a263526342533261a490a980215087403210a398a6956395a095526370625341a98052602160521063956195a0956095a9856094859364535491509153415490 box35051_15_gram113_run0_eq (run_from_eq row35051Orientation.signs 8 24 0x8421829021909240213082a742a79265a263526342533261a490a980215087403210a398a6956395a095526370625341a98052602160521063956195a0956095 box35051_15_gram113_run8_eq (run_from_eq row35051Orientation.signs 8 16 0x8421829021909240213082a742a79265a263526342533261a490a980215087403210a398a6956395a095526370625341 box35051_15_gram113_run16_eq (run_from_eq row35051Orientation.signs 8 8 0x8421829021909240213082a742a79265a263526342533261a490a98021508740 box35051_15_gram113_run24_eq (box35051_15_gram113_run32_eq))))

def box35051_15_gram113 : Tree 11 := .close 40 0x8421829021909240213082a742a79265a263526342533261a490a980215087403210a398a6956395a095526370625341a98052602160521063956195a0956095a9856094859364535491509153415490
private theorem box35051_15_gram113_checked : box35051_15_gram113.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram113_run (by decide +kernel)

private def box35051_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram112_right.bind (run row35051Orientation.signs 8 0x974070a9974097848740706260a9a695a095a980a095a9806195a095a9858593))).map Grid.toRows)
private def box35051_15_gram114_run0 : Option (Grid 11) := box35051_15_gram114_run0Rows.map Grid.ofRows
private theorem box35051_15_gram114_run0_eq : (box35051_15_gram112_right.bind (run row35051Orientation.signs 8 0x974070a9974097848740706260a9a695a095a980a095a9806195a095a9858593)) = box35051_15_gram114_run0 := by decide +kernel

private def box35051_15_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram114_run0.bind (run row35051Orientation.signs 8 0x974070a9974097848740706260a9a695))).map Grid.toRows)
private def box35051_15_gram114_run8 : Option (Grid 11) := box35051_15_gram114_run8Rows.map Grid.ofRows
private theorem box35051_15_gram114_run8_eq : (box35051_15_gram114_run0.bind (run row35051Orientation.signs 8 0x974070a9974097848740706260a9a695)) = box35051_15_gram114_run8 := by decide +kernel

private theorem box35051_15_gram114_run : box35051_15_gram112_right.bind (run row35051Orientation.signs 16 0x974070a9974097848740706260a9a695a095a980a095a9806195a095a9858593) = box35051_15_gram114_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x974070a9974097848740706260a9a695a095a980a095a9806195a095a9858593 box35051_15_gram114_run0_eq (box35051_15_gram114_run8_eq)

private def box35051_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram114_run8 0 0 1 9 (127566946494413) false).map Grid.toRows)
private def box35051_15_gram114_left : Option (Grid 11) := box35051_15_gram114_leftRows.map Grid.ofRows
private theorem box35051_15_gram114_left_eq : splitChild? row35051Orientation.signs box35051_15_gram114_run8 0 0 1 9 (127566946494413) false = box35051_15_gram114_left := by decide +kernel

private def box35051_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram114_run8 0 0 1 9 (127566946494413) true).map Grid.toRows)
private def box35051_15_gram114_right : Option (Grid 11) := box35051_15_gram114_rightRows.map Grid.ofRows
private theorem box35051_15_gram114_right_eq : splitChild? row35051Orientation.signs box35051_15_gram114_run8 0 0 1 9 (127566946494413) true = box35051_15_gram114_right := by decide +kernel

private def box35051_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram114_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382612160612060a9a39882a7a69586956395a0748593706253414031a490a9808740762070a9a095609584938193804354914391809150919031))).map Grid.toRows)
private def box35051_15_gram115_run0 : Option (Grid 11) := box35051_15_gram115_run0Rows.map Grid.ofRows
private theorem box35051_15_gram115_run0_eq : (box35051_15_gram114_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382612160612060a9a39882a7a69586956395a0748593706253414031a490a9808740762070a9a095609584938193804354914391809150919031)) = box35051_15_gram115_run0 := by decide +kernel

private def box35051_15_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram115_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382612160612060a9a39882a7a69586956395a0748593706253414031a490a9808740762070a9a0956095))).map Grid.toRows)
private def box35051_15_gram115_run8 : Option (Grid 11) := box35051_15_gram115_run8Rows.map Grid.ofRows
private theorem box35051_15_gram115_run8_eq : (box35051_15_gram115_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382612160612060a9a39882a7a69586956395a0748593706253414031a490a9808740762070a9a0956095)) = box35051_15_gram115_run8 := by decide +kernel

private def box35051_15_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram115_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382612160612060a9a39882a7a69586956395a074859370625341))).map Grid.toRows)
private def box35051_15_gram115_run16 : Option (Grid 11) := box35051_15_gram115_run16Rows.map Grid.ofRows
private theorem box35051_15_gram115_run16_eq : (box35051_15_gram115_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382612160612060a9a39882a7a69586956395a074859370625341)) = box35051_15_gram115_run16 := by decide +kernel

private def box35051_15_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram115_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382612160612060a9a398))).map Grid.toRows)
private def box35051_15_gram115_run24 : Option (Grid 11) := box35051_15_gram115_run24Rows.map Grid.ofRows
private theorem box35051_15_gram115_run24_eq : (box35051_15_gram115_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382612160612060a9a398)) = box35051_15_gram115_run24 := by decide +kernel

private def box35051_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram115_run24.bind (run row35051Orientation.signs 3 0x328082403240))).map Grid.toRows)
private def box35051_15_gram115_run32 : Option (Grid 11) := box35051_15_gram115_run32Rows.map Grid.ofRows
private theorem box35051_15_gram115_run32_eq : (box35051_15_gram115_run24.bind (run row35051Orientation.signs 3 0x328082403240)) = box35051_15_gram115_run32 := by decide +kernel

private theorem box35051_15_gram115_run : box35051_15_gram114_left.bind (run row35051Orientation.signs 35 0x328082403240321042a7a26382612160612060a9a39882a7a69586956395a0748593706253414031a490a9808740762070a9a095609584938193804354914391809150919031) = box35051_15_gram115_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x328082403240321042a7a26382612160612060a9a39882a7a69586956395a0748593706253414031a490a9808740762070a9a095609584938193804354914391809150919031 box35051_15_gram115_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x328082403240321042a7a26382612160612060a9a39882a7a69586956395a0748593706253414031a490a9808740762070a9a0956095 box35051_15_gram115_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x328082403240321042a7a26382612160612060a9a39882a7a69586956395a074859370625341 box35051_15_gram115_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x328082403240321042a7a26382612160612060a9a398 box35051_15_gram115_run24_eq (box35051_15_gram115_run32_eq))))

def box35051_15_gram115 : Tree 11 := .close 35 0x328082403240321042a7a26382612160612060a9a39882a7a69586956395a0748593706253414031a490a9808740762070a9a095609584938193804354914391809150919031
private theorem box35051_15_gram115_checked : box35051_15_gram115.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram114_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram115_run (by decide +kernel)

private def box35051_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram114_right.bind (run row35051Orientation.signs 8 0xa074a0727062a260762070a960a9a695a07470624031a490a980762070a9a09560954391809150919031))).map Grid.toRows)
private def box35051_15_gram116_run0 : Option (Grid 11) := box35051_15_gram116_run0Rows.map Grid.ofRows
private theorem box35051_15_gram116_run0_eq : (box35051_15_gram114_right.bind (run row35051Orientation.signs 8 0xa074a0727062a260762070a960a9a695a07470624031a490a980762070a9a09560954391809150919031)) = box35051_15_gram116_run0 := by decide +kernel

private def box35051_15_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram116_run0.bind (run row35051Orientation.signs 8 0xa074a0727062a260762070a960a9a695a07470624031a490a980))).map Grid.toRows)
private def box35051_15_gram116_run8 : Option (Grid 11) := box35051_15_gram116_run8Rows.map Grid.ofRows
private theorem box35051_15_gram116_run8_eq : (box35051_15_gram116_run0.bind (run row35051Orientation.signs 8 0xa074a0727062a260762070a960a9a695a07470624031a490a980)) = box35051_15_gram116_run8 := by decide +kernel

private def box35051_15_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram116_run8.bind (run row35051Orientation.signs 5 0xa074a0727062a2607620))).map Grid.toRows)
private def box35051_15_gram116_run16 : Option (Grid 11) := box35051_15_gram116_run16Rows.map Grid.ofRows
private theorem box35051_15_gram116_run16_eq : (box35051_15_gram116_run8.bind (run row35051Orientation.signs 5 0xa074a0727062a2607620)) = box35051_15_gram116_run16 := by decide +kernel

private theorem box35051_15_gram116_run : box35051_15_gram114_right.bind (run row35051Orientation.signs 21 0xa074a0727062a260762070a960a9a695a07470624031a490a980762070a9a09560954391809150919031) = box35051_15_gram116_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0xa074a0727062a260762070a960a9a695a07470624031a490a980762070a9a09560954391809150919031 box35051_15_gram116_run0_eq (run_from_eq row35051Orientation.signs 8 5 0xa074a0727062a260762070a960a9a695a07470624031a490a980 box35051_15_gram116_run8_eq (box35051_15_gram116_run16_eq))

def box35051_15_gram116 : Tree 11 := .close 21 0xa074a0727062a260762070a960a9a695a07470624031a490a980762070a9a09560954391809150919031
private theorem box35051_15_gram116_checked : box35051_15_gram116.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram116_run (by decide +kernel)

def box35051_15_gram114 : Tree 11 := .split 16 0x974070a9974097848740706260a9a695a095a980a095a9806195a095a9858593 1 9 (127566946494413) box35051_15_gram115 box35051_15_gram116
private theorem box35051_15_gram114_checked : box35051_15_gram114.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram114_run box35051_15_gram114_left_eq box35051_15_gram114_right_eq box35051_15_gram115_checked box35051_15_gram116_checked

def box35051_15_gram112 : Tree 11 := .split 10 0x84904031a0838043438180318193439150919031 5 9 (-89561212514430) box35051_15_gram113 box35051_15_gram114
private theorem box35051_15_gram112_checked : box35051_15_gram112.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram111_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram112_run box35051_15_gram112_left_eq box35051_15_gram112_right_eq box35051_15_gram113_checked box35051_15_gram114_checked

private def box35051_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram111_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_15_gram117_run0 : Option (Grid 11) := box35051_15_gram117_run0Rows.map Grid.ofRows
private theorem box35051_15_gram117_run0_eq : (box35051_15_gram111_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_15_gram117_run0 := by decide +kernel

private theorem box35051_15_gram117_run : box35051_15_gram111_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_15_gram117_run0 :=
  box35051_15_gram117_run0_eq

def box35051_15_gram117 : Tree 11 := .close 1 0x9051
private theorem box35051_15_gram117_checked : box35051_15_gram117.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram117_run (by decide +kernel)

def box35051_15_gram111 : Tree 11 := .split 0 0x0 1 9 (136227931080661) box35051_15_gram112 box35051_15_gram117
private theorem box35051_15_gram111_checked : box35051_15_gram111.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram110_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram111_run box35051_15_gram111_left_eq box35051_15_gram111_right_eq box35051_15_gram112_checked box35051_15_gram117_checked

private def box35051_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram110_right.bind (run row35051Orientation.signs 3 0xa395a9858593))).map Grid.toRows)
private def box35051_15_gram118_run0 : Option (Grid 11) := box35051_15_gram118_run0Rows.map Grid.ofRows
private theorem box35051_15_gram118_run0_eq : (box35051_15_gram110_right.bind (run row35051Orientation.signs 3 0xa395a9858593)) = box35051_15_gram118_run0 := by decide +kernel

private theorem box35051_15_gram118_run : box35051_15_gram110_right.bind (run row35051Orientation.signs 3 0xa395a9858593) = box35051_15_gram118_run0 :=
  box35051_15_gram118_run0_eq

private def box35051_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram118_run0 0 0 1 9 (136227931080661) false).map Grid.toRows)
private def box35051_15_gram118_left : Option (Grid 11) := box35051_15_gram118_leftRows.map Grid.ofRows
private theorem box35051_15_gram118_left_eq : splitChild? row35051Orientation.signs box35051_15_gram118_run0 0 0 1 9 (136227931080661) false = box35051_15_gram118_left := by decide +kernel

private def box35051_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram118_run0 0 0 1 9 (136227931080661) true).map Grid.toRows)
private def box35051_15_gram118_right : Option (Grid 11) := box35051_15_gram118_rightRows.map Grid.ofRows
private theorem box35051_15_gram118_right_eq : splitChild? row35051Orientation.signs box35051_15_gram118_run0 0 0 1 9 (136227931080661) true = box35051_15_gram118_right := by decide +kernel

private def box35051_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram118_left.bind (run row35051Orientation.signs 8 0x849060988695a095a0838043803140318193439150919031))).map Grid.toRows)
private def box35051_15_gram119_run0 : Option (Grid 11) := box35051_15_gram119_run0Rows.map Grid.ofRows
private theorem box35051_15_gram119_run0_eq : (box35051_15_gram118_left.bind (run row35051Orientation.signs 8 0x849060988695a095a0838043803140318193439150919031)) = box35051_15_gram119_run0 := by decide +kernel

private def box35051_15_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram119_run0.bind (run row35051Orientation.signs 4 0x849060988695a095))).map Grid.toRows)
private def box35051_15_gram119_run8 : Option (Grid 11) := box35051_15_gram119_run8Rows.map Grid.ofRows
private theorem box35051_15_gram119_run8_eq : (box35051_15_gram119_run0.bind (run row35051Orientation.signs 4 0x849060988695a095)) = box35051_15_gram119_run8 := by decide +kernel

private theorem box35051_15_gram119_run : box35051_15_gram118_left.bind (run row35051Orientation.signs 12 0x849060988695a095a0838043803140318193439150919031) = box35051_15_gram119_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x849060988695a095a0838043803140318193439150919031 box35051_15_gram119_run0_eq (box35051_15_gram119_run8_eq)

private def box35051_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram119_run8 0 0 5 9 (-65297245480421) false).map Grid.toRows)
private def box35051_15_gram119_left : Option (Grid 11) := box35051_15_gram119_leftRows.map Grid.ofRows
private theorem box35051_15_gram119_left_eq : splitChild? row35051Orientation.signs box35051_15_gram119_run8 0 0 5 9 (-65297245480421) false = box35051_15_gram119_left := by decide +kernel

private def box35051_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram119_run8 0 0 5 9 (-65297245480421) true).map Grid.toRows)
private def box35051_15_gram119_right : Option (Grid 11) := box35051_15_gram119_rightRows.map Grid.ofRows
private theorem box35051_15_gram119_right_eq : splitChild? row35051Orientation.signs box35051_15_gram119_run8 0 0 5 9 (-65297245480421) true = box35051_15_gram119_right := by decide +kernel

private def box35051_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram119_left.bind (run row35051Orientation.signs 5 0xa980a09552635490a980))).map Grid.toRows)
private def box35051_15_gram120_run0 : Option (Grid 11) := box35051_15_gram120_run0Rows.map Grid.ofRows
private theorem box35051_15_gram120_run0_eq : (box35051_15_gram119_left.bind (run row35051Orientation.signs 5 0xa980a09552635490a980)) = box35051_15_gram120_run0 := by decide +kernel

private theorem box35051_15_gram120_run : box35051_15_gram119_left.bind (run row35051Orientation.signs 5 0xa980a09552635490a980) = box35051_15_gram120_run0 :=
  box35051_15_gram120_run0_eq

private def box35051_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram120_run0 0 0 1 9 (127566946494413) false).map Grid.toRows)
private def box35051_15_gram120_left : Option (Grid 11) := box35051_15_gram120_leftRows.map Grid.ofRows
private theorem box35051_15_gram120_left_eq : splitChild? row35051Orientation.signs box35051_15_gram120_run0 0 0 1 9 (127566946494413) false = box35051_15_gram120_left := by decide +kernel

private def box35051_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram120_run0 0 0 1 9 (127566946494413) true).map Grid.toRows)
private def box35051_15_gram120_right : Option (Grid 11) := box35051_15_gram120_rightRows.map Grid.ofRows
private theorem box35051_15_gram120_right_eq : splitChild? row35051Orientation.signs box35051_15_gram120_run0 0 0 1 9 (127566946494413) true = box35051_15_gram120_right := by decide +kernel

private def box35051_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram120_left.bind (run row35051Orientation.signs 8 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095809142818261854153414031a4908490a980216092508230619886956495a09560958193859154914391809150919031))).map Grid.toRows)
private def box35051_15_gram121_run0 : Option (Grid 11) := box35051_15_gram121_run0Rows.map Grid.ofRows
private theorem box35051_15_gram121_run0_eq : (box35051_15_gram120_left.bind (run row35051Orientation.signs 8 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095809142818261854153414031a4908490a980216092508230619886956495a09560958193859154914391809150919031)) = box35051_15_gram121_run0 := by decide +kernel

private def box35051_15_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram121_run0.bind (run row35051Orientation.signs 8 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095809142818261854153414031a4908490a980216092508230619886956495a095))).map Grid.toRows)
private def box35051_15_gram121_run8 : Option (Grid 11) := box35051_15_gram121_run8Rows.map Grid.ofRows
private theorem box35051_15_gram121_run8_eq : (box35051_15_gram121_run0.bind (run row35051Orientation.signs 8 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095809142818261854153414031a4908490a980216092508230619886956495a095)) = box35051_15_gram121_run8 := by decide +kernel

private def box35051_15_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram121_run8.bind (run row35051Orientation.signs 8 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095809142818261854153414031a4908490))).map Grid.toRows)
private def box35051_15_gram121_run16 : Option (Grid 11) := box35051_15_gram121_run16Rows.map Grid.ofRows
private theorem box35051_15_gram121_run16_eq : (box35051_15_gram121_run8.bind (run row35051Orientation.signs 8 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095809142818261854153414031a4908490)) = box35051_15_gram121_run16 := by decide +kernel

private def box35051_15_gram121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram121_run16.bind (run row35051Orientation.signs 8 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095))).map Grid.toRows)
private def box35051_15_gram121_run24 : Option (Grid 11) := box35051_15_gram121_run24Rows.map Grid.ofRows
private theorem box35051_15_gram121_run24_eq : (box35051_15_gram121_run16.bind (run row35051Orientation.signs 8 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095)) = box35051_15_gram121_run24 := by decide +kernel

private def box35051_15_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram121_run24.bind (run row35051Orientation.signs 8 0x643242818261849082902160924032406420321060a9))).map Grid.toRows)
private def box35051_15_gram121_run32 : Option (Grid 11) := box35051_15_gram121_run32Rows.map Grid.ofRows
private theorem box35051_15_gram121_run32_eq : (box35051_15_gram121_run24.bind (run row35051Orientation.signs 8 0x643242818261849082902160924032406420321060a9)) = box35051_15_gram121_run32 := by decide +kernel

private def box35051_15_gram121_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram121_run32.bind (run row35051Orientation.signs 3 0x643242818261))).map Grid.toRows)
private def box35051_15_gram121_run40 : Option (Grid 11) := box35051_15_gram121_run40Rows.map Grid.ofRows
private theorem box35051_15_gram121_run40_eq : (box35051_15_gram121_run32.bind (run row35051Orientation.signs 3 0x643242818261)) = box35051_15_gram121_run40 := by decide +kernel

private theorem box35051_15_gram121_run : box35051_15_gram120_left.bind (run row35051Orientation.signs 43 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095809142818261854153414031a4908490a980216092508230619886956495a09560958193859154914391809150919031) = box35051_15_gram121_run40 :=
  run_from_eq row35051Orientation.signs 8 35 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095809142818261854153414031a4908490a980216092508230619886956495a09560958193859154914391809150919031 box35051_15_gram121_run0_eq (run_from_eq row35051Orientation.signs 8 27 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095809142818261854153414031a4908490a980216092508230619886956495a095 box35051_15_gram121_run8_eq (run_from_eq row35051Orientation.signs 8 19 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095809142818261854153414031a4908490 box35051_15_gram121_run16_eq (run_from_eq row35051Orientation.signs 8 11 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095 box35051_15_gram121_run24_eq (run_from_eq row35051Orientation.signs 8 3 0x643242818261849082902160924032406420321060a9 box35051_15_gram121_run32_eq (box35051_15_gram121_run40_eq)))))

def box35051_15_gram121 : Tree 11 := .close 43 0x643242818261849082902160924032406420321060a9619842a7a2968296a69586956395a095809142818261854153414031a4908490a980216092508230619886956495a09560958193859154914391809150919031
private theorem box35051_15_gram121_checked : box35051_15_gram121.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram120_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram121_run (by decide +kernel)

private def box35051_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram120_right.bind (run row35051Orientation.signs 8 0x76a0a670762076a970a960a9a695a0747062a9809740762060a9a695a09570a497847062408180318490a980a480a0956095849381938043439150919031))).map Grid.toRows)
private def box35051_15_gram122_run0 : Option (Grid 11) := box35051_15_gram122_run0Rows.map Grid.ofRows
private theorem box35051_15_gram122_run0_eq : (box35051_15_gram120_right.bind (run row35051Orientation.signs 8 0x76a0a670762076a970a960a9a695a0747062a9809740762060a9a695a09570a497847062408180318490a980a480a0956095849381938043439150919031)) = box35051_15_gram122_run0 := by decide +kernel

private def box35051_15_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram122_run0.bind (run row35051Orientation.signs 8 0x76a0a670762076a970a960a9a695a0747062a9809740762060a9a695a09570a497847062408180318490a980a480))).map Grid.toRows)
private def box35051_15_gram122_run8 : Option (Grid 11) := box35051_15_gram122_run8Rows.map Grid.ofRows
private theorem box35051_15_gram122_run8_eq : (box35051_15_gram122_run0.bind (run row35051Orientation.signs 8 0x76a0a670762076a970a960a9a695a0747062a9809740762060a9a695a09570a497847062408180318490a980a480)) = box35051_15_gram122_run8 := by decide +kernel

private def box35051_15_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram122_run8.bind (run row35051Orientation.signs 8 0x76a0a670762076a970a960a9a695a0747062a9809740762060a9a695a095))).map Grid.toRows)
private def box35051_15_gram122_run16 : Option (Grid 11) := box35051_15_gram122_run16Rows.map Grid.ofRows
private theorem box35051_15_gram122_run16_eq : (box35051_15_gram122_run8.bind (run row35051Orientation.signs 8 0x76a0a670762076a970a960a9a695a0747062a9809740762060a9a695a095)) = box35051_15_gram122_run16 := by decide +kernel

private def box35051_15_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram122_run16.bind (run row35051Orientation.signs 7 0x76a0a670762076a970a960a9a695))).map Grid.toRows)
private def box35051_15_gram122_run24 : Option (Grid 11) := box35051_15_gram122_run24Rows.map Grid.ofRows
private theorem box35051_15_gram122_run24_eq : (box35051_15_gram122_run16.bind (run row35051Orientation.signs 7 0x76a0a670762076a970a960a9a695)) = box35051_15_gram122_run24 := by decide +kernel

private theorem box35051_15_gram122_run : box35051_15_gram120_right.bind (run row35051Orientation.signs 31 0x76a0a670762076a970a960a9a695a0747062a9809740762060a9a695a09570a497847062408180318490a980a480a0956095849381938043439150919031) = box35051_15_gram122_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0x76a0a670762076a970a960a9a695a0747062a9809740762060a9a695a09570a497847062408180318490a980a480a0956095849381938043439150919031 box35051_15_gram122_run0_eq (run_from_eq row35051Orientation.signs 8 15 0x76a0a670762076a970a960a9a695a0747062a9809740762060a9a695a09570a497847062408180318490a980a480 box35051_15_gram122_run8_eq (run_from_eq row35051Orientation.signs 8 7 0x76a0a670762076a970a960a9a695a0747062a9809740762060a9a695a095 box35051_15_gram122_run16_eq (box35051_15_gram122_run24_eq)))

def box35051_15_gram122 : Tree 11 := .close 31 0x76a0a670762076a970a960a9a695a0747062a9809740762060a9a695a09570a497847062408180318490a980a480a0956095849381938043439150919031
private theorem box35051_15_gram122_checked : box35051_15_gram122.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram122_run (by decide +kernel)

def box35051_15_gram120 : Tree 11 := .split 5 0xa980a09552635490a980 1 9 (127566946494413) box35051_15_gram121 box35051_15_gram122
private theorem box35051_15_gram120_checked : box35051_15_gram120.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram119_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram120_run box35051_15_gram120_left_eq box35051_15_gram120_right_eq box35051_15_gram121_checked box35051_15_gram122_checked

private def box35051_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram119_right.bind (run row35051Orientation.signs 8 0x431040a77094a074706297a176a1a48161a5a695a09571a4a193a981a481a398a195a193a983a480a398a3955341a9806195a0956095549150915490a980))).map Grid.toRows)
private def box35051_15_gram123_run0 : Option (Grid 11) := box35051_15_gram123_run0Rows.map Grid.ofRows
private theorem box35051_15_gram123_run0_eq : (box35051_15_gram119_right.bind (run row35051Orientation.signs 8 0x431040a77094a074706297a176a1a48161a5a695a09571a4a193a981a481a398a195a193a983a480a398a3955341a9806195a0956095549150915490a980)) = box35051_15_gram123_run0 := by decide +kernel

private def box35051_15_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram123_run0.bind (run row35051Orientation.signs 8 0x431040a77094a074706297a176a1a48161a5a695a09571a4a193a981a481a398a195a193a983a480a398a3955341))).map Grid.toRows)
private def box35051_15_gram123_run8 : Option (Grid 11) := box35051_15_gram123_run8Rows.map Grid.ofRows
private theorem box35051_15_gram123_run8_eq : (box35051_15_gram123_run0.bind (run row35051Orientation.signs 8 0x431040a77094a074706297a176a1a48161a5a695a09571a4a193a981a481a398a195a193a983a480a398a3955341)) = box35051_15_gram123_run8 := by decide +kernel

private def box35051_15_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram123_run8.bind (run row35051Orientation.signs 8 0x431040a77094a074706297a176a1a48161a5a695a09571a4a193a981a481))).map Grid.toRows)
private def box35051_15_gram123_run16 : Option (Grid 11) := box35051_15_gram123_run16Rows.map Grid.ofRows
private theorem box35051_15_gram123_run16_eq : (box35051_15_gram123_run8.bind (run row35051Orientation.signs 8 0x431040a77094a074706297a176a1a48161a5a695a09571a4a193a981a481)) = box35051_15_gram123_run16 := by decide +kernel

private def box35051_15_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram123_run16.bind (run row35051Orientation.signs 7 0x431040a77094a074706297a176a1))).map Grid.toRows)
private def box35051_15_gram123_run24 : Option (Grid 11) := box35051_15_gram123_run24Rows.map Grid.ofRows
private theorem box35051_15_gram123_run24_eq : (box35051_15_gram123_run16.bind (run row35051Orientation.signs 7 0x431040a77094a074706297a176a1)) = box35051_15_gram123_run24 := by decide +kernel

private theorem box35051_15_gram123_run : box35051_15_gram119_right.bind (run row35051Orientation.signs 31 0x431040a77094a074706297a176a1a48161a5a695a09571a4a193a981a481a398a195a193a983a480a398a3955341a9806195a0956095549150915490a980) = box35051_15_gram123_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0x431040a77094a074706297a176a1a48161a5a695a09571a4a193a981a481a398a195a193a983a480a398a3955341a9806195a0956095549150915490a980 box35051_15_gram123_run0_eq (run_from_eq row35051Orientation.signs 8 15 0x431040a77094a074706297a176a1a48161a5a695a09571a4a193a981a481a398a195a193a983a480a398a3955341 box35051_15_gram123_run8_eq (run_from_eq row35051Orientation.signs 8 7 0x431040a77094a074706297a176a1a48161a5a695a09571a4a193a981a481 box35051_15_gram123_run16_eq (box35051_15_gram123_run24_eq)))

def box35051_15_gram123 : Tree 11 := .close 31 0x431040a77094a074706297a176a1a48161a5a695a09571a4a193a981a481a398a195a193a983a480a398a3955341a9806195a0956095549150915490a980
private theorem box35051_15_gram123_checked : box35051_15_gram123.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram123_run (by decide +kernel)

def box35051_15_gram119 : Tree 11 := .split 12 0x849060988695a095a0838043803140318193439150919031 5 9 (-65297245480421) box35051_15_gram120 box35051_15_gram123
private theorem box35051_15_gram119_checked : box35051_15_gram119.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram118_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram119_run box35051_15_gram119_left_eq box35051_15_gram119_right_eq box35051_15_gram120_checked box35051_15_gram123_checked

private def box35051_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram118_right.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7a395a095706240818490a980a48060988695a0958593a083408185415341543180318490819380435491439150919031))).map Grid.toRows)
private def box35051_15_gram124_run0 : Option (Grid 11) := box35051_15_gram124_run0Rows.map Grid.ofRows
private theorem box35051_15_gram124_run0_eq : (box35051_15_gram118_right.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7a395a095706240818490a980a48060988695a0958593a083408185415341543180318490819380435491439150919031)) = box35051_15_gram124_run0 := by decide +kernel

private def box35051_15_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram124_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7a395a095706240818490a980a48060988695a0958593a0834081854153415431))).map Grid.toRows)
private def box35051_15_gram124_run8 : Option (Grid 11) := box35051_15_gram124_run8Rows.map Grid.ofRows
private theorem box35051_15_gram124_run8_eq : (box35051_15_gram124_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7a395a095706240818490a980a48060988695a0958593a0834081854153415431)) = box35051_15_gram124_run8 := by decide +kernel

private def box35051_15_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram124_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7a395a095706240818490a980a4806098))).map Grid.toRows)
private def box35051_15_gram124_run16 : Option (Grid 11) := box35051_15_gram124_run16Rows.map Grid.ofRows
private theorem box35051_15_gram124_run16_eq : (box35051_15_gram124_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7a395a095706240818490a980a4806098)) = box35051_15_gram124_run16 := by decide +kernel

private def box35051_15_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram124_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7))).map Grid.toRows)
private def box35051_15_gram124_run24 : Option (Grid 11) := box35051_15_gram124_run24Rows.map Grid.ofRows
private theorem box35051_15_gram124_run24_eq : (box35051_15_gram124_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7)) = box35051_15_gram124_run24 := by decide +kernel

private def box35051_15_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram124_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a980a480428021808230))).map Grid.toRows)
private def box35051_15_gram124_run32 : Option (Grid 11) := box35051_15_gram124_run32Rows.map Grid.ofRows
private theorem box35051_15_gram124_run32_eq : (box35051_15_gram124_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a980a480428021808230)) = box35051_15_gram124_run32 := by decide +kernel

private def box35051_15_gram124_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram124_run32.bind (run row35051Orientation.signs 3 0x4320321042a7))).map Grid.toRows)
private def box35051_15_gram124_run40 : Option (Grid 11) := box35051_15_gram124_run40Rows.map Grid.ofRows
private theorem box35051_15_gram124_run40_eq : (box35051_15_gram124_run32.bind (run row35051Orientation.signs 3 0x4320321042a7)) = box35051_15_gram124_run40 := by decide +kernel

private theorem box35051_15_gram124_run : box35051_15_gram118_right.bind (run row35051Orientation.signs 43 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7a395a095706240818490a980a48060988695a0958593a083408185415341543180318490819380435491439150919031) = box35051_15_gram124_run40 :=
  run_from_eq row35051Orientation.signs 8 35 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7a395a095706240818490a980a48060988695a0958593a083408185415341543180318490819380435491439150919031 box35051_15_gram124_run0_eq (run_from_eq row35051Orientation.signs 8 27 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7a395a095706240818490a980a48060988695a0958593a0834081854153415431 box35051_15_gram124_run8_eq (run_from_eq row35051Orientation.signs 8 19 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7a395a095706240818490a980a4806098 box35051_15_gram124_run16_eq (run_from_eq row35051Orientation.signs 8 11 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7 box35051_15_gram124_run24_eq (run_from_eq row35051Orientation.signs 8 3 0x4320321042a732a6a695a274a980a480428021808230 box35051_15_gram124_run32_eq (box35051_15_gram124_run40_eq)))))

def box35051_15_gram124 : Tree 11 := .close 43 0x4320321042a732a6a695a274a980a480428021808230a39882a7a09540818490a980874042a7a395a095706240818490a980a48060988695a0958593a083408185415341543180318490819380435491439150919031
private theorem box35051_15_gram124_checked : box35051_15_gram124.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram124_run (by decide +kernel)

def box35051_15_gram118 : Tree 11 := .split 3 0xa395a9858593 1 9 (136227931080661) box35051_15_gram119 box35051_15_gram124
private theorem box35051_15_gram118_checked : box35051_15_gram118.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram110_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram118_run box35051_15_gram118_left_eq box35051_15_gram118_right_eq box35051_15_gram119_checked box35051_15_gram124_checked

def box35051_15_gram110 : Tree 11 := .split 2 0x40314391 5 9 (-77429228997425) box35051_15_gram111 box35051_15_gram118
private theorem box35051_15_gram110_checked : box35051_15_gram110.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram109_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram110_run box35051_15_gram110_left_eq box35051_15_gram110_right_eq box35051_15_gram111_checked box35051_15_gram118_checked

private def box35051_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram109_right.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095a985a065609485938193a653645391534081854195315431803160318490531061958193804354914391509195319031))).map Grid.toRows)
private def box35051_15_gram125_run0 : Option (Grid 11) := box35051_15_gram125_run0Rows.map Grid.ofRows
private theorem box35051_15_gram125_run0_eq : (box35051_15_gram109_right.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095a985a065609485938193a653645391534081854195315431803160318490531061958193804354914391509195319031)) = box35051_15_gram125_run0 := by decide +kernel

private def box35051_15_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram125_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095a985a065609485938193a6536453915340818541953154318031603184905310))).map Grid.toRows)
private def box35051_15_gram125_run8 : Option (Grid 11) := box35051_15_gram125_run8Rows.map Grid.ofRows
private theorem box35051_15_gram125_run8_eq : (box35051_15_gram125_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095a985a065609485938193a6536453915340818541953154318031603184905310)) = box35051_15_gram125_run8 := by decide +kernel

private def box35051_15_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram125_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095a985a065609485938193a65364539153))).map Grid.toRows)
private def box35051_15_gram125_run16 : Option (Grid 11) := box35051_15_gram125_run16Rows.map Grid.ofRows
private theorem box35051_15_gram125_run16_eq : (box35051_15_gram125_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095a985a065609485938193a65364539153)) = box35051_15_gram125_run16 := by decide +kernel

private def box35051_15_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram125_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095))).map Grid.toRows)
private def box35051_15_gram125_run24 : Option (Grid 11) := box35051_15_gram125_run24Rows.map Grid.ofRows
private theorem box35051_15_gram125_run24_eq : (box35051_15_gram125_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095)) = box35051_15_gram125_run24 := by decide +kernel

private def box35051_15_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram125_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261))).map Grid.toRows)
private def box35051_15_gram125_run32 : Option (Grid 11) := box35051_15_gram125_run32Rows.map Grid.ofRows
private theorem box35051_15_gram125_run32_eq : (box35051_15_gram125_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261)) = box35051_15_gram125_run32 := by decide +kernel

private def box35051_15_gram125_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram125_run32.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a48082302130))).map Grid.toRows)
private def box35051_15_gram125_run40 : Option (Grid 11) := box35051_15_gram125_run40Rows.map Grid.ofRows
private theorem box35051_15_gram125_run40_eq : (box35051_15_gram125_run32.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a2744381428182618490a980a48082302130)) = box35051_15_gram125_run40 := by decide +kernel

private def box35051_15_gram125_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram125_run40.bind (run row35051Orientation.signs 7 0x4320321042a732a6a695a395a274))).map Grid.toRows)
private def box35051_15_gram125_run48 : Option (Grid 11) := box35051_15_gram125_run48Rows.map Grid.ofRows
private theorem box35051_15_gram125_run48_eq : (box35051_15_gram125_run40.bind (run row35051Orientation.signs 7 0x4320321042a732a6a695a395a274)) = box35051_15_gram125_run48 := by decide +kernel

private theorem box35051_15_gram125_run : box35051_15_gram109_right.bind (run row35051Orientation.signs 55 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095a985a065609485938193a653645391534081854195315431803160318490531061958193804354914391509195319031) = box35051_15_gram125_run48 :=
  run_from_eq row35051Orientation.signs 8 47 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095a985a065609485938193a653645391534081854195315431803160318490531061958193804354914391509195319031 box35051_15_gram125_run0_eq (run_from_eq row35051Orientation.signs 8 39 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095a985a065609485938193a6536453915340818541953154318031603184905310 box35051_15_gram125_run8_eq (run_from_eq row35051Orientation.signs 8 31 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095a985a065609485938193a65364539153 box35051_15_gram125_run16_eq (run_from_eq row35051Orientation.signs 8 23 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095 box35051_15_gram125_run24_eq (run_from_eq row35051Orientation.signs 8 15 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261 box35051_15_gram125_run32_eq (run_from_eq row35051Orientation.signs 8 7 0x4320321042a732a6a695a395a2744381428182618490a980a48082302130 box35051_15_gram125_run40_eq (box35051_15_gram125_run48_eq))))))

def box35051_15_gram125 : Tree 11 := .close 55 0x4320321042a732a6a695a395a2744381428182618490a980a480823021303210a39842a7a0958691509140813261903180318490a980a48021606195a095a985a065609485938193a653645391534081854195315431803160318490531061958193804354914391509195319031
private theorem box35051_15_gram125_checked : box35051_15_gram125.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram125_run (by decide +kernel)

def box35051_15_gram109 : Tree 11 := .split 1 0x9153 1 9 (153549900253156) box35051_15_gram110 box35051_15_gram125
private theorem box35051_15_gram109_checked : box35051_15_gram109.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram108_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram109_run box35051_15_gram109_left_eq box35051_15_gram109_right_eq box35051_15_gram110_checked box35051_15_gram125_checked

private def box35051_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram108_right.bind (run row35051Orientation.signs 1 0xa695))).map Grid.toRows)
private def box35051_15_gram126_run0 : Option (Grid 11) := box35051_15_gram126_run0Rows.map Grid.ofRows
private theorem box35051_15_gram126_run0_eq : (box35051_15_gram108_right.bind (run row35051Orientation.signs 1 0xa695)) = box35051_15_gram126_run0 := by decide +kernel

private theorem box35051_15_gram126_run : box35051_15_gram108_right.bind (run row35051Orientation.signs 1 0xa695) = box35051_15_gram126_run0 :=
  box35051_15_gram126_run0_eq

private def box35051_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram126_run0 0 0 1 9 (160000768447222) false).map Grid.toRows)
private def box35051_15_gram126_left : Option (Grid 11) := box35051_15_gram126_leftRows.map Grid.ofRows
private theorem box35051_15_gram126_left_eq : splitChild? row35051Orientation.signs box35051_15_gram126_run0 0 0 1 9 (160000768447222) false = box35051_15_gram126_left := by decide +kernel

private def box35051_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram126_run0 0 0 1 9 (160000768447222) true).map Grid.toRows)
private def box35051_15_gram126_right : Option (Grid 11) := box35051_15_gram126_rightRows.map Grid.ofRows
private theorem box35051_15_gram126_right_eq : splitChild? row35051Orientation.signs box35051_15_gram126_run0 0 0 1 9 (160000768447222) true = box35051_15_gram126_right := by decide +kernel

private def box35051_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram126_left.bind (run row35051Orientation.signs 1 0x9031))).map Grid.toRows)
private def box35051_15_gram127_run0 : Option (Grid 11) := box35051_15_gram127_run0Rows.map Grid.ofRows
private theorem box35051_15_gram127_run0_eq : (box35051_15_gram126_left.bind (run row35051Orientation.signs 1 0x9031)) = box35051_15_gram127_run0 := by decide +kernel

private theorem box35051_15_gram127_run : box35051_15_gram126_left.bind (run row35051Orientation.signs 1 0x9031) = box35051_15_gram127_run0 :=
  box35051_15_gram127_run0_eq

private def box35051_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram127_run0 0 0 5 9 (-28901294929407) false).map Grid.toRows)
private def box35051_15_gram127_left : Option (Grid 11) := box35051_15_gram127_leftRows.map Grid.ofRows
private theorem box35051_15_gram127_left_eq : splitChild? row35051Orientation.signs box35051_15_gram127_run0 0 0 5 9 (-28901294929407) false = box35051_15_gram127_left := by decide +kernel

private def box35051_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram127_run0 0 0 5 9 (-28901294929407) true).map Grid.toRows)
private def box35051_15_gram127_right : Option (Grid 11) := box35051_15_gram127_rightRows.map Grid.ofRows
private theorem box35051_15_gram127_right_eq : splitChild? row35051Orientation.signs box35051_15_gram127_run0 0 0 5 9 (-28901294929407) true = box35051_15_gram127_right := by decide +kernel

private def box35051_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram127_left.bind (run row35051Orientation.signs 8 0xa398a983a398a395a983a398a395a983a398a695a395a983a083a398a395a9835490a398a395a9858593))).map Grid.toRows)
private def box35051_15_gram128_run0 : Option (Grid 11) := box35051_15_gram128_run0Rows.map Grid.ofRows
private theorem box35051_15_gram128_run0_eq : (box35051_15_gram127_left.bind (run row35051Orientation.signs 8 0xa398a983a398a395a983a398a395a983a398a695a395a983a083a398a395a9835490a398a395a9858593)) = box35051_15_gram128_run0 := by decide +kernel

private def box35051_15_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram128_run0.bind (run row35051Orientation.signs 8 0xa398a983a398a395a983a398a395a983a398a695a395a983a083))).map Grid.toRows)
private def box35051_15_gram128_run8 : Option (Grid 11) := box35051_15_gram128_run8Rows.map Grid.ofRows
private theorem box35051_15_gram128_run8_eq : (box35051_15_gram128_run0.bind (run row35051Orientation.signs 8 0xa398a983a398a395a983a398a395a983a398a695a395a983a083)) = box35051_15_gram128_run8 := by decide +kernel

private def box35051_15_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram128_run8.bind (run row35051Orientation.signs 5 0xa398a983a398a395a983))).map Grid.toRows)
private def box35051_15_gram128_run16 : Option (Grid 11) := box35051_15_gram128_run16Rows.map Grid.ofRows
private theorem box35051_15_gram128_run16_eq : (box35051_15_gram128_run8.bind (run row35051Orientation.signs 5 0xa398a983a398a395a983)) = box35051_15_gram128_run16 := by decide +kernel

private theorem box35051_15_gram128_run : box35051_15_gram127_left.bind (run row35051Orientation.signs 21 0xa398a983a398a395a983a398a395a983a398a695a395a983a083a398a395a9835490a398a395a9858593) = box35051_15_gram128_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0xa398a983a398a395a983a398a395a983a398a695a395a983a083a398a395a9835490a398a395a9858593 box35051_15_gram128_run0_eq (run_from_eq row35051Orientation.signs 8 5 0xa398a983a398a395a983a398a395a983a398a695a395a983a083 box35051_15_gram128_run8_eq (box35051_15_gram128_run16_eq))

private def box35051_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram128_run16 0 0 1 9 (139453365177694) false).map Grid.toRows)
private def box35051_15_gram128_left : Option (Grid 11) := box35051_15_gram128_leftRows.map Grid.ofRows
private theorem box35051_15_gram128_left_eq : splitChild? row35051Orientation.signs box35051_15_gram128_run16 0 0 1 9 (139453365177694) false = box35051_15_gram128_left := by decide +kernel

private def box35051_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram128_run16 0 0 1 9 (139453365177694) true).map Grid.toRows)
private def box35051_15_gram128_right : Option (Grid 11) := box35051_15_gram128_rightRows.map Grid.ofRows
private theorem box35051_15_gram128_right_eq : splitChild? row35051Orientation.signs box35051_15_gram128_run16 0 0 1 9 (139453365177694) true = box35051_15_gram128_right := by decide +kernel

private def box35051_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram128_left.bind (run row35051Orientation.signs 8 0x706276a160a961a571947094a193a65397a1a091a98153414031a398a195a095a1938193a9835491439150919031))).map Grid.toRows)
private def box35051_15_gram129_run0 : Option (Grid 11) := box35051_15_gram129_run0Rows.map Grid.ofRows
private theorem box35051_15_gram129_run0_eq : (box35051_15_gram128_left.bind (run row35051Orientation.signs 8 0x706276a160a961a571947094a193a65397a1a091a98153414031a398a195a095a1938193a9835491439150919031)) = box35051_15_gram129_run0 := by decide +kernel

private def box35051_15_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram129_run0.bind (run row35051Orientation.signs 8 0x706276a160a961a571947094a193a65397a1a091a98153414031a398a195))).map Grid.toRows)
private def box35051_15_gram129_run8 : Option (Grid 11) := box35051_15_gram129_run8Rows.map Grid.ofRows
private theorem box35051_15_gram129_run8_eq : (box35051_15_gram129_run0.bind (run row35051Orientation.signs 8 0x706276a160a961a571947094a193a65397a1a091a98153414031a398a195)) = box35051_15_gram129_run8 := by decide +kernel

private def box35051_15_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram129_run8.bind (run row35051Orientation.signs 7 0x706276a160a961a571947094a193))).map Grid.toRows)
private def box35051_15_gram129_run16 : Option (Grid 11) := box35051_15_gram129_run16Rows.map Grid.ofRows
private theorem box35051_15_gram129_run16_eq : (box35051_15_gram129_run8.bind (run row35051Orientation.signs 7 0x706276a160a961a571947094a193)) = box35051_15_gram129_run16 := by decide +kernel

private theorem box35051_15_gram129_run : box35051_15_gram128_left.bind (run row35051Orientation.signs 23 0x706276a160a961a571947094a193a65397a1a091a98153414031a398a195a095a1938193a9835491439150919031) = box35051_15_gram129_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x706276a160a961a571947094a193a65397a1a091a98153414031a398a195a095a1938193a9835491439150919031 box35051_15_gram129_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x706276a160a961a571947094a193a65397a1a091a98153414031a398a195 box35051_15_gram129_run8_eq (box35051_15_gram129_run16_eq))

def box35051_15_gram129 : Tree 11 := .close 23 0x706276a160a961a571947094a193a65397a1a091a98153414031a398a195a095a1938193a9835491439150919031
private theorem box35051_15_gram129_checked : box35051_15_gram129.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram128_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram129_run (by decide +kernel)

private def box35051_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram128_right.bind (run row35051Orientation.signs 8 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a2968695874085a9a653706240818261854184905490a980a48060988695a081408180316195a0958493a19381934391809150919031))).map Grid.toRows)
private def box35051_15_gram130_run0 : Option (Grid 11) := box35051_15_gram130_run0Rows.map Grid.ofRows
private theorem box35051_15_gram130_run0_eq : (box35051_15_gram128_right.bind (run row35051Orientation.signs 8 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a2968695874085a9a653706240818261854184905490a980a48060988695a081408180316195a0958493a19381934391809150919031)) = box35051_15_gram130_run0 := by decide +kernel

private def box35051_15_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram130_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a2968695874085a9a653706240818261854184905490a980a48060988695a081408180316195))).map Grid.toRows)
private def box35051_15_gram130_run8 : Option (Grid 11) := box35051_15_gram130_run8Rows.map Grid.ofRows
private theorem box35051_15_gram130_run8_eq : (box35051_15_gram130_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a2968695874085a9a653706240818261854184905490a980a48060988695a081408180316195)) = box35051_15_gram130_run8 := by decide +kernel

private def box35051_15_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram130_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a2968695874085a9a653706240818261854184905490))).map Grid.toRows)
private def box35051_15_gram130_run16 : Option (Grid 11) := box35051_15_gram130_run16Rows.map Grid.ofRows
private theorem box35051_15_gram130_run16_eq : (box35051_15_gram130_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a2968695874085a9a653706240818261854184905490)) = box35051_15_gram130_run16 := by decide +kernel

private def box35051_15_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram130_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a29686958740))).map Grid.toRows)
private def box35051_15_gram130_run24 : Option (Grid 11) := box35051_15_gram130_run24Rows.map Grid.ofRows
private theorem box35051_15_gram130_run24_eq : (box35051_15_gram130_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a29686958740)) = box35051_15_gram130_run24 := by decide +kernel

private def box35051_15_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram130_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a62184a274a6534381428182618490))).map Grid.toRows)
private def box35051_15_gram130_run32 : Option (Grid 11) := box35051_15_gram130_run32Rows.map Grid.ofRows
private theorem box35051_15_gram130_run32_eq : (box35051_15_gram130_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a62184a274a6534381428182618490)) = box35051_15_gram130_run32 := by decide +kernel

private def box35051_15_gram130_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram130_run32.bind (run row35051Orientation.signs 3 0x4320321042a7))).map Grid.toRows)
private def box35051_15_gram130_run40 : Option (Grid 11) := box35051_15_gram130_run40Rows.map Grid.ofRows
private theorem box35051_15_gram130_run40_eq : (box35051_15_gram130_run32.bind (run row35051Orientation.signs 3 0x4320321042a7)) = box35051_15_gram130_run40 := by decide +kernel

private theorem box35051_15_gram130_run : box35051_15_gram128_right.bind (run row35051Orientation.signs 43 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a2968695874085a9a653706240818261854184905490a980a48060988695a081408180316195a0958493a19381934391809150919031) = box35051_15_gram130_run40 :=
  run_from_eq row35051Orientation.signs 8 35 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a2968695874085a9a653706240818261854184905490a980a48060988695a081408180316195a0958493a19381934391809150919031 box35051_15_gram130_run0_eq (run_from_eq row35051Orientation.signs 8 27 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a2968695874085a9a653706240818261854184905490a980a48060988695a081408180316195 box35051_15_gram130_run8_eq (run_from_eq row35051Orientation.signs 8 19 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a2968695874085a9a653706240818261854184905490 box35051_15_gram130_run16_eq (run_from_eq row35051Orientation.signs 8 11 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a29686958740 box35051_15_gram130_run24_eq (run_from_eq row35051Orientation.signs 8 3 0x4320321042a732a62184a274a6534381428182618490 box35051_15_gram130_run32_eq (box35051_15_gram130_run40_eq)))))

def box35051_15_gram130 : Tree 11 := .close 43 0x4320321042a732a62184a274a6534381428182618490a4802180a39882a742a7a2968695874085a9a653706240818261854184905490a980a48060988695a081408180316195a0958493a19381934391809150919031
private theorem box35051_15_gram130_checked : box35051_15_gram130.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram128_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram130_run (by decide +kernel)

def box35051_15_gram128 : Tree 11 := .split 21 0xa398a983a398a395a983a398a395a983a398a695a395a983a083a398a395a9835490a398a395a9858593 1 9 (139453365177694) box35051_15_gram129 box35051_15_gram130
private theorem box35051_15_gram128_checked : box35051_15_gram128.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram127_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram128_run box35051_15_gram128_left_eq box35051_15_gram128_right_eq box35051_15_gram129_checked box35051_15_gram130_checked

private def box35051_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram127_right.bind (run row35051Orientation.signs 3 0x935195315396))).map Grid.toRows)
private def box35051_15_gram131_run0 : Option (Grid 11) := box35051_15_gram131_run0Rows.map Grid.ofRows
private theorem box35051_15_gram131_run0_eq : (box35051_15_gram127_right.bind (run row35051Orientation.signs 3 0x935195315396)) = box35051_15_gram131_run0 := by decide +kernel

private theorem box35051_15_gram131_run : box35051_15_gram127_right.bind (run row35051Orientation.signs 3 0x935195315396) = box35051_15_gram131_run0 :=
  box35051_15_gram131_run0_eq

def box35051_15_gram131 : Tree 11 := .close 3 0x935195315396
private theorem box35051_15_gram131_checked : box35051_15_gram131.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram131_run (by decide +kernel)

def box35051_15_gram127 : Tree 11 := .split 1 0x9031 5 9 (-28901294929407) box35051_15_gram128 box35051_15_gram131
private theorem box35051_15_gram127_checked : box35051_15_gram127.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram126_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram127_run box35051_15_gram127_left_eq box35051_15_gram127_right_eq box35051_15_gram128_checked box35051_15_gram131_checked

private def box35051_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram126_right.bind (run row35051Orientation.signs 8 0x4081803160318490819361938093804343919031))).map Grid.toRows)
private def box35051_15_gram132_run0 : Option (Grid 11) := box35051_15_gram132_run0Rows.map Grid.ofRows
private theorem box35051_15_gram132_run0_eq : (box35051_15_gram126_right.bind (run row35051Orientation.signs 8 0x4081803160318490819361938093804343919031)) = box35051_15_gram132_run0 := by decide +kernel

private def box35051_15_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram132_run0.bind (run row35051Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box35051_15_gram132_run8 : Option (Grid 11) := box35051_15_gram132_run8Rows.map Grid.ofRows
private theorem box35051_15_gram132_run8_eq : (box35051_15_gram132_run0.bind (run row35051Orientation.signs 2 0x40818031)) = box35051_15_gram132_run8 := by decide +kernel

private theorem box35051_15_gram132_run : box35051_15_gram126_right.bind (run row35051Orientation.signs 10 0x4081803160318490819361938093804343919031) = box35051_15_gram132_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x4081803160318490819361938093804343919031 box35051_15_gram132_run0_eq (box35051_15_gram132_run8_eq)

private def box35051_15_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram132_run8 0 0 5 9 (-28901294929407) false).map Grid.toRows)
private def box35051_15_gram132_left : Option (Grid 11) := box35051_15_gram132_leftRows.map Grid.ofRows
private theorem box35051_15_gram132_left_eq : splitChild? row35051Orientation.signs box35051_15_gram132_run8 0 0 5 9 (-28901294929407) false = box35051_15_gram132_left := by decide +kernel

private def box35051_15_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram132_run8 0 0 5 9 (-28901294929407) true).map Grid.toRows)
private def box35051_15_gram132_right : Option (Grid 11) := box35051_15_gram132_rightRows.map Grid.ofRows
private theorem box35051_15_gram132_right_eq : splitChild? row35051Orientation.signs box35051_15_gram132_run8 0 0 5 9 (-28901294929407) true = box35051_15_gram132_right := by decide +kernel

private def box35051_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram132_left.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095a193a983a39891a5a395a193a983a398a695a395a983a398a39570626031a9806195a095a985a0658593509185415490))).map Grid.toRows)
private def box35051_15_gram133_run0 : Option (Grid 11) := box35051_15_gram133_run0Rows.map Grid.ofRows
private theorem box35051_15_gram133_run0_eq : (box35051_15_gram132_left.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095a193a983a39891a5a395a193a983a398a695a395a983a398a39570626031a9806195a095a985a0658593509185415490)) = box35051_15_gram133_run0 := by decide +kernel

private def box35051_15_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run0.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095a193a983a39891a5a395a193a983a398a695a395a983a398a39570626031a980))).map Grid.toRows)
private def box35051_15_gram133_run8 : Option (Grid 11) := box35051_15_gram133_run8Rows.map Grid.ofRows
private theorem box35051_15_gram133_run8_eq : (box35051_15_gram133_run0.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095a193a983a39891a5a395a193a983a398a695a395a983a398a39570626031a980)) = box35051_15_gram133_run8 := by decide +kernel

private def box35051_15_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run8.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095a193a983a39891a5a395a193a983a398))).map Grid.toRows)
private def box35051_15_gram133_run16 : Option (Grid 11) := box35051_15_gram133_run16Rows.map Grid.ofRows
private theorem box35051_15_gram133_run16_eq : (box35051_15_gram133_run8.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095a193a983a39891a5a395a193a983a398)) = box35051_15_gram133_run16 := by decide +kernel

private def box35051_15_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run16.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095))).map Grid.toRows)
private def box35051_15_gram133_run24 : Option (Grid 11) := box35051_15_gram133_run24Rows.map Grid.ofRows
private theorem box35051_15_gram133_run24_eq : (box35051_15_gram133_run16.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095)) = box35051_15_gram133_run24 := by decide +kernel

private def box35051_15_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run24.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a398))).map Grid.toRows)
private def box35051_15_gram133_run32 : Option (Grid 11) := box35051_15_gram133_run32Rows.map Grid.ofRows
private theorem box35051_15_gram133_run32_eq : (box35051_15_gram133_run24.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a398)) = box35051_15_gram133_run32 := by decide +kernel

private def box35051_15_gram133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run32.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980))).map Grid.toRows)
private def box35051_15_gram133_run40 : Option (Grid 11) := box35051_15_gram133_run40Rows.map Grid.ofRows
private theorem box35051_15_gram133_run40_eq : (box35051_15_gram133_run32.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980)) = box35051_15_gram133_run40 := by decide +kernel

private def box35051_15_gram133_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run40.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980))).map Grid.toRows)
private def box35051_15_gram133_run48 : Option (Grid 11) := box35051_15_gram133_run48Rows.map Grid.ofRows
private theorem box35051_15_gram133_run48_eq : (box35051_15_gram133_run40.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980)) = box35051_15_gram133_run48 := by decide +kernel

private def box35051_15_gram133_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run48.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a398))).map Grid.toRows)
private def box35051_15_gram133_run56 : Option (Grid 11) := box35051_15_gram133_run56Rows.map Grid.ofRows
private theorem box35051_15_gram133_run56_eq : (box35051_15_gram133_run48.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a398)) = box35051_15_gram133_run56 := by decide +kernel

private def box35051_15_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run56.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193))).map Grid.toRows)
private def box35051_15_gram133_run64 : Option (Grid 11) := box35051_15_gram133_run64Rows.map Grid.ofRows
private theorem box35051_15_gram133_run64_eq : (box35051_15_gram133_run56.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193)) = box35051_15_gram133_run64 := by decide +kernel

private def box35051_15_gram133_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run64.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a0935491438140819031))).map Grid.toRows)
private def box35051_15_gram133_run72 : Option (Grid 11) := box35051_15_gram133_run72Rows.map Grid.ofRows
private theorem box35051_15_gram133_run72_eq : (box35051_15_gram133_run64.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a0935491438140819031)) = box35051_15_gram133_run72 := by decide +kernel

private def box35051_15_gram133_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run72.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a46094))).map Grid.toRows)
private def box35051_15_gram133_run80 : Option (Grid 11) := box35051_15_gram133_run80Rows.map Grid.ofRows
private theorem box35051_15_gram133_run80_eq : (box35051_15_gram133_run72.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a46094)) = box35051_15_gram133_run80 := by decide +kernel

private def box35051_15_gram133_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run80.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490))).map Grid.toRows)
private def box35051_15_gram133_run88 : Option (Grid 11) := box35051_15_gram133_run88Rows.map Grid.ofRows
private theorem box35051_15_gram133_run88_eq : (box35051_15_gram133_run80.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490)) = box35051_15_gram133_run88 := by decide +kernel

private def box35051_15_gram133_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run88.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193))).map Grid.toRows)
private def box35051_15_gram133_run96 : Option (Grid 11) := box35051_15_gram133_run96Rows.map Grid.ofRows
private theorem box35051_15_gram133_run96_eq : (box35051_15_gram133_run88.bind (run row35051Orientation.signs 8 0x85a982a742a7a29691a5a09575a4a1938193)) = box35051_15_gram133_run96 := by decide +kernel

private def box35051_15_gram133_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_run96.bind (run row35051Orientation.signs 1 0x85a9))).map Grid.toRows)
private def box35051_15_gram133_run104 : Option (Grid 11) := box35051_15_gram133_run104Rows.map Grid.ofRows
private theorem box35051_15_gram133_run104_eq : (box35051_15_gram133_run96.bind (run row35051Orientation.signs 1 0x85a9)) = box35051_15_gram133_run104 := by decide +kernel

private theorem box35051_15_gram133_run : box35051_15_gram132_left.bind (run row35051Orientation.signs 105 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095a193a983a39891a5a395a193a983a398a695a395a983a398a39570626031a9806195a095a985a0658593509185415490) = box35051_15_gram133_run104 :=
  run_from_eq row35051Orientation.signs 8 97 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095a193a983a39891a5a395a193a983a398a695a395a983a398a39570626031a9806195a095a985a0658593509185415490 box35051_15_gram133_run0_eq (run_from_eq row35051Orientation.signs 8 89 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095a193a983a39891a5a395a193a983a398a695a395a983a398a39570626031a980 box35051_15_gram133_run8_eq (run_from_eq row35051Orientation.signs 8 81 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095a193a983a39891a5a395a193a983a398 box35051_15_gram133_run16_eq (run_from_eq row35051Orientation.signs 8 73 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095 box35051_15_gram133_run24_eq (run_from_eq row35051Orientation.signs 8 65 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a398 box35051_15_gram133_run32_eq (run_from_eq row35051Orientation.signs 8 57 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980 box35051_15_gram133_run40_eq (run_from_eq row35051Orientation.signs 8 49 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980 box35051_15_gram133_run48_eq (run_from_eq row35051Orientation.signs 8 41 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a398 box35051_15_gram133_run56_eq (run_from_eq row35051Orientation.signs 8 33 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193 box35051_15_gram133_run64_eq (run_from_eq row35051Orientation.signs 8 25 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a0935491438140819031 box35051_15_gram133_run72_eq (run_from_eq row35051Orientation.signs 8 17 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a46094 box35051_15_gram133_run80_eq (run_from_eq row35051Orientation.signs 8 9 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490 box35051_15_gram133_run88_eq (run_from_eq row35051Orientation.signs 8 1 0x85a982a742a7a29691a5a09575a4a1938193 box35051_15_gram133_run96_eq (box35051_15_gram133_run104_eq)))))))))))))

private def box35051_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram133_run104 0 0 1 9 (173155574207692) false).map Grid.toRows)
private def box35051_15_gram133_left : Option (Grid 11) := box35051_15_gram133_leftRows.map Grid.ofRows
private theorem box35051_15_gram133_left_eq : splitChild? row35051Orientation.signs box35051_15_gram133_run104 0 0 1 9 (173155574207692) false = box35051_15_gram133_left := by decide +kernel

private def box35051_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_15_gram133_run104 0 0 1 9 (173155574207692) true).map Grid.toRows)
private def box35051_15_gram133_right : Option (Grid 11) := box35051_15_gram133_rightRows.map Grid.ofRows
private theorem box35051_15_gram133_right_eq : splitChild? row35051Orientation.signs box35051_15_gram133_run104 0 0 1 9 (173155574207692) true = box35051_15_gram133_right := by decide +kernel

private def box35051_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_left.bind (run row35051Orientation.signs 8 0x82618621824082302130321042a7a2744281823021303210))).map Grid.toRows)
private def box35051_15_gram134_run0 : Option (Grid 11) := box35051_15_gram134_run0Rows.map Grid.ofRows
private theorem box35051_15_gram134_run0_eq : (box35051_15_gram133_left.bind (run row35051Orientation.signs 8 0x82618621824082302130321042a7a2744281823021303210)) = box35051_15_gram134_run0 := by decide +kernel

private def box35051_15_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram134_run0.bind (run row35051Orientation.signs 4 0x8261862182408230))).map Grid.toRows)
private def box35051_15_gram134_run8 : Option (Grid 11) := box35051_15_gram134_run8Rows.map Grid.ofRows
private theorem box35051_15_gram134_run8_eq : (box35051_15_gram134_run0.bind (run row35051Orientation.signs 4 0x8261862182408230)) = box35051_15_gram134_run8 := by decide +kernel

private theorem box35051_15_gram134_run : box35051_15_gram133_left.bind (run row35051Orientation.signs 12 0x82618621824082302130321042a7a2744281823021303210) = box35051_15_gram134_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x82618621824082302130321042a7a2744281823021303210 box35051_15_gram134_run0_eq (box35051_15_gram134_run8_eq)

def box35051_15_gram134 : Tree 11 := .close 12 0x82618621824082302130321042a7a2744281823021303210
private theorem box35051_15_gram134_checked : box35051_15_gram134.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram133_left = true :=
  Tree.checkToFrom_close_eq box35051_15_gram134_run (by decide +kernel)

private def box35051_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram133_right.bind (run row35051Orientation.signs 8 0x632121808240324082304230321082a742a76195a274875481938093549143914381428140813261903180318490a480823021303210))).map Grid.toRows)
private def box35051_15_gram135_run0 : Option (Grid 11) := box35051_15_gram135_run0Rows.map Grid.ofRows
private theorem box35051_15_gram135_run0_eq : (box35051_15_gram133_right.bind (run row35051Orientation.signs 8 0x632121808240324082304230321082a742a76195a274875481938093549143914381428140813261903180318490a480823021303210)) = box35051_15_gram135_run0 := by decide +kernel

private def box35051_15_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram135_run0.bind (run row35051Orientation.signs 8 0x632121808240324082304230321082a742a76195a27487548193809354914391438142814081))).map Grid.toRows)
private def box35051_15_gram135_run8 : Option (Grid 11) := box35051_15_gram135_run8Rows.map Grid.ofRows
private theorem box35051_15_gram135_run8_eq : (box35051_15_gram135_run0.bind (run row35051Orientation.signs 8 0x632121808240324082304230321082a742a76195a27487548193809354914391438142814081)) = box35051_15_gram135_run8 := by decide +kernel

private def box35051_15_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram135_run8.bind (run row35051Orientation.signs 8 0x632121808240324082304230321082a742a76195a274))).map Grid.toRows)
private def box35051_15_gram135_run16 : Option (Grid 11) := box35051_15_gram135_run16Rows.map Grid.ofRows
private theorem box35051_15_gram135_run16_eq : (box35051_15_gram135_run8.bind (run row35051Orientation.signs 8 0x632121808240324082304230321082a742a76195a274)) = box35051_15_gram135_run16 := by decide +kernel

private def box35051_15_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram135_run16.bind (run row35051Orientation.signs 3 0x632121808240))).map Grid.toRows)
private def box35051_15_gram135_run24 : Option (Grid 11) := box35051_15_gram135_run24Rows.map Grid.ofRows
private theorem box35051_15_gram135_run24_eq : (box35051_15_gram135_run16.bind (run row35051Orientation.signs 3 0x632121808240)) = box35051_15_gram135_run24 := by decide +kernel

private theorem box35051_15_gram135_run : box35051_15_gram133_right.bind (run row35051Orientation.signs 27 0x632121808240324082304230321082a742a76195a274875481938093549143914381428140813261903180318490a480823021303210) = box35051_15_gram135_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x632121808240324082304230321082a742a76195a274875481938093549143914381428140813261903180318490a480823021303210 box35051_15_gram135_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x632121808240324082304230321082a742a76195a27487548193809354914391438142814081 box35051_15_gram135_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x632121808240324082304230321082a742a76195a274 box35051_15_gram135_run16_eq (box35051_15_gram135_run24_eq)))

def box35051_15_gram135 : Tree 11 := .close 27 0x632121808240324082304230321082a742a76195a274875481938093549143914381428140813261903180318490a480823021303210
private theorem box35051_15_gram135_checked : box35051_15_gram135.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram133_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram135_run (by decide +kernel)

def box35051_15_gram133 : Tree 11 := .split 105 0x85a982a742a7a29691a5a09575a4a1938193a093a653408132615431903180318490a980a48021608740a39891a570a460946493a1938193a093549143814081903180318490a980a48091a56495a1938193a09354914081543190318031a980a39891a5a1938193a083438180318490a980a39891a58193a083408190318031a980a39891a5a1938193a983a0838031a39891a5a1938193a983a39891a5a395a095a193a983a39891a5a395a193a983a398a695a395a983a398a39570626031a9806195a095a985a0658593509185415490 1 9 (173155574207692) box35051_15_gram134 box35051_15_gram135
private theorem box35051_15_gram133_checked : box35051_15_gram133.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram132_left = true :=
  Tree.checkToFrom_split_eq box35051_15_gram133_run box35051_15_gram133_left_eq box35051_15_gram133_right_eq box35051_15_gram134_checked box35051_15_gram135_checked

private def box35051_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram132_right.bind (run row35051Orientation.signs 8 0x842042a7a2744281826182a0a480215052108695a095a985503150988596539661958593))).map Grid.toRows)
private def box35051_15_gram136_run0 : Option (Grid 11) := box35051_15_gram136_run0Rows.map Grid.ofRows
private theorem box35051_15_gram136_run0_eq : (box35051_15_gram132_right.bind (run row35051Orientation.signs 8 0x842042a7a2744281826182a0a480215052108695a095a985503150988596539661958593)) = box35051_15_gram136_run0 := by decide +kernel

private def box35051_15_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram136_run0.bind (run row35051Orientation.signs 8 0x842042a7a2744281826182a0a480215052108695))).map Grid.toRows)
private def box35051_15_gram136_run8 : Option (Grid 11) := box35051_15_gram136_run8Rows.map Grid.ofRows
private theorem box35051_15_gram136_run8_eq : (box35051_15_gram136_run0.bind (run row35051Orientation.signs 8 0x842042a7a2744281826182a0a480215052108695)) = box35051_15_gram136_run8 := by decide +kernel

private def box35051_15_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_15_gram136_run8.bind (run row35051Orientation.signs 2 0x842042a7))).map Grid.toRows)
private def box35051_15_gram136_run16 : Option (Grid 11) := box35051_15_gram136_run16Rows.map Grid.ofRows
private theorem box35051_15_gram136_run16_eq : (box35051_15_gram136_run8.bind (run row35051Orientation.signs 2 0x842042a7)) = box35051_15_gram136_run16 := by decide +kernel

private theorem box35051_15_gram136_run : box35051_15_gram132_right.bind (run row35051Orientation.signs 18 0x842042a7a2744281826182a0a480215052108695a095a985503150988596539661958593) = box35051_15_gram136_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x842042a7a2744281826182a0a480215052108695a095a985503150988596539661958593 box35051_15_gram136_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x842042a7a2744281826182a0a480215052108695 box35051_15_gram136_run8_eq (box35051_15_gram136_run16_eq))

def box35051_15_gram136 : Tree 11 := .close 18 0x842042a7a2744281826182a0a480215052108695a095a985503150988596539661958593
private theorem box35051_15_gram136_checked : box35051_15_gram136.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram132_right = true :=
  Tree.checkToFrom_close_eq box35051_15_gram136_run (by decide +kernel)

def box35051_15_gram132 : Tree 11 := .split 10 0x4081803160318490819361938093804343919031 5 9 (-28901294929407) box35051_15_gram133 box35051_15_gram136
private theorem box35051_15_gram132_checked : box35051_15_gram132.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram126_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram132_run box35051_15_gram132_left_eq box35051_15_gram132_right_eq box35051_15_gram133_checked box35051_15_gram136_checked

def box35051_15_gram126 : Tree 11 := .split 1 0xa695 1 9 (160000768447222) box35051_15_gram127 box35051_15_gram132
private theorem box35051_15_gram126_checked : box35051_15_gram126.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram108_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram126_run box35051_15_gram126_left_eq box35051_15_gram126_right_eq box35051_15_gram127_checked box35051_15_gram132_checked

def box35051_15_gram108 : Tree 11 := .split 1 0x7194 5 9 (-53165261963416) box35051_15_gram109 box35051_15_gram126
private theorem box35051_15_gram108_checked : box35051_15_gram108.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram108_run box35051_15_gram108_left_eq box35051_15_gram108_right_eq box35051_15_gram109_checked box35051_15_gram126_checked

def box35051_15_gram80 : Tree 11 := .split 0 0x0 1 9 (118905961908166) box35051_15_gram81 box35051_15_gram108
private theorem box35051_15_gram80_checked : box35051_15_gram80.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_15_gram80_run box35051_15_gram80_left_eq box35051_15_gram80_right_eq box35051_15_gram81_checked box35051_15_gram108_checked

def box35051_15_gram0 : Tree 11 := .split 8 0x32102130321021303210213032102130 5 9 (-101693196031434) box35051_15_gram1 box35051_15_gram80
private theorem box35051_15_gram0_checked : box35051_15_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_15_start = true :=
  Tree.checkToFrom_split_eq box35051_15_gram0_run box35051_15_gram0_left_eq box35051_15_gram0_right_eq box35051_15_gram1_checked box35051_15_gram80_checked

def box35051_15 : CoherenceTree 11 := .box box35051_15_gram0

theorem box35051_15_checked : box35051_15.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (200665709920282, 201095574986278) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (200665709920282, 201095574986278)) (t := box35051_15_gram0)
    box35051_15_start_eq box35051_15_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
