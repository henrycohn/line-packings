module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (200235844854287, 200665709920282)))).map Grid.toRows)
private def box35051_14_start : Option (Grid 11) := box35051_14_startRows.map Grid.ofRows
private theorem box35051_14_start_eq : (some (angleStart row35051Pattern row35051Cuts (200235844854287, 200665709920282))) = box35051_14_start := by decide +kernel

private def box35051_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_start.bind (run row35051Orientation.signs 8 0x21303210213032102130321021305263))).map Grid.toRows)
private def box35051_14_gram0_run0 : Option (Grid 11) := box35051_14_gram0_run0Rows.map Grid.ofRows
private theorem box35051_14_gram0_run0_eq : (box35051_14_start.bind (run row35051Orientation.signs 8 0x21303210213032102130321021305263)) = box35051_14_gram0_run0 := by decide +kernel

private theorem box35051_14_gram0_run : box35051_14_start.bind (run row35051Orientation.signs 8 0x21303210213032102130321021305263) = box35051_14_gram0_run0 :=
  box35051_14_gram0_run0_eq

private def box35051_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram0_run0 0 0 5 9 (-101457686241470) false).map Grid.toRows)
private def box35051_14_gram0_left : Option (Grid 11) := box35051_14_gram0_leftRows.map Grid.ofRows
private theorem box35051_14_gram0_left_eq : splitChild? row35051Orientation.signs box35051_14_gram0_run0 0 0 5 9 (-101457686241470) false = box35051_14_gram0_left := by decide +kernel

private def box35051_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram0_run0 0 0 5 9 (-101457686241470) true).map Grid.toRows)
private def box35051_14_gram0_right : Option (Grid 11) := box35051_14_gram0_rightRows.map Grid.ofRows
private theorem box35051_14_gram0_right_eq : splitChild? row35051Orientation.signs box35051_14_gram0_run0 0 0 5 9 (-101457686241470) true = box35051_14_gram0_right := by decide +kernel

private def box35051_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram0_left.bind (run row35051Orientation.signs 1 0x5296))).map Grid.toRows)
private def box35051_14_gram1_run0 : Option (Grid 11) := box35051_14_gram1_run0Rows.map Grid.ofRows
private theorem box35051_14_gram1_run0_eq : (box35051_14_gram0_left.bind (run row35051Orientation.signs 1 0x5296)) = box35051_14_gram1_run0 := by decide +kernel

private theorem box35051_14_gram1_run : box35051_14_gram0_left.bind (run row35051Orientation.signs 1 0x5296) = box35051_14_gram1_run0 :=
  box35051_14_gram1_run0_eq

private def box35051_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram1_run0 0 0 1 9 (93096200834458) false).map Grid.toRows)
private def box35051_14_gram1_left : Option (Grid 11) := box35051_14_gram1_leftRows.map Grid.ofRows
private theorem box35051_14_gram1_left_eq : splitChild? row35051Orientation.signs box35051_14_gram1_run0 0 0 1 9 (93096200834458) false = box35051_14_gram1_left := by decide +kernel

private def box35051_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram1_run0 0 0 1 9 (93096200834458) true).map Grid.toRows)
private def box35051_14_gram1_right : Option (Grid 11) := box35051_14_gram1_rightRows.map Grid.ofRows
private theorem box35051_14_gram1_right_eq : splitChild? row35051Orientation.signs box35051_14_gram1_run0 0 0 1 9 (93096200834458) true = box35051_14_gram1_right := by decide +kernel

private theorem box35051_14_gram2_run : box35051_14_gram1_left.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram1_left :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram1_left

private def box35051_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram1_left 0 0 5 9 (-150337966289320) false).map Grid.toRows)
private def box35051_14_gram2_left : Option (Grid 11) := box35051_14_gram2_leftRows.map Grid.ofRows
private theorem box35051_14_gram2_left_eq : splitChild? row35051Orientation.signs box35051_14_gram1_left 0 0 5 9 (-150337966289320) false = box35051_14_gram2_left := by decide +kernel

private def box35051_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram1_left 0 0 5 9 (-150337966289320) true).map Grid.toRows)
private def box35051_14_gram2_right : Option (Grid 11) := box35051_14_gram2_rightRows.map Grid.ofRows
private theorem box35051_14_gram2_right_eq : splitChild? row35051Orientation.signs box35051_14_gram1_left 0 0 5 9 (-150337966289320) true = box35051_14_gram2_right := by decide +kernel

private def box35051_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram2_left.bind (run row35051Orientation.signs 1 0xa953))).map Grid.toRows)
private def box35051_14_gram3_run0 : Option (Grid 11) := box35051_14_gram3_run0Rows.map Grid.ofRows
private theorem box35051_14_gram3_run0_eq : (box35051_14_gram2_left.bind (run row35051Orientation.signs 1 0xa953)) = box35051_14_gram3_run0 := by decide +kernel

private theorem box35051_14_gram3_run : box35051_14_gram2_left.bind (run row35051Orientation.signs 1 0xa953) = box35051_14_gram3_run0 :=
  box35051_14_gram3_run0_eq

private def box35051_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram3_run0 0 0 1 9 (64397092000897) false).map Grid.toRows)
private def box35051_14_gram3_left : Option (Grid 11) := box35051_14_gram3_leftRows.map Grid.ofRows
private theorem box35051_14_gram3_left_eq : splitChild? row35051Orientation.signs box35051_14_gram3_run0 0 0 1 9 (64397092000897) false = box35051_14_gram3_left := by decide +kernel

private def box35051_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram3_run0 0 0 1 9 (64397092000897) true).map Grid.toRows)
private def box35051_14_gram3_right : Option (Grid 11) := box35051_14_gram3_rightRows.map Grid.ofRows
private theorem box35051_14_gram3_right_eq : splitChild? row35051Orientation.signs box35051_14_gram3_run0 0 0 1 9 (64397092000897) true = box35051_14_gram3_right := by decide +kernel

private def box35051_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram3_left.bind (run row35051Orientation.signs 8 0x918484934391a198918484938193a9834391a39885949184))).map Grid.toRows)
private def box35051_14_gram4_run0 : Option (Grid 11) := box35051_14_gram4_run0Rows.map Grid.ofRows
private theorem box35051_14_gram4_run0_eq : (box35051_14_gram3_left.bind (run row35051Orientation.signs 8 0x918484934391a198918484938193a9834391a39885949184)) = box35051_14_gram4_run0 := by decide +kernel

private def box35051_14_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram4_run0.bind (run row35051Orientation.signs 4 0x918484934391a198))).map Grid.toRows)
private def box35051_14_gram4_run8 : Option (Grid 11) := box35051_14_gram4_run8Rows.map Grid.ofRows
private theorem box35051_14_gram4_run8_eq : (box35051_14_gram4_run0.bind (run row35051Orientation.signs 4 0x918484934391a198)) = box35051_14_gram4_run8 := by decide +kernel

private theorem box35051_14_gram4_run : box35051_14_gram3_left.bind (run row35051Orientation.signs 12 0x918484934391a198918484938193a9834391a39885949184) = box35051_14_gram4_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x918484934391a198918484938193a9834391a39885949184 box35051_14_gram4_run0_eq (box35051_14_gram4_run8_eq)

private def box35051_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram4_run8 0 0 5 9 (-169983730720879) false).map Grid.toRows)
private def box35051_14_gram4_left : Option (Grid 11) := box35051_14_gram4_leftRows.map Grid.ofRows
private theorem box35051_14_gram4_left_eq : splitChild? row35051Orientation.signs box35051_14_gram4_run8 0 0 5 9 (-169983730720879) false = box35051_14_gram4_left := by decide +kernel

private def box35051_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram4_run8 0 0 5 9 (-169983730720879) true).map Grid.toRows)
private def box35051_14_gram4_right : Option (Grid 11) := box35051_14_gram4_rightRows.map Grid.ofRows
private theorem box35051_14_gram4_right_eq : splitChild? row35051Orientation.signs box35051_14_gram4_run8 0 0 5 9 (-169983730720879) true = box35051_14_gram4_right := by decide +kernel

private def box35051_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram4_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_14_gram5_run0 : Option (Grid 11) := box35051_14_gram5_run0Rows.map Grid.ofRows
private theorem box35051_14_gram5_run0_eq : (box35051_14_gram4_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_14_gram5_run0 := by decide +kernel

private theorem box35051_14_gram5_run : box35051_14_gram4_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_14_gram5_run0 :=
  box35051_14_gram5_run0_eq

def box35051_14_gram5 : Tree 11 := .close 1 0x9051
private theorem box35051_14_gram5_checked : box35051_14_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram5_run (by decide +kernel)

private def box35051_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram4_right.bind (run row35051Orientation.signs 3 0xa69586956195))).map Grid.toRows)
private def box35051_14_gram6_run0 : Option (Grid 11) := box35051_14_gram6_run0Rows.map Grid.ofRows
private theorem box35051_14_gram6_run0_eq : (box35051_14_gram4_right.bind (run row35051Orientation.signs 3 0xa69586956195)) = box35051_14_gram6_run0 := by decide +kernel

private theorem box35051_14_gram6_run : box35051_14_gram4_right.bind (run row35051Orientation.signs 3 0xa69586956195) = box35051_14_gram6_run0 :=
  box35051_14_gram6_run0_eq

private def box35051_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram6_run0 0 0 1 9 (51671650704683) false).map Grid.toRows)
private def box35051_14_gram6_left : Option (Grid 11) := box35051_14_gram6_leftRows.map Grid.ofRows
private theorem box35051_14_gram6_left_eq : splitChild? row35051Orientation.signs box35051_14_gram6_run0 0 0 1 9 (51671650704683) false = box35051_14_gram6_left := by decide +kernel

private def box35051_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram6_run0 0 0 1 9 (51671650704683) true).map Grid.toRows)
private def box35051_14_gram6_right : Option (Grid 11) := box35051_14_gram6_rightRows.map Grid.ofRows
private theorem box35051_14_gram6_right_eq : splitChild? row35051Orientation.signs box35051_14_gram6_run0 0 0 1 9 (51671650704683) true = box35051_14_gram6_right := by decide +kernel

private def box35051_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram6_left.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a69561958193a0839143804386914391809182614031a980218082306195819481938093a083914386914391a09180919041))).map Grid.toRows)
private def box35051_14_gram7_run0 : Option (Grid 11) := box35051_14_gram7_run0Rows.map Grid.ofRows
private theorem box35051_14_gram7_run0_eq : (box35051_14_gram6_left.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a69561958193a0839143804386914391809182614031a980218082306195819481938093a083914386914391a09180919041)) = box35051_14_gram7_run0 := by decide +kernel

private def box35051_14_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram7_run0.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a69561958193a0839143804386914391809182614031a98021808230619581948193))).map Grid.toRows)
private def box35051_14_gram7_run8 : Option (Grid 11) := box35051_14_gram7_run8Rows.map Grid.ofRows
private theorem box35051_14_gram7_run8_eq : (box35051_14_gram7_run0.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a69561958193a0839143804386914391809182614031a98021808230619581948193)) = box35051_14_gram7_run8 := by decide +kernel

private def box35051_14_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram7_run8.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a69561958193a08391438043869143918091))).map Grid.toRows)
private def box35051_14_gram7_run16 : Option (Grid 11) := box35051_14_gram7_run16Rows.map Grid.ofRows
private theorem box35051_14_gram7_run16_eq : (box35051_14_gram7_run8.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a69561958193a08391438043869143918091)) = box35051_14_gram7_run16 := by decide +kernel

private def box35051_14_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram7_run16.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a695))).map Grid.toRows)
private def box35051_14_gram7_run24 : Option (Grid 11) := box35051_14_gram7_run24Rows.map Grid.ofRows
private theorem box35051_14_gram7_run24_eq : (box35051_14_gram7_run16.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a695)) = box35051_14_gram7_run24 := by decide +kernel

private def box35051_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram7_run24.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a65391438691439182918091))).map Grid.toRows)
private def box35051_14_gram7_run32 : Option (Grid 11) := box35051_14_gram7_run32Rows.map Grid.ofRows
private theorem box35051_14_gram7_run32_eq : (box35051_14_gram7_run24.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a65391438691439182918091)) = box35051_14_gram7_run32 := by decide +kernel

private def box35051_14_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram7_run32.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193))).map Grid.toRows)
private def box35051_14_gram7_run40 : Option (Grid 11) := box35051_14_gram7_run40Rows.map Grid.ofRows
private theorem box35051_14_gram7_run40_eq : (box35051_14_gram7_run32.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193)) = box35051_14_gram7_run40 := by decide +kernel

private def box35051_14_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram7_run40.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031))).map Grid.toRows)
private def box35051_14_gram7_run48 : Option (Grid 11) := box35051_14_gram7_run48Rows.map Grid.ofRows
private theorem box35051_14_gram7_run48_eq : (box35051_14_gram7_run40.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031)) = box35051_14_gram7_run48 := by decide +kernel

private def box35051_14_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram7_run48.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263))).map Grid.toRows)
private def box35051_14_gram7_run56 : Option (Grid 11) := box35051_14_gram7_run56Rows.map Grid.ofRows
private theorem box35051_14_gram7_run56_eq : (box35051_14_gram7_run48.bind (run row35051Orientation.signs 8 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263)) = box35051_14_gram7_run56 := by decide +kernel

private def box35051_14_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram7_run56.bind (run row35051Orientation.signs 7 0xa742a421a29042902190a980a480))).map Grid.toRows)
private def box35051_14_gram7_run64 : Option (Grid 11) := box35051_14_gram7_run64Rows.map Grid.ofRows
private theorem box35051_14_gram7_run64_eq : (box35051_14_gram7_run56.bind (run row35051Orientation.signs 7 0xa742a421a29042902190a980a480)) = box35051_14_gram7_run64 := by decide +kernel

private theorem box35051_14_gram7_run : box35051_14_gram6_left.bind (run row35051Orientation.signs 71 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a69561958193a0839143804386914391809182614031a980218082306195819481938093a083914386914391a09180919041) = box35051_14_gram7_run64 :=
  run_from_eq row35051Orientation.signs 8 63 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a69561958193a0839143804386914391809182614031a980218082306195819481938093a083914386914391a09180919041 box35051_14_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 55 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a69561958193a0839143804386914391809182614031a98021808230619581948193 box35051_14_gram7_run8_eq (run_from_eq row35051Orientation.signs 8 47 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a69561958193a08391438043869143918091 box35051_14_gram7_run16_eq (run_from_eq row35051Orientation.signs 8 39 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a695 box35051_14_gram7_run24_eq (run_from_eq row35051Orientation.signs 8 31 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a65391438691439182918091 box35051_14_gram7_run32_eq (run_from_eq row35051Orientation.signs 8 23 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193 box35051_14_gram7_run40_eq (run_from_eq row35051Orientation.signs 8 15 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031 box35051_14_gram7_run48_eq (run_from_eq row35051Orientation.signs 8 7 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263 box35051_14_gram7_run56_eq (box35051_14_gram7_run64_eq))))))))

def box35051_14_gram7 : Tree 11 := .close 71 0xa742a421a29042902190a980a4809240a09842a7a186a274a493a083a263a6538691439180919281826190314031a48042803210a09842a7a38661958193a083a263a6539143869143918291809190314031a48032802180a098a386a69561958193a0839143804386914391809182614031a980218082306195819481938093a083914386914391a09180919041
private theorem box35051_14_gram7_checked : box35051_14_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram7_run (by decide +kernel)

private def box35051_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram6_right.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a6539281826121808261a0512180a386a186869180918261403182308695619585948193a083859154914391809150919031))).map Grid.toRows)
private def box35051_14_gram8_run0 : Option (Grid 11) := box35051_14_gram8_run0Rows.map Grid.ofRows
private theorem box35051_14_gram8_run0_eq : (box35051_14_gram6_right.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a6539281826121808261a0512180a386a186869180918261403182308695619585948193a083859154914391809150919031)) = box35051_14_gram8_run0 := by decide +kernel

private def box35051_14_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram8_run0.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a6539281826121808261a0512180a386a18686918091826140318230869561958594))).map Grid.toRows)
private def box35051_14_gram8_run8 : Option (Grid 11) := box35051_14_gram8_run8Rows.map Grid.ofRows
private theorem box35051_14_gram8_run8_eq : (box35051_14_gram8_run0.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a6539281826121808261a0512180a386a18686918091826140318230869561958594)) = box35051_14_gram8_run8 := by decide +kernel

private def box35051_14_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram8_run8.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a6539281826121808261a0512180a386a186))).map Grid.toRows)
private def box35051_14_gram8_run16 : Option (Grid 11) := box35051_14_gram8_run16Rows.map Grid.ofRows
private theorem box35051_14_gram8_run16_eq : (box35051_14_gram8_run8.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a6539281826121808261a0512180a386a186)) = box35051_14_gram8_run16 := by decide +kernel

private def box35051_14_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram8_run16.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a653))).map Grid.toRows)
private def box35051_14_gram8_run24 : Option (Grid 11) := box35051_14_gram8_run24Rows.map Grid.ofRows
private theorem box35051_14_gram8_run24_eq : (box35051_14_gram8_run16.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a653)) = box35051_14_gram8_run24 := by decide +kernel

private def box35051_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram8_run24.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386))).map Grid.toRows)
private def box35051_14_gram8_run32 : Option (Grid 11) := box35051_14_gram8_run32Rows.map Grid.ofRows
private theorem box35051_14_gram8_run32_eq : (box35051_14_gram8_run24.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386)) = box35051_14_gram8_run32 := by decide +kernel

private def box35051_14_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram8_run32.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240))).map Grid.toRows)
private def box35051_14_gram8_run40 : Option (Grid 11) := box35051_14_gram8_run40Rows.map Grid.ofRows
private theorem box35051_14_gram8_run40_eq : (box35051_14_gram8_run32.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240)) = box35051_14_gram8_run40 := by decide +kernel

private def box35051_14_gram8_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram8_run40.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190))).map Grid.toRows)
private def box35051_14_gram8_run48 : Option (Grid 11) := box35051_14_gram8_run48Rows.map Grid.ofRows
private theorem box35051_14_gram8_run48_eq : (box35051_14_gram8_run40.bind (run row35051Orientation.signs 8 0x3240321042a740a7a07470929742a290429032902190)) = box35051_14_gram8_run48 := by decide +kernel

private def box35051_14_gram8_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram8_run48.bind (run row35051Orientation.signs 3 0x3240321042a7))).map Grid.toRows)
private def box35051_14_gram8_run56 : Option (Grid 11) := box35051_14_gram8_run56Rows.map Grid.ofRows
private theorem box35051_14_gram8_run56_eq : (box35051_14_gram8_run48.bind (run row35051Orientation.signs 3 0x3240321042a7)) = box35051_14_gram8_run56 := by decide +kernel

private theorem box35051_14_gram8_run : box35051_14_gram6_right.bind (run row35051Orientation.signs 59 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a6539281826121808261a0512180a386a186869180918261403182308695619585948193a083859154914391809150919031) = box35051_14_gram8_run56 :=
  run_from_eq row35051Orientation.signs 8 51 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a6539281826121808261a0512180a386a186869180918261403182308695619585948193a083859154914391809150919031 box35051_14_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 43 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a6539281826121808261a0512180a386a18686918091826140318230869561958594 box35051_14_gram8_run8_eq (run_from_eq row35051Orientation.signs 8 35 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a6539281826121808261a0512180a386a186 box35051_14_gram8_run16_eq (run_from_eq row35051Orientation.signs 8 27 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a653 box35051_14_gram8_run24_eq (run_from_eq row35051Orientation.signs 8 19 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386 box35051_14_gram8_run32_eq (run_from_eq row35051Orientation.signs 8 11 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240 box35051_14_gram8_run40_eq (run_from_eq row35051Orientation.signs 8 3 0x3240321042a740a7a07470929742a290429032902190 box35051_14_gram8_run48_eq (box35051_14_gram8_run56_eq)))))))

def box35051_14_gram8 : Tree 11 := .close 59 0x3240321042a740a7a07470929742a290429032902190924042a7a26392814231219092808240321042a7a263a653a45321903210a386a983a65392818261a4902190a386a6539281826121808261a0512180a386a186869180918261403182308695619585948193a083859154914391809150919031
private theorem box35051_14_gram8_checked : box35051_14_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram8_run (by decide +kernel)

def box35051_14_gram6 : Tree 11 := .split 3 0xa69586956195 1 9 (51671650704683) box35051_14_gram7 box35051_14_gram8
private theorem box35051_14_gram6_checked : box35051_14_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram6_run box35051_14_gram6_left_eq box35051_14_gram6_right_eq box35051_14_gram7_checked box35051_14_gram8_checked

def box35051_14_gram4 : Tree 11 := .split 12 0x918484934391a198918484938193a9834391a39885949184 5 9 (-169983730720879) box35051_14_gram5 box35051_14_gram6
private theorem box35051_14_gram4_checked : box35051_14_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram4_run box35051_14_gram4_left_eq box35051_14_gram4_right_eq box35051_14_gram5_checked box35051_14_gram6_checked

private def box35051_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram3_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_14_gram9_run0 : Option (Grid 11) := box35051_14_gram9_run0Rows.map Grid.ofRows
private theorem box35051_14_gram9_run0_eq : (box35051_14_gram3_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_14_gram9_run0 := by decide +kernel

private theorem box35051_14_gram9_run : box35051_14_gram3_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_14_gram9_run0 :=
  box35051_14_gram9_run0_eq

def box35051_14_gram9 : Tree 11 := .close 1 0x9051
private theorem box35051_14_gram9_checked : box35051_14_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram9_run (by decide +kernel)

def box35051_14_gram3 : Tree 11 := .split 1 0xa953 1 9 (64397092000897) box35051_14_gram4 box35051_14_gram9
private theorem box35051_14_gram3_checked : box35051_14_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram3_run box35051_14_gram3_left_eq box35051_14_gram3_right_eq box35051_14_gram4_checked box35051_14_gram9_checked

private theorem box35051_14_gram10_run : box35051_14_gram2_right.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram2_right :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram2_right

private def box35051_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram2_right 0 0 1 9 (64397092000897) false).map Grid.toRows)
private def box35051_14_gram10_left : Option (Grid 11) := box35051_14_gram10_leftRows.map Grid.ofRows
private theorem box35051_14_gram10_left_eq : splitChild? row35051Orientation.signs box35051_14_gram2_right 0 0 1 9 (64397092000897) false = box35051_14_gram10_left := by decide +kernel

private def box35051_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram2_right 0 0 1 9 (64397092000897) true).map Grid.toRows)
private def box35051_14_gram10_right : Option (Grid 11) := box35051_14_gram10_rightRows.map Grid.ofRows
private theorem box35051_14_gram10_right_eq : splitChild? row35051Orientation.signs box35051_14_gram2_right 0 0 1 9 (64397092000897) true = box35051_14_gram10_right := by decide +kernel

private def box35051_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram10_left.bind (run row35051Orientation.signs 8 0x80418193403191848493a08343918091918484919041))).map Grid.toRows)
private def box35051_14_gram11_run0 : Option (Grid 11) := box35051_14_gram11_run0Rows.map Grid.ofRows
private theorem box35051_14_gram11_run0_eq : (box35051_14_gram10_left.bind (run row35051Orientation.signs 8 0x80418193403191848493a08343918091918484919041)) = box35051_14_gram11_run0 := by decide +kernel

private def box35051_14_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram11_run0.bind (run row35051Orientation.signs 3 0x804181934031))).map Grid.toRows)
private def box35051_14_gram11_run8 : Option (Grid 11) := box35051_14_gram11_run8Rows.map Grid.ofRows
private theorem box35051_14_gram11_run8_eq : (box35051_14_gram11_run0.bind (run row35051Orientation.signs 3 0x804181934031)) = box35051_14_gram11_run8 := by decide +kernel

private theorem box35051_14_gram11_run : box35051_14_gram10_left.bind (run row35051Orientation.signs 11 0x80418193403191848493a08343918091918484919041) = box35051_14_gram11_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0x80418193403191848493a08343918091918484919041 box35051_14_gram11_run0_eq (box35051_14_gram11_run8_eq)

private def box35051_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram11_run8 0 0 5 9 (-125897826265395) false).map Grid.toRows)
private def box35051_14_gram11_left : Option (Grid 11) := box35051_14_gram11_leftRows.map Grid.ofRows
private theorem box35051_14_gram11_left_eq : splitChild? row35051Orientation.signs box35051_14_gram11_run8 0 0 5 9 (-125897826265395) false = box35051_14_gram11_left := by decide +kernel

private def box35051_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram11_run8 0 0 5 9 (-125897826265395) true).map Grid.toRows)
private def box35051_14_gram11_right : Option (Grid 11) := box35051_14_gram11_rightRows.map Grid.ofRows
private theorem box35051_14_gram11_right_eq : splitChild? row35051Orientation.signs box35051_14_gram11_run8 0 0 5 9 (-125897826265395) true = box35051_14_gram11_right := by decide +kernel

private theorem box35051_14_gram12_run : box35051_14_gram11_left.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram11_left :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram11_left

private def box35051_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram11_left 0 0 1 9 (51671650704683) false).map Grid.toRows)
private def box35051_14_gram12_left : Option (Grid 11) := box35051_14_gram12_leftRows.map Grid.ofRows
private theorem box35051_14_gram12_left_eq : splitChild? row35051Orientation.signs box35051_14_gram11_left 0 0 1 9 (51671650704683) false = box35051_14_gram12_left := by decide +kernel

private def box35051_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram11_left 0 0 1 9 (51671650704683) true).map Grid.toRows)
private def box35051_14_gram12_right : Option (Grid 11) := box35051_14_gram12_rightRows.map Grid.ofRows
private theorem box35051_14_gram12_right_eq : splitChild? row35051Orientation.signs box35051_14_gram11_left 0 0 1 9 (51671650704683) true = box35051_14_gram12_right := by decide +kernel

private def box35051_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram12_left.bind (run row35051Orientation.signs 8 0x91434391819391434391a940914343914031a480a08391438043439180918194914343919041))).map Grid.toRows)
private def box35051_14_gram13_run0 : Option (Grid 11) := box35051_14_gram13_run0Rows.map Grid.ofRows
private theorem box35051_14_gram13_run0_eq : (box35051_14_gram12_left.bind (run row35051Orientation.signs 8 0x91434391819391434391a940914343914031a480a08391438043439180918194914343919041)) = box35051_14_gram13_run0 := by decide +kernel

private def box35051_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram13_run0.bind (run row35051Orientation.signs 8 0x91434391819391434391a940914343914031a480a083))).map Grid.toRows)
private def box35051_14_gram13_run8 : Option (Grid 11) := box35051_14_gram13_run8Rows.map Grid.ofRows
private theorem box35051_14_gram13_run8_eq : (box35051_14_gram13_run0.bind (run row35051Orientation.signs 8 0x91434391819391434391a940914343914031a480a083)) = box35051_14_gram13_run8 := by decide +kernel

private def box35051_14_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram13_run8.bind (run row35051Orientation.signs 3 0x914343918193))).map Grid.toRows)
private def box35051_14_gram13_run16 : Option (Grid 11) := box35051_14_gram13_run16Rows.map Grid.ofRows
private theorem box35051_14_gram13_run16_eq : (box35051_14_gram13_run8.bind (run row35051Orientation.signs 3 0x914343918193)) = box35051_14_gram13_run16 := by decide +kernel

private theorem box35051_14_gram13_run : box35051_14_gram12_left.bind (run row35051Orientation.signs 19 0x91434391819391434391a940914343914031a480a08391438043439180918194914343919041) = box35051_14_gram13_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x91434391819391434391a940914343914031a480a08391438043439180918194914343919041 box35051_14_gram13_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x91434391819391434391a940914343914031a480a083 box35051_14_gram13_run8_eq (box35051_14_gram13_run16_eq))

private def box35051_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram13_run16 0 0 5 9 (-138117896277358) false).map Grid.toRows)
private def box35051_14_gram13_left : Option (Grid 11) := box35051_14_gram13_leftRows.map Grid.ofRows
private theorem box35051_14_gram13_left_eq : splitChild? row35051Orientation.signs box35051_14_gram13_run16 0 0 5 9 (-138117896277358) false = box35051_14_gram13_left := by decide +kernel

private def box35051_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram13_run16 0 0 5 9 (-138117896277358) true).map Grid.toRows)
private def box35051_14_gram13_right : Option (Grid 11) := box35051_14_gram13_rightRows.map Grid.ofRows
private theorem box35051_14_gram13_right_eq : splitChild? row35051Orientation.signs box35051_14_gram13_run16 0 0 5 9 (-138117896277358) true = box35051_14_gram13_right := by decide +kernel

private def box35051_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram13_left.bind (run row35051Orientation.signs 8 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493a0838691829180918261504190314031a9802180823086956195a0548193a083a9539143859154914391809150919031))).map Grid.toRows)
private def box35051_14_gram14_run0 : Option (Grid 11) := box35051_14_gram14_run0Rows.map Grid.ofRows
private theorem box35051_14_gram14_run0_eq : (box35051_14_gram13_left.bind (run row35051Orientation.signs 8 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493a0838691829180918261504190314031a9802180823086956195a0548193a083a9539143859154914391809150919031)) = box35051_14_gram14_run0 := by decide +kernel

private def box35051_14_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram14_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493a0838691829180918261504190314031a9802180823086956195a0548193a083))).map Grid.toRows)
private def box35051_14_gram14_run8 : Option (Grid 11) := box35051_14_gram14_run8Rows.map Grid.ofRows
private theorem box35051_14_gram14_run8_eq : (box35051_14_gram14_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493a0838691829180918261504190314031a9802180823086956195a0548193a083)) = box35051_14_gram14_run8 := by decide +kernel

private def box35051_14_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram14_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493a0838691829180918261504190314031))).map Grid.toRows)
private def box35051_14_gram14_run16 : Option (Grid 11) := box35051_14_gram14_run16Rows.map Grid.ofRows
private theorem box35051_14_gram14_run16_eq : (box35051_14_gram14_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493a0838691829180918261504190314031)) = box35051_14_gram14_run16 := by decide +kernel

private def box35051_14_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram14_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493))).map Grid.toRows)
private def box35051_14_gram14_run24 : Option (Grid 11) := box35051_14_gram14_run24Rows.map Grid.ofRows
private theorem box35051_14_gram14_run24_eq : (box35051_14_gram14_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493)) = box35051_14_gram14_run24 := by decide +kernel

private def box35051_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram14_run24.bind (run row35051Orientation.signs 8 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261))).map Grid.toRows)
private def box35051_14_gram14_run32 : Option (Grid 11) := box35051_14_gram14_run32Rows.map Grid.ofRows
private theorem box35051_14_gram14_run32_eq : (box35051_14_gram14_run24.bind (run row35051Orientation.signs 8 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261)) = box35051_14_gram14_run32 := by decide +kernel

private def box35051_14_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram14_run32.bind (run row35051Orientation.signs 7 0xa0747092a0829742829192814290))).map Grid.toRows)
private def box35051_14_gram14_run40 : Option (Grid 11) := box35051_14_gram14_run40Rows.map Grid.ofRows
private theorem box35051_14_gram14_run40_eq : (box35051_14_gram14_run32.bind (run row35051Orientation.signs 7 0xa0747092a0829742829192814290)) = box35051_14_gram14_run40 := by decide +kernel

private theorem box35051_14_gram14_run : box35051_14_gram13_left.bind (run row35051Orientation.signs 47 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493a0838691829180918261504190314031a9802180823086956195a0548193a083a9539143859154914391809150919031) = box35051_14_gram14_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493a0838691829180918261504190314031a9802180823086956195a0548193a083a9539143859154914391809150919031 box35051_14_gram14_run0_eq (run_from_eq row35051Orientation.signs 8 31 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493a0838691829180918261504190314031a9802180823086956195a0548193a083 box35051_14_gram14_run8_eq (run_from_eq row35051Orientation.signs 8 23 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493a0838691829180918261504190314031 box35051_14_gram14_run16_eq (run_from_eq row35051Orientation.signs 8 15 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493 box35051_14_gram14_run24_eq (run_from_eq row35051Orientation.signs 8 7 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261 box35051_14_gram14_run32_eq (box35051_14_gram14_run40_eq)))))

def box35051_14_gram14 : Tree 11 := .close 47 0xa0747092a08297428291928142902190a4809280824042a7a263a0918261a48042803280a386a186a695a0958493a0838691829180918261504190314031a9802180823086956195a0548193a083a9539143859154914391809150919031
private theorem box35051_14_gram14_checked : box35051_14_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram14_run (by decide +kernel)

private def box35051_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram13_right.bind (run row35051Orientation.signs 8 0xa274a263a480425032505410a386a69586956395a095a985859384935263549153915091))).map Grid.toRows)
private def box35051_14_gram15_run0 : Option (Grid 11) := box35051_14_gram15_run0Rows.map Grid.ofRows
private theorem box35051_14_gram15_run0_eq : (box35051_14_gram13_right.bind (run row35051Orientation.signs 8 0xa274a263a480425032505410a386a69586956395a095a985859384935263549153915091)) = box35051_14_gram15_run0 := by decide +kernel

private def box35051_14_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram15_run0.bind (run row35051Orientation.signs 8 0xa274a263a480425032505410a386a69586956395))).map Grid.toRows)
private def box35051_14_gram15_run8 : Option (Grid 11) := box35051_14_gram15_run8Rows.map Grid.ofRows
private theorem box35051_14_gram15_run8_eq : (box35051_14_gram15_run0.bind (run row35051Orientation.signs 8 0xa274a263a480425032505410a386a69586956395)) = box35051_14_gram15_run8 := by decide +kernel

private def box35051_14_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram15_run8.bind (run row35051Orientation.signs 2 0xa274a263))).map Grid.toRows)
private def box35051_14_gram15_run16 : Option (Grid 11) := box35051_14_gram15_run16Rows.map Grid.ofRows
private theorem box35051_14_gram15_run16_eq : (box35051_14_gram15_run8.bind (run row35051Orientation.signs 2 0xa274a263)) = box35051_14_gram15_run16 := by decide +kernel

private theorem box35051_14_gram15_run : box35051_14_gram13_right.bind (run row35051Orientation.signs 18 0xa274a263a480425032505410a386a69586956395a095a985859384935263549153915091) = box35051_14_gram15_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0xa274a263a480425032505410a386a69586956395a095a985859384935263549153915091 box35051_14_gram15_run0_eq (run_from_eq row35051Orientation.signs 8 2 0xa274a263a480425032505410a386a69586956395 box35051_14_gram15_run8_eq (box35051_14_gram15_run16_eq))

def box35051_14_gram15 : Tree 11 := .close 18 0xa274a263a480425032505410a386a69586956395a095a985859384935263549153915091
private theorem box35051_14_gram15_checked : box35051_14_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram15_run (by decide +kernel)

def box35051_14_gram13 : Tree 11 := .split 19 0x91434391819391434391a940914343914031a480a08391438043439180918194914343919041 5 9 (-138117896277358) box35051_14_gram14 box35051_14_gram15
private theorem box35051_14_gram13_checked : box35051_14_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram13_run box35051_14_gram13_left_eq box35051_14_gram13_right_eq box35051_14_gram14_checked box35051_14_gram15_checked

private def box35051_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram12_right.bind (run row35051Orientation.signs 4 0x8091823081939031))).map Grid.toRows)
private def box35051_14_gram16_run0 : Option (Grid 11) := box35051_14_gram16_run0Rows.map Grid.ofRows
private theorem box35051_14_gram16_run0_eq : (box35051_14_gram12_right.bind (run row35051Orientation.signs 4 0x8091823081939031)) = box35051_14_gram16_run0 := by decide +kernel

private theorem box35051_14_gram16_run : box35051_14_gram12_right.bind (run row35051Orientation.signs 4 0x8091823081939031) = box35051_14_gram16_run0 :=
  box35051_14_gram16_run0_eq

private def box35051_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram16_run0 0 0 5 9 (-138117896277358) false).map Grid.toRows)
private def box35051_14_gram16_left : Option (Grid 11) := box35051_14_gram16_leftRows.map Grid.ofRows
private theorem box35051_14_gram16_left_eq : splitChild? row35051Orientation.signs box35051_14_gram16_run0 0 0 5 9 (-138117896277358) false = box35051_14_gram16_left := by decide +kernel

private def box35051_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram16_run0 0 0 5 9 (-138117896277358) true).map Grid.toRows)
private def box35051_14_gram16_right : Option (Grid 11) := box35051_14_gram16_rightRows.map Grid.ofRows
private theorem box35051_14_gram16_right_eq : splitChild? row35051Orientation.signs box35051_14_gram16_run0 0 0 5 9 (-138117896277358) true = box35051_14_gram16_right := by decide +kernel

private def box35051_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram16_left.bind (run row35051Orientation.signs 8 0x82612180a69582618691a39886956195a953))).map Grid.toRows)
private def box35051_14_gram17_run0 : Option (Grid 11) := box35051_14_gram17_run0Rows.map Grid.ofRows
private theorem box35051_14_gram17_run0_eq : (box35051_14_gram16_left.bind (run row35051Orientation.signs 8 0x82612180a69582618691a39886956195a953)) = box35051_14_gram17_run0 := by decide +kernel

private def box35051_14_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram17_run0.bind (run row35051Orientation.signs 1 0x8261))).map Grid.toRows)
private def box35051_14_gram17_run8 : Option (Grid 11) := box35051_14_gram17_run8Rows.map Grid.ofRows
private theorem box35051_14_gram17_run8_eq : (box35051_14_gram17_run0.bind (run row35051Orientation.signs 1 0x8261)) = box35051_14_gram17_run8 := by decide +kernel

private theorem box35051_14_gram17_run : box35051_14_gram16_left.bind (run row35051Orientation.signs 9 0x82612180a69582618691a39886956195a953) = box35051_14_gram17_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0x82612180a69582618691a39886956195a953 box35051_14_gram17_run0_eq (box35051_14_gram17_run8_eq)

private def box35051_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram17_run8 0 0 1 9 (58034371352790) false).map Grid.toRows)
private def box35051_14_gram17_left : Option (Grid 11) := box35051_14_gram17_leftRows.map Grid.ofRows
private theorem box35051_14_gram17_left_eq : splitChild? row35051Orientation.signs box35051_14_gram17_run8 0 0 1 9 (58034371352790) false = box35051_14_gram17_left := by decide +kernel

private def box35051_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram17_run8 0 0 1 9 (58034371352790) true).map Grid.toRows)
private def box35051_14_gram17_right : Option (Grid 11) := box35051_14_gram17_rightRows.map Grid.ofRows
private theorem box35051_14_gram17_right_eq : splitChild? row35051Orientation.signs box35051_14_gram17_run8 0 0 1 9 (58034371352790) true = box35051_14_gram17_right := by decide +kernel

private def box35051_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram17_left.bind (run row35051Orientation.signs 8 0x2180a9838091826140312180a3868193a0838691439180919031))).map Grid.toRows)
private def box35051_14_gram18_run0 : Option (Grid 11) := box35051_14_gram18_run0Rows.map Grid.ofRows
private theorem box35051_14_gram18_run0_eq : (box35051_14_gram17_left.bind (run row35051Orientation.signs 8 0x2180a9838091826140312180a3868193a0838691439180919031)) = box35051_14_gram18_run0 := by decide +kernel

private def box35051_14_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram18_run0.bind (run row35051Orientation.signs 5 0x2180a983809182614031))).map Grid.toRows)
private def box35051_14_gram18_run8 : Option (Grid 11) := box35051_14_gram18_run8Rows.map Grid.ofRows
private theorem box35051_14_gram18_run8_eq : (box35051_14_gram18_run0.bind (run row35051Orientation.signs 5 0x2180a983809182614031)) = box35051_14_gram18_run8 := by decide +kernel

private theorem box35051_14_gram18_run : box35051_14_gram17_left.bind (run row35051Orientation.signs 13 0x2180a9838091826140312180a3868193a0838691439180919031) = box35051_14_gram18_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x2180a9838091826140312180a3868193a0838691439180919031 box35051_14_gram18_run0_eq (box35051_14_gram18_run8_eq)

private def box35051_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram18_run8 0 0 5 9 (-144227931283339) false).map Grid.toRows)
private def box35051_14_gram18_left : Option (Grid 11) := box35051_14_gram18_leftRows.map Grid.ofRows
private theorem box35051_14_gram18_left_eq : splitChild? row35051Orientation.signs box35051_14_gram18_run8 0 0 5 9 (-144227931283339) false = box35051_14_gram18_left := by decide +kernel

private def box35051_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram18_run8 0 0 5 9 (-144227931283339) true).map Grid.toRows)
private def box35051_14_gram18_right : Option (Grid 11) := box35051_14_gram18_rightRows.map Grid.ofRows
private theorem box35051_14_gram18_right_eq : splitChild? row35051Orientation.signs box35051_14_gram18_run8 0 0 5 9 (-144227931283339) true = box35051_14_gram18_right := by decide +kernel

private def box35051_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram18_left.bind (run row35051Orientation.signs 8 0xa9709740709297429281429021909280824042a7a983a263a653a4538261a051a386a186a695a9838691a386a6956195a953549150913210))).map Grid.toRows)
private def box35051_14_gram19_run0 : Option (Grid 11) := box35051_14_gram19_run0Rows.map Grid.ofRows
private theorem box35051_14_gram19_run0_eq : (box35051_14_gram18_left.bind (run row35051Orientation.signs 8 0xa9709740709297429281429021909280824042a7a983a263a653a4538261a051a386a186a695a9838691a386a6956195a953549150913210)) = box35051_14_gram19_run0 := by decide +kernel

private def box35051_14_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram19_run0.bind (run row35051Orientation.signs 8 0xa9709740709297429281429021909280824042a7a983a263a653a4538261a051a386a186a695a983))).map Grid.toRows)
private def box35051_14_gram19_run8 : Option (Grid 11) := box35051_14_gram19_run8Rows.map Grid.ofRows
private theorem box35051_14_gram19_run8_eq : (box35051_14_gram19_run0.bind (run row35051Orientation.signs 8 0xa9709740709297429281429021909280824042a7a983a263a653a4538261a051a386a186a695a983)) = box35051_14_gram19_run8 := by decide +kernel

private def box35051_14_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram19_run8.bind (run row35051Orientation.signs 8 0xa9709740709297429281429021909280824042a7a983a263))).map Grid.toRows)
private def box35051_14_gram19_run16 : Option (Grid 11) := box35051_14_gram19_run16Rows.map Grid.ofRows
private theorem box35051_14_gram19_run16_eq : (box35051_14_gram19_run8.bind (run row35051Orientation.signs 8 0xa9709740709297429281429021909280824042a7a983a263)) = box35051_14_gram19_run16 := by decide +kernel

private def box35051_14_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram19_run16.bind (run row35051Orientation.signs 4 0xa970974070929742))).map Grid.toRows)
private def box35051_14_gram19_run24 : Option (Grid 11) := box35051_14_gram19_run24Rows.map Grid.ofRows
private theorem box35051_14_gram19_run24_eq : (box35051_14_gram19_run16.bind (run row35051Orientation.signs 4 0xa970974070929742)) = box35051_14_gram19_run24 := by decide +kernel

private theorem box35051_14_gram19_run : box35051_14_gram18_left.bind (run row35051Orientation.signs 28 0xa9709740709297429281429021909280824042a7a983a263a653a4538261a051a386a186a695a9838691a386a6956195a953549150913210) = box35051_14_gram19_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0xa9709740709297429281429021909280824042a7a983a263a653a4538261a051a386a186a695a9838691a386a6956195a953549150913210 box35051_14_gram19_run0_eq (run_from_eq row35051Orientation.signs 8 12 0xa9709740709297429281429021909280824042a7a983a263a653a4538261a051a386a186a695a983 box35051_14_gram19_run8_eq (run_from_eq row35051Orientation.signs 8 4 0xa9709740709297429281429021909280824042a7a983a263 box35051_14_gram19_run16_eq (box35051_14_gram19_run24_eq)))

def box35051_14_gram19 : Tree 11 := .close 28 0xa9709740709297429281429021909280824042a7a983a263a653a4538261a051a386a186a695a9838691a386a6956195a953549150913210
private theorem box35051_14_gram19_checked : box35051_14_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram19_run (by decide +kernel)

private def box35051_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram18_right.bind (run row35051Orientation.signs 8 0xa695a983928182612180a386a695a98382612180a386a186a695869182616195))).map Grid.toRows)
private def box35051_14_gram20_run0 : Option (Grid 11) := box35051_14_gram20_run0Rows.map Grid.ofRows
private theorem box35051_14_gram20_run0_eq : (box35051_14_gram18_right.bind (run row35051Orientation.signs 8 0xa695a983928182612180a386a695a98382612180a386a186a695869182616195)) = box35051_14_gram20_run0 := by decide +kernel

private def box35051_14_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram20_run0.bind (run row35051Orientation.signs 8 0xa695a983928182612180a386a695a983))).map Grid.toRows)
private def box35051_14_gram20_run8 : Option (Grid 11) := box35051_14_gram20_run8Rows.map Grid.ofRows
private theorem box35051_14_gram20_run8_eq : (box35051_14_gram20_run0.bind (run row35051Orientation.signs 8 0xa695a983928182612180a386a695a983)) = box35051_14_gram20_run8 := by decide +kernel

private theorem box35051_14_gram20_run : box35051_14_gram18_right.bind (run row35051Orientation.signs 16 0xa695a983928182612180a386a695a98382612180a386a186a695869182616195) = box35051_14_gram20_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0xa695a983928182612180a386a695a98382612180a386a186a695869182616195 box35051_14_gram20_run0_eq (box35051_14_gram20_run8_eq)

private def box35051_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram20_run8 0 0 1 9 (54853011028736) false).map Grid.toRows)
private def box35051_14_gram20_left : Option (Grid 11) := box35051_14_gram20_leftRows.map Grid.ofRows
private theorem box35051_14_gram20_left_eq : splitChild? row35051Orientation.signs box35051_14_gram20_run8 0 0 1 9 (54853011028736) false = box35051_14_gram20_left := by decide +kernel

private def box35051_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram20_run8 0 0 1 9 (54853011028736) true).map Grid.toRows)
private def box35051_14_gram20_right : Option (Grid 11) := box35051_14_gram20_rightRows.map Grid.ofRows
private theorem box35051_14_gram20_right_eq : splitChild? row35051Orientation.signs box35051_14_gram20_run8 0 0 1 9 (54853011028736) true = box35051_14_gram20_right := by decide +kernel

private def box35051_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram20_left.bind (run row35051Orientation.signs 8 0x542042a7a48585935493a2635263a65354915391439150919031))).map Grid.toRows)
private def box35051_14_gram21_run0 : Option (Grid 11) := box35051_14_gram21_run0Rows.map Grid.ofRows
private theorem box35051_14_gram21_run0_eq : (box35051_14_gram20_left.bind (run row35051Orientation.signs 8 0x542042a7a48585935493a2635263a65354915391439150919031)) = box35051_14_gram21_run0 := by decide +kernel

private def box35051_14_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram21_run0.bind (run row35051Orientation.signs 5 0x542042a7a48585935493))).map Grid.toRows)
private def box35051_14_gram21_run8 : Option (Grid 11) := box35051_14_gram21_run8Rows.map Grid.ofRows
private theorem box35051_14_gram21_run8_eq : (box35051_14_gram21_run0.bind (run row35051Orientation.signs 5 0x542042a7a48585935493)) = box35051_14_gram21_run8 := by decide +kernel

private theorem box35051_14_gram21_run : box35051_14_gram20_left.bind (run row35051Orientation.signs 13 0x542042a7a48585935493a2635263a65354915391439150919031) = box35051_14_gram21_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x542042a7a48585935493a2635263a65354915391439150919031 box35051_14_gram21_run0_eq (box35051_14_gram21_run8_eq)

def box35051_14_gram21 : Tree 11 := .close 13 0x542042a7a48585935493a2635263a65354915391439150919031
private theorem box35051_14_gram21_checked : box35051_14_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram21_run (by decide +kernel)

private def box35051_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram20_right.bind (run row35051Orientation.signs 8 0xa490a980a470a07470927082a472974242919281a0512190a4809280824042a7a186a083a26386918091a0514031a4803210a386a18661958193a0834391a0918091509190312190))).map Grid.toRows)
private def box35051_14_gram22_run0 : Option (Grid 11) := box35051_14_gram22_run0Rows.map Grid.ofRows
private theorem box35051_14_gram22_run0_eq : (box35051_14_gram20_right.bind (run row35051Orientation.signs 8 0xa490a980a470a07470927082a472974242919281a0512190a4809280824042a7a186a083a26386918091a0514031a4803210a386a18661958193a0834391a0918091509190312190)) = box35051_14_gram22_run0 := by decide +kernel

private def box35051_14_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram22_run0.bind (run row35051Orientation.signs 8 0xa490a980a470a07470927082a472974242919281a0512190a4809280824042a7a186a083a26386918091a0514031a4803210a386a1866195))).map Grid.toRows)
private def box35051_14_gram22_run8 : Option (Grid 11) := box35051_14_gram22_run8Rows.map Grid.ofRows
private theorem box35051_14_gram22_run8_eq : (box35051_14_gram22_run0.bind (run row35051Orientation.signs 8 0xa490a980a470a07470927082a472974242919281a0512190a4809280824042a7a186a083a26386918091a0514031a4803210a386a1866195)) = box35051_14_gram22_run8 := by decide +kernel

private def box35051_14_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram22_run8.bind (run row35051Orientation.signs 8 0xa490a980a470a07470927082a472974242919281a0512190a4809280824042a7a186a083a2638691))).map Grid.toRows)
private def box35051_14_gram22_run16 : Option (Grid 11) := box35051_14_gram22_run16Rows.map Grid.ofRows
private theorem box35051_14_gram22_run16_eq : (box35051_14_gram22_run8.bind (run row35051Orientation.signs 8 0xa490a980a470a07470927082a472974242919281a0512190a4809280824042a7a186a083a2638691)) = box35051_14_gram22_run16 := by decide +kernel

private def box35051_14_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram22_run16.bind (run row35051Orientation.signs 8 0xa490a980a470a07470927082a472974242919281a0512190))).map Grid.toRows)
private def box35051_14_gram22_run24 : Option (Grid 11) := box35051_14_gram22_run24Rows.map Grid.ofRows
private theorem box35051_14_gram22_run24_eq : (box35051_14_gram22_run16.bind (run row35051Orientation.signs 8 0xa490a980a470a07470927082a472974242919281a0512190)) = box35051_14_gram22_run24 := by decide +kernel

private def box35051_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram22_run24.bind (run row35051Orientation.signs 4 0xa490a980a470a074))).map Grid.toRows)
private def box35051_14_gram22_run32 : Option (Grid 11) := box35051_14_gram22_run32Rows.map Grid.ofRows
private theorem box35051_14_gram22_run32_eq : (box35051_14_gram22_run24.bind (run row35051Orientation.signs 4 0xa490a980a470a074)) = box35051_14_gram22_run32 := by decide +kernel

private theorem box35051_14_gram22_run : box35051_14_gram20_right.bind (run row35051Orientation.signs 36 0xa490a980a470a07470927082a472974242919281a0512190a4809280824042a7a186a083a26386918091a0514031a4803210a386a18661958193a0834391a0918091509190312190) = box35051_14_gram22_run32 :=
  run_from_eq row35051Orientation.signs 8 28 0xa490a980a470a07470927082a472974242919281a0512190a4809280824042a7a186a083a26386918091a0514031a4803210a386a18661958193a0834391a0918091509190312190 box35051_14_gram22_run0_eq (run_from_eq row35051Orientation.signs 8 20 0xa490a980a470a07470927082a472974242919281a0512190a4809280824042a7a186a083a26386918091a0514031a4803210a386a1866195 box35051_14_gram22_run8_eq (run_from_eq row35051Orientation.signs 8 12 0xa490a980a470a07470927082a472974242919281a0512190a4809280824042a7a186a083a2638691 box35051_14_gram22_run16_eq (run_from_eq row35051Orientation.signs 8 4 0xa490a980a470a07470927082a472974242919281a0512190 box35051_14_gram22_run24_eq (box35051_14_gram22_run32_eq))))

def box35051_14_gram22 : Tree 11 := .close 36 0xa490a980a470a07470927082a472974242919281a0512190a4809280824042a7a186a083a26386918091a0514031a4803210a386a18661958193a0834391a0918091509190312190
private theorem box35051_14_gram22_checked : box35051_14_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram22_run (by decide +kernel)

def box35051_14_gram20 : Tree 11 := .split 16 0xa695a983928182612180a386a695a98382612180a386a186a695869182616195 1 9 (54853011028736) box35051_14_gram21 box35051_14_gram22
private theorem box35051_14_gram20_checked : box35051_14_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram20_run box35051_14_gram20_left_eq box35051_14_gram20_right_eq box35051_14_gram21_checked box35051_14_gram22_checked

def box35051_14_gram18 : Tree 11 := .split 13 0x2180a9838091826140312180a3868193a0838691439180919031 5 9 (-144227931283339) box35051_14_gram19 box35051_14_gram20
private theorem box35051_14_gram18_checked : box35051_14_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram18_run box35051_14_gram18_left_eq box35051_14_gram18_right_eq box35051_14_gram19_checked box35051_14_gram20_checked

private def box35051_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram17_right.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a653928182612180a386a186a695a9838691829180918261874140312180a38661958193a0835491439180915091826190312180))).map Grid.toRows)
private def box35051_14_gram23_run0 : Option (Grid 11) := box35051_14_gram23_run0Rows.map Grid.ofRows
private theorem box35051_14_gram23_run0_eq : (box35051_14_gram17_right.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a653928182612180a386a186a695a9838691829180918261874140312180a38661958193a0835491439180915091826190312180)) = box35051_14_gram23_run0 := by decide +kernel

private def box35051_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram23_run0.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a653928182612180a386a186a695a9838691829180918261874140312180a38661958193))).map Grid.toRows)
private def box35051_14_gram23_run8 : Option (Grid 11) := box35051_14_gram23_run8Rows.map Grid.ofRows
private theorem box35051_14_gram23_run8_eq : (box35051_14_gram23_run0.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a653928182612180a386a186a695a9838691829180918261874140312180a38661958193)) = box35051_14_gram23_run8 := by decide +kernel

private def box35051_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram23_run8.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a653928182612180a386a186a695a98386918291))).map Grid.toRows)
private def box35051_14_gram23_run16 : Option (Grid 11) := box35051_14_gram23_run16Rows.map Grid.ofRows
private theorem box35051_14_gram23_run16_eq : (box35051_14_gram23_run8.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a653928182612180a386a186a695a98386918291)) = box35051_14_gram23_run16 := by decide +kernel

private def box35051_14_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram23_run16.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a6539281))).map Grid.toRows)
private def box35051_14_gram23_run24 : Option (Grid 11) := box35051_14_gram23_run24Rows.map Grid.ofRows
private theorem box35051_14_gram23_run24_eq : (box35051_14_gram23_run16.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a6539281)) = box35051_14_gram23_run24 := by decide +kernel

private def box35051_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram23_run24.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386))).map Grid.toRows)
private def box35051_14_gram23_run32 : Option (Grid 11) := box35051_14_gram23_run32Rows.map Grid.ofRows
private theorem box35051_14_gram23_run32_eq : (box35051_14_gram23_run24.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386)) = box35051_14_gram23_run32 := by decide +kernel

private def box35051_14_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram23_run32.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7))).map Grid.toRows)
private def box35051_14_gram23_run40 : Option (Grid 11) := box35051_14_gram23_run40Rows.map Grid.ofRows
private theorem box35051_14_gram23_run40_eq : (box35051_14_gram23_run32.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7)) = box35051_14_gram23_run40 := by decide +kernel

private def box35051_14_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram23_run40.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291))).map Grid.toRows)
private def box35051_14_gram23_run48 : Option (Grid 11) := box35051_14_gram23_run48Rows.map Grid.ofRows
private theorem box35051_14_gram23_run48_eq : (box35051_14_gram23_run40.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291)) = box35051_14_gram23_run48 := by decide +kernel

private def box35051_14_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram23_run48.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a2902190974092403210))).map Grid.toRows)
private def box35051_14_gram23_run56 : Option (Grid 11) := box35051_14_gram23_run56Rows.map Grid.ofRows
private theorem box35051_14_gram23_run56_eq : (box35051_14_gram23_run48.bind (run row35051Orientation.signs 8 0xa470a450a0747092a47292314231a2902190974092403210)) = box35051_14_gram23_run56 := by decide +kernel

private def box35051_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram23_run56.bind (run row35051Orientation.signs 4 0xa470a450a0747092))).map Grid.toRows)
private def box35051_14_gram23_run64 : Option (Grid 11) := box35051_14_gram23_run64Rows.map Grid.ofRows
private theorem box35051_14_gram23_run64_eq : (box35051_14_gram23_run56.bind (run row35051Orientation.signs 4 0xa470a450a0747092)) = box35051_14_gram23_run64 := by decide +kernel

private theorem box35051_14_gram23_run : box35051_14_gram17_right.bind (run row35051Orientation.signs 68 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a653928182612180a386a186a695a9838691829180918261874140312180a38661958193a0835491439180915091826190312180) = box35051_14_gram23_run64 :=
  run_from_eq row35051Orientation.signs 8 60 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a653928182612180a386a186a695a9838691829180918261874140312180a38661958193a0835491439180915091826190312180 box35051_14_gram23_run0_eq (run_from_eq row35051Orientation.signs 8 52 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a653928182612180a386a186a695a9838691829180918261874140312180a38661958193 box35051_14_gram23_run8_eq (run_from_eq row35051Orientation.signs 8 44 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a653928182612180a386a186a695a98386918291 box35051_14_gram23_run16_eq (run_from_eq row35051Orientation.signs 8 36 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a6539281 box35051_14_gram23_run24_eq (run_from_eq row35051Orientation.signs 8 28 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386 box35051_14_gram23_run32_eq (run_from_eq row35051Orientation.signs 8 20 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7 box35051_14_gram23_run40_eq (run_from_eq row35051Orientation.signs 8 12 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291 box35051_14_gram23_run48_eq (run_from_eq row35051Orientation.signs 8 4 0xa470a450a0747092a47292314231a2902190974092403210 box35051_14_gram23_run56_eq (box35051_14_gram23_run64_eq))))))))

def box35051_14_gram23 : Tree 11 := .close 68 0xa470a450a0747092a47292314231a290219097409240321042a7a263a653a4537092708297428291329192814231219092808240321042a7a386a983a263a653a45321903210a386a65392818261a0512190a386a653928182612180a386a186a695a9838691829180918261874140312180a38661958193a0835491439180915091826190312180
private theorem box35051_14_gram23_checked : box35051_14_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram23_run (by decide +kernel)

def box35051_14_gram17 : Tree 11 := .split 9 0x82612180a69582618691a39886956195a953 1 9 (58034371352790) box35051_14_gram18 box35051_14_gram23
private theorem box35051_14_gram17_checked : box35051_14_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram17_run box35051_14_gram17_left_eq box35051_14_gram17_right_eq box35051_14_gram18_checked box35051_14_gram23_checked

private theorem box35051_14_gram24_run : box35051_14_gram16_right.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram16_right :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram16_right

private def box35051_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram16_right 0 0 1 9 (58034371352790) false).map Grid.toRows)
private def box35051_14_gram24_left : Option (Grid 11) := box35051_14_gram24_leftRows.map Grid.ofRows
private theorem box35051_14_gram24_left_eq : splitChild? row35051Orientation.signs box35051_14_gram16_right 0 0 1 9 (58034371352790) false = box35051_14_gram24_left := by decide +kernel

private def box35051_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram16_right 0 0 1 9 (58034371352790) true).map Grid.toRows)
private def box35051_14_gram24_right : Option (Grid 11) := box35051_14_gram24_rightRows.map Grid.ofRows
private theorem box35051_14_gram24_right_eq : splitChild? row35051Orientation.signs box35051_14_gram16_right 0 0 1 9 (58034371352790) true = box35051_14_gram24_right := by decide +kernel

private def box35051_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram24_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a48042503250a3956395a095a98585935493526353915091))).map Grid.toRows)
private def box35051_14_gram25_run0 : Option (Grid 11) := box35051_14_gram25_run0Rows.map Grid.ofRows
private theorem box35051_14_gram25_run0_eq : (box35051_14_gram24_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a48042503250a3956395a095a98585935493526353915091)) = box35051_14_gram25_run0 := by decide +kernel

private def box35051_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram25_run0.bind (run row35051Orientation.signs 7 0x42a7a263a653a48042503250a395))).map Grid.toRows)
private def box35051_14_gram25_run8 : Option (Grid 11) := box35051_14_gram25_run8Rows.map Grid.ofRows
private theorem box35051_14_gram25_run8_eq : (box35051_14_gram25_run0.bind (run row35051Orientation.signs 7 0x42a7a263a653a48042503250a395)) = box35051_14_gram25_run8 := by decide +kernel

private theorem box35051_14_gram25_run : box35051_14_gram24_left.bind (run row35051Orientation.signs 15 0x42a7a263a653a48042503250a3956395a095a98585935493526353915091) = box35051_14_gram25_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x42a7a263a653a48042503250a3956395a095a98585935493526353915091 box35051_14_gram25_run0_eq (box35051_14_gram25_run8_eq)

def box35051_14_gram25 : Tree 11 := .close 15 0x42a7a263a653a48042503250a3956395a095a98585935493526353915091
private theorem box35051_14_gram25_checked : box35051_14_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram25_run (by decide +kernel)

private def box35051_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram24_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915098a386a6958695a3956395a98585935493539143918091))).map Grid.toRows)
private def box35051_14_gram26_run0 : Option (Grid 11) := box35051_14_gram26_run0Rows.map Grid.ofRows
private theorem box35051_14_gram26_run0_eq : (box35051_14_gram24_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915098a386a6958695a3956395a98585935493539143918091)) = box35051_14_gram26_run0 := by decide +kernel

private def box35051_14_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram26_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915098a386a6958695))).map Grid.toRows)
private def box35051_14_gram26_run8 : Option (Grid 11) := box35051_14_gram26_run8Rows.map Grid.ofRows
private theorem box35051_14_gram26_run8_eq : (box35051_14_gram26_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915098a386a6958695)) = box35051_14_gram26_run8 := by decide +kernel

private def box35051_14_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram26_run8.bind (run row35051Orientation.signs 4 0x542042a7a2635263))).map Grid.toRows)
private def box35051_14_gram26_run16 : Option (Grid 11) := box35051_14_gram26_run16Rows.map Grid.ofRows
private theorem box35051_14_gram26_run16_eq : (box35051_14_gram26_run8.bind (run row35051Orientation.signs 4 0x542042a7a2635263)) = box35051_14_gram26_run16 := by decide +kernel

private theorem box35051_14_gram26_run : box35051_14_gram24_right.bind (run row35051Orientation.signs 20 0x542042a7a2635263a653a453549150915098a386a6958695a3956395a98585935493539143918091) = box35051_14_gram26_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x542042a7a2635263a653a453549150915098a386a6958695a3956395a98585935493539143918091 box35051_14_gram26_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x542042a7a2635263a653a453549150915098a386a6958695 box35051_14_gram26_run8_eq (box35051_14_gram26_run16_eq))

def box35051_14_gram26 : Tree 11 := .close 20 0x542042a7a2635263a653a453549150915098a386a6958695a3956395a98585935493539143918091
private theorem box35051_14_gram26_checked : box35051_14_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram26_run (by decide +kernel)

def box35051_14_gram24 : Tree 11 := .split 0 0x0 1 9 (58034371352790) box35051_14_gram25 box35051_14_gram26
private theorem box35051_14_gram24_checked : box35051_14_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram24_run box35051_14_gram24_left_eq box35051_14_gram24_right_eq box35051_14_gram25_checked box35051_14_gram26_checked

def box35051_14_gram16 : Tree 11 := .split 4 0x8091823081939031 5 9 (-138117896277358) box35051_14_gram17 box35051_14_gram24
private theorem box35051_14_gram16_checked : box35051_14_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram16_run box35051_14_gram16_left_eq box35051_14_gram16_right_eq box35051_14_gram17_checked box35051_14_gram24_checked

def box35051_14_gram12 : Tree 11 := .split 0 0x0 1 9 (51671650704683) box35051_14_gram13 box35051_14_gram16
private theorem box35051_14_gram12_checked : box35051_14_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram12_run box35051_14_gram12_left_eq box35051_14_gram12_right_eq box35051_14_gram13_checked box35051_14_gram16_checked

private def box35051_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram11_right.bind (run row35051Orientation.signs 8 0x3250a3985296a985854192505263549150415490a4803250a095a98550915031859352635391))).map Grid.toRows)
private def box35051_14_gram27_run0 : Option (Grid 11) := box35051_14_gram27_run0Rows.map Grid.ofRows
private theorem box35051_14_gram27_run0_eq : (box35051_14_gram11_right.bind (run row35051Orientation.signs 8 0x3250a3985296a985854192505263549150415490a4803250a095a98550915031859352635391)) = box35051_14_gram27_run0 := by decide +kernel

private def box35051_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram27_run0.bind (run row35051Orientation.signs 8 0x3250a3985296a985854192505263549150415490a480))).map Grid.toRows)
private def box35051_14_gram27_run8 : Option (Grid 11) := box35051_14_gram27_run8Rows.map Grid.ofRows
private theorem box35051_14_gram27_run8_eq : (box35051_14_gram27_run0.bind (run row35051Orientation.signs 8 0x3250a3985296a985854192505263549150415490a480)) = box35051_14_gram27_run8 := by decide +kernel

private def box35051_14_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram27_run8.bind (run row35051Orientation.signs 3 0x3250a3985296))).map Grid.toRows)
private def box35051_14_gram27_run16 : Option (Grid 11) := box35051_14_gram27_run16Rows.map Grid.ofRows
private theorem box35051_14_gram27_run16_eq : (box35051_14_gram27_run8.bind (run row35051Orientation.signs 3 0x3250a3985296)) = box35051_14_gram27_run16 := by decide +kernel

private theorem box35051_14_gram27_run : box35051_14_gram11_right.bind (run row35051Orientation.signs 19 0x3250a3985296a985854192505263549150415490a4803250a095a98550915031859352635391) = box35051_14_gram27_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x3250a3985296a985854192505263549150415490a4803250a095a98550915031859352635391 box35051_14_gram27_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x3250a3985296a985854192505263549150415490a480 box35051_14_gram27_run8_eq (box35051_14_gram27_run16_eq))

private def box35051_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram27_run16 0 0 1 9 (51671650704683) false).map Grid.toRows)
private def box35051_14_gram27_left : Option (Grid 11) := box35051_14_gram27_leftRows.map Grid.ofRows
private theorem box35051_14_gram27_left_eq : splitChild? row35051Orientation.signs box35051_14_gram27_run16 0 0 1 9 (51671650704683) false = box35051_14_gram27_left := by decide +kernel

private def box35051_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram27_run16 0 0 1 9 (51671650704683) true).map Grid.toRows)
private def box35051_14_gram27_right : Option (Grid 11) := box35051_14_gram27_rightRows.map Grid.ofRows
private theorem box35051_14_gram27_right_eq : splitChild? row35051Orientation.signs box35051_14_gram27_run16 0 0 1 9 (51671650704683) true = box35051_14_gram27_right := by decide +kernel

private def box35051_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram27_left.bind (run row35051Orientation.signs 8 0x32a6a296a695a3956395a2744253a472549153914391a981a381a4804250325042a75296a195a095a98581948093a2539253914385915491539143918091509140919041a190))).map Grid.toRows)
private def box35051_14_gram28_run0 : Option (Grid 11) := box35051_14_gram28_run0Rows.map Grid.ofRows
private theorem box35051_14_gram28_run0_eq : (box35051_14_gram27_left.bind (run row35051Orientation.signs 8 0x32a6a296a695a3956395a2744253a472549153914391a981a381a4804250325042a75296a195a095a98581948093a2539253914385915491539143918091509140919041a190)) = box35051_14_gram28_run0 := by decide +kernel

private def box35051_14_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram28_run0.bind (run row35051Orientation.signs 8 0x32a6a296a695a3956395a2744253a472549153914391a981a381a4804250325042a75296a195a095a98581948093a253925391438591))).map Grid.toRows)
private def box35051_14_gram28_run8 : Option (Grid 11) := box35051_14_gram28_run8Rows.map Grid.ofRows
private theorem box35051_14_gram28_run8_eq : (box35051_14_gram28_run0.bind (run row35051Orientation.signs 8 0x32a6a296a695a3956395a2744253a472549153914391a981a381a4804250325042a75296a195a095a98581948093a253925391438591)) = box35051_14_gram28_run8 := by decide +kernel

private def box35051_14_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram28_run8.bind (run row35051Orientation.signs 8 0x32a6a296a695a3956395a2744253a472549153914391a981a381a4804250325042a75296a195))).map Grid.toRows)
private def box35051_14_gram28_run16 : Option (Grid 11) := box35051_14_gram28_run16Rows.map Grid.ofRows
private theorem box35051_14_gram28_run16_eq : (box35051_14_gram28_run8.bind (run row35051Orientation.signs 8 0x32a6a296a695a3956395a2744253a472549153914391a981a381a4804250325042a75296a195)) = box35051_14_gram28_run16 := by decide +kernel

private def box35051_14_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram28_run16.bind (run row35051Orientation.signs 8 0x32a6a296a695a3956395a2744253a472549153914391))).map Grid.toRows)
private def box35051_14_gram28_run24 : Option (Grid 11) := box35051_14_gram28_run24Rows.map Grid.ofRows
private theorem box35051_14_gram28_run24_eq : (box35051_14_gram28_run16.bind (run row35051Orientation.signs 8 0x32a6a296a695a3956395a2744253a472549153914391)) = box35051_14_gram28_run24 := by decide +kernel

private def box35051_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram28_run24.bind (run row35051Orientation.signs 3 0x32a6a296a695))).map Grid.toRows)
private def box35051_14_gram28_run32 : Option (Grid 11) := box35051_14_gram28_run32Rows.map Grid.ofRows
private theorem box35051_14_gram28_run32_eq : (box35051_14_gram28_run24.bind (run row35051Orientation.signs 3 0x32a6a296a695)) = box35051_14_gram28_run32 := by decide +kernel

private theorem box35051_14_gram28_run : box35051_14_gram27_left.bind (run row35051Orientation.signs 35 0x32a6a296a695a3956395a2744253a472549153914391a981a381a4804250325042a75296a195a095a98581948093a2539253914385915491539143918091509140919041a190) = box35051_14_gram28_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x32a6a296a695a3956395a2744253a472549153914391a981a381a4804250325042a75296a195a095a98581948093a2539253914385915491539143918091509140919041a190 box35051_14_gram28_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x32a6a296a695a3956395a2744253a472549153914391a981a381a4804250325042a75296a195a095a98581948093a253925391438591 box35051_14_gram28_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x32a6a296a695a3956395a2744253a472549153914391a981a381a4804250325042a75296a195 box35051_14_gram28_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x32a6a296a695a3956395a2744253a472549153914391 box35051_14_gram28_run24_eq (box35051_14_gram28_run32_eq))))

def box35051_14_gram28 : Tree 11 := .close 35 0x32a6a296a695a3956395a2744253a472549153914391a981a381a4804250325042a75296a195a095a98581948093a2539253914385915491539143918091509140919041a190
private theorem box35051_14_gram28_checked : box35051_14_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram28_run (by decide +kernel)

private def box35051_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram27_right.bind (run row35051Orientation.signs 8 0x542042a75296a4809250a095a985a25385915391809150919031))).map Grid.toRows)
private def box35051_14_gram29_run0 : Option (Grid 11) := box35051_14_gram29_run0Rows.map Grid.ofRows
private theorem box35051_14_gram29_run0_eq : (box35051_14_gram27_right.bind (run row35051Orientation.signs 8 0x542042a75296a4809250a095a985a25385915391809150919031)) = box35051_14_gram29_run0 := by decide +kernel

private def box35051_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram29_run0.bind (run row35051Orientation.signs 5 0x542042a75296a4809250))).map Grid.toRows)
private def box35051_14_gram29_run8 : Option (Grid 11) := box35051_14_gram29_run8Rows.map Grid.ofRows
private theorem box35051_14_gram29_run8_eq : (box35051_14_gram29_run0.bind (run row35051Orientation.signs 5 0x542042a75296a4809250)) = box35051_14_gram29_run8 := by decide +kernel

private theorem box35051_14_gram29_run : box35051_14_gram27_right.bind (run row35051Orientation.signs 13 0x542042a75296a4809250a095a985a25385915391809150919031) = box35051_14_gram29_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x542042a75296a4809250a095a985a25385915391809150919031 box35051_14_gram29_run0_eq (box35051_14_gram29_run8_eq)

def box35051_14_gram29 : Tree 11 := .close 13 0x542042a75296a4809250a095a985a25385915391809150919031
private theorem box35051_14_gram29_checked : box35051_14_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram29_run (by decide +kernel)

def box35051_14_gram27 : Tree 11 := .split 19 0x3250a3985296a985854192505263549150415490a4803250a095a98550915031859352635391 1 9 (51671650704683) box35051_14_gram28 box35051_14_gram29
private theorem box35051_14_gram27_checked : box35051_14_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram27_run box35051_14_gram27_left_eq box35051_14_gram27_right_eq box35051_14_gram28_checked box35051_14_gram29_checked

def box35051_14_gram11 : Tree 11 := .split 11 0x80418193403191848493a08343918091918484919041 5 9 (-125897826265395) box35051_14_gram12 box35051_14_gram27
private theorem box35051_14_gram11_checked : box35051_14_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram11_run box35051_14_gram11_left_eq box35051_14_gram11_right_eq box35051_14_gram12_checked box35051_14_gram27_checked

private theorem box35051_14_gram30_run : box35051_14_gram10_right.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram10_right :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram10_right

private def box35051_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram10_right 0 0 5 9 (-125897826265395) false).map Grid.toRows)
private def box35051_14_gram30_left : Option (Grid 11) := box35051_14_gram30_leftRows.map Grid.ofRows
private theorem box35051_14_gram30_left_eq : splitChild? row35051Orientation.signs box35051_14_gram10_right 0 0 5 9 (-125897826265395) false = box35051_14_gram30_left := by decide +kernel

private def box35051_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram10_right 0 0 5 9 (-125897826265395) true).map Grid.toRows)
private def box35051_14_gram30_right : Option (Grid 11) := box35051_14_gram30_rightRows.map Grid.ofRows
private theorem box35051_14_gram30_right_eq : splitChild? row35051Orientation.signs box35051_14_gram10_right 0 0 5 9 (-125897826265395) true = box35051_14_gram30_right := by decide +kernel

private theorem box35051_14_gram31_run : box35051_14_gram30_left.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram30_left :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram30_left

private def box35051_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram30_left 0 0 1 9 (78746646417677) false).map Grid.toRows)
private def box35051_14_gram31_left : Option (Grid 11) := box35051_14_gram31_leftRows.map Grid.ofRows
private theorem box35051_14_gram31_left_eq : splitChild? row35051Orientation.signs box35051_14_gram30_left 0 0 1 9 (78746646417677) false = box35051_14_gram31_left := by decide +kernel

private def box35051_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram30_left 0 0 1 9 (78746646417677) true).map Grid.toRows)
private def box35051_14_gram31_right : Option (Grid 11) := box35051_14_gram31_rightRows.map Grid.ofRows
private theorem box35051_14_gram31_right_eq : splitChild? row35051Orientation.signs box35051_14_gram30_left 0 0 1 9 (78746646417677) true = box35051_14_gram31_right := by decide +kernel

private def box35051_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram31_left.bind (run row35051Orientation.signs 5 0x80918230819380919031))).map Grid.toRows)
private def box35051_14_gram32_run0 : Option (Grid 11) := box35051_14_gram32_run0Rows.map Grid.ofRows
private theorem box35051_14_gram32_run0_eq : (box35051_14_gram31_left.bind (run row35051Orientation.signs 5 0x80918230819380919031)) = box35051_14_gram32_run0 := by decide +kernel

private theorem box35051_14_gram32_run : box35051_14_gram31_left.bind (run row35051Orientation.signs 5 0x80918230819380919031) = box35051_14_gram32_run0 :=
  box35051_14_gram32_run0_eq

private def box35051_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram32_run0 0 0 5 9 (-138117896277358) false).map Grid.toRows)
private def box35051_14_gram32_left : Option (Grid 11) := box35051_14_gram32_leftRows.map Grid.ofRows
private theorem box35051_14_gram32_left_eq : splitChild? row35051Orientation.signs box35051_14_gram32_run0 0 0 5 9 (-138117896277358) false = box35051_14_gram32_left := by decide +kernel

private def box35051_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram32_run0 0 0 5 9 (-138117896277358) true).map Grid.toRows)
private def box35051_14_gram32_right : Option (Grid 11) := box35051_14_gram32_rightRows.map Grid.ofRows
private theorem box35051_14_gram32_right_eq : splitChild? row35051Orientation.signs box35051_14_gram32_run0 0 0 5 9 (-138117896277358) true = box35051_14_gram32_right := by decide +kernel

private def box35051_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram32_left.bind (run row35051Orientation.signs 8 0x3210a695a9832190a386a695a983928182612190928182612190a386a695a983928182612180a386a69582618691a3986195a953))).map Grid.toRows)
private def box35051_14_gram33_run0 : Option (Grid 11) := box35051_14_gram33_run0Rows.map Grid.ofRows
private theorem box35051_14_gram33_run0_eq : (box35051_14_gram32_left.bind (run row35051Orientation.signs 8 0x3210a695a9832190a386a695a983928182612190928182612190a386a695a983928182612180a386a69582618691a3986195a953)) = box35051_14_gram33_run0 := by decide +kernel

private def box35051_14_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram33_run0.bind (run row35051Orientation.signs 8 0x3210a695a9832190a386a695a983928182612190928182612190a386a695a98392818261))).map Grid.toRows)
private def box35051_14_gram33_run8 : Option (Grid 11) := box35051_14_gram33_run8Rows.map Grid.ofRows
private theorem box35051_14_gram33_run8_eq : (box35051_14_gram33_run0.bind (run row35051Orientation.signs 8 0x3210a695a9832190a386a695a983928182612190928182612190a386a695a98392818261)) = box35051_14_gram33_run8 := by decide +kernel

private def box35051_14_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram33_run8.bind (run row35051Orientation.signs 8 0x3210a695a9832190a386a695a983928182612190))).map Grid.toRows)
private def box35051_14_gram33_run16 : Option (Grid 11) := box35051_14_gram33_run16Rows.map Grid.ofRows
private theorem box35051_14_gram33_run16_eq : (box35051_14_gram33_run8.bind (run row35051Orientation.signs 8 0x3210a695a9832190a386a695a983928182612190)) = box35051_14_gram33_run16 := by decide +kernel

private def box35051_14_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram33_run16.bind (run row35051Orientation.signs 2 0x3210a695))).map Grid.toRows)
private def box35051_14_gram33_run24 : Option (Grid 11) := box35051_14_gram33_run24Rows.map Grid.ofRows
private theorem box35051_14_gram33_run24_eq : (box35051_14_gram33_run16.bind (run row35051Orientation.signs 2 0x3210a695)) = box35051_14_gram33_run24 := by decide +kernel

private theorem box35051_14_gram33_run : box35051_14_gram32_left.bind (run row35051Orientation.signs 26 0x3210a695a9832190a386a695a983928182612190928182612190a386a695a983928182612180a386a69582618691a3986195a953) = box35051_14_gram33_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x3210a695a9832190a386a695a983928182612190928182612190a386a695a983928182612180a386a69582618691a3986195a953 box35051_14_gram33_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x3210a695a9832190a386a695a983928182612190928182612190a386a695a98392818261 box35051_14_gram33_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x3210a695a9832190a386a695a983928182612190 box35051_14_gram33_run16_eq (box35051_14_gram33_run24_eq)))

private def box35051_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram33_run24 0 0 1 9 (71571869209287) false).map Grid.toRows)
private def box35051_14_gram33_left : Option (Grid 11) := box35051_14_gram33_leftRows.map Grid.ofRows
private theorem box35051_14_gram33_left_eq : splitChild? row35051Orientation.signs box35051_14_gram33_run24 0 0 1 9 (71571869209287) false = box35051_14_gram33_left := by decide +kernel

private def box35051_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram33_run24 0 0 1 9 (71571869209287) true).map Grid.toRows)
private def box35051_14_gram33_right : Option (Grid 11) := box35051_14_gram33_rightRows.map Grid.ofRows
private theorem box35051_14_gram33_right_eq : splitChild? row35051Orientation.signs box35051_14_gram33_run24 0 0 1 9 (71571869209287) true = box35051_14_gram33_right := by decide +kernel

private def box35051_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram33_left.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a653a45332914031429021903210a386869154914391926190312190))).map Grid.toRows)
private def box35051_14_gram34_run0 : Option (Grid 11) := box35051_14_gram34_run0Rows.map Grid.ofRows
private theorem box35051_14_gram34_run0_eq : (box35051_14_gram33_left.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a653a45332914031429021903210a386869154914391926190312190)) = box35051_14_gram34_run0 := by decide +kernel

private def box35051_14_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram34_run0.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a653a4533291403142902190))).map Grid.toRows)
private def box35051_14_gram34_run8 : Option (Grid 11) := box35051_14_gram34_run8Rows.map Grid.ofRows
private theorem box35051_14_gram34_run8_eq : (box35051_14_gram34_run0.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a653a4533291403142902190)) = box35051_14_gram34_run8 := by decide +kernel

private def box35051_14_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram34_run8.bind (run row35051Orientation.signs 4 0x4321219092403210))).map Grid.toRows)
private def box35051_14_gram34_run16 : Option (Grid 11) := box35051_14_gram34_run16Rows.map Grid.ofRows
private theorem box35051_14_gram34_run16_eq : (box35051_14_gram34_run8.bind (run row35051Orientation.signs 4 0x4321219092403210)) = box35051_14_gram34_run16 := by decide +kernel

private theorem box35051_14_gram34_run : box35051_14_gram33_left.bind (run row35051Orientation.signs 20 0x432121909240321042a7a263a653a45332914031429021903210a386869154914391926190312190) = box35051_14_gram34_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x432121909240321042a7a263a653a45332914031429021903210a386869154914391926190312190 box35051_14_gram34_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x432121909240321042a7a263a653a4533291403142902190 box35051_14_gram34_run8_eq (box35051_14_gram34_run16_eq))

def box35051_14_gram34 : Tree 11 := .close 20 0x432121909240321042a7a263a653a45332914031429021903210a386869154914391926190312190
private theorem box35051_14_gram34_checked : box35051_14_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram34_run (by decide +kernel)

private def box35051_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram33_right.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292819261a25142314031219092808240524042a7a386a186869561958193a083a2635263a45385918491549143918091509140919031))).map Grid.toRows)
private def box35051_14_gram35_run0 : Option (Grid 11) := box35051_14_gram35_run0Rows.map Grid.ofRows
private theorem box35051_14_gram35_run0_eq : (box35051_14_gram33_right.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292819261a25142314031219092808240524042a7a386a186869561958193a083a2635263a45385918491549143918091509140919031)) = box35051_14_gram35_run0 := by decide +kernel

private def box35051_14_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram35_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292819261a25142314031219092808240524042a7a386a186869561958193a083a2635263a453))).map Grid.toRows)
private def box35051_14_gram35_run8 : Option (Grid 11) := box35051_14_gram35_run8Rows.map Grid.ofRows
private theorem box35051_14_gram35_run8_eq : (box35051_14_gram35_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292819261a25142314031219092808240524042a7a386a186869561958193a083a2635263a453)) = box35051_14_gram35_run8 := by decide +kernel

private def box35051_14_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram35_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292819261a25142314031219092808240524042a7a386))).map Grid.toRows)
private def box35051_14_gram35_run16 : Option (Grid 11) := box35051_14_gram35_run16Rows.map Grid.ofRows
private theorem box35051_14_gram35_run16_eq : (box35051_14_gram35_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292819261a25142314031219092808240524042a7a386)) = box35051_14_gram35_run16 := by decide +kernel

private def box35051_14_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram35_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292819261a251))).map Grid.toRows)
private def box35051_14_gram35_run24 : Option (Grid 11) := box35051_14_gram35_run24Rows.map Grid.ofRows
private theorem box35051_14_gram35_run24_eq : (box35051_14_gram35_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292819261a251)) = box35051_14_gram35_run24 := by decide +kernel

private def box35051_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram35_run24.bind (run row35051Orientation.signs 1 0xa074))).map Grid.toRows)
private def box35051_14_gram35_run32 : Option (Grid 11) := box35051_14_gram35_run32Rows.map Grid.ofRows
private theorem box35051_14_gram35_run32_eq : (box35051_14_gram35_run24.bind (run row35051Orientation.signs 1 0xa074)) = box35051_14_gram35_run32 := by decide +kernel

private theorem box35051_14_gram35_run : box35051_14_gram33_right.bind (run row35051Orientation.signs 33 0xa074a054a4537092a472974292819261a25142314031219092808240524042a7a386a186869561958193a083a2635263a45385918491549143918091509140919031) = box35051_14_gram35_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0xa074a054a4537092a472974292819261a25142314031219092808240524042a7a386a186869561958193a083a2635263a45385918491549143918091509140919031 box35051_14_gram35_run0_eq (run_from_eq row35051Orientation.signs 8 17 0xa074a054a4537092a472974292819261a25142314031219092808240524042a7a386a186869561958193a083a2635263a453 box35051_14_gram35_run8_eq (run_from_eq row35051Orientation.signs 8 9 0xa074a054a4537092a472974292819261a25142314031219092808240524042a7a386 box35051_14_gram35_run16_eq (run_from_eq row35051Orientation.signs 8 1 0xa074a054a4537092a472974292819261a251 box35051_14_gram35_run24_eq (box35051_14_gram35_run32_eq))))

def box35051_14_gram35 : Tree 11 := .close 33 0xa074a054a4537092a472974292819261a25142314031219092808240524042a7a386a186869561958193a083a2635263a45385918491549143918091509140919031
private theorem box35051_14_gram35_checked : box35051_14_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram35_run (by decide +kernel)

def box35051_14_gram33 : Tree 11 := .split 26 0x3210a695a9832190a386a695a983928182612190928182612190a386a695a983928182612180a386a69582618691a3986195a953 1 9 (71571869209287) box35051_14_gram34 box35051_14_gram35
private theorem box35051_14_gram33_checked : box35051_14_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram33_run box35051_14_gram33_left_eq box35051_14_gram33_right_eq box35051_14_gram34_checked box35051_14_gram35_checked

private def box35051_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram32_right.bind (run row35051Orientation.signs 3 0xa69586956195))).map Grid.toRows)
private def box35051_14_gram36_run0 : Option (Grid 11) := box35051_14_gram36_run0Rows.map Grid.ofRows
private theorem box35051_14_gram36_run0_eq : (box35051_14_gram32_right.bind (run row35051Orientation.signs 3 0xa69586956195)) = box35051_14_gram36_run0 := by decide +kernel

private theorem box35051_14_gram36_run : box35051_14_gram32_right.bind (run row35051Orientation.signs 3 0xa69586956195) = box35051_14_gram36_run0 :=
  box35051_14_gram36_run0_eq

private def box35051_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram36_run0 0 0 1 9 (71571869209287) false).map Grid.toRows)
private def box35051_14_gram36_left : Option (Grid 11) := box35051_14_gram36_leftRows.map Grid.ofRows
private theorem box35051_14_gram36_left_eq : splitChild? row35051Orientation.signs box35051_14_gram36_run0 0 0 1 9 (71571869209287) false = box35051_14_gram36_left := by decide +kernel

private def box35051_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram36_run0 0 0 1 9 (71571869209287) true).map Grid.toRows)
private def box35051_14_gram36_right : Option (Grid 11) := box35051_14_gram36_rightRows.map Grid.ofRows
private theorem box35051_14_gram36_right_eq : splitChild? row35051Orientation.signs box35051_14_gram36_run0 0 0 1 9 (71571869209287) true = box35051_14_gram36_right := by decide +kernel

private def box35051_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram36_left.bind (run row35051Orientation.signs 8 0x32102180a386a6958291218082918261a9802180a98382918261a0512180a386a186a695a98384918091a3818261403121808230a1868193a083869154914391809150919031))).map Grid.toRows)
private def box35051_14_gram37_run0 : Option (Grid 11) := box35051_14_gram37_run0Rows.map Grid.ofRows
private theorem box35051_14_gram37_run0_eq : (box35051_14_gram36_left.bind (run row35051Orientation.signs 8 0x32102180a386a6958291218082918261a9802180a98382918261a0512180a386a186a695a98384918091a3818261403121808230a1868193a083869154914391809150919031)) = box35051_14_gram37_run0 := by decide +kernel

private def box35051_14_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram37_run0.bind (run row35051Orientation.signs 8 0x32102180a386a6958291218082918261a9802180a98382918261a0512180a386a186a695a98384918091a3818261403121808230a186))).map Grid.toRows)
private def box35051_14_gram37_run8 : Option (Grid 11) := box35051_14_gram37_run8Rows.map Grid.ofRows
private theorem box35051_14_gram37_run8_eq : (box35051_14_gram37_run0.bind (run row35051Orientation.signs 8 0x32102180a386a6958291218082918261a9802180a98382918261a0512180a386a186a695a98384918091a3818261403121808230a186)) = box35051_14_gram37_run8 := by decide +kernel

private def box35051_14_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram37_run8.bind (run row35051Orientation.signs 8 0x32102180a386a6958291218082918261a9802180a98382918261a0512180a386a186a695a983))).map Grid.toRows)
private def box35051_14_gram37_run16 : Option (Grid 11) := box35051_14_gram37_run16Rows.map Grid.ofRows
private theorem box35051_14_gram37_run16_eq : (box35051_14_gram37_run8.bind (run row35051Orientation.signs 8 0x32102180a386a6958291218082918261a9802180a98382918261a0512180a386a186a695a983)) = box35051_14_gram37_run16 := by decide +kernel

private def box35051_14_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram37_run16.bind (run row35051Orientation.signs 8 0x32102180a386a6958291218082918261a9802180a983))).map Grid.toRows)
private def box35051_14_gram37_run24 : Option (Grid 11) := box35051_14_gram37_run24Rows.map Grid.ofRows
private theorem box35051_14_gram37_run24_eq : (box35051_14_gram37_run16.bind (run row35051Orientation.signs 8 0x32102180a386a6958291218082918261a9802180a983)) = box35051_14_gram37_run24 := by decide +kernel

private def box35051_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram37_run24.bind (run row35051Orientation.signs 3 0x32102180a386))).map Grid.toRows)
private def box35051_14_gram37_run32 : Option (Grid 11) := box35051_14_gram37_run32Rows.map Grid.ofRows
private theorem box35051_14_gram37_run32_eq : (box35051_14_gram37_run24.bind (run row35051Orientation.signs 3 0x32102180a386)) = box35051_14_gram37_run32 := by decide +kernel

private theorem box35051_14_gram37_run : box35051_14_gram36_left.bind (run row35051Orientation.signs 35 0x32102180a386a6958291218082918261a9802180a98382918261a0512180a386a186a695a98384918091a3818261403121808230a1868193a083869154914391809150919031) = box35051_14_gram37_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x32102180a386a6958291218082918261a9802180a98382918261a0512180a386a186a695a98384918091a3818261403121808230a1868193a083869154914391809150919031 box35051_14_gram37_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x32102180a386a6958291218082918261a9802180a98382918261a0512180a386a186a695a98384918091a3818261403121808230a186 box35051_14_gram37_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x32102180a386a6958291218082918261a9802180a98382918261a0512180a386a186a695a983 box35051_14_gram37_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x32102180a386a6958291218082918261a9802180a983 box35051_14_gram37_run24_eq (box35051_14_gram37_run32_eq))))

private def box35051_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram37_run32 0 0 5 9 (-132007861271377) false).map Grid.toRows)
private def box35051_14_gram37_left : Option (Grid 11) := box35051_14_gram37_leftRows.map Grid.ofRows
private theorem box35051_14_gram37_left_eq : splitChild? row35051Orientation.signs box35051_14_gram37_run32 0 0 5 9 (-132007861271377) false = box35051_14_gram37_left := by decide +kernel

private def box35051_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram37_run32 0 0 5 9 (-132007861271377) true).map Grid.toRows)
private def box35051_14_gram37_right : Option (Grid 11) := box35051_14_gram37_rightRows.map Grid.ofRows
private theorem box35051_14_gram37_right_eq : splitChild? row35051Orientation.signs box35051_14_gram37_run32 0 0 5 9 (-132007861271377) true = box35051_14_gram37_right := by decide +kernel

private def box35051_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram37_left.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092708297428291329192814231219092808240321042a7a386a695a983a263a653a453a0512180a386a186a69586918261a98086956195a0958593859154915091))).map Grid.toRows)
private def box35051_14_gram38_run0 : Option (Grid 11) := box35051_14_gram38_run0Rows.map Grid.ofRows
private theorem box35051_14_gram38_run0_eq : (box35051_14_gram37_left.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092708297428291329192814231219092808240321042a7a386a695a983a263a653a453a0512180a386a186a69586918261a98086956195a0958593859154915091)) = box35051_14_gram38_run0 := by decide +kernel

private def box35051_14_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram38_run0.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092708297428291329192814231219092808240321042a7a386a695a983a263a653a453a0512180a386a186a69586918261))).map Grid.toRows)
private def box35051_14_gram38_run8 : Option (Grid 11) := box35051_14_gram38_run8Rows.map Grid.ofRows
private theorem box35051_14_gram38_run8_eq : (box35051_14_gram38_run0.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092708297428291329192814231219092808240321042a7a386a695a983a263a653a453a0512180a386a186a69586918261)) = box35051_14_gram38_run8 := by decide +kernel

private def box35051_14_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram38_run8.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092708297428291329192814231219092808240321042a7a386a695a983a263a653))).map Grid.toRows)
private def box35051_14_gram38_run16 : Option (Grid 11) := box35051_14_gram38_run16Rows.map Grid.ofRows
private theorem box35051_14_gram38_run16_eq : (box35051_14_gram38_run8.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092708297428291329192814231219092808240321042a7a386a695a983a263a653)) = box35051_14_gram38_run16 := by decide +kernel

private def box35051_14_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram38_run16.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a453709270829742829132919281423121909280))).map Grid.toRows)
private def box35051_14_gram38_run24 : Option (Grid 11) := box35051_14_gram38_run24Rows.map Grid.ofRows
private theorem box35051_14_gram38_run24_eq : (box35051_14_gram38_run16.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a453709270829742829132919281423121909280)) = box35051_14_gram38_run24 := by decide +kernel

private def box35051_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram38_run24.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092))).map Grid.toRows)
private def box35051_14_gram38_run32 : Option (Grid 11) := box35051_14_gram38_run32Rows.map Grid.ofRows
private theorem box35051_14_gram38_run32_eq : (box35051_14_gram38_run24.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092)) = box35051_14_gram38_run32 := by decide +kernel

private def box35051_14_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram38_run32.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a29052902190))).map Grid.toRows)
private def box35051_14_gram38_run40 : Option (Grid 11) := box35051_14_gram38_run40Rows.map Grid.ofRows
private theorem box35051_14_gram38_run40_eq : (box35051_14_gram38_run32.bind (run row35051Orientation.signs 8 0xa074a0547092a472923142315421a29052902190)) = box35051_14_gram38_run40 := by decide +kernel

private def box35051_14_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram38_run40.bind (run row35051Orientation.signs 2 0xa074a054))).map Grid.toRows)
private def box35051_14_gram38_run48 : Option (Grid 11) := box35051_14_gram38_run48Rows.map Grid.ofRows
private theorem box35051_14_gram38_run48_eq : (box35051_14_gram38_run40.bind (run row35051Orientation.signs 2 0xa074a054)) = box35051_14_gram38_run48 := by decide +kernel

private theorem box35051_14_gram38_run : box35051_14_gram37_left.bind (run row35051Orientation.signs 50 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092708297428291329192814231219092808240321042a7a386a695a983a263a653a453a0512180a386a186a69586918261a98086956195a0958593859154915091) = box35051_14_gram38_run48 :=
  run_from_eq row35051Orientation.signs 8 42 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092708297428291329192814231219092808240321042a7a386a695a983a263a653a453a0512180a386a186a69586918261a98086956195a0958593859154915091 box35051_14_gram38_run0_eq (run_from_eq row35051Orientation.signs 8 34 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092708297428291329192814231219092808240321042a7a386a695a983a263a653a453a0512180a386a186a69586918261 box35051_14_gram38_run8_eq (run_from_eq row35051Orientation.signs 8 26 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092708297428291329192814231219092808240321042a7a386a695a983a263a653 box35051_14_gram38_run16_eq (run_from_eq row35051Orientation.signs 8 18 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a453709270829742829132919281423121909280 box35051_14_gram38_run24_eq (run_from_eq row35051Orientation.signs 8 10 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092 box35051_14_gram38_run32_eq (run_from_eq row35051Orientation.signs 8 2 0xa074a0547092a472923142315421a29052902190 box35051_14_gram38_run40_eq (box35051_14_gram38_run48_eq))))))

def box35051_14_gram38 : Tree 11 := .close 50 0xa074a0547092a472923142315421a2905290219097409240321042a75296a263a4537092708297428291329192814231219092808240321042a7a386a695a983a263a653a453a0512180a386a186a69586918261a98086956195a0958593859154915091
private theorem box35051_14_gram38_checked : box35051_14_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram38_run (by decide +kernel)

private def box35051_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram37_right.bind (run row35051Orientation.signs 8 0x542042a7a48585935493a2635263a65353915091))).map Grid.toRows)
private def box35051_14_gram39_run0 : Option (Grid 11) := box35051_14_gram39_run0Rows.map Grid.ofRows
private theorem box35051_14_gram39_run0_eq : (box35051_14_gram37_right.bind (run row35051Orientation.signs 8 0x542042a7a48585935493a2635263a65353915091)) = box35051_14_gram39_run0 := by decide +kernel

private def box35051_14_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram39_run0.bind (run row35051Orientation.signs 2 0x542042a7))).map Grid.toRows)
private def box35051_14_gram39_run8 : Option (Grid 11) := box35051_14_gram39_run8Rows.map Grid.ofRows
private theorem box35051_14_gram39_run8_eq : (box35051_14_gram39_run0.bind (run row35051Orientation.signs 2 0x542042a7)) = box35051_14_gram39_run8 := by decide +kernel

private theorem box35051_14_gram39_run : box35051_14_gram37_right.bind (run row35051Orientation.signs 10 0x542042a7a48585935493a2635263a65353915091) = box35051_14_gram39_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x542042a7a48585935493a2635263a65353915091 box35051_14_gram39_run0_eq (box35051_14_gram39_run8_eq)

def box35051_14_gram39 : Tree 11 := .close 10 0x542042a7a48585935493a2635263a65353915091
private theorem box35051_14_gram39_checked : box35051_14_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram39_run (by decide +kernel)

def box35051_14_gram37 : Tree 11 := .split 35 0x32102180a386a6958291218082918261a9802180a98382918261a0512180a386a186a695a98384918091a3818261403121808230a1868193a083869154914391809150919031 5 9 (-132007861271377) box35051_14_gram38 box35051_14_gram39
private theorem box35051_14_gram37_checked : box35051_14_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram37_run box35051_14_gram37_left_eq box35051_14_gram37_right_eq box35051_14_gram38_checked box35051_14_gram39_checked

private def box35051_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram36_right.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186a695a98382918261a0512180a386a1868691849182918091a38182614031a18661958193a08386914391809150919031))).map Grid.toRows)
private def box35051_14_gram40_run0 : Option (Grid 11) := box35051_14_gram40_run0Rows.map Grid.ofRows
private theorem box35051_14_gram40_run0_eq : (box35051_14_gram36_right.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186a695a98382918261a0512180a386a1868691849182918091a38182614031a18661958193a08386914391809150919031)) = box35051_14_gram40_run0 := by decide +kernel

private def box35051_14_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram40_run0.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186a695a98382918261a0512180a386a1868691849182918091a38182614031a186))).map Grid.toRows)
private def box35051_14_gram40_run8 : Option (Grid 11) := box35051_14_gram40_run8Rows.map Grid.ofRows
private theorem box35051_14_gram40_run8_eq : (box35051_14_gram40_run0.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186a695a98382918261a0512180a386a1868691849182918091a38182614031a186)) = box35051_14_gram40_run8 := by decide +kernel

private def box35051_14_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram40_run8.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186a695a98382918261a0512180a386a186))).map Grid.toRows)
private def box35051_14_gram40_run16 : Option (Grid 11) := box35051_14_gram40_run16Rows.map Grid.ofRows
private theorem box35051_14_gram40_run16_eq : (box35051_14_gram40_run8.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186a695a98382918261a0512180a386a186)) = box35051_14_gram40_run16 := by decide +kernel

private def box35051_14_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram40_run16.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186))).map Grid.toRows)
private def box35051_14_gram40_run24 : Option (Grid 11) := box35051_14_gram40_run24Rows.map Grid.ofRows
private theorem box35051_14_gram40_run24_eq : (box35051_14_gram40_run16.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186)) = box35051_14_gram40_run24 := by decide +kernel

private def box35051_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram40_run24.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a48021808230))).map Grid.toRows)
private def box35051_14_gram40_run32 : Option (Grid 11) := box35051_14_gram40_run32Rows.map Grid.ofRows
private theorem box35051_14_gram40_run32_eq : (box35051_14_gram40_run24.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a48021808230)) = box35051_14_gram40_run32 := by decide +kernel

private def box35051_14_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram40_run32.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240))).map Grid.toRows)
private def box35051_14_gram40_run40 : Option (Grid 11) := box35051_14_gram40_run40Rows.map Grid.ofRows
private theorem box35051_14_gram40_run40_eq : (box35051_14_gram40_run32.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240)) = box35051_14_gram40_run40 := by decide +kernel

private def box35051_14_gram40_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram40_run40.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a263709270829742))).map Grid.toRows)
private def box35051_14_gram40_run48 : Option (Grid 11) := box35051_14_gram40_run48Rows.map Grid.ofRows
private theorem box35051_14_gram40_run48_eq : (box35051_14_gram40_run40.bind (run row35051Orientation.signs 8 0xa763a6537692739263927341923171902190974092403240321042a7a386a263709270829742)) = box35051_14_gram40_run48 := by decide +kernel

private def box35051_14_gram40_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram40_run48.bind (run row35051Orientation.signs 8 0xa763a653769273926392734192317190219097409240))).map Grid.toRows)
private def box35051_14_gram40_run56 : Option (Grid 11) := box35051_14_gram40_run56Rows.map Grid.ofRows
private theorem box35051_14_gram40_run56_eq : (box35051_14_gram40_run48.bind (run row35051Orientation.signs 8 0xa763a653769273926392734192317190219097409240)) = box35051_14_gram40_run56 := by decide +kernel

private def box35051_14_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram40_run56.bind (run row35051Orientation.signs 3 0xa763a6537692))).map Grid.toRows)
private def box35051_14_gram40_run64 : Option (Grid 11) := box35051_14_gram40_run64Rows.map Grid.ofRows
private theorem box35051_14_gram40_run64_eq : (box35051_14_gram40_run56.bind (run row35051Orientation.signs 3 0xa763a6537692)) = box35051_14_gram40_run64 := by decide +kernel

private theorem box35051_14_gram40_run : box35051_14_gram36_right.bind (run row35051Orientation.signs 67 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186a695a98382918261a0512180a386a1868691849182918091a38182614031a18661958193a08386914391809150919031) = box35051_14_gram40_run64 :=
  run_from_eq row35051Orientation.signs 8 59 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186a695a98382918261a0512180a386a1868691849182918091a38182614031a18661958193a08386914391809150919031 box35051_14_gram40_run0_eq (run_from_eq row35051Orientation.signs 8 51 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186a695a98382918261a0512180a386a1868691849182918091a38182614031a186 box35051_14_gram40_run8_eq (run_from_eq row35051Orientation.signs 8 43 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186a695a98382918261a0512180a386a186 box35051_14_gram40_run16_eq (run_from_eq row35051Orientation.signs 8 35 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186 box35051_14_gram40_run24_eq (run_from_eq row35051Orientation.signs 8 27 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a48021808230 box35051_14_gram40_run32_eq (run_from_eq row35051Orientation.signs 8 19 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240 box35051_14_gram40_run40_eq (run_from_eq row35051Orientation.signs 8 11 0xa763a6537692739263927341923171902190974092403240321042a7a386a263709270829742 box35051_14_gram40_run48_eq (run_from_eq row35051Orientation.signs 8 3 0xa763a653769273926392734192317190219097409240 box35051_14_gram40_run56_eq (box35051_14_gram40_run64_eq))))))))

def box35051_14_gram40 : Tree 11 := .close 67 0xa763a6537692739263927341923171902190974092403240321042a7a386a26370927082974232919281923142318621219092808240321042a7a695a263a980a480218082303210a386a6958261a051a9802180a186a695a98382918261a0512180a386a1868691849182918091a38182614031a18661958193a08386914391809150919031
private theorem box35051_14_gram40_checked : box35051_14_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram40_run (by decide +kernel)

def box35051_14_gram36 : Tree 11 := .split 3 0xa69586956195 1 9 (71571869209287) box35051_14_gram37 box35051_14_gram40
private theorem box35051_14_gram36_checked : box35051_14_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram36_run box35051_14_gram36_left_eq box35051_14_gram36_right_eq box35051_14_gram37_checked box35051_14_gram40_checked

def box35051_14_gram32 : Tree 11 := .split 5 0x80918230819380919031 5 9 (-138117896277358) box35051_14_gram33 box35051_14_gram36
private theorem box35051_14_gram32_checked : box35051_14_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram32_run box35051_14_gram32_left_eq box35051_14_gram32_right_eq box35051_14_gram33_checked box35051_14_gram36_checked

private def box35051_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram31_right.bind (run row35051Orientation.signs 8 0xa381a186a69586918091823086956195819380919031))).map Grid.toRows)
private def box35051_14_gram41_run0 : Option (Grid 11) := box35051_14_gram41_run0Rows.map Grid.ofRows
private theorem box35051_14_gram41_run0_eq : (box35051_14_gram31_right.bind (run row35051Orientation.signs 8 0xa381a186a69586918091823086956195819380919031)) = box35051_14_gram41_run0 := by decide +kernel

private def box35051_14_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram41_run0.bind (run row35051Orientation.signs 3 0xa381a186a695))).map Grid.toRows)
private def box35051_14_gram41_run8 : Option (Grid 11) := box35051_14_gram41_run8Rows.map Grid.ofRows
private theorem box35051_14_gram41_run8_eq : (box35051_14_gram41_run0.bind (run row35051Orientation.signs 3 0xa381a186a695)) = box35051_14_gram41_run8 := by decide +kernel

private theorem box35051_14_gram41_run : box35051_14_gram31_right.bind (run row35051Orientation.signs 11 0xa381a186a69586918091823086956195819380919031) = box35051_14_gram41_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0xa381a186a69586918091823086956195819380919031 box35051_14_gram41_run0_eq (box35051_14_gram41_run8_eq)

private def box35051_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram41_run8 0 0 5 9 (-138117896277358) false).map Grid.toRows)
private def box35051_14_gram41_left : Option (Grid 11) := box35051_14_gram41_leftRows.map Grid.ofRows
private theorem box35051_14_gram41_left_eq : splitChild? row35051Orientation.signs box35051_14_gram41_run8 0 0 5 9 (-138117896277358) false = box35051_14_gram41_left := by decide +kernel

private def box35051_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram41_run8 0 0 5 9 (-138117896277358) true).map Grid.toRows)
private def box35051_14_gram41_right : Option (Grid 11) := box35051_14_gram41_rightRows.map Grid.ofRows
private theorem box35051_14_gram41_right_eq : splitChild? row35051Orientation.signs box35051_14_gram41_run8 0 0 5 9 (-138117896277358) true = box35051_14_gram41_right := by decide +kernel

private def box35051_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram41_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_14_gram42_run0 : Option (Grid 11) := box35051_14_gram42_run0Rows.map Grid.ofRows
private theorem box35051_14_gram42_run0_eq : (box35051_14_gram41_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_14_gram42_run0 := by decide +kernel

private theorem box35051_14_gram42_run : box35051_14_gram41_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_14_gram42_run0 :=
  box35051_14_gram42_run0_eq

def box35051_14_gram42 : Tree 11 := .close 1 0x9051
private theorem box35051_14_gram42_checked : box35051_14_gram42.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram42_run (by decide +kernel)

private def box35051_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram41_right.bind (run row35051Orientation.signs 8 0x928182612190928182612190928182612190928182612190a695a983928182612180a386a695a9838261a386a695a98386916195))).map Grid.toRows)
private def box35051_14_gram43_run0 : Option (Grid 11) := box35051_14_gram43_run0Rows.map Grid.ofRows
private theorem box35051_14_gram43_run0_eq : (box35051_14_gram41_right.bind (run row35051Orientation.signs 8 0x928182612190928182612190928182612190928182612190a695a983928182612180a386a695a9838261a386a695a98386916195)) = box35051_14_gram43_run0 := by decide +kernel

private def box35051_14_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram43_run0.bind (run row35051Orientation.signs 8 0x928182612190928182612190928182612190928182612190a695a983928182612180a386))).map Grid.toRows)
private def box35051_14_gram43_run8 : Option (Grid 11) := box35051_14_gram43_run8Rows.map Grid.ofRows
private theorem box35051_14_gram43_run8_eq : (box35051_14_gram43_run0.bind (run row35051Orientation.signs 8 0x928182612190928182612190928182612190928182612190a695a983928182612180a386)) = box35051_14_gram43_run8 := by decide +kernel

private def box35051_14_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram43_run8.bind (run row35051Orientation.signs 8 0x9281826121909281826121909281826121909281))).map Grid.toRows)
private def box35051_14_gram43_run16 : Option (Grid 11) := box35051_14_gram43_run16Rows.map Grid.ofRows
private theorem box35051_14_gram43_run16_eq : (box35051_14_gram43_run8.bind (run row35051Orientation.signs 8 0x9281826121909281826121909281826121909281)) = box35051_14_gram43_run16 := by decide +kernel

private def box35051_14_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram43_run16.bind (run row35051Orientation.signs 2 0x92818261))).map Grid.toRows)
private def box35051_14_gram43_run24 : Option (Grid 11) := box35051_14_gram43_run24Rows.map Grid.ofRows
private theorem box35051_14_gram43_run24_eq : (box35051_14_gram43_run16.bind (run row35051Orientation.signs 2 0x92818261)) = box35051_14_gram43_run24 := by decide +kernel

private theorem box35051_14_gram43_run : box35051_14_gram41_right.bind (run row35051Orientation.signs 26 0x928182612190928182612190928182612190928182612190a695a983928182612180a386a695a9838261a386a695a98386916195) = box35051_14_gram43_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x928182612190928182612190928182612190928182612190a695a983928182612180a386a695a9838261a386a695a98386916195 box35051_14_gram43_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x928182612190928182612190928182612190928182612190a695a983928182612180a386 box35051_14_gram43_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x9281826121909281826121909281826121909281 box35051_14_gram43_run16_eq (box35051_14_gram43_run24_eq)))

private def box35051_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram43_run24 0 0 1 9 (85921423626067) false).map Grid.toRows)
private def box35051_14_gram43_left : Option (Grid 11) := box35051_14_gram43_leftRows.map Grid.ofRows
private theorem box35051_14_gram43_left_eq : splitChild? row35051Orientation.signs box35051_14_gram43_run24 0 0 1 9 (85921423626067) false = box35051_14_gram43_left := by decide +kernel

private def box35051_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram43_run24 0 0 1 9 (85921423626067) true).map Grid.toRows)
private def box35051_14_gram43_right : Option (Grid 11) := box35051_14_gram43_rightRows.map Grid.ofRows
private theorem box35051_14_gram43_right_eq : splitChild? row35051Orientation.signs box35051_14_gram43_run24 0 0 1 9 (85921423626067) true = box35051_14_gram43_right := by decide +kernel

private def box35051_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram43_left.bind (run row35051Orientation.signs 8 0xa9729742a2519231423152902190a9809240321042a7a186a263a653a453329180919261a051543140314280218082303210a386a1866195819386918491549143918091509190312190))).map Grid.toRows)
private def box35051_14_gram44_run0 : Option (Grid 11) := box35051_14_gram44_run0Rows.map Grid.ofRows
private theorem box35051_14_gram44_run0_eq : (box35051_14_gram43_left.bind (run row35051Orientation.signs 8 0xa9729742a2519231423152902190a9809240321042a7a186a263a653a453329180919261a051543140314280218082303210a386a1866195819386918491549143918091509190312190)) = box35051_14_gram44_run0 := by decide +kernel

private def box35051_14_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram44_run0.bind (run row35051Orientation.signs 8 0xa9729742a2519231423152902190a9809240321042a7a186a263a653a453329180919261a051543140314280218082303210a386a18661958193))).map Grid.toRows)
private def box35051_14_gram44_run8 : Option (Grid 11) := box35051_14_gram44_run8Rows.map Grid.ofRows
private theorem box35051_14_gram44_run8_eq : (box35051_14_gram44_run0.bind (run row35051Orientation.signs 8 0xa9729742a2519231423152902190a9809240321042a7a186a263a653a453329180919261a051543140314280218082303210a386a18661958193)) = box35051_14_gram44_run8 := by decide +kernel

private def box35051_14_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram44_run8.bind (run row35051Orientation.signs 8 0xa9729742a2519231423152902190a9809240321042a7a186a263a653a453329180919261a05154314031))).map Grid.toRows)
private def box35051_14_gram44_run16 : Option (Grid 11) := box35051_14_gram44_run16Rows.map Grid.ofRows
private theorem box35051_14_gram44_run16_eq : (box35051_14_gram44_run8.bind (run row35051Orientation.signs 8 0xa9729742a2519231423152902190a9809240321042a7a186a263a653a453329180919261a05154314031)) = box35051_14_gram44_run16 := by decide +kernel

private def box35051_14_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram44_run16.bind (run row35051Orientation.signs 8 0xa9729742a2519231423152902190a9809240321042a7a186a263))).map Grid.toRows)
private def box35051_14_gram44_run24 : Option (Grid 11) := box35051_14_gram44_run24Rows.map Grid.ofRows
private theorem box35051_14_gram44_run24_eq : (box35051_14_gram44_run16.bind (run row35051Orientation.signs 8 0xa9729742a2519231423152902190a9809240321042a7a186a263)) = box35051_14_gram44_run24 := by decide +kernel

private def box35051_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram44_run24.bind (run row35051Orientation.signs 5 0xa9729742a25192314231))).map Grid.toRows)
private def box35051_14_gram44_run32 : Option (Grid 11) := box35051_14_gram44_run32Rows.map Grid.ofRows
private theorem box35051_14_gram44_run32_eq : (box35051_14_gram44_run24.bind (run row35051Orientation.signs 5 0xa9729742a25192314231)) = box35051_14_gram44_run32 := by decide +kernel

private theorem box35051_14_gram44_run : box35051_14_gram43_left.bind (run row35051Orientation.signs 37 0xa9729742a2519231423152902190a9809240321042a7a186a263a653a453329180919261a051543140314280218082303210a386a1866195819386918491549143918091509190312190) = box35051_14_gram44_run32 :=
  run_from_eq row35051Orientation.signs 8 29 0xa9729742a2519231423152902190a9809240321042a7a186a263a653a453329180919261a051543140314280218082303210a386a1866195819386918491549143918091509190312190 box35051_14_gram44_run0_eq (run_from_eq row35051Orientation.signs 8 21 0xa9729742a2519231423152902190a9809240321042a7a186a263a653a453329180919261a051543140314280218082303210a386a18661958193 box35051_14_gram44_run8_eq (run_from_eq row35051Orientation.signs 8 13 0xa9729742a2519231423152902190a9809240321042a7a186a263a653a453329180919261a05154314031 box35051_14_gram44_run16_eq (run_from_eq row35051Orientation.signs 8 5 0xa9729742a2519231423152902190a9809240321042a7a186a263 box35051_14_gram44_run24_eq (box35051_14_gram44_run32_eq))))

def box35051_14_gram44 : Tree 11 := .close 37 0xa9729742a2519231423152902190a9809240321042a7a186a263a653a453329180919261a051543140314280218082303210a386a1866195819386918491549143918091509190312190
private theorem box35051_14_gram44_checked : box35051_14_gram44.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram44_run (by decide +kernel)

private def box35051_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram43_right.bind (run row35051Orientation.signs 8 0x705475a354a3759270927382a47297429281a251874173413241543192314231403150212180824052408230521042a7a386a186a69586956195a985a485715484938193a2635263a6538691859154915391439180915091409190313210))).map Grid.toRows)
private def box35051_14_gram45_run0 : Option (Grid 11) := box35051_14_gram45_run0Rows.map Grid.ofRows
private theorem box35051_14_gram45_run0_eq : (box35051_14_gram43_right.bind (run row35051Orientation.signs 8 0x705475a354a3759270927382a47297429281a251874173413241543192314231403150212180824052408230521042a7a386a186a69586956195a985a485715484938193a2635263a6538691859154915391439180915091409190313210)) = box35051_14_gram45_run0 := by decide +kernel

private def box35051_14_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram45_run0.bind (run row35051Orientation.signs 8 0x705475a354a3759270927382a47297429281a251874173413241543192314231403150212180824052408230521042a7a386a186a69586956195a985a485715484938193a2635263a65386918591))).map Grid.toRows)
private def box35051_14_gram45_run8 : Option (Grid 11) := box35051_14_gram45_run8Rows.map Grid.ofRows
private theorem box35051_14_gram45_run8_eq : (box35051_14_gram45_run0.bind (run row35051Orientation.signs 8 0x705475a354a3759270927382a47297429281a251874173413241543192314231403150212180824052408230521042a7a386a186a69586956195a985a485715484938193a2635263a65386918591)) = box35051_14_gram45_run8 := by decide +kernel

private def box35051_14_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram45_run8.bind (run row35051Orientation.signs 8 0x705475a354a3759270927382a47297429281a251874173413241543192314231403150212180824052408230521042a7a386a186a69586956195a985a485))).map Grid.toRows)
private def box35051_14_gram45_run16 : Option (Grid 11) := box35051_14_gram45_run16Rows.map Grid.ofRows
private theorem box35051_14_gram45_run16_eq : (box35051_14_gram45_run8.bind (run row35051Orientation.signs 8 0x705475a354a3759270927382a47297429281a251874173413241543192314231403150212180824052408230521042a7a386a186a69586956195a985a485)) = box35051_14_gram45_run16 := by decide +kernel

private def box35051_14_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram45_run16.bind (run row35051Orientation.signs 8 0x705475a354a3759270927382a47297429281a2518741734132415431923142314031502121808240524082305210))).map Grid.toRows)
private def box35051_14_gram45_run24 : Option (Grid 11) := box35051_14_gram45_run24Rows.map Grid.ofRows
private theorem box35051_14_gram45_run24_eq : (box35051_14_gram45_run16.bind (run row35051Orientation.signs 8 0x705475a354a3759270927382a47297429281a2518741734132415431923142314031502121808240524082305210)) = box35051_14_gram45_run24 := by decide +kernel

private def box35051_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram45_run24.bind (run row35051Orientation.signs 8 0x705475a354a3759270927382a47297429281a25187417341324154319231))).map Grid.toRows)
private def box35051_14_gram45_run32 : Option (Grid 11) := box35051_14_gram45_run32Rows.map Grid.ofRows
private theorem box35051_14_gram45_run32_eq : (box35051_14_gram45_run24.bind (run row35051Orientation.signs 8 0x705475a354a3759270927382a47297429281a25187417341324154319231)) = box35051_14_gram45_run32 := by decide +kernel

private def box35051_14_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram45_run32.bind (run row35051Orientation.signs 7 0x705475a354a3759270927382a472))).map Grid.toRows)
private def box35051_14_gram45_run40 : Option (Grid 11) := box35051_14_gram45_run40Rows.map Grid.ofRows
private theorem box35051_14_gram45_run40_eq : (box35051_14_gram45_run32.bind (run row35051Orientation.signs 7 0x705475a354a3759270927382a472)) = box35051_14_gram45_run40 := by decide +kernel

private theorem box35051_14_gram45_run : box35051_14_gram43_right.bind (run row35051Orientation.signs 47 0x705475a354a3759270927382a47297429281a251874173413241543192314231403150212180824052408230521042a7a386a186a69586956195a985a485715484938193a2635263a6538691859154915391439180915091409190313210) = box35051_14_gram45_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0x705475a354a3759270927382a47297429281a251874173413241543192314231403150212180824052408230521042a7a386a186a69586956195a985a485715484938193a2635263a6538691859154915391439180915091409190313210 box35051_14_gram45_run0_eq (run_from_eq row35051Orientation.signs 8 31 0x705475a354a3759270927382a47297429281a251874173413241543192314231403150212180824052408230521042a7a386a186a69586956195a985a485715484938193a2635263a65386918591 box35051_14_gram45_run8_eq (run_from_eq row35051Orientation.signs 8 23 0x705475a354a3759270927382a47297429281a251874173413241543192314231403150212180824052408230521042a7a386a186a69586956195a985a485 box35051_14_gram45_run16_eq (run_from_eq row35051Orientation.signs 8 15 0x705475a354a3759270927382a47297429281a2518741734132415431923142314031502121808240524082305210 box35051_14_gram45_run24_eq (run_from_eq row35051Orientation.signs 8 7 0x705475a354a3759270927382a47297429281a25187417341324154319231 box35051_14_gram45_run32_eq (box35051_14_gram45_run40_eq)))))

def box35051_14_gram45 : Tree 11 := .close 47 0x705475a354a3759270927382a47297429281a251874173413241543192314231403150212180824052408230521042a7a386a186a69586956195a985a485715484938193a2635263a6538691859154915391439180915091409190313210
private theorem box35051_14_gram45_checked : box35051_14_gram45.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram45_run (by decide +kernel)

def box35051_14_gram43 : Tree 11 := .split 26 0x928182612190928182612190928182612190928182612190a695a983928182612180a386a695a9838261a386a695a98386916195 1 9 (85921423626067) box35051_14_gram44 box35051_14_gram45
private theorem box35051_14_gram43_checked : box35051_14_gram43.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram43_run box35051_14_gram43_left_eq box35051_14_gram43_right_eq box35051_14_gram44_checked box35051_14_gram45_checked

def box35051_14_gram41 : Tree 11 := .split 11 0xa381a186a69586918091823086956195819380919031 5 9 (-138117896277358) box35051_14_gram42 box35051_14_gram43
private theorem box35051_14_gram41_checked : box35051_14_gram41.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram41_run box35051_14_gram41_left_eq box35051_14_gram41_right_eq box35051_14_gram42_checked box35051_14_gram43_checked

def box35051_14_gram31 : Tree 11 := .split 0 0x0 1 9 (78746646417677) box35051_14_gram32 box35051_14_gram41
private theorem box35051_14_gram31_checked : box35051_14_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram31_run box35051_14_gram31_left_eq box35051_14_gram31_right_eq box35051_14_gram32_checked box35051_14_gram41_checked

private theorem box35051_14_gram46_run : box35051_14_gram30_right.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram30_right :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram30_right

private def box35051_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram30_right 0 0 1 9 (78746646417677) false).map Grid.toRows)
private def box35051_14_gram46_left : Option (Grid 11) := box35051_14_gram46_leftRows.map Grid.ofRows
private theorem box35051_14_gram46_left_eq : splitChild? row35051Orientation.signs box35051_14_gram30_right 0 0 1 9 (78746646417677) false = box35051_14_gram46_left := by decide +kernel

private def box35051_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram30_right 0 0 1 9 (78746646417677) true).map Grid.toRows)
private def box35051_14_gram46_right : Option (Grid 11) := box35051_14_gram46_rightRows.map Grid.ofRows
private theorem box35051_14_gram46_right_eq : splitChild? row35051Orientation.signs box35051_14_gram30_right 0 0 1 9 (78746646417677) true = box35051_14_gram46_right := by decide +kernel

private def box35051_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram46_left.bind (run row35051Orientation.signs 8 0x50425240542042a75296a263a480925042503250a3985296a695a0955490a9809250a095a9858591809150915031403185938193a0835391439180919031))).map Grid.toRows)
private def box35051_14_gram47_run0 : Option (Grid 11) := box35051_14_gram47_run0Rows.map Grid.ofRows
private theorem box35051_14_gram47_run0_eq : (box35051_14_gram46_left.bind (run row35051Orientation.signs 8 0x50425240542042a75296a263a480925042503250a3985296a695a0955490a9809250a095a9858591809150915031403185938193a0835391439180919031)) = box35051_14_gram47_run0 := by decide +kernel

private def box35051_14_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram47_run0.bind (run row35051Orientation.signs 8 0x50425240542042a75296a263a480925042503250a3985296a695a0955490a9809250a095a9858591809150915031))).map Grid.toRows)
private def box35051_14_gram47_run8 : Option (Grid 11) := box35051_14_gram47_run8Rows.map Grid.ofRows
private theorem box35051_14_gram47_run8_eq : (box35051_14_gram47_run0.bind (run row35051Orientation.signs 8 0x50425240542042a75296a263a480925042503250a3985296a695a0955490a9809250a095a9858591809150915031)) = box35051_14_gram47_run8 := by decide +kernel

private def box35051_14_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram47_run8.bind (run row35051Orientation.signs 8 0x50425240542042a75296a263a480925042503250a3985296a695a0955490))).map Grid.toRows)
private def box35051_14_gram47_run16 : Option (Grid 11) := box35051_14_gram47_run16Rows.map Grid.ofRows
private theorem box35051_14_gram47_run16_eq : (box35051_14_gram47_run8.bind (run row35051Orientation.signs 8 0x50425240542042a75296a263a480925042503250a3985296a695a0955490)) = box35051_14_gram47_run16 := by decide +kernel

private def box35051_14_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram47_run16.bind (run row35051Orientation.signs 7 0x50425240542042a75296a263a480))).map Grid.toRows)
private def box35051_14_gram47_run24 : Option (Grid 11) := box35051_14_gram47_run24Rows.map Grid.ofRows
private theorem box35051_14_gram47_run24_eq : (box35051_14_gram47_run16.bind (run row35051Orientation.signs 7 0x50425240542042a75296a263a480)) = box35051_14_gram47_run24 := by decide +kernel

private theorem box35051_14_gram47_run : box35051_14_gram46_left.bind (run row35051Orientation.signs 31 0x50425240542042a75296a263a480925042503250a3985296a695a0955490a9809250a095a9858591809150915031403185938193a0835391439180919031) = box35051_14_gram47_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0x50425240542042a75296a263a480925042503250a3985296a695a0955490a9809250a095a9858591809150915031403185938193a0835391439180919031 box35051_14_gram47_run0_eq (run_from_eq row35051Orientation.signs 8 15 0x50425240542042a75296a263a480925042503250a3985296a695a0955490a9809250a095a9858591809150915031 box35051_14_gram47_run8_eq (run_from_eq row35051Orientation.signs 8 7 0x50425240542042a75296a263a480925042503250a3985296a695a0955490 box35051_14_gram47_run16_eq (box35051_14_gram47_run24_eq)))

def box35051_14_gram47 : Tree 11 := .close 31 0x50425240542042a75296a263a480925042503250a3985296a695a0955490a9809250a095a9858591809150915031403185938193a0835391439180919031
private theorem box35051_14_gram47_checked : box35051_14_gram47.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram47_run (by decide +kernel)

private def box35051_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram46_right.bind (run row35051Orientation.signs 7 0x849180918193a083809140919031))).map Grid.toRows)
private def box35051_14_gram48_run0 : Option (Grid 11) := box35051_14_gram48_run0Rows.map Grid.ofRows
private theorem box35051_14_gram48_run0_eq : (box35051_14_gram46_right.bind (run row35051Orientation.signs 7 0x849180918193a083809140919031)) = box35051_14_gram48_run0 := by decide +kernel

private theorem box35051_14_gram48_run : box35051_14_gram46_right.bind (run row35051Orientation.signs 7 0x849180918193a083809140919031) = box35051_14_gram48_run0 :=
  box35051_14_gram48_run0_eq

private def box35051_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram48_run0 0 0 5 9 (-113677756253433) false).map Grid.toRows)
private def box35051_14_gram48_left : Option (Grid 11) := box35051_14_gram48_leftRows.map Grid.ofRows
private theorem box35051_14_gram48_left_eq : splitChild? row35051Orientation.signs box35051_14_gram48_run0 0 0 5 9 (-113677756253433) false = box35051_14_gram48_left := by decide +kernel

private def box35051_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram48_run0 0 0 5 9 (-113677756253433) true).map Grid.toRows)
private def box35051_14_gram48_right : Option (Grid 11) := box35051_14_gram48_rightRows.map Grid.ofRows
private theorem box35051_14_gram48_right_eq : splitChild? row35051Orientation.signs box35051_14_gram48_run0 0 0 5 9 (-113677756253433) true = box35051_14_gram48_right := by decide +kernel

private def box35051_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram48_left.bind (run row35051Orientation.signs 5 0xa69586956195a9858593))).map Grid.toRows)
private def box35051_14_gram49_run0 : Option (Grid 11) := box35051_14_gram49_run0Rows.map Grid.ofRows
private theorem box35051_14_gram49_run0_eq : (box35051_14_gram48_left.bind (run row35051Orientation.signs 5 0xa69586956195a9858593)) = box35051_14_gram49_run0 := by decide +kernel

private theorem box35051_14_gram49_run : box35051_14_gram48_left.bind (run row35051Orientation.signs 5 0xa69586956195a9858593) = box35051_14_gram49_run0 :=
  box35051_14_gram49_run0_eq

private def box35051_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram49_run0 0 0 1 9 (85921423626067) false).map Grid.toRows)
private def box35051_14_gram49_left : Option (Grid 11) := box35051_14_gram49_leftRows.map Grid.ofRows
private theorem box35051_14_gram49_left_eq : splitChild? row35051Orientation.signs box35051_14_gram49_run0 0 0 1 9 (85921423626067) false = box35051_14_gram49_left := by decide +kernel

private def box35051_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram49_run0 0 0 1 9 (85921423626067) true).map Grid.toRows)
private def box35051_14_gram49_right : Option (Grid 11) := box35051_14_gram49_rightRows.map Grid.ofRows
private theorem box35051_14_gram49_right_eq : splitChild? row35051Orientation.signs box35051_14_gram49_run0 0 0 1 9 (85921423626067) true = box35051_14_gram49_right := by decide +kernel

private def box35051_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram49_left.bind (run row35051Orientation.signs 8 0x218082303210526382612180823032102180849182918091a3818261403121808230a186819386915491439180919031))).map Grid.toRows)
private def box35051_14_gram50_run0 : Option (Grid 11) := box35051_14_gram50_run0Rows.map Grid.ofRows
private theorem box35051_14_gram50_run0_eq : (box35051_14_gram49_left.bind (run row35051Orientation.signs 8 0x218082303210526382612180823032102180849182918091a3818261403121808230a186819386915491439180919031)) = box35051_14_gram50_run0 := by decide +kernel

private def box35051_14_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram50_run0.bind (run row35051Orientation.signs 8 0x218082303210526382612180823032102180849182918091a381826140312180))).map Grid.toRows)
private def box35051_14_gram50_run8 : Option (Grid 11) := box35051_14_gram50_run8Rows.map Grid.ofRows
private theorem box35051_14_gram50_run8_eq : (box35051_14_gram50_run0.bind (run row35051Orientation.signs 8 0x218082303210526382612180823032102180849182918091a381826140312180)) = box35051_14_gram50_run8 := by decide +kernel

private def box35051_14_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram50_run8.bind (run row35051Orientation.signs 8 0x21808230321052638261218082303210))).map Grid.toRows)
private def box35051_14_gram50_run16 : Option (Grid 11) := box35051_14_gram50_run16Rows.map Grid.ofRows
private theorem box35051_14_gram50_run16_eq : (box35051_14_gram50_run8.bind (run row35051Orientation.signs 8 0x21808230321052638261218082303210)) = box35051_14_gram50_run16 := by decide +kernel

private theorem box35051_14_gram50_run : box35051_14_gram49_left.bind (run row35051Orientation.signs 24 0x218082303210526382612180823032102180849182918091a3818261403121808230a186819386915491439180919031) = box35051_14_gram50_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x218082303210526382612180823032102180849182918091a3818261403121808230a186819386915491439180919031 box35051_14_gram50_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x218082303210526382612180823032102180849182918091a381826140312180 box35051_14_gram50_run8_eq (box35051_14_gram50_run16_eq))

private def box35051_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram50_run16 0 0 5 9 (-119787791259414) false).map Grid.toRows)
private def box35051_14_gram50_left : Option (Grid 11) := box35051_14_gram50_leftRows.map Grid.ofRows
private theorem box35051_14_gram50_left_eq : splitChild? row35051Orientation.signs box35051_14_gram50_run16 0 0 5 9 (-119787791259414) false = box35051_14_gram50_left := by decide +kernel

private def box35051_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram50_run16 0 0 5 9 (-119787791259414) true).map Grid.toRows)
private def box35051_14_gram50_right : Option (Grid 11) := box35051_14_gram50_rightRows.map Grid.ofRows
private theorem box35051_14_gram50_right_eq : splitChild? row35051Orientation.signs box35051_14_gram50_run16 0 0 5 9 (-119787791259414) true = box35051_14_gram50_right := by decide +kernel

private def box35051_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram50_left.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332802180824042a7a386a695a263869142818261a980a4803210a386a695869563956195a095a985859385915091))).map Grid.toRows)
private def box35051_14_gram51_run0 : Option (Grid 11) := box35051_14_gram51_run0Rows.map Grid.ofRows
private theorem box35051_14_gram51_run0_eq : (box35051_14_gram50_left.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332802180824042a7a386a695a263869142818261a980a4803210a386a695869563956195a095a985859385915091)) = box35051_14_gram51_run0 := by decide +kernel

private def box35051_14_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram51_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332802180824042a7a386a695a263869142818261a980a4803210a386a695))).map Grid.toRows)
private def box35051_14_gram51_run8 : Option (Grid 11) := box35051_14_gram51_run8Rows.map Grid.ofRows
private theorem box35051_14_gram51_run8_eq : (box35051_14_gram51_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332802180824042a7a386a695a263869142818261a980a4803210a386a695)) = box35051_14_gram51_run8 := by decide +kernel

private def box35051_14_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram51_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332802180824042a7a386a695a263))).map Grid.toRows)
private def box35051_14_gram51_run16 : Option (Grid 11) := box35051_14_gram51_run16Rows.map Grid.ofRows
private theorem box35051_14_gram51_run16_eq : (box35051_14_gram51_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332802180824042a7a386a695a263)) = box35051_14_gram51_run16 := by decide +kernel

private def box35051_14_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram51_run16.bind (run row35051Orientation.signs 4 0x32404230321042a7))).map Grid.toRows)
private def box35051_14_gram51_run24 : Option (Grid 11) := box35051_14_gram51_run24Rows.map Grid.ofRows
private theorem box35051_14_gram51_run24_eq : (box35051_14_gram51_run16.bind (run row35051Orientation.signs 4 0x32404230321042a7)) = box35051_14_gram51_run24 := by decide +kernel

private theorem box35051_14_gram51_run : box35051_14_gram50_left.bind (run row35051Orientation.signs 28 0x32404230321042a7a26332802180824042a7a386a695a263869142818261a980a4803210a386a695869563956195a095a985859385915091) = box35051_14_gram51_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x32404230321042a7a26332802180824042a7a386a695a263869142818261a980a4803210a386a695869563956195a095a985859385915091 box35051_14_gram51_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x32404230321042a7a26332802180824042a7a386a695a263869142818261a980a4803210a386a695 box35051_14_gram51_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x32404230321042a7a26332802180824042a7a386a695a263 box35051_14_gram51_run16_eq (box35051_14_gram51_run24_eq)))

def box35051_14_gram51 : Tree 11 := .close 28 0x32404230321042a7a26332802180824042a7a386a695a263869142818261a980a4803210a386a695869563956195a095a985859385915091
private theorem box35051_14_gram51_checked : box35051_14_gram51.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram51_run (by decide +kernel)

private def box35051_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram50_right.bind (run row35051Orientation.signs 8 0x542042a7a295a985a48554935263925385915391509192813210))).map Grid.toRows)
private def box35051_14_gram52_run0 : Option (Grid 11) := box35051_14_gram52_run0Rows.map Grid.ofRows
private theorem box35051_14_gram52_run0_eq : (box35051_14_gram50_right.bind (run row35051Orientation.signs 8 0x542042a7a295a985a48554935263925385915391509192813210)) = box35051_14_gram52_run0 := by decide +kernel

private def box35051_14_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram52_run0.bind (run row35051Orientation.signs 5 0x542042a7a295a985a485))).map Grid.toRows)
private def box35051_14_gram52_run8 : Option (Grid 11) := box35051_14_gram52_run8Rows.map Grid.ofRows
private theorem box35051_14_gram52_run8_eq : (box35051_14_gram52_run0.bind (run row35051Orientation.signs 5 0x542042a7a295a985a485)) = box35051_14_gram52_run8 := by decide +kernel

private theorem box35051_14_gram52_run : box35051_14_gram50_right.bind (run row35051Orientation.signs 13 0x542042a7a295a985a48554935263925385915391509192813210) = box35051_14_gram52_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x542042a7a295a985a48554935263925385915391509192813210 box35051_14_gram52_run0_eq (box35051_14_gram52_run8_eq)

def box35051_14_gram52 : Tree 11 := .close 13 0x542042a7a295a985a48554935263925385915391509192813210
private theorem box35051_14_gram52_checked : box35051_14_gram52.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram52_run (by decide +kernel)

def box35051_14_gram50 : Tree 11 := .split 24 0x218082303210526382612180823032102180849182918091a3818261403121808230a186819386915491439180919031 5 9 (-119787791259414) box35051_14_gram51 box35051_14_gram52
private theorem box35051_14_gram50_checked : box35051_14_gram50.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram50_run box35051_14_gram50_left_eq box35051_14_gram50_right_eq box35051_14_gram51_checked box35051_14_gram52_checked

private def box35051_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram49_right.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a480218082303210a386a695a095a9802180a095869182612180a94082918091a381a0514031a4808230a1866195a0958493819343918091509140919031))).map Grid.toRows)
private def box35051_14_gram53_run0 : Option (Grid 11) := box35051_14_gram53_run0Rows.map Grid.ofRows
private theorem box35051_14_gram53_run0_eq : (box35051_14_gram49_right.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a480218082303210a386a695a095a9802180a095869182612180a94082918091a381a0514031a4808230a1866195a0958493819343918091509140919031)) = box35051_14_gram53_run0 := by decide +kernel

private def box35051_14_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram53_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a480218082303210a386a695a095a9802180a095869182612180a94082918091a381a0514031a4808230a1866195))).map Grid.toRows)
private def box35051_14_gram53_run8 : Option (Grid 11) := box35051_14_gram53_run8Rows.map Grid.ofRows
private theorem box35051_14_gram53_run8_eq : (box35051_14_gram53_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a480218082303210a386a695a095a9802180a095869182612180a94082918091a381a0514031a4808230a1866195)) = box35051_14_gram53_run8 := by decide +kernel

private def box35051_14_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram53_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a480218082303210a386a695a095a9802180a095869182612180a9408291))).map Grid.toRows)
private def box35051_14_gram53_run16 : Option (Grid 11) := box35051_14_gram53_run16Rows.map Grid.ofRows
private theorem box35051_14_gram53_run16_eq : (box35051_14_gram53_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a480218082303210a386a695a095a9802180a095869182612180a9408291)) = box35051_14_gram53_run16 := by decide +kernel

private def box35051_14_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram53_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a480218082303210a386a695a095))).map Grid.toRows)
private def box35051_14_gram53_run24 : Option (Grid 11) := box35051_14_gram53_run24Rows.map Grid.ofRows
private theorem box35051_14_gram53_run24_eq : (box35051_14_gram53_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a480218082303210a386a695a095)) = box35051_14_gram53_run24 := by decide +kernel

private def box35051_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram53_run24.bind (run row35051Orientation.signs 5 0x328082403240321042a7))).map Grid.toRows)
private def box35051_14_gram53_run32 : Option (Grid 11) := box35051_14_gram53_run32Rows.map Grid.ofRows
private theorem box35051_14_gram53_run32_eq : (box35051_14_gram53_run24.bind (run row35051Orientation.signs 5 0x328082403240321042a7)) = box35051_14_gram53_run32 := by decide +kernel

private theorem box35051_14_gram53_run : box35051_14_gram49_right.bind (run row35051Orientation.signs 37 0x328082403240321042a7a263a480218082303210a386a695a095a9802180a095869182612180a94082918091a381a0514031a4808230a1866195a0958493819343918091509140919031) = box35051_14_gram53_run32 :=
  run_from_eq row35051Orientation.signs 8 29 0x328082403240321042a7a263a480218082303210a386a695a095a9802180a095869182612180a94082918091a381a0514031a4808230a1866195a0958493819343918091509140919031 box35051_14_gram53_run0_eq (run_from_eq row35051Orientation.signs 8 21 0x328082403240321042a7a263a480218082303210a386a695a095a9802180a095869182612180a94082918091a381a0514031a4808230a1866195 box35051_14_gram53_run8_eq (run_from_eq row35051Orientation.signs 8 13 0x328082403240321042a7a263a480218082303210a386a695a095a9802180a095869182612180a9408291 box35051_14_gram53_run16_eq (run_from_eq row35051Orientation.signs 8 5 0x328082403240321042a7a263a480218082303210a386a695a095 box35051_14_gram53_run24_eq (box35051_14_gram53_run32_eq))))

def box35051_14_gram53 : Tree 11 := .close 37 0x328082403240321042a7a263a480218082303210a386a695a095a9802180a095869182612180a94082918091a381a0514031a4808230a1866195a0958493819343918091509140919031
private theorem box35051_14_gram53_checked : box35051_14_gram53.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram53_run (by decide +kernel)

def box35051_14_gram49 : Tree 11 := .split 5 0xa69586956195a9858593 1 9 (85921423626067) box35051_14_gram50 box35051_14_gram53
private theorem box35051_14_gram49_checked : box35051_14_gram49.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram49_run box35051_14_gram49_left_eq box35051_14_gram49_right_eq box35051_14_gram50_checked box35051_14_gram53_checked

private def box35051_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram48_right.bind (run row35051Orientation.signs 8 0x542042a7a2965296a6955491a980a4809250a095a985526385915091503185935391))).map Grid.toRows)
private def box35051_14_gram54_run0 : Option (Grid 11) := box35051_14_gram54_run0Rows.map Grid.ofRows
private theorem box35051_14_gram54_run0_eq : (box35051_14_gram48_right.bind (run row35051Orientation.signs 8 0x542042a7a2965296a6955491a980a4809250a095a985526385915091503185935391)) = box35051_14_gram54_run0 := by decide +kernel

private def box35051_14_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram54_run0.bind (run row35051Orientation.signs 8 0x542042a7a2965296a6955491a980a4809250))).map Grid.toRows)
private def box35051_14_gram54_run8 : Option (Grid 11) := box35051_14_gram54_run8Rows.map Grid.ofRows
private theorem box35051_14_gram54_run8_eq : (box35051_14_gram54_run0.bind (run row35051Orientation.signs 8 0x542042a7a2965296a6955491a980a4809250)) = box35051_14_gram54_run8 := by decide +kernel

private def box35051_14_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram54_run8.bind (run row35051Orientation.signs 1 0x5420))).map Grid.toRows)
private def box35051_14_gram54_run16 : Option (Grid 11) := box35051_14_gram54_run16Rows.map Grid.ofRows
private theorem box35051_14_gram54_run16_eq : (box35051_14_gram54_run8.bind (run row35051Orientation.signs 1 0x5420)) = box35051_14_gram54_run16 := by decide +kernel

private theorem box35051_14_gram54_run : box35051_14_gram48_right.bind (run row35051Orientation.signs 17 0x542042a7a2965296a6955491a980a4809250a095a985526385915091503185935391) = box35051_14_gram54_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x542042a7a2965296a6955491a980a4809250a095a985526385915091503185935391 box35051_14_gram54_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x542042a7a2965296a6955491a980a4809250 box35051_14_gram54_run8_eq (box35051_14_gram54_run16_eq))

def box35051_14_gram54 : Tree 11 := .close 17 0x542042a7a2965296a6955491a980a4809250a095a985526385915091503185935391
private theorem box35051_14_gram54_checked : box35051_14_gram54.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram54_run (by decide +kernel)

def box35051_14_gram48 : Tree 11 := .split 7 0x849180918193a083809140919031 5 9 (-113677756253433) box35051_14_gram49 box35051_14_gram54
private theorem box35051_14_gram48_checked : box35051_14_gram48.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram48_run box35051_14_gram48_left_eq box35051_14_gram48_right_eq box35051_14_gram49_checked box35051_14_gram54_checked

def box35051_14_gram46 : Tree 11 := .split 0 0x0 1 9 (78746646417677) box35051_14_gram47 box35051_14_gram48
private theorem box35051_14_gram46_checked : box35051_14_gram46.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram46_run box35051_14_gram46_left_eq box35051_14_gram46_right_eq box35051_14_gram47_checked box35051_14_gram48_checked

def box35051_14_gram30 : Tree 11 := .split 0 0x0 5 9 (-125897826265395) box35051_14_gram31 box35051_14_gram46
private theorem box35051_14_gram30_checked : box35051_14_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram30_run box35051_14_gram30_left_eq box35051_14_gram30_right_eq box35051_14_gram31_checked box35051_14_gram46_checked

def box35051_14_gram10 : Tree 11 := .split 0 0x0 1 9 (64397092000897) box35051_14_gram11 box35051_14_gram30
private theorem box35051_14_gram10_checked : box35051_14_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram10_run box35051_14_gram10_left_eq box35051_14_gram10_right_eq box35051_14_gram11_checked box35051_14_gram30_checked

def box35051_14_gram2 : Tree 11 := .split 0 0x0 5 9 (-150337966289320) box35051_14_gram3 box35051_14_gram10
private theorem box35051_14_gram2_checked : box35051_14_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram2_run box35051_14_gram2_left_eq box35051_14_gram2_right_eq box35051_14_gram3_checked box35051_14_gram10_checked

private theorem box35051_14_gram55_run : box35051_14_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram1_right

private def box35051_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram1_right 0 0 5 9 (-131176482869559) false).map Grid.toRows)
private def box35051_14_gram55_left : Option (Grid 11) := box35051_14_gram55_leftRows.map Grid.ofRows
private theorem box35051_14_gram55_left_eq : splitChild? row35051Orientation.signs box35051_14_gram1_right 0 0 5 9 (-131176482869559) false = box35051_14_gram55_left := by decide +kernel

private def box35051_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram1_right 0 0 5 9 (-131176482869559) true).map Grid.toRows)
private def box35051_14_gram55_right : Option (Grid 11) := box35051_14_gram55_rightRows.map Grid.ofRows
private theorem box35051_14_gram55_right_eq : splitChild? row35051Orientation.signs box35051_14_gram1_right 0 0 5 9 (-131176482869559) true = box35051_14_gram55_right := by decide +kernel

private def box35051_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram55_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_14_gram56_run0 : Option (Grid 11) := box35051_14_gram56_run0Rows.map Grid.ofRows
private theorem box35051_14_gram56_run0_eq : (box35051_14_gram55_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_14_gram56_run0 := by decide +kernel

private theorem box35051_14_gram56_run : box35051_14_gram55_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_14_gram56_run0 :=
  box35051_14_gram56_run0_eq

def box35051_14_gram56 : Tree 11 := .close 1 0x9051
private theorem box35051_14_gram56_checked : box35051_14_gram56.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram56_run (by decide +kernel)

private theorem box35051_14_gram57_run : box35051_14_gram55_right.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram55_right :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram55_right

private def box35051_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram55_right 0 0 1 9 (121795309668019) false).map Grid.toRows)
private def box35051_14_gram57_left : Option (Grid 11) := box35051_14_gram57_leftRows.map Grid.ofRows
private theorem box35051_14_gram57_left_eq : splitChild? row35051Orientation.signs box35051_14_gram55_right 0 0 1 9 (121795309668019) false = box35051_14_gram57_left := by decide +kernel

private def box35051_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram55_right 0 0 1 9 (121795309668019) true).map Grid.toRows)
private def box35051_14_gram57_right : Option (Grid 11) := box35051_14_gram57_rightRows.map Grid.ofRows
private theorem box35051_14_gram57_right_eq : splitChild? row35051Orientation.signs box35051_14_gram55_right 0 0 1 9 (121795309668019) true = box35051_14_gram57_right := by decide +kernel

private def box35051_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram57_left.bind (run row35051Orientation.signs 3 0x403181934391))).map Grid.toRows)
private def box35051_14_gram58_run0 : Option (Grid 11) := box35051_14_gram58_run0Rows.map Grid.ofRows
private theorem box35051_14_gram58_run0_eq : (box35051_14_gram57_left.bind (run row35051Orientation.signs 3 0x403181934391)) = box35051_14_gram58_run0 := by decide +kernel

private theorem box35051_14_gram58_run : box35051_14_gram57_left.bind (run row35051Orientation.signs 3 0x403181934391) = box35051_14_gram58_run0 :=
  box35051_14_gram58_run0_eq

private def box35051_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram58_run0 0 0 5 9 (-116317084555515) false).map Grid.toRows)
private def box35051_14_gram58_left : Option (Grid 11) := box35051_14_gram58_leftRows.map Grid.ofRows
private theorem box35051_14_gram58_left_eq : splitChild? row35051Orientation.signs box35051_14_gram58_run0 0 0 5 9 (-116317084555515) false = box35051_14_gram58_left := by decide +kernel

private def box35051_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram58_run0 0 0 5 9 (-116317084555515) true).map Grid.toRows)
private def box35051_14_gram58_right : Option (Grid 11) := box35051_14_gram58_rightRows.map Grid.ofRows
private theorem box35051_14_gram58_right_eq : splitChild? row35051Orientation.signs box35051_14_gram58_run0 0 0 5 9 (-116317084555515) true = box35051_14_gram58_right := by decide +kernel

private def box35051_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram58_left.bind (run row35051Orientation.signs 1 0x6195))).map Grid.toRows)
private def box35051_14_gram59_run0 : Option (Grid 11) := box35051_14_gram59_run0Rows.map Grid.ofRows
private theorem box35051_14_gram59_run0_eq : (box35051_14_gram58_left.bind (run row35051Orientation.signs 1 0x6195)) = box35051_14_gram59_run0 := by decide +kernel

private theorem box35051_14_gram59_run : box35051_14_gram58_left.bind (run row35051Orientation.signs 1 0x6195) = box35051_14_gram59_run0 :=
  box35051_14_gram59_run0_eq

private def box35051_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram59_run0 0 0 1 9 (107445755251238) false).map Grid.toRows)
private def box35051_14_gram59_left : Option (Grid 11) := box35051_14_gram59_leftRows.map Grid.ofRows
private theorem box35051_14_gram59_left_eq : splitChild? row35051Orientation.signs box35051_14_gram59_run0 0 0 1 9 (107445755251238) false = box35051_14_gram59_left := by decide +kernel

private def box35051_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram59_run0 0 0 1 9 (107445755251238) true).map Grid.toRows)
private def box35051_14_gram59_right : Option (Grid 11) := box35051_14_gram59_rightRows.map Grid.ofRows
private theorem box35051_14_gram59_right_eq : splitChild? row35051Orientation.signs box35051_14_gram59_run0 0 0 1 9 (107445755251238) true = box35051_14_gram59_right := by decide +kernel

private def box35051_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram59_left.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983a653869180916481a3819281826153415431403121608230a186a6956195609481936453869154914391809150919031))).map Grid.toRows)
private def box35051_14_gram60_run0 : Option (Grid 11) := box35051_14_gram60_run0Rows.map Grid.ofRows
private theorem box35051_14_gram60_run0_eq : (box35051_14_gram59_left.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983a653869180916481a3819281826153415431403121608230a186a6956195609481936453869154914391809150919031)) = box35051_14_gram60_run0 := by decide +kernel

private def box35051_14_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram60_run0.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983a653869180916481a3819281826153415431403121608230a186a69561956094))).map Grid.toRows)
private def box35051_14_gram60_run8 : Option (Grid 11) := box35051_14_gram60_run8Rows.map Grid.ofRows
private theorem box35051_14_gram60_run8_eq : (box35051_14_gram60_run0.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983a653869180916481a3819281826153415431403121608230a186a69561956094)) = box35051_14_gram60_run8 := by decide +kernel

private def box35051_14_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram60_run8.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983a653869180916481a381928182615341))).map Grid.toRows)
private def box35051_14_gram60_run16 : Option (Grid 11) := box35051_14_gram60_run16Rows.map Grid.ofRows
private theorem box35051_14_gram60_run16_eq : (box35051_14_gram60_run8.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983a653869180916481a381928182615341)) = box35051_14_gram60_run16 := by decide +kernel

private def box35051_14_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram60_run16.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983))).map Grid.toRows)
private def box35051_14_gram60_run24 : Option (Grid 11) := box35051_14_gram60_run24Rows.map Grid.ofRows
private theorem box35051_14_gram60_run24_eq : (box35051_14_gram60_run16.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983)) = box35051_14_gram60_run24 := by decide +kernel

private def box35051_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram60_run24.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490))).map Grid.toRows)
private def box35051_14_gram60_run32 : Option (Grid 11) := box35051_14_gram60_run32Rows.map Grid.ofRows
private theorem box35051_14_gram60_run32_eq : (box35051_14_gram60_run24.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490)) = box35051_14_gram60_run32 := by decide +kernel

private def box35051_14_gram60_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram60_run32.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261))).map Grid.toRows)
private def box35051_14_gram60_run40 : Option (Grid 11) := box35051_14_gram60_run40Rows.map Grid.ofRows
private theorem box35051_14_gram60_run40_eq : (box35051_14_gram60_run32.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261)) = box35051_14_gram60_run40 := by decide +kernel

private def box35051_14_gram60_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram60_run40.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a2632180))).map Grid.toRows)
private def box35051_14_gram60_run48 : Option (Grid 11) := box35051_14_gram60_run48Rows.map Grid.ofRows
private theorem box35051_14_gram60_run48_eq : (box35051_14_gram60_run40.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a2632180)) = box35051_14_gram60_run48 := by decide +kernel

private def box35051_14_gram60_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram60_run48.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a0519231))).map Grid.toRows)
private def box35051_14_gram60_run56 : Option (Grid 11) := box35051_14_gram60_run56Rows.map Grid.ofRows
private theorem box35051_14_gram60_run56_eq : (box35051_14_gram60_run48.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a0519231)) = box35051_14_gram60_run56 := by decide +kernel

private def box35051_14_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram60_run56.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a980974082403210))).map Grid.toRows)
private def box35051_14_gram60_run64 : Option (Grid 11) := box35051_14_gram60_run64Rows.map Grid.ofRows
private theorem box35051_14_gram60_run64_eq : (box35051_14_gram60_run56.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a980974082403210)) = box35051_14_gram60_run64 := by decide +kernel

private def box35051_14_gram60_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram60_run64.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a26370923291))).map Grid.toRows)
private def box35051_14_gram60_run72 : Option (Grid 11) := box35051_14_gram60_run72Rows.map Grid.ofRows
private theorem box35051_14_gram60_run72_eq : (box35051_14_gram60_run64.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190219097409240321042a7a26370923291)) = box35051_14_gram60_run72 := by decide +kernel

private def box35051_14_gram60_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram60_run72.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190))).map Grid.toRows)
private def box35051_14_gram60_run80 : Option (Grid 11) := box35051_14_gram60_run80Rows.map Grid.ofRows
private theorem box35051_14_gram60_run80_eq : (box35051_14_gram60_run72.bind (run row35051Orientation.signs 8 0x507475a37563769273927092734192317190)) = box35051_14_gram60_run80 := by decide +kernel

private def box35051_14_gram60_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram60_run80.bind (run row35051Orientation.signs 1 0x5074))).map Grid.toRows)
private def box35051_14_gram60_run88 : Option (Grid 11) := box35051_14_gram60_run88Rows.map Grid.ofRows
private theorem box35051_14_gram60_run88_eq : (box35051_14_gram60_run80.bind (run row35051Orientation.signs 1 0x5074)) = box35051_14_gram60_run88 := by decide +kernel

private theorem box35051_14_gram60_run : box35051_14_gram59_left.bind (run row35051Orientation.signs 89 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983a653869180916481a3819281826153415431403121608230a186a6956195609481936453869154914391809150919031) = box35051_14_gram60_run88 :=
  run_from_eq row35051Orientation.signs 8 81 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983a653869180916481a3819281826153415431403121608230a186a6956195609481936453869154914391809150919031 box35051_14_gram60_run0_eq (run_from_eq row35051Orientation.signs 8 73 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983a653869180916481a3819281826153415431403121608230a186a69561956094 box35051_14_gram60_run8_eq (run_from_eq row35051Orientation.signs 8 65 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983a653869180916481a381928182615341 box35051_14_gram60_run16_eq (run_from_eq row35051Orientation.signs 8 57 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983 box35051_14_gram60_run24_eq (run_from_eq row35051Orientation.signs 8 49 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490 box35051_14_gram60_run32_eq (run_from_eq row35051Orientation.signs 8 41 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261 box35051_14_gram60_run40_eq (run_from_eq row35051Orientation.signs 8 33 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a2632180 box35051_14_gram60_run48_eq (run_from_eq row35051Orientation.signs 8 25 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a0519231 box35051_14_gram60_run56_eq (run_from_eq row35051Orientation.signs 8 17 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a980974082403210 box35051_14_gram60_run64_eq (run_from_eq row35051Orientation.signs 8 9 0x507475a37563769273927092734192317190219097409240321042a7a26370923291 box35051_14_gram60_run72_eq (run_from_eq row35051Orientation.signs 8 1 0x507475a37563769273927092734192317190 box35051_14_gram60_run80_eq (box35051_14_gram60_run88_eq)))))))))))

def box35051_14_gram60 : Tree 11 := .close 89 0x507475a37563769273927092734192317190219097409240321042a7a2637092329192819231a4902190a98097408240321042a7a2637062974276429261a05192314231218082408230321042a7a263218082303210a386a186a695869192818261a4902190a980a98392818261a0518490219021806120a386a186a6956094a983a653869180916481a3819281826153415431403121608230a186a6956195609481936453869154914391809150919031
private theorem box35051_14_gram60_checked : box35051_14_gram60.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram60_run (by decide +kernel)

private def box35051_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram59_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_14_gram61_run0 : Option (Grid 11) := box35051_14_gram61_run0Rows.map Grid.ofRows
private theorem box35051_14_gram61_run0_eq : (box35051_14_gram59_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_14_gram61_run0 := by decide +kernel

private theorem box35051_14_gram61_run : box35051_14_gram59_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_14_gram61_run0 :=
  box35051_14_gram61_run0_eq

def box35051_14_gram61 : Tree 11 := .close 1 0x9051
private theorem box35051_14_gram61_checked : box35051_14_gram61.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram61_run (by decide +kernel)

def box35051_14_gram59 : Tree 11 := .split 1 0x6195 1 9 (107445755251238) box35051_14_gram60 box35051_14_gram61
private theorem box35051_14_gram59_checked : box35051_14_gram59.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram59_run box35051_14_gram59_left_eq box35051_14_gram59_right_eq box35051_14_gram60_checked box35051_14_gram61_checked

private def box35051_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram58_right.bind (run row35051Orientation.signs 2 0xa9858593))).map Grid.toRows)
private def box35051_14_gram62_run0 : Option (Grid 11) := box35051_14_gram62_run0Rows.map Grid.ofRows
private theorem box35051_14_gram62_run0_eq : (box35051_14_gram58_right.bind (run row35051Orientation.signs 2 0xa9858593)) = box35051_14_gram62_run0 := by decide +kernel

private theorem box35051_14_gram62_run : box35051_14_gram58_right.bind (run row35051Orientation.signs 2 0xa9858593) = box35051_14_gram62_run0 :=
  box35051_14_gram62_run0_eq

private def box35051_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram62_run0 0 0 1 9 (107445755251238) false).map Grid.toRows)
private def box35051_14_gram62_left : Option (Grid 11) := box35051_14_gram62_leftRows.map Grid.ofRows
private theorem box35051_14_gram62_left_eq : splitChild? row35051Orientation.signs box35051_14_gram62_run0 0 0 1 9 (107445755251238) false = box35051_14_gram62_left := by decide +kernel

private def box35051_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram62_run0 0 0 1 9 (107445755251238) true).map Grid.toRows)
private def box35051_14_gram62_right : Option (Grid 11) := box35051_14_gram62_rightRows.map Grid.ofRows
private theorem box35051_14_gram62_right_eq : splitChild? row35051Orientation.signs box35051_14_gram62_run0 0 0 1 9 (107445755251238) true = box35051_14_gram62_right := by decide +kernel

private def box35051_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram62_left.bind (run row35051Orientation.signs 8 0xa398809140318193a083439180919031))).map Grid.toRows)
private def box35051_14_gram63_run0 : Option (Grid 11) := box35051_14_gram63_run0Rows.map Grid.ofRows
private theorem box35051_14_gram63_run0_eq : (box35051_14_gram62_left.bind (run row35051Orientation.signs 8 0xa398809140318193a083439180919031)) = box35051_14_gram63_run0 := by decide +kernel

private theorem box35051_14_gram63_run : box35051_14_gram62_left.bind (run row35051Orientation.signs 8 0xa398809140318193a083439180919031) = box35051_14_gram63_run0 :=
  box35051_14_gram63_run0_eq

private def box35051_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram63_run0 0 0 5 9 (-108887385398493) false).map Grid.toRows)
private def box35051_14_gram63_left : Option (Grid 11) := box35051_14_gram63_leftRows.map Grid.ofRows
private theorem box35051_14_gram63_left_eq : splitChild? row35051Orientation.signs box35051_14_gram63_run0 0 0 5 9 (-108887385398493) false = box35051_14_gram63_left := by decide +kernel

private def box35051_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram63_run0 0 0 5 9 (-108887385398493) true).map Grid.toRows)
private def box35051_14_gram63_right : Option (Grid 11) := box35051_14_gram63_rightRows.map Grid.ofRows
private theorem box35051_14_gram63_right_eq : splitChild? row35051Orientation.signs box35051_14_gram63_run0 0 0 5 9 (-108887385398493) true = box35051_14_gram63_right := by decide +kernel

private def box35051_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram63_left.bind (run row35051Orientation.signs 6 0x3210a695a9806195a0955091))).map Grid.toRows)
private def box35051_14_gram64_run0 : Option (Grid 11) := box35051_14_gram64_run0Rows.map Grid.ofRows
private theorem box35051_14_gram64_run0_eq : (box35051_14_gram63_left.bind (run row35051Orientation.signs 6 0x3210a695a9806195a0955091)) = box35051_14_gram64_run0 := by decide +kernel

private theorem box35051_14_gram64_run : box35051_14_gram63_left.bind (run row35051Orientation.signs 6 0x3210a695a9806195a0955091) = box35051_14_gram64_run0 :=
  box35051_14_gram64_run0_eq

private def box35051_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram64_run0 0 0 1 9 (100270978042848) false).map Grid.toRows)
private def box35051_14_gram64_left : Option (Grid 11) := box35051_14_gram64_leftRows.map Grid.ofRows
private theorem box35051_14_gram64_left_eq : splitChild? row35051Orientation.signs box35051_14_gram64_run0 0 0 1 9 (100270978042848) false = box35051_14_gram64_left := by decide +kernel

private def box35051_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram64_run0 0 0 1 9 (100270978042848) true).map Grid.toRows)
private def box35051_14_gram64_right : Option (Grid 11) := box35051_14_gram64_rightRows.map Grid.ofRows
private theorem box35051_14_gram64_right_eq : splitChild? row35051Orientation.signs box35051_14_gram64_run0 0 0 1 9 (100270978042848) true = box35051_14_gram64_right := by decide +kernel

private def box35051_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram64_left.bind (run row35051Orientation.signs 8 0xa0747092a4727062974292819261a29042902190a980a48092808240612042a76094a263648182614031a4808230a386869563956195a09584938193869153914391809150919031))).map Grid.toRows)
private def box35051_14_gram65_run0 : Option (Grid 11) := box35051_14_gram65_run0Rows.map Grid.ofRows
private theorem box35051_14_gram65_run0_eq : (box35051_14_gram64_left.bind (run row35051Orientation.signs 8 0xa0747092a4727062974292819261a29042902190a980a48092808240612042a76094a263648182614031a4808230a386869563956195a09584938193869153914391809150919031)) = box35051_14_gram65_run0 := by decide +kernel

private def box35051_14_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram65_run0.bind (run row35051Orientation.signs 8 0xa0747092a4727062974292819261a29042902190a980a48092808240612042a76094a263648182614031a4808230a386869563956195a095))).map Grid.toRows)
private def box35051_14_gram65_run8 : Option (Grid 11) := box35051_14_gram65_run8Rows.map Grid.ofRows
private theorem box35051_14_gram65_run8_eq : (box35051_14_gram65_run0.bind (run row35051Orientation.signs 8 0xa0747092a4727062974292819261a29042902190a980a48092808240612042a76094a263648182614031a4808230a386869563956195a095)) = box35051_14_gram65_run8 := by decide +kernel

private def box35051_14_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram65_run8.bind (run row35051Orientation.signs 8 0xa0747092a4727062974292819261a29042902190a980a48092808240612042a76094a26364818261))).map Grid.toRows)
private def box35051_14_gram65_run16 : Option (Grid 11) := box35051_14_gram65_run16Rows.map Grid.ofRows
private theorem box35051_14_gram65_run16_eq : (box35051_14_gram65_run8.bind (run row35051Orientation.signs 8 0xa0747092a4727062974292819261a29042902190a980a48092808240612042a76094a26364818261)) = box35051_14_gram65_run16 := by decide +kernel

private def box35051_14_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram65_run16.bind (run row35051Orientation.signs 8 0xa0747092a4727062974292819261a29042902190a980a480))).map Grid.toRows)
private def box35051_14_gram65_run24 : Option (Grid 11) := box35051_14_gram65_run24Rows.map Grid.ofRows
private theorem box35051_14_gram65_run24_eq : (box35051_14_gram65_run16.bind (run row35051Orientation.signs 8 0xa0747092a4727062974292819261a29042902190a980a480)) = box35051_14_gram65_run24 := by decide +kernel

private def box35051_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram65_run24.bind (run row35051Orientation.signs 4 0xa0747092a4727062))).map Grid.toRows)
private def box35051_14_gram65_run32 : Option (Grid 11) := box35051_14_gram65_run32Rows.map Grid.ofRows
private theorem box35051_14_gram65_run32_eq : (box35051_14_gram65_run24.bind (run row35051Orientation.signs 4 0xa0747092a4727062)) = box35051_14_gram65_run32 := by decide +kernel

private theorem box35051_14_gram65_run : box35051_14_gram64_left.bind (run row35051Orientation.signs 36 0xa0747092a4727062974292819261a29042902190a980a48092808240612042a76094a263648182614031a4808230a386869563956195a09584938193869153914391809150919031) = box35051_14_gram65_run32 :=
  run_from_eq row35051Orientation.signs 8 28 0xa0747092a4727062974292819261a29042902190a980a48092808240612042a76094a263648182614031a4808230a386869563956195a09584938193869153914391809150919031 box35051_14_gram65_run0_eq (run_from_eq row35051Orientation.signs 8 20 0xa0747092a4727062974292819261a29042902190a980a48092808240612042a76094a263648182614031a4808230a386869563956195a095 box35051_14_gram65_run8_eq (run_from_eq row35051Orientation.signs 8 12 0xa0747092a4727062974292819261a29042902190a980a48092808240612042a76094a26364818261 box35051_14_gram65_run16_eq (run_from_eq row35051Orientation.signs 8 4 0xa0747092a4727062974292819261a29042902190a980a480 box35051_14_gram65_run24_eq (box35051_14_gram65_run32_eq))))

def box35051_14_gram65 : Tree 11 := .close 36 0xa0747092a4727062974292819261a29042902190a980a48092808240612042a76094a263648182614031a4808230a386869563956195a09584938193869153914391809150919031
private theorem box35051_14_gram65_checked : box35051_14_gram65.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram65_run (by decide +kernel)

private def box35051_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram64_right.bind (run row35051Orientation.signs 8 0x82408230321042a7a26332614031a490a9802160a386869563956195a09560948593849364538591549153914391809150919031))).map Grid.toRows)
private def box35051_14_gram66_run0 : Option (Grid 11) := box35051_14_gram66_run0Rows.map Grid.ofRows
private theorem box35051_14_gram66_run0_eq : (box35051_14_gram64_right.bind (run row35051Orientation.signs 8 0x82408230321042a7a26332614031a490a9802160a386869563956195a09560948593849364538591549153914391809150919031)) = box35051_14_gram66_run0 := by decide +kernel

private def box35051_14_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram66_run0.bind (run row35051Orientation.signs 8 0x82408230321042a7a26332614031a490a9802160a386869563956195a095609485938493))).map Grid.toRows)
private def box35051_14_gram66_run8 : Option (Grid 11) := box35051_14_gram66_run8Rows.map Grid.ofRows
private theorem box35051_14_gram66_run8_eq : (box35051_14_gram66_run0.bind (run row35051Orientation.signs 8 0x82408230321042a7a26332614031a490a9802160a386869563956195a095609485938493)) = box35051_14_gram66_run8 := by decide +kernel

private def box35051_14_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram66_run8.bind (run row35051Orientation.signs 8 0x82408230321042a7a26332614031a490a9802160))).map Grid.toRows)
private def box35051_14_gram66_run16 : Option (Grid 11) := box35051_14_gram66_run16Rows.map Grid.ofRows
private theorem box35051_14_gram66_run16_eq : (box35051_14_gram66_run8.bind (run row35051Orientation.signs 8 0x82408230321042a7a26332614031a490a9802160)) = box35051_14_gram66_run16 := by decide +kernel

private def box35051_14_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram66_run16.bind (run row35051Orientation.signs 2 0x82408230))).map Grid.toRows)
private def box35051_14_gram66_run24 : Option (Grid 11) := box35051_14_gram66_run24Rows.map Grid.ofRows
private theorem box35051_14_gram66_run24_eq : (box35051_14_gram66_run16.bind (run row35051Orientation.signs 2 0x82408230)) = box35051_14_gram66_run24 := by decide +kernel

private theorem box35051_14_gram66_run : box35051_14_gram64_right.bind (run row35051Orientation.signs 26 0x82408230321042a7a26332614031a490a9802160a386869563956195a09560948593849364538591549153914391809150919031) = box35051_14_gram66_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x82408230321042a7a26332614031a490a9802160a386869563956195a09560948593849364538591549153914391809150919031 box35051_14_gram66_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x82408230321042a7a26332614031a490a9802160a386869563956195a095609485938493 box35051_14_gram66_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x82408230321042a7a26332614031a490a9802160 box35051_14_gram66_run16_eq (box35051_14_gram66_run24_eq)))

def box35051_14_gram66 : Tree 11 := .close 26 0x82408230321042a7a26332614031a490a9802160a386869563956195a09560948593849364538591549153914391809150919031
private theorem box35051_14_gram66_checked : box35051_14_gram66.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram66_run (by decide +kernel)

def box35051_14_gram64 : Tree 11 := .split 6 0x3210a695a9806195a0955091 1 9 (100270978042848) box35051_14_gram65 box35051_14_gram66
private theorem box35051_14_gram64_checked : box35051_14_gram64.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram64_run box35051_14_gram64_left_eq box35051_14_gram64_right_eq box35051_14_gram65_checked box35051_14_gram66_checked

private def box35051_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram63_right.bind (run row35051Orientation.signs 1 0x6395))).map Grid.toRows)
private def box35051_14_gram67_run0 : Option (Grid 11) := box35051_14_gram67_run0Rows.map Grid.ofRows
private theorem box35051_14_gram67_run0_eq : (box35051_14_gram63_right.bind (run row35051Orientation.signs 1 0x6395)) = box35051_14_gram67_run0 := by decide +kernel

private theorem box35051_14_gram67_run : box35051_14_gram63_right.bind (run row35051Orientation.signs 1 0x6395) = box35051_14_gram67_run0 :=
  box35051_14_gram67_run0_eq

private def box35051_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram67_run0 0 0 1 9 (100270978042848) false).map Grid.toRows)
private def box35051_14_gram67_left : Option (Grid 11) := box35051_14_gram67_leftRows.map Grid.ofRows
private theorem box35051_14_gram67_left_eq : splitChild? row35051Orientation.signs box35051_14_gram67_run0 0 0 1 9 (100270978042848) false = box35051_14_gram67_left := by decide +kernel

private def box35051_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram67_run0 0 0 1 9 (100270978042848) true).map Grid.toRows)
private def box35051_14_gram67_right : Option (Grid 11) := box35051_14_gram67_rightRows.map Grid.ofRows
private theorem box35051_14_gram67_right_eq : splitChild? row35051Orientation.signs box35051_14_gram67_run0 0 0 1 9 (100270978042848) true = box35051_14_gram67_right := by decide +kernel

private def box35051_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram67_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a98584935263549153914391809150919031))).map Grid.toRows)
private def box35051_14_gram68_run0 : Option (Grid 11) := box35051_14_gram68_run0Rows.map Grid.ofRows
private theorem box35051_14_gram68_run0_eq : (box35051_14_gram67_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a98584935263549153914391809150919031)) = box35051_14_gram68_run0 := by decide +kernel

private def box35051_14_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram68_run0.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a985))).map Grid.toRows)
private def box35051_14_gram68_run8 : Option (Grid 11) := box35051_14_gram68_run8Rows.map Grid.ofRows
private theorem box35051_14_gram68_run8_eq : (box35051_14_gram68_run0.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a985)) = box35051_14_gram68_run8 := by decide +kernel

private def box35051_14_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram68_run8.bind (run row35051Orientation.signs 2 0x42a7a296))).map Grid.toRows)
private def box35051_14_gram68_run16 : Option (Grid 11) := box35051_14_gram68_run16Rows.map Grid.ofRows
private theorem box35051_14_gram68_run16_eq : (box35051_14_gram68_run8.bind (run row35051Orientation.signs 2 0x42a7a296)) = box35051_14_gram68_run16 := by decide +kernel

private theorem box35051_14_gram68_run : box35051_14_gram67_left.bind (run row35051Orientation.signs 18 0x42a7a296a695a274a980a48092504250a095a98584935263549153914391809150919031) = box35051_14_gram68_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x42a7a296a695a274a980a48092504250a095a98584935263549153914391809150919031 box35051_14_gram68_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x42a7a296a695a274a980a48092504250a095a985 box35051_14_gram68_run8_eq (box35051_14_gram68_run16_eq))

def box35051_14_gram68 : Tree 11 := .close 18 0x42a7a296a695a274a980a48092504250a095a98584935263549153914391809150919031
private theorem box35051_14_gram68_checked : box35051_14_gram68.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram68_run (by decide +kernel)

private def box35051_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram67_right.bind (run row35051Orientation.signs 8 0x842042a7a274a26382614231a4908490a9802160823061203210a39842a7a6956395a095609486916481534164314031a4908490a98086956195a09554914391809150919031))).map Grid.toRows)
private def box35051_14_gram69_run0 : Option (Grid 11) := box35051_14_gram69_run0Rows.map Grid.ofRows
private theorem box35051_14_gram69_run0_eq : (box35051_14_gram67_right.bind (run row35051Orientation.signs 8 0x842042a7a274a26382614231a4908490a9802160823061203210a39842a7a6956395a095609486916481534164314031a4908490a98086956195a09554914391809150919031)) = box35051_14_gram69_run0 := by decide +kernel

private def box35051_14_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram69_run0.bind (run row35051Orientation.signs 8 0x842042a7a274a26382614231a4908490a9802160823061203210a39842a7a6956395a095609486916481534164314031a4908490a980))).map Grid.toRows)
private def box35051_14_gram69_run8 : Option (Grid 11) := box35051_14_gram69_run8Rows.map Grid.ofRows
private theorem box35051_14_gram69_run8_eq : (box35051_14_gram69_run0.bind (run row35051Orientation.signs 8 0x842042a7a274a26382614231a4908490a9802160823061203210a39842a7a6956395a095609486916481534164314031a4908490a980)) = box35051_14_gram69_run8 := by decide +kernel

private def box35051_14_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram69_run8.bind (run row35051Orientation.signs 8 0x842042a7a274a26382614231a4908490a9802160823061203210a39842a7a6956395a0956094))).map Grid.toRows)
private def box35051_14_gram69_run16 : Option (Grid 11) := box35051_14_gram69_run16Rows.map Grid.ofRows
private theorem box35051_14_gram69_run16_eq : (box35051_14_gram69_run8.bind (run row35051Orientation.signs 8 0x842042a7a274a26382614231a4908490a9802160823061203210a39842a7a6956395a0956094)) = box35051_14_gram69_run16 := by decide +kernel

private def box35051_14_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram69_run16.bind (run row35051Orientation.signs 8 0x842042a7a274a26382614231a4908490a98021608230))).map Grid.toRows)
private def box35051_14_gram69_run24 : Option (Grid 11) := box35051_14_gram69_run24Rows.map Grid.ofRows
private theorem box35051_14_gram69_run24_eq : (box35051_14_gram69_run16.bind (run row35051Orientation.signs 8 0x842042a7a274a26382614231a4908490a98021608230)) = box35051_14_gram69_run24 := by decide +kernel

private def box35051_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram69_run24.bind (run row35051Orientation.signs 3 0x842042a7a274))).map Grid.toRows)
private def box35051_14_gram69_run32 : Option (Grid 11) := box35051_14_gram69_run32Rows.map Grid.ofRows
private theorem box35051_14_gram69_run32_eq : (box35051_14_gram69_run24.bind (run row35051Orientation.signs 3 0x842042a7a274)) = box35051_14_gram69_run32 := by decide +kernel

private theorem box35051_14_gram69_run : box35051_14_gram67_right.bind (run row35051Orientation.signs 35 0x842042a7a274a26382614231a4908490a9802160823061203210a39842a7a6956395a095609486916481534164314031a4908490a98086956195a09554914391809150919031) = box35051_14_gram69_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x842042a7a274a26382614231a4908490a9802160823061203210a39842a7a6956395a095609486916481534164314031a4908490a98086956195a09554914391809150919031 box35051_14_gram69_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x842042a7a274a26382614231a4908490a9802160823061203210a39842a7a6956395a095609486916481534164314031a4908490a980 box35051_14_gram69_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x842042a7a274a26382614231a4908490a9802160823061203210a39842a7a6956395a0956094 box35051_14_gram69_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x842042a7a274a26382614231a4908490a98021608230 box35051_14_gram69_run24_eq (box35051_14_gram69_run32_eq))))

def box35051_14_gram69 : Tree 11 := .close 35 0x842042a7a274a26382614231a4908490a9802160823061203210a39842a7a6956395a095609486916481534164314031a4908490a98086956195a09554914391809150919031
private theorem box35051_14_gram69_checked : box35051_14_gram69.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram69_run (by decide +kernel)

def box35051_14_gram67 : Tree 11 := .split 1 0x6395 1 9 (100270978042848) box35051_14_gram68 box35051_14_gram69
private theorem box35051_14_gram67_checked : box35051_14_gram67.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram67_run box35051_14_gram67_left_eq box35051_14_gram67_right_eq box35051_14_gram68_checked box35051_14_gram69_checked

def box35051_14_gram63 : Tree 11 := .split 8 0xa398809140318193a083439180919031 5 9 (-108887385398493) box35051_14_gram64 box35051_14_gram67
private theorem box35051_14_gram63_checked : box35051_14_gram63.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram63_run box35051_14_gram63_left_eq box35051_14_gram63_right_eq box35051_14_gram64_checked box35051_14_gram67_checked

private def box35051_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram62_right.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261823021303210a398a6953261a980a480216061206395a095609480916481534164314031a98086956195a09584938193a08354914391809150919031))).map Grid.toRows)
private def box35051_14_gram70_run0 : Option (Grid 11) := box35051_14_gram70_run0Rows.map Grid.ofRows
private theorem box35051_14_gram70_run0_eq : (box35051_14_gram62_right.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261823021303210a398a6953261a980a480216061206395a095609480916481534164314031a98086956195a09584938193a08354914391809150919031)) = box35051_14_gram70_run0 := by decide +kernel

private def box35051_14_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram70_run0.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261823021303210a398a6953261a980a480216061206395a095609480916481534164314031a98086956195a095))).map Grid.toRows)
private def box35051_14_gram70_run8 : Option (Grid 11) := box35051_14_gram70_run8Rows.map Grid.ofRows
private theorem box35051_14_gram70_run8_eq : (box35051_14_gram70_run0.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261823021303210a398a6953261a980a480216061206395a095609480916481534164314031a98086956195a095)) = box35051_14_gram70_run8 := by decide +kernel

private def box35051_14_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram70_run8.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261823021303210a398a6953261a980a480216061206395a09560948091))).map Grid.toRows)
private def box35051_14_gram70_run16 : Option (Grid 11) := box35051_14_gram70_run16Rows.map Grid.ofRows
private theorem box35051_14_gram70_run16_eq : (box35051_14_gram70_run8.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261823021303210a398a6953261a980a480216061206395a09560948091)) = box35051_14_gram70_run16 := by decide +kernel

private def box35051_14_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram70_run16.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261823021303210a398a6953261))).map Grid.toRows)
private def box35051_14_gram70_run24 : Option (Grid 11) := box35051_14_gram70_run24Rows.map Grid.ofRows
private theorem box35051_14_gram70_run24_eq : (box35051_14_gram70_run16.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261823021303210a398a6953261)) = box35051_14_gram70_run24 := by decide +kernel

private def box35051_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram70_run24.bind (run row35051Orientation.signs 4 0x32808240324042a7))).map Grid.toRows)
private def box35051_14_gram70_run32 : Option (Grid 11) := box35051_14_gram70_run32Rows.map Grid.ofRows
private theorem box35051_14_gram70_run32_eq : (box35051_14_gram70_run24.bind (run row35051Orientation.signs 4 0x32808240324042a7)) = box35051_14_gram70_run32 := by decide +kernel

private theorem box35051_14_gram70_run : box35051_14_gram62_right.bind (run row35051Orientation.signs 36 0x32808240324042a7a2638261823021303210a398a6953261a980a480216061206395a095609480916481534164314031a98086956195a09584938193a08354914391809150919031) = box35051_14_gram70_run32 :=
  run_from_eq row35051Orientation.signs 8 28 0x32808240324042a7a2638261823021303210a398a6953261a980a480216061206395a095609480916481534164314031a98086956195a09584938193a08354914391809150919031 box35051_14_gram70_run0_eq (run_from_eq row35051Orientation.signs 8 20 0x32808240324042a7a2638261823021303210a398a6953261a980a480216061206395a095609480916481534164314031a98086956195a095 box35051_14_gram70_run8_eq (run_from_eq row35051Orientation.signs 8 12 0x32808240324042a7a2638261823021303210a398a6953261a980a480216061206395a09560948091 box35051_14_gram70_run16_eq (run_from_eq row35051Orientation.signs 8 4 0x32808240324042a7a2638261823021303210a398a6953261 box35051_14_gram70_run24_eq (box35051_14_gram70_run32_eq))))

def box35051_14_gram70 : Tree 11 := .close 36 0x32808240324042a7a2638261823021303210a398a6953261a980a480216061206395a095609480916481534164314031a98086956195a09584938193a08354914391809150919031
private theorem box35051_14_gram70_checked : box35051_14_gram70.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram70_run (by decide +kernel)

def box35051_14_gram62 : Tree 11 := .split 2 0xa9858593 1 9 (107445755251238) box35051_14_gram63 box35051_14_gram70
private theorem box35051_14_gram62_checked : box35051_14_gram62.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram62_run box35051_14_gram62_left_eq box35051_14_gram62_right_eq box35051_14_gram63_checked box35051_14_gram70_checked

def box35051_14_gram58 : Tree 11 := .split 3 0x403181934391 5 9 (-116317084555515) box35051_14_gram59 box35051_14_gram62
private theorem box35051_14_gram58_checked : box35051_14_gram58.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram58_run box35051_14_gram58_left_eq box35051_14_gram58_right_eq box35051_14_gram59_checked box35051_14_gram62_checked

private def box35051_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram57_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_14_gram71_run0 : Option (Grid 11) := box35051_14_gram71_run0Rows.map Grid.ofRows
private theorem box35051_14_gram71_run0_eq : (box35051_14_gram57_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_14_gram71_run0 := by decide +kernel

private theorem box35051_14_gram71_run : box35051_14_gram57_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_14_gram71_run0 :=
  box35051_14_gram71_run0_eq

def box35051_14_gram71 : Tree 11 := .close 1 0x9051
private theorem box35051_14_gram71_checked : box35051_14_gram71.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram71_run (by decide +kernel)

def box35051_14_gram57 : Tree 11 := .split 0 0x0 1 9 (121795309668019) box35051_14_gram58 box35051_14_gram71
private theorem box35051_14_gram57_checked : box35051_14_gram57.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram57_run box35051_14_gram57_left_eq box35051_14_gram57_right_eq box35051_14_gram58_checked box35051_14_gram71_checked

def box35051_14_gram55 : Tree 11 := .split 0 0x0 5 9 (-131176482869559) box35051_14_gram56 box35051_14_gram57
private theorem box35051_14_gram55_checked : box35051_14_gram55.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram55_run box35051_14_gram55_left_eq box35051_14_gram55_right_eq box35051_14_gram56_checked box35051_14_gram57_checked

def box35051_14_gram1 : Tree 11 := .split 1 0x5296 1 9 (93096200834458) box35051_14_gram2 box35051_14_gram55
private theorem box35051_14_gram1_checked : box35051_14_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram1_run box35051_14_gram1_left_eq box35051_14_gram1_right_eq box35051_14_gram2_checked box35051_14_gram55_checked

private theorem box35051_14_gram72_run : box35051_14_gram0_right.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram0_right :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram0_right

private def box35051_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram0_right 0 0 1 9 (118181846543809) false).map Grid.toRows)
private def box35051_14_gram72_left : Option (Grid 11) := box35051_14_gram72_leftRows.map Grid.ofRows
private theorem box35051_14_gram72_left_eq : splitChild? row35051Orientation.signs box35051_14_gram0_right 0 0 1 9 (118181846543809) false = box35051_14_gram72_left := by decide +kernel

private def box35051_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram0_right 0 0 1 9 (118181846543809) true).map Grid.toRows)
private def box35051_14_gram72_right : Option (Grid 11) := box35051_14_gram72_rightRows.map Grid.ofRows
private theorem box35051_14_gram72_right_eq : splitChild? row35051Orientation.signs box35051_14_gram0_right 0 0 1 9 (118181846543809) true = box35051_14_gram72_right := by decide +kernel

private theorem box35051_14_gram73_run : box35051_14_gram72_left.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram72_left :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram72_left

private def box35051_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram72_left 0 0 5 9 (-52435255225252) false).map Grid.toRows)
private def box35051_14_gram73_left : Option (Grid 11) := box35051_14_gram73_leftRows.map Grid.ofRows
private theorem box35051_14_gram73_left_eq : splitChild? row35051Orientation.signs box35051_14_gram72_left 0 0 5 9 (-52435255225252) false = box35051_14_gram73_left := by decide +kernel

private def box35051_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram72_left 0 0 5 9 (-52435255225252) true).map Grid.toRows)
private def box35051_14_gram73_right : Option (Grid 11) := box35051_14_gram73_rightRows.map Grid.ofRows
private theorem box35051_14_gram73_right_eq : splitChild? row35051Orientation.signs box35051_14_gram72_left 0 0 5 9 (-52435255225252) true = box35051_14_gram73_right := by decide +kernel

private theorem box35051_14_gram74_run : box35051_14_gram73_left.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram73_left :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram73_left

private def box35051_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram73_left 0 0 1 9 (76939914855572) false).map Grid.toRows)
private def box35051_14_gram74_left : Option (Grid 11) := box35051_14_gram74_leftRows.map Grid.ofRows
private theorem box35051_14_gram74_left_eq : splitChild? row35051Orientation.signs box35051_14_gram73_left 0 0 1 9 (76939914855572) false = box35051_14_gram74_left := by decide +kernel

private def box35051_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram73_left 0 0 1 9 (76939914855572) true).map Grid.toRows)
private def box35051_14_gram74_right : Option (Grid 11) := box35051_14_gram74_rightRows.map Grid.ofRows
private theorem box35051_14_gram74_right_eq : splitChild? row35051Orientation.signs box35051_14_gram73_left 0 0 1 9 (76939914855572) true = box35051_14_gram74_right := by decide +kernel

private def box35051_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram74_left.bind (run row35051Orientation.signs 8 0x509190319184849143918193a08391848091))).map Grid.toRows)
private def box35051_14_gram75_run0 : Option (Grid 11) := box35051_14_gram75_run0Rows.map Grid.ofRows
private theorem box35051_14_gram75_run0_eq : (box35051_14_gram74_left.bind (run row35051Orientation.signs 8 0x509190319184849143918193a08391848091)) = box35051_14_gram75_run0 := by decide +kernel

private def box35051_14_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram75_run0.bind (run row35051Orientation.signs 1 0x5091))).map Grid.toRows)
private def box35051_14_gram75_run8 : Option (Grid 11) := box35051_14_gram75_run8Rows.map Grid.ofRows
private theorem box35051_14_gram75_run8_eq : (box35051_14_gram75_run0.bind (run row35051Orientation.signs 1 0x5091)) = box35051_14_gram75_run8 := by decide +kernel

private theorem box35051_14_gram75_run : box35051_14_gram74_left.bind (run row35051Orientation.signs 9 0x509190319184849143918193a08391848091) = box35051_14_gram75_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0x509190319184849143918193a08391848091 box35051_14_gram75_run0_eq (box35051_14_gram75_run8_eq)

private def box35051_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram75_run8 0 0 5 9 (-76946470733361) false).map Grid.toRows)
private def box35051_14_gram75_left : Option (Grid 11) := box35051_14_gram75_leftRows.map Grid.ofRows
private theorem box35051_14_gram75_left_eq : splitChild? row35051Orientation.signs box35051_14_gram75_run8 0 0 5 9 (-76946470733361) false = box35051_14_gram75_left := by decide +kernel

private def box35051_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram75_run8 0 0 5 9 (-76946470733361) true).map Grid.toRows)
private def box35051_14_gram75_right : Option (Grid 11) := box35051_14_gram75_rightRows.map Grid.ofRows
private theorem box35051_14_gram75_right_eq : splitChild? row35051Orientation.signs box35051_14_gram75_run8 0 0 5 9 (-76946470733361) true = box35051_14_gram75_right := by decide +kernel

private def box35051_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram75_left.bind (run row35051Orientation.signs 8 0x61a9a981a695a195a190a095a985859353415490))).map Grid.toRows)
private def box35051_14_gram76_run0 : Option (Grid 11) := box35051_14_gram76_run0Rows.map Grid.ofRows
private theorem box35051_14_gram76_run0_eq : (box35051_14_gram75_left.bind (run row35051Orientation.signs 8 0x61a9a981a695a195a190a095a985859353415490)) = box35051_14_gram76_run0 := by decide +kernel

private def box35051_14_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram76_run0.bind (run row35051Orientation.signs 2 0x61a9a981))).map Grid.toRows)
private def box35051_14_gram76_run8 : Option (Grid 11) := box35051_14_gram76_run8Rows.map Grid.ofRows
private theorem box35051_14_gram76_run8_eq : (box35051_14_gram76_run0.bind (run row35051Orientation.signs 2 0x61a9a981)) = box35051_14_gram76_run8 := by decide +kernel

private theorem box35051_14_gram76_run : box35051_14_gram75_left.bind (run row35051Orientation.signs 10 0x61a9a981a695a195a190a095a985859353415490) = box35051_14_gram76_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x61a9a981a695a195a190a095a985859353415490 box35051_14_gram76_run0_eq (box35051_14_gram76_run8_eq)

private def box35051_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram76_run8 0 0 1 9 (56643401295732) false).map Grid.toRows)
private def box35051_14_gram76_left : Option (Grid 11) := box35051_14_gram76_leftRows.map Grid.ofRows
private theorem box35051_14_gram76_left_eq : splitChild? row35051Orientation.signs box35051_14_gram76_run8 0 0 1 9 (56643401295732) false = box35051_14_gram76_left := by decide +kernel

private def box35051_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram76_run8 0 0 1 9 (56643401295732) true).map Grid.toRows)
private def box35051_14_gram76_right : Option (Grid 11) := box35051_14_gram76_rightRows.map Grid.ofRows
private theorem box35051_14_gram76_right_eq : splitChild? row35051Orientation.signs box35051_14_gram76_run8 0 0 1 9 (56643401295732) true = box35051_14_gram76_right := by decide +kernel

private def box35051_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram76_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a4815341549032505210a398a695a19550919041))).map Grid.toRows)
private def box35051_14_gram77_run0 : Option (Grid 11) := box35051_14_gram77_run0Rows.map Grid.ofRows
private theorem box35051_14_gram77_run0_eq : (box35051_14_gram76_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a4815341549032505210a398a695a19550919041)) = box35051_14_gram77_run0 := by decide +kernel

private def box35051_14_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram77_run0.bind (run row35051Orientation.signs 6 0x542042a7a2635263a4815341))).map Grid.toRows)
private def box35051_14_gram77_run8 : Option (Grid 11) := box35051_14_gram77_run8Rows.map Grid.ofRows
private theorem box35051_14_gram77_run8_eq : (box35051_14_gram77_run0.bind (run row35051Orientation.signs 6 0x542042a7a2635263a4815341)) = box35051_14_gram77_run8 := by decide +kernel

private theorem box35051_14_gram77_run : box35051_14_gram76_left.bind (run row35051Orientation.signs 14 0x542042a7a2635263a4815341549032505210a398a695a19550919041) = box35051_14_gram77_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x542042a7a2635263a4815341549032505210a398a695a19550919041 box35051_14_gram77_run0_eq (box35051_14_gram77_run8_eq)

def box35051_14_gram77 : Tree 11 := .close 14 0x542042a7a2635263a4815341549032505210a398a695a19550919041
private theorem box35051_14_gram77_checked : box35051_14_gram77.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram77_run (by decide +kernel)

private def box35051_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram76_right.bind (run row35051Orientation.signs 8 0x65416420542042a7a2635263a4813250a3986198a6958695a395a195a9815261645185415341403161988695a19561956095859381935491539143915091a9819031))).map Grid.toRows)
private def box35051_14_gram78_run0 : Option (Grid 11) := box35051_14_gram78_run0Rows.map Grid.ofRows
private theorem box35051_14_gram78_run0_eq : (box35051_14_gram76_right.bind (run row35051Orientation.signs 8 0x65416420542042a7a2635263a4813250a3986198a6958695a395a195a9815261645185415341403161988695a19561956095859381935491539143915091a9819031)) = box35051_14_gram78_run0 := by decide +kernel

private def box35051_14_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram78_run0.bind (run row35051Orientation.signs 8 0x65416420542042a7a2635263a4813250a3986198a6958695a395a195a9815261645185415341403161988695a19561956095))).map Grid.toRows)
private def box35051_14_gram78_run8 : Option (Grid 11) := box35051_14_gram78_run8Rows.map Grid.ofRows
private theorem box35051_14_gram78_run8_eq : (box35051_14_gram78_run0.bind (run row35051Orientation.signs 8 0x65416420542042a7a2635263a4813250a3986198a6958695a395a195a9815261645185415341403161988695a19561956095)) = box35051_14_gram78_run8 := by decide +kernel

private def box35051_14_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram78_run8.bind (run row35051Orientation.signs 8 0x65416420542042a7a2635263a4813250a3986198a6958695a395a195a98152616451))).map Grid.toRows)
private def box35051_14_gram78_run16 : Option (Grid 11) := box35051_14_gram78_run16Rows.map Grid.ofRows
private theorem box35051_14_gram78_run16_eq : (box35051_14_gram78_run8.bind (run row35051Orientation.signs 8 0x65416420542042a7a2635263a4813250a3986198a6958695a395a195a98152616451)) = box35051_14_gram78_run16 := by decide +kernel

private def box35051_14_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram78_run16.bind (run row35051Orientation.signs 8 0x65416420542042a7a2635263a4813250a398))).map Grid.toRows)
private def box35051_14_gram78_run24 : Option (Grid 11) := box35051_14_gram78_run24Rows.map Grid.ofRows
private theorem box35051_14_gram78_run24_eq : (box35051_14_gram78_run16.bind (run row35051Orientation.signs 8 0x65416420542042a7a2635263a4813250a398)) = box35051_14_gram78_run24 := by decide +kernel

private def box35051_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram78_run24.bind (run row35051Orientation.signs 1 0x6541))).map Grid.toRows)
private def box35051_14_gram78_run32 : Option (Grid 11) := box35051_14_gram78_run32Rows.map Grid.ofRows
private theorem box35051_14_gram78_run32_eq : (box35051_14_gram78_run24.bind (run row35051Orientation.signs 1 0x6541)) = box35051_14_gram78_run32 := by decide +kernel

private theorem box35051_14_gram78_run : box35051_14_gram76_right.bind (run row35051Orientation.signs 33 0x65416420542042a7a2635263a4813250a3986198a6958695a395a195a9815261645185415341403161988695a19561956095859381935491539143915091a9819031) = box35051_14_gram78_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x65416420542042a7a2635263a4813250a3986198a6958695a395a195a9815261645185415341403161988695a19561956095859381935491539143915091a9819031 box35051_14_gram78_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x65416420542042a7a2635263a4813250a3986198a6958695a395a195a9815261645185415341403161988695a19561956095 box35051_14_gram78_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x65416420542042a7a2635263a4813250a3986198a6958695a395a195a98152616451 box35051_14_gram78_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x65416420542042a7a2635263a4813250a398 box35051_14_gram78_run24_eq (box35051_14_gram78_run32_eq))))

def box35051_14_gram78 : Tree 11 := .close 33 0x65416420542042a7a2635263a4813250a3986198a6958695a395a195a9815261645185415341403161988695a19561956095859381935491539143915091a9819031
private theorem box35051_14_gram78_checked : box35051_14_gram78.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram78_run (by decide +kernel)

def box35051_14_gram76 : Tree 11 := .split 10 0x61a9a981a695a195a190a095a985859353415490 1 9 (56643401295732) box35051_14_gram77 box35051_14_gram78
private theorem box35051_14_gram76_checked : box35051_14_gram76.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram76_run box35051_14_gram76_left_eq box35051_14_gram76_right_eq box35051_14_gram77_checked box35051_14_gram78_checked

private def box35051_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram75_right.bind (run row35051Orientation.signs 8 0x542042a7a296a69552639253a981a48154903250a19552633250a1305210a095a9855091854153415490))).map Grid.toRows)
private def box35051_14_gram79_run0 : Option (Grid 11) := box35051_14_gram79_run0Rows.map Grid.ofRows
private theorem box35051_14_gram79_run0_eq : (box35051_14_gram75_right.bind (run row35051Orientation.signs 8 0x542042a7a296a69552639253a981a48154903250a19552633250a1305210a095a9855091854153415490)) = box35051_14_gram79_run0 := by decide +kernel

private def box35051_14_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram79_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a69552639253a981a48154903250a19552633250))).map Grid.toRows)
private def box35051_14_gram79_run8 : Option (Grid 11) := box35051_14_gram79_run8Rows.map Grid.ofRows
private theorem box35051_14_gram79_run8_eq : (box35051_14_gram79_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a69552639253a981a48154903250a19552633250)) = box35051_14_gram79_run8 := by decide +kernel

private def box35051_14_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram79_run8.bind (run row35051Orientation.signs 5 0x542042a7a296a6955263))).map Grid.toRows)
private def box35051_14_gram79_run16 : Option (Grid 11) := box35051_14_gram79_run16Rows.map Grid.ofRows
private theorem box35051_14_gram79_run16_eq : (box35051_14_gram79_run8.bind (run row35051Orientation.signs 5 0x542042a7a296a6955263)) = box35051_14_gram79_run16 := by decide +kernel

private theorem box35051_14_gram79_run : box35051_14_gram75_right.bind (run row35051Orientation.signs 21 0x542042a7a296a69552639253a981a48154903250a19552633250a1305210a095a9855091854153415490) = box35051_14_gram79_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x542042a7a296a69552639253a981a48154903250a19552633250a1305210a095a9855091854153415490 box35051_14_gram79_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x542042a7a296a69552639253a981a48154903250a19552633250 box35051_14_gram79_run8_eq (box35051_14_gram79_run16_eq))

def box35051_14_gram79 : Tree 11 := .close 21 0x542042a7a296a69552639253a981a48154903250a19552633250a1305210a095a9855091854153415490
private theorem box35051_14_gram79_checked : box35051_14_gram79.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram79_run (by decide +kernel)

def box35051_14_gram75 : Tree 11 := .split 9 0x509190319184849143918193a08391848091 5 9 (-76946470733361) box35051_14_gram76 box35051_14_gram79
private theorem box35051_14_gram75_checked : box35051_14_gram75.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram75_run box35051_14_gram75_left_eq box35051_14_gram75_right_eq box35051_14_gram76_checked box35051_14_gram79_checked

private theorem box35051_14_gram80_run : box35051_14_gram74_right.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram74_right :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram74_right

private def box35051_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram74_right 0 0 5 9 (-76946470733361) false).map Grid.toRows)
private def box35051_14_gram80_left : Option (Grid 11) := box35051_14_gram80_leftRows.map Grid.ofRows
private theorem box35051_14_gram80_left_eq : splitChild? row35051Orientation.signs box35051_14_gram74_right 0 0 5 9 (-76946470733361) false = box35051_14_gram80_left := by decide +kernel

private def box35051_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram74_right 0 0 5 9 (-76946470733361) true).map Grid.toRows)
private def box35051_14_gram80_right : Option (Grid 11) := box35051_14_gram80_rightRows.map Grid.ofRows
private theorem box35051_14_gram80_right_eq : splitChild? row35051Orientation.signs box35051_14_gram74_right 0 0 5 9 (-76946470733361) true = box35051_14_gram80_right := by decide +kernel

private def box35051_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram80_left.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_14_gram81_run0 : Option (Grid 11) := box35051_14_gram81_run0Rows.map Grid.ofRows
private theorem box35051_14_gram81_run0_eq : (box35051_14_gram80_left.bind (run row35051Orientation.signs 1 0x8593)) = box35051_14_gram81_run0 := by decide +kernel

private theorem box35051_14_gram81_run : box35051_14_gram80_left.bind (run row35051Orientation.signs 1 0x8593) = box35051_14_gram81_run0 :=
  box35051_14_gram81_run0_eq

private def box35051_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram81_run0 0 0 1 9 (97560880699690) false).map Grid.toRows)
private def box35051_14_gram81_left : Option (Grid 11) := box35051_14_gram81_leftRows.map Grid.ofRows
private theorem box35051_14_gram81_left_eq : splitChild? row35051Orientation.signs box35051_14_gram81_run0 0 0 1 9 (97560880699690) false = box35051_14_gram81_left := by decide +kernel

private def box35051_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram81_run0 0 0 1 9 (97560880699690) true).map Grid.toRows)
private def box35051_14_gram81_right : Option (Grid 11) := box35051_14_gram81_rightRows.map Grid.ofRows
private theorem box35051_14_gram81_right_eq : splitChild? row35051Orientation.signs box35051_14_gram81_run0 0 0 1 9 (97560880699690) true = box35051_14_gram81_right := by decide +kernel

private def box35051_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram81_left.bind (run row35051Orientation.signs 8 0xa190a095a985854153415491403154908193a0834391809150919031))).map Grid.toRows)
private def box35051_14_gram82_run0 : Option (Grid 11) := box35051_14_gram82_run0Rows.map Grid.ofRows
private theorem box35051_14_gram82_run0_eq : (box35051_14_gram81_left.bind (run row35051Orientation.signs 8 0xa190a095a985854153415491403154908193a0834391809150919031)) = box35051_14_gram82_run0 := by decide +kernel

private def box35051_14_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram82_run0.bind (run row35051Orientation.signs 6 0xa190a095a985854153415491))).map Grid.toRows)
private def box35051_14_gram82_run8 : Option (Grid 11) := box35051_14_gram82_run8Rows.map Grid.ofRows
private theorem box35051_14_gram82_run8_eq : (box35051_14_gram82_run0.bind (run row35051Orientation.signs 6 0xa190a095a985854153415491)) = box35051_14_gram82_run8 := by decide +kernel

private theorem box35051_14_gram82_run : box35051_14_gram81_left.bind (run row35051Orientation.signs 14 0xa190a095a985854153415491403154908193a0834391809150919031) = box35051_14_gram82_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0xa190a095a985854153415491403154908193a0834391809150919031 box35051_14_gram82_run0_eq (box35051_14_gram82_run8_eq)

private def box35051_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram82_run8 0 0 5 9 (-89202078487416) false).map Grid.toRows)
private def box35051_14_gram82_left : Option (Grid 11) := box35051_14_gram82_leftRows.map Grid.ofRows
private theorem box35051_14_gram82_left_eq : splitChild? row35051Orientation.signs box35051_14_gram82_run8 0 0 5 9 (-89202078487416) false = box35051_14_gram82_left := by decide +kernel

private def box35051_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram82_run8 0 0 5 9 (-89202078487416) true).map Grid.toRows)
private def box35051_14_gram82_right : Option (Grid 11) := box35051_14_gram82_rightRows.map Grid.ofRows
private theorem box35051_14_gram82_right_eq : splitChild? row35051Orientation.signs box35051_14_gram82_run8 0 0 5 9 (-89202078487416) true = box35051_14_gram82_right := by decide +kernel

private def box35051_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram82_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a981a4909250425042a7a195a095a2635263a9815490a480a398a6956395a195a095a9855091))).map Grid.toRows)
private def box35051_14_gram83_run0 : Option (Grid 11) := box35051_14_gram83_run0Rows.map Grid.ofRows
private theorem box35051_14_gram83_run0_eq : (box35051_14_gram82_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a981a4909250425042a7a195a095a2635263a9815490a480a398a6956395a195a095a9855091)) = box35051_14_gram83_run0 := by decide +kernel

private def box35051_14_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram83_run0.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a981a4909250425042a7a195a095a2635263a9815490))).map Grid.toRows)
private def box35051_14_gram83_run8 : Option (Grid 11) := box35051_14_gram83_run8Rows.map Grid.ofRows
private theorem box35051_14_gram83_run8_eq : (box35051_14_gram83_run0.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a981a4909250425042a7a195a095a2635263a9815490)) = box35051_14_gram83_run8 := by decide +kernel

private def box35051_14_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram83_run8.bind (run row35051Orientation.signs 7 0x42a7a296a695a274a981a4909250))).map Grid.toRows)
private def box35051_14_gram83_run16 : Option (Grid 11) := box35051_14_gram83_run16Rows.map Grid.ofRows
private theorem box35051_14_gram83_run16_eq : (box35051_14_gram83_run8.bind (run row35051Orientation.signs 7 0x42a7a296a695a274a981a4909250)) = box35051_14_gram83_run16 := by decide +kernel

private theorem box35051_14_gram83_run : box35051_14_gram82_left.bind (run row35051Orientation.signs 23 0x42a7a296a695a274a981a4909250425042a7a195a095a2635263a9815490a480a398a6956395a195a095a9855091) = box35051_14_gram83_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x42a7a296a695a274a981a4909250425042a7a195a095a2635263a9815490a480a398a6956395a195a095a9855091 box35051_14_gram83_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x42a7a296a695a274a981a4909250425042a7a195a095a2635263a9815490 box35051_14_gram83_run8_eq (box35051_14_gram83_run16_eq))

def box35051_14_gram83 : Tree 11 := .close 23 0x42a7a296a695a274a981a4909250425042a7a195a095a2635263a9815490a480a398a6956395a195a095a9855091
private theorem box35051_14_gram83_checked : box35051_14_gram83.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram83_run (by decide +kernel)

private def box35051_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram82_right.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a2635263a653a48153415490a3986495a3956395a1956095a98585935491509153415490))).map Grid.toRows)
private def box35051_14_gram84_run0 : Option (Grid 11) := box35051_14_gram84_run0Rows.map Grid.ofRows
private theorem box35051_14_gram84_run0_eq : (box35051_14_gram82_right.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a2635263a653a48153415490a3986495a3956395a1956095a98585935491509153415490)) = box35051_14_gram84_run0 := by decide +kernel

private def box35051_14_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram84_run0.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a2635263a653a48153415490a3986495a3956395))).map Grid.toRows)
private def box35051_14_gram84_run8 : Option (Grid 11) := box35051_14_gram84_run8Rows.map Grid.ofRows
private theorem box35051_14_gram84_run8_eq : (box35051_14_gram84_run0.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a2635263a653a48153415490a3986495a3956395)) = box35051_14_gram84_run8 := by decide +kernel

private def box35051_14_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram84_run8.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a2635263))).map Grid.toRows)
private def box35051_14_gram84_run16 : Option (Grid 11) := box35051_14_gram84_run16Rows.map Grid.ofRows
private theorem box35051_14_gram84_run16_eq : (box35051_14_gram84_run8.bind (run row35051Orientation.signs 8 0x6432425032505240642042a7a2635263)) = box35051_14_gram84_run16 := by decide +kernel

private theorem box35051_14_gram84_run : box35051_14_gram82_right.bind (run row35051Orientation.signs 24 0x6432425032505240642042a7a2635263a653a48153415490a3986495a3956395a1956095a98585935491509153415490) = box35051_14_gram84_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x6432425032505240642042a7a2635263a653a48153415490a3986495a3956395a1956095a98585935491509153415490 box35051_14_gram84_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x6432425032505240642042a7a2635263a653a48153415490a3986495a3956395 box35051_14_gram84_run8_eq (box35051_14_gram84_run16_eq))

def box35051_14_gram84 : Tree 11 := .close 24 0x6432425032505240642042a7a2635263a653a48153415490a3986495a3956395a1956095a98585935491509153415490
private theorem box35051_14_gram84_checked : box35051_14_gram84.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram84_run (by decide +kernel)

def box35051_14_gram82 : Tree 11 := .split 14 0xa190a095a985854153415491403154908193a0834391809150919031 5 9 (-89202078487416) box35051_14_gram83 box35051_14_gram84
private theorem box35051_14_gram82_checked : box35051_14_gram82.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram81_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram82_run box35051_14_gram82_left_eq box35051_14_gram82_right_eq box35051_14_gram83_checked box35051_14_gram84_checked

private def box35051_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram81_right.bind (run row35051Orientation.signs 3 0x8193a0838091))).map Grid.toRows)
private def box35051_14_gram85_run0 : Option (Grid 11) := box35051_14_gram85_run0Rows.map Grid.ofRows
private theorem box35051_14_gram85_run0_eq : (box35051_14_gram81_right.bind (run row35051Orientation.signs 3 0x8193a0838091)) = box35051_14_gram85_run0 := by decide +kernel

private theorem box35051_14_gram85_run : box35051_14_gram81_right.bind (run row35051Orientation.signs 3 0x8193a0838091) = box35051_14_gram85_run0 :=
  box35051_14_gram85_run0_eq

private def box35051_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram85_run0 0 0 5 9 (-89202078487416) false).map Grid.toRows)
private def box35051_14_gram85_left : Option (Grid 11) := box35051_14_gram85_leftRows.map Grid.ofRows
private theorem box35051_14_gram85_left_eq : splitChild? row35051Orientation.signs box35051_14_gram85_run0 0 0 5 9 (-89202078487416) false = box35051_14_gram85_left := by decide +kernel

private def box35051_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram85_run0 0 0 5 9 (-89202078487416) true).map Grid.toRows)
private def box35051_14_gram85_right : Option (Grid 11) := box35051_14_gram85_rightRows.map Grid.ofRows
private theorem box35051_14_gram85_right_eq : splitChild? row35051Orientation.signs box35051_14_gram85_run0 0 0 5 9 (-89202078487416) true = box35051_14_gram85_right := by decide +kernel

private def box35051_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram85_left.bind (run row35051Orientation.signs 2 0x6195a985))).map Grid.toRows)
private def box35051_14_gram86_run0 : Option (Grid 11) := box35051_14_gram86_run0Rows.map Grid.ofRows
private theorem box35051_14_gram86_run0_eq : (box35051_14_gram85_left.bind (run row35051Orientation.signs 2 0x6195a985)) = box35051_14_gram86_run0 := by decide +kernel

private theorem box35051_14_gram86_run : box35051_14_gram85_left.bind (run row35051Orientation.signs 2 0x6195a985) = box35051_14_gram86_run0 :=
  box35051_14_gram86_run0_eq

private def box35051_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram86_run0 0 0 1 9 (107871363621749) false).map Grid.toRows)
private def box35051_14_gram86_left : Option (Grid 11) := box35051_14_gram86_leftRows.map Grid.ofRows
private theorem box35051_14_gram86_left_eq : splitChild? row35051Orientation.signs box35051_14_gram86_run0 0 0 1 9 (107871363621749) false = box35051_14_gram86_left := by decide +kernel

private def box35051_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram86_run0 0 0 1 9 (107871363621749) true).map Grid.toRows)
private def box35051_14_gram86_right : Option (Grid 11) := box35051_14_gram86_rightRows.map Grid.ofRows
private theorem box35051_14_gram86_right_eq : splitChild? row35051Orientation.signs box35051_14_gram86_run0 0 0 1 9 (107871363621749) true = box35051_14_gram86_right := by decide +kernel

private def box35051_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram86_left.bind (run row35051Orientation.signs 8 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695a0955263854140315490a980a4805260216082306395a095609560948493819364536153549153914391809150919031))).map Grid.toRows)
private def box35051_14_gram87_run0 : Option (Grid 11) := box35051_14_gram87_run0Rows.map Grid.ofRows
private theorem box35051_14_gram87_run0_eq : (box35051_14_gram86_left.bind (run row35051Orientation.signs 8 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695a0955263854140315490a980a4805260216082306395a095609560948493819364536153549153914391809150919031)) = box35051_14_gram87_run0 := by decide +kernel

private def box35051_14_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram87_run0.bind (run row35051Orientation.signs 8 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695a0955263854140315490a980a4805260216082306395a0956095609484938193))).map Grid.toRows)
private def box35051_14_gram87_run8 : Option (Grid 11) := box35051_14_gram87_run8Rows.map Grid.ofRows
private theorem box35051_14_gram87_run8_eq : (box35051_14_gram87_run0.bind (run row35051Orientation.signs 8 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695a0955263854140315490a980a4805260216082306395a0956095609484938193)) = box35051_14_gram87_run8 := by decide +kernel

private def box35051_14_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram87_run8.bind (run row35051Orientation.signs 8 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695a0955263854140315490a980a4805260))).map Grid.toRows)
private def box35051_14_gram87_run16 : Option (Grid 11) := box35051_14_gram87_run16Rows.map Grid.ofRows
private theorem box35051_14_gram87_run16_eq : (box35051_14_gram87_run8.bind (run row35051Orientation.signs 8 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695a0955263854140315490a980a4805260)) = box35051_14_gram87_run16 := by decide +kernel

private def box35051_14_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram87_run16.bind (run row35051Orientation.signs 8 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695))).map Grid.toRows)
private def box35051_14_gram87_run24 : Option (Grid 11) := box35051_14_gram87_run24Rows.map Grid.ofRows
private theorem box35051_14_gram87_run24_eq : (box35051_14_gram87_run16.bind (run row35051Orientation.signs 8 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695)) = box35051_14_gram87_run24 := by decide +kernel

private def box35051_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram87_run24.bind (run row35051Orientation.signs 8 0x842042a7a274a26382918261a48021609250))).map Grid.toRows)
private def box35051_14_gram87_run32 : Option (Grid 11) := box35051_14_gram87_run32Rows.map Grid.ofRows
private theorem box35051_14_gram87_run32_eq : (box35051_14_gram87_run24.bind (run row35051Orientation.signs 8 0x842042a7a274a26382918261a48021609250)) = box35051_14_gram87_run32 := by decide +kernel

private def box35051_14_gram87_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram87_run32.bind (run row35051Orientation.signs 1 0x8420))).map Grid.toRows)
private def box35051_14_gram87_run40 : Option (Grid 11) := box35051_14_gram87_run40Rows.map Grid.ofRows
private theorem box35051_14_gram87_run40_eq : (box35051_14_gram87_run32.bind (run row35051Orientation.signs 1 0x8420)) = box35051_14_gram87_run40 := by decide +kernel

private theorem box35051_14_gram87_run : box35051_14_gram86_left.bind (run row35051Orientation.signs 41 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695a0955263854140315490a980a4805260216082306395a095609560948493819364536153549153914391809150919031) = box35051_14_gram87_run40 :=
  run_from_eq row35051Orientation.signs 8 33 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695a0955263854140315490a980a4805260216082306395a095609560948493819364536153549153914391809150919031 box35051_14_gram87_run0_eq (run_from_eq row35051Orientation.signs 8 25 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695a0955263854140315490a980a4805260216082306395a0956095609484938193 box35051_14_gram87_run8_eq (run_from_eq row35051Orientation.signs 8 17 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695a0955263854140315490a980a4805260 box35051_14_gram87_run16_eq (run_from_eq row35051Orientation.signs 8 9 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695 box35051_14_gram87_run24_eq (run_from_eq row35051Orientation.signs 8 1 0x842042a7a274a26382918261a48021609250 box35051_14_gram87_run32_eq (box35051_14_gram87_run40_eq)))))

def box35051_14_gram87 : Tree 11 := .close 41 0x842042a7a274a26382918261a480216092504250321060a9a398619842a7a6958695a0955263854140315490a980a4805260216082306395a095609560948493819364536153549153914391809150919031
private theorem box35051_14_gram87_checked : box35051_14_gram87.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram87_run (by decide +kernel)

private def box35051_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram86_right.bind (run row35051Orientation.signs 8 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980974075a8a09573949784a98087406395a095859370628091534154314031609560948193645384915491439150919031))).map Grid.toRows)
private def box35051_14_gram88_run0 : Option (Grid 11) := box35051_14_gram88_run0Rows.map Grid.ofRows
private theorem box35051_14_gram88_run0_eq : (box35051_14_gram86_right.bind (run row35051Orientation.signs 8 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980974075a8a09573949784a98087406395a095859370628091534154314031609560948193645384915491439150919031)) = box35051_14_gram88_run0 := by decide +kernel

private def box35051_14_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram88_run0.bind (run row35051Orientation.signs 8 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980974075a8a09573949784a98087406395a0958593706280915341543140316095))).map Grid.toRows)
private def box35051_14_gram88_run8 : Option (Grid 11) := box35051_14_gram88_run8Rows.map Grid.ofRows
private theorem box35051_14_gram88_run8_eq : (box35051_14_gram88_run0.bind (run row35051Orientation.signs 8 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980974075a8a09573949784a98087406395a0958593706280915341543140316095)) = box35051_14_gram88_run8 := by decide +kernel

private def box35051_14_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram88_run8.bind (run row35051Orientation.signs 8 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980974075a8a09573949784a98087406395))).map Grid.toRows)
private def box35051_14_gram88_run16 : Option (Grid 11) := box35051_14_gram88_run16Rows.map Grid.ofRows
private theorem box35051_14_gram88_run16_eq : (box35051_14_gram88_run8.bind (run row35051Orientation.signs 8 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980974075a8a09573949784a98087406395)) = box35051_14_gram88_run16 := by decide +kernel

private def box35051_14_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram88_run16.bind (run row35051Orientation.signs 8 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980))).map Grid.toRows)
private def box35051_14_gram88_run24 : Option (Grid 11) := box35051_14_gram88_run24Rows.map Grid.ofRows
private theorem box35051_14_gram88_run24_eq : (box35051_14_gram88_run16.bind (run row35051Orientation.signs 8 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980)) = box35051_14_gram88_run24 := by decide +kernel

private def box35051_14_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram88_run24.bind (run row35051Orientation.signs 8 0x40a77062a490a980762060a9a07476a37062))).map Grid.toRows)
private def box35051_14_gram88_run32 : Option (Grid 11) := box35051_14_gram88_run32Rows.map Grid.ofRows
private theorem box35051_14_gram88_run32_eq : (box35051_14_gram88_run24.bind (run row35051Orientation.signs 8 0x40a77062a490a980762060a9a07476a37062)) = box35051_14_gram88_run32 := by decide +kernel

private def box35051_14_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram88_run32.bind (run row35051Orientation.signs 1 0x40a7))).map Grid.toRows)
private def box35051_14_gram88_run40 : Option (Grid 11) := box35051_14_gram88_run40Rows.map Grid.ofRows
private theorem box35051_14_gram88_run40_eq : (box35051_14_gram88_run32.bind (run row35051Orientation.signs 1 0x40a7)) = box35051_14_gram88_run40 := by decide +kernel

private theorem box35051_14_gram88_run : box35051_14_gram86_right.bind (run row35051Orientation.signs 41 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980974075a8a09573949784a98087406395a095859370628091534154314031609560948193645384915491439150919031) = box35051_14_gram88_run40 :=
  run_from_eq row35051Orientation.signs 8 33 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980974075a8a09573949784a98087406395a095859370628091534154314031609560948193645384915491439150919031 box35051_14_gram88_run0_eq (run_from_eq row35051Orientation.signs 8 25 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980974075a8a09573949784a98087406395a0958593706280915341543140316095 box35051_14_gram88_run8_eq (run_from_eq row35051Orientation.signs 8 17 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980974075a8a09573949784a98087406395 box35051_14_gram88_run16_eq (run_from_eq row35051Orientation.signs 8 9 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980 box35051_14_gram88_run24_eq (run_from_eq row35051Orientation.signs 8 1 0x40a77062a490a980762060a9a07476a37062 box35051_14_gram88_run32_eq (box35051_14_gram88_run40_eq)))))

def box35051_14_gram88 : Tree 11 := .close 41 0x40a77062a490a980762060a9a07476a37062762070a960a9a398a6957354a490a980974075a8a09573949784a98087406395a095859370628091534154314031609560948193645384915491439150919031
private theorem box35051_14_gram88_checked : box35051_14_gram88.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram88_run (by decide +kernel)

def box35051_14_gram86 : Tree 11 := .split 2 0x6195a985 1 9 (107871363621749) box35051_14_gram87 box35051_14_gram88
private theorem box35051_14_gram86_checked : box35051_14_gram86.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram86_run box35051_14_gram86_left_eq box35051_14_gram86_right_eq box35051_14_gram87_checked box35051_14_gram88_checked

private theorem box35051_14_gram89_run : box35051_14_gram85_right.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram85_right :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram85_right

private def box35051_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram85_right 0 0 1 9 (107871363621749) false).map Grid.toRows)
private def box35051_14_gram89_left : Option (Grid 11) := box35051_14_gram89_leftRows.map Grid.ofRows
private theorem box35051_14_gram89_left_eq : splitChild? row35051Orientation.signs box35051_14_gram85_right 0 0 1 9 (107871363621749) false = box35051_14_gram89_left := by decide +kernel

private def box35051_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram85_right 0 0 1 9 (107871363621749) true).map Grid.toRows)
private def box35051_14_gram89_right : Option (Grid 11) := box35051_14_gram89_rightRows.map Grid.ofRows
private theorem box35051_14_gram89_right_eq : splitChild? row35051Orientation.signs box35051_14_gram85_right 0 0 1 9 (107871363621749) true = box35051_14_gram89_right := by decide +kernel

private def box35051_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram89_left.bind (run row35051Orientation.signs 8 0x542042a7a296a6954031a490a98052609250a0956095a9858593549153914391809150919031))).map Grid.toRows)
private def box35051_14_gram90_run0 : Option (Grid 11) := box35051_14_gram90_run0Rows.map Grid.ofRows
private theorem box35051_14_gram90_run0_eq : (box35051_14_gram89_left.bind (run row35051Orientation.signs 8 0x542042a7a296a6954031a490a98052609250a0956095a9858593549153914391809150919031)) = box35051_14_gram90_run0 := by decide +kernel

private def box35051_14_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram90_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a6954031a490a98052609250a0956095))).map Grid.toRows)
private def box35051_14_gram90_run8 : Option (Grid 11) := box35051_14_gram90_run8Rows.map Grid.ofRows
private theorem box35051_14_gram90_run8_eq : (box35051_14_gram90_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a6954031a490a98052609250a0956095)) = box35051_14_gram90_run8 := by decide +kernel

private def box35051_14_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram90_run8.bind (run row35051Orientation.signs 3 0x542042a7a296))).map Grid.toRows)
private def box35051_14_gram90_run16 : Option (Grid 11) := box35051_14_gram90_run16Rows.map Grid.ofRows
private theorem box35051_14_gram90_run16_eq : (box35051_14_gram90_run8.bind (run row35051Orientation.signs 3 0x542042a7a296)) = box35051_14_gram90_run16 := by decide +kernel

private theorem box35051_14_gram90_run : box35051_14_gram89_left.bind (run row35051Orientation.signs 19 0x542042a7a296a6954031a490a98052609250a0956095a9858593549153914391809150919031) = box35051_14_gram90_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x542042a7a296a6954031a490a98052609250a0956095a9858593549153914391809150919031 box35051_14_gram90_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x542042a7a296a6954031a490a98052609250a0956095 box35051_14_gram90_run8_eq (box35051_14_gram90_run16_eq))

def box35051_14_gram90 : Tree 11 := .close 19 0x542042a7a296a6954031a490a98052609250a0956095a9858593549153914391809150919031
private theorem box35051_14_gram90_checked : box35051_14_gram90.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram90_run (by decide +kernel)

private def box35051_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram89_right.bind (run row35051Orientation.signs 8 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281826140315490a980a480216092508230619886956195a0956095a9856094849381936453859154914391809150919031))).map Grid.toRows)
private def box35051_14_gram91_run0 : Option (Grid 11) := box35051_14_gram91_run0Rows.map Grid.ofRows
private theorem box35051_14_gram91_run0_eq : (box35051_14_gram89_right.bind (run row35051Orientation.signs 8 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281826140315490a980a480216092508230619886956195a0956095a9856094849381936453859154914391809150919031)) = box35051_14_gram91_run0 := by decide +kernel

private def box35051_14_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram91_run0.bind (run row35051Orientation.signs 8 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281826140315490a980a480216092508230619886956195a0956095a98560948493))).map Grid.toRows)
private def box35051_14_gram91_run8 : Option (Grid 11) := box35051_14_gram91_run8Rows.map Grid.ofRows
private theorem box35051_14_gram91_run8_eq : (box35051_14_gram91_run0.bind (run row35051Orientation.signs 8 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281826140315490a980a480216092508230619886956195a0956095a98560948493)) = box35051_14_gram91_run8 := by decide +kernel

private def box35051_14_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram91_run8.bind (run row35051Orientation.signs 8 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281826140315490a980a480216092508230))).map Grid.toRows)
private def box35051_14_gram91_run16 : Option (Grid 11) := box35051_14_gram91_run16Rows.map Grid.ofRows
private theorem box35051_14_gram91_run16_eq : (box35051_14_gram91_run8.bind (run row35051Orientation.signs 8 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281826140315490a980a480216092508230)) = box35051_14_gram91_run16 := by decide +kernel

private def box35051_14_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram91_run16.bind (run row35051Orientation.signs 8 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281))).map Grid.toRows)
private def box35051_14_gram91_run24 : Option (Grid 11) := box35051_14_gram91_run24Rows.map Grid.ofRows
private theorem box35051_14_gram91_run24_eq : (box35051_14_gram91_run16.bind (run row35051Orientation.signs 8 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281)) = box35051_14_gram91_run24 := by decide +kernel

private def box35051_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram91_run24.bind (run row35051Orientation.signs 8 0x209492644281408182618290216092406420))).map Grid.toRows)
private def box35051_14_gram91_run32 : Option (Grid 11) := box35051_14_gram91_run32Rows.map Grid.ofRows
private theorem box35051_14_gram91_run32_eq : (box35051_14_gram91_run24.bind (run row35051Orientation.signs 8 0x209492644281408182618290216092406420)) = box35051_14_gram91_run32 := by decide +kernel

private def box35051_14_gram91_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram91_run32.bind (run row35051Orientation.signs 1 0x2094))).map Grid.toRows)
private def box35051_14_gram91_run40 : Option (Grid 11) := box35051_14_gram91_run40Rows.map Grid.ofRows
private theorem box35051_14_gram91_run40_eq : (box35051_14_gram91_run32.bind (run row35051Orientation.signs 1 0x2094)) = box35051_14_gram91_run40 := by decide +kernel

private theorem box35051_14_gram91_run : box35051_14_gram89_right.bind (run row35051Orientation.signs 41 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281826140315490a980a480216092508230619886956195a0956095a9856094849381936453859154914391809150919031) = box35051_14_gram91_run40 :=
  run_from_eq row35051Orientation.signs 8 33 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281826140315490a980a480216092508230619886956195a0956095a9856094849381936453859154914391809150919031 box35051_14_gram91_run0_eq (run_from_eq row35051Orientation.signs 8 25 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281826140315490a980a480216092508230619886956195a0956095a98560948493 box35051_14_gram91_run8_eq (run_from_eq row35051Orientation.signs 8 17 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281826140315490a980a480216092508230 box35051_14_gram91_run16_eq (run_from_eq row35051Orientation.signs 8 9 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281 box35051_14_gram91_run24_eq (run_from_eq row35051Orientation.signs 8 1 0x209492644281408182618290216092406420 box35051_14_gram91_run32_eq (box35051_14_gram91_run40_eq)))))

def box35051_14_gram91 : Tree 11 := .close 41 0x20949264428140818261829021609240642060a942a7a2968296a6956495a0954281826140315490a980a480216092508230619886956195a0956095a9856094849381936453859154914391809150919031
private theorem box35051_14_gram91_checked : box35051_14_gram91.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram91_run (by decide +kernel)

def box35051_14_gram89 : Tree 11 := .split 0 0x0 1 9 (107871363621749) box35051_14_gram90 box35051_14_gram91
private theorem box35051_14_gram89_checked : box35051_14_gram89.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram89_run box35051_14_gram89_left_eq box35051_14_gram89_right_eq box35051_14_gram90_checked box35051_14_gram91_checked

def box35051_14_gram85 : Tree 11 := .split 3 0x8193a0838091 5 9 (-89202078487416) box35051_14_gram86 box35051_14_gram89
private theorem box35051_14_gram85_checked : box35051_14_gram85.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram81_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram85_run box35051_14_gram85_left_eq box35051_14_gram85_right_eq box35051_14_gram86_checked box35051_14_gram89_checked

def box35051_14_gram81 : Tree 11 := .split 1 0x8593 1 9 (97560880699690) box35051_14_gram82 box35051_14_gram85
private theorem box35051_14_gram81_checked : box35051_14_gram81.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram81_run box35051_14_gram81_left_eq box35051_14_gram81_right_eq box35051_14_gram82_checked box35051_14_gram85_checked

private def box35051_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram80_right.bind (run row35051Orientation.signs 8 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a395a983a083a398a395a9858593))).map Grid.toRows)
private def box35051_14_gram92_run0 : Option (Grid 11) := box35051_14_gram92_run0Rows.map Grid.ofRows
private theorem box35051_14_gram92_run0_eq : (box35051_14_gram80_right.bind (run row35051Orientation.signs 8 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a395a983a083a398a395a9858593)) = box35051_14_gram92_run0 := by decide +kernel

private def box35051_14_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram92_run0.bind (run row35051Orientation.signs 8 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395))).map Grid.toRows)
private def box35051_14_gram92_run8 : Option (Grid 11) := box35051_14_gram92_run8Rows.map Grid.ofRows
private theorem box35051_14_gram92_run8_eq : (box35051_14_gram92_run0.bind (run row35051Orientation.signs 8 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395)) = box35051_14_gram92_run8 := by decide +kernel

private def box35051_14_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram92_run8.bind (run row35051Orientation.signs 6 0xa398a395a983a398a395a983))).map Grid.toRows)
private def box35051_14_gram92_run16 : Option (Grid 11) := box35051_14_gram92_run16Rows.map Grid.ofRows
private theorem box35051_14_gram92_run16_eq : (box35051_14_gram92_run8.bind (run row35051Orientation.signs 6 0xa398a395a983a398a395a983)) = box35051_14_gram92_run16 := by decide +kernel

private theorem box35051_14_gram92_run : box35051_14_gram80_right.bind (run row35051Orientation.signs 22 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a395a983a083a398a395a9858593) = box35051_14_gram92_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a395a983a083a398a395a9858593 box35051_14_gram92_run0_eq (run_from_eq row35051Orientation.signs 8 6 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395 box35051_14_gram92_run8_eq (box35051_14_gram92_run16_eq))

private def box35051_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram92_run16 0 0 1 9 (97560880699690) false).map Grid.toRows)
private def box35051_14_gram92_left : Option (Grid 11) := box35051_14_gram92_leftRows.map Grid.ofRows
private theorem box35051_14_gram92_left_eq : splitChild? row35051Orientation.signs box35051_14_gram92_run16 0 0 1 9 (97560880699690) false = box35051_14_gram92_left := by decide +kernel

private def box35051_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram92_run16 0 0 1 9 (97560880699690) true).map Grid.toRows)
private def box35051_14_gram92_right : Option (Grid 11) := box35051_14_gram92_rightRows.map Grid.ofRows
private theorem box35051_14_gram92_right_eq : splitChild? row35051Orientation.signs box35051_14_gram92_run16 0 0 1 9 (97560880699690) true = box35051_14_gram92_right := by decide +kernel

private def box35051_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram92_left.bind (run row35051Orientation.signs 8 0x642042a7a493a263a6536053a9813250a3985296a395a1956453a981534140315490a1909250a09581935491439150919031))).map Grid.toRows)
private def box35051_14_gram93_run0 : Option (Grid 11) := box35051_14_gram93_run0Rows.map Grid.ofRows
private theorem box35051_14_gram93_run0_eq : (box35051_14_gram92_left.bind (run row35051Orientation.signs 8 0x642042a7a493a263a6536053a9813250a3985296a395a1956453a981534140315490a1909250a09581935491439150919031)) = box35051_14_gram93_run0 := by decide +kernel

private def box35051_14_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram93_run0.bind (run row35051Orientation.signs 8 0x642042a7a493a263a6536053a9813250a3985296a395a1956453a981534140315490))).map Grid.toRows)
private def box35051_14_gram93_run8 : Option (Grid 11) := box35051_14_gram93_run8Rows.map Grid.ofRows
private theorem box35051_14_gram93_run8_eq : (box35051_14_gram93_run0.bind (run row35051Orientation.signs 8 0x642042a7a493a263a6536053a9813250a3985296a395a1956453a981534140315490)) = box35051_14_gram93_run8 := by decide +kernel

private def box35051_14_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram93_run8.bind (run row35051Orientation.signs 8 0x642042a7a493a263a6536053a9813250a398))).map Grid.toRows)
private def box35051_14_gram93_run16 : Option (Grid 11) := box35051_14_gram93_run16Rows.map Grid.ofRows
private theorem box35051_14_gram93_run16_eq : (box35051_14_gram93_run8.bind (run row35051Orientation.signs 8 0x642042a7a493a263a6536053a9813250a398)) = box35051_14_gram93_run16 := by decide +kernel

private def box35051_14_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram93_run16.bind (run row35051Orientation.signs 1 0x6420))).map Grid.toRows)
private def box35051_14_gram93_run24 : Option (Grid 11) := box35051_14_gram93_run24Rows.map Grid.ofRows
private theorem box35051_14_gram93_run24_eq : (box35051_14_gram93_run16.bind (run row35051Orientation.signs 1 0x6420)) = box35051_14_gram93_run24 := by decide +kernel

private theorem box35051_14_gram93_run : box35051_14_gram92_left.bind (run row35051Orientation.signs 25 0x642042a7a493a263a6536053a9813250a3985296a395a1956453a981534140315490a1909250a09581935491439150919031) = box35051_14_gram93_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x642042a7a493a263a6536053a9813250a3985296a395a1956453a981534140315490a1909250a09581935491439150919031 box35051_14_gram93_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x642042a7a493a263a6536053a9813250a3985296a395a1956453a981534140315490 box35051_14_gram93_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x642042a7a493a263a6536053a9813250a398 box35051_14_gram93_run16_eq (box35051_14_gram93_run24_eq)))

def box35051_14_gram93 : Tree 11 := .close 25 0x642042a7a493a263a6536053a9813250a3985296a395a1956453a981534140315490a1909250a09581935491439150919031
private theorem box35051_14_gram93_checked : box35051_14_gram93.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram92_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram93_run (by decide +kernel)

private def box35051_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram92_right.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a981534184905490a398a195a985a1938091a981854140315490a190a398a6956195a09584938193a98354914391509140919031))).map Grid.toRows)
private def box35051_14_gram94_run0 : Option (Grid 11) := box35051_14_gram94_run0Rows.map Grid.ofRows
private theorem box35051_14_gram94_run0_eq : (box35051_14_gram92_right.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a981534184905490a398a195a985a1938091a981854140315490a190a398a6956195a09584938193a98354914391509140919031)) = box35051_14_gram94_run0 := by decide +kernel

private def box35051_14_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram94_run0.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a981534184905490a398a195a985a1938091a981854140315490a190a398a6956195a095))).map Grid.toRows)
private def box35051_14_gram94_run8 : Option (Grid 11) := box35051_14_gram94_run8Rows.map Grid.ofRows
private theorem box35051_14_gram94_run8_eq : (box35051_14_gram94_run0.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a981534184905490a398a195a985a1938091a981854140315490a190a398a6956195a095)) = box35051_14_gram94_run8 := by decide +kernel

private def box35051_14_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram94_run8.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a981534184905490a398a195a985a1938091a981))).map Grid.toRows)
private def box35051_14_gram94_run16 : Option (Grid 11) := box35051_14_gram94_run16Rows.map Grid.ofRows
private theorem box35051_14_gram94_run16_eq : (box35051_14_gram94_run8.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a981534184905490a398a195a985a1938091a981)) = box35051_14_gram94_run16 := by decide +kernel

private def box35051_14_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram94_run16.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a9815341))).map Grid.toRows)
private def box35051_14_gram94_run24 : Option (Grid 11) := box35051_14_gram94_run24Rows.map Grid.ofRows
private theorem box35051_14_gram94_run24_eq : (box35051_14_gram94_run16.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a9815341)) = box35051_14_gram94_run24 := by decide +kernel

private def box35051_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram94_run24.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4))).map Grid.toRows)
private def box35051_14_gram94_run32 : Option (Grid 11) := box35051_14_gram94_run32Rows.map Grid.ofRows
private theorem box35051_14_gram94_run32_eq : (box35051_14_gram94_run24.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4)) = box35051_14_gram94_run32 := by decide +kernel

private def box35051_14_gram94_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram94_run32.bind (run row35051Orientation.signs 7 0x50636072706276a161a960a97194))).map Grid.toRows)
private def box35051_14_gram94_run40 : Option (Grid 11) := box35051_14_gram94_run40Rows.map Grid.ofRows
private theorem box35051_14_gram94_run40_eq : (box35051_14_gram94_run32.bind (run row35051Orientation.signs 7 0x50636072706276a161a960a97194)) = box35051_14_gram94_run40 := by decide +kernel

private theorem box35051_14_gram94_run : box35051_14_gram92_right.bind (run row35051Orientation.signs 47 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a981534184905490a398a195a985a1938091a981854140315490a190a398a6956195a09584938193a98354914391509140919031) = box35051_14_gram94_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a981534184905490a398a195a985a1938091a981854140315490a190a398a6956195a09584938193a98354914391509140919031 box35051_14_gram94_run0_eq (run_from_eq row35051Orientation.signs 8 31 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a981534184905490a398a195a985a1938091a981854140315490a190a398a6956195a095 box35051_14_gram94_run8_eq (run_from_eq row35051Orientation.signs 8 23 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a981534184905490a398a195a985a1938091a981 box35051_14_gram94_run16_eq (run_from_eq row35051Orientation.signs 8 15 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a9815341 box35051_14_gram94_run24_eq (run_from_eq row35051Orientation.signs 8 7 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4 box35051_14_gram94_run32_eq (box35051_14_gram94_run40_eq)))))

def box35051_14_gram94 : Tree 11 := .close 47 0x50636072706276a161a960a971947094a193a65397a1a091a981a39871a4a193a983a481a398a395a193a981534184905490a398a195a985a1938091a981854140315490a190a398a6956195a09584938193a98354914391509140919031
private theorem box35051_14_gram94_checked : box35051_14_gram94.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram92_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram94_run (by decide +kernel)

def box35051_14_gram92 : Tree 11 := .split 22 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a395a983a083a398a395a9858593 1 9 (97560880699690) box35051_14_gram93 box35051_14_gram94
private theorem box35051_14_gram92_checked : box35051_14_gram92.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram92_run box35051_14_gram92_left_eq box35051_14_gram92_right_eq box35051_14_gram93_checked box35051_14_gram94_checked

def box35051_14_gram80 : Tree 11 := .split 0 0x0 5 9 (-76946470733361) box35051_14_gram81 box35051_14_gram92
private theorem box35051_14_gram80_checked : box35051_14_gram80.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram80_run box35051_14_gram80_left_eq box35051_14_gram80_right_eq box35051_14_gram81_checked box35051_14_gram92_checked

def box35051_14_gram74 : Tree 11 := .split 0 0x0 1 9 (76939914855572) box35051_14_gram75 box35051_14_gram80
private theorem box35051_14_gram74_checked : box35051_14_gram74.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram74_run box35051_14_gram74_left_eq box35051_14_gram74_right_eq box35051_14_gram75_checked box35051_14_gram80_checked

private def box35051_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram73_right.bind (run row35051Orientation.signs 1 0xa695))).map Grid.toRows)
private def box35051_14_gram95_run0 : Option (Grid 11) := box35051_14_gram95_run0Rows.map Grid.ofRows
private theorem box35051_14_gram95_run0_eq : (box35051_14_gram73_right.bind (run row35051Orientation.signs 1 0xa695)) = box35051_14_gram95_run0 := by decide +kernel

private theorem box35051_14_gram95_run : box35051_14_gram73_right.bind (run row35051Orientation.signs 1 0xa695) = box35051_14_gram95_run0 :=
  box35051_14_gram95_run0_eq

private def box35051_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram95_run0 0 0 1 9 (76939914855572) false).map Grid.toRows)
private def box35051_14_gram95_left : Option (Grid 11) := box35051_14_gram95_leftRows.map Grid.ofRows
private theorem box35051_14_gram95_left_eq : splitChild? row35051Orientation.signs box35051_14_gram95_run0 0 0 1 9 (76939914855572) false = box35051_14_gram95_left := by decide +kernel

private def box35051_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram95_run0 0 0 1 9 (76939914855572) true).map Grid.toRows)
private def box35051_14_gram95_right : Option (Grid 11) := box35051_14_gram95_rightRows.map Grid.ofRows
private theorem box35051_14_gram95_right_eq : splitChild? row35051Orientation.signs box35051_14_gram95_run0 0 0 1 9 (76939914855572) true = box35051_14_gram95_right := by decide +kernel

private def box35051_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram95_left.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695a36552639253905385414231403153215490325021502130918452633250526384914391325091845263325052105091))).map Grid.toRows)
private def box35051_14_gram96_run0 : Option (Grid 11) := box35051_14_gram96_run0Rows.map Grid.ofRows
private theorem box35051_14_gram96_run0_eq : (box35051_14_gram95_left.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695a36552639253905385414231403153215490325021502130918452633250526384914391325091845263325052105091)) = box35051_14_gram96_run0 := by decide +kernel

private def box35051_14_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram96_run0.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695a365526392539053854142314031532154903250215021309184526332505263))).map Grid.toRows)
private def box35051_14_gram96_run8 : Option (Grid 11) := box35051_14_gram96_run8Rows.map Grid.ofRows
private theorem box35051_14_gram96_run8_eq : (box35051_14_gram96_run0.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695a365526392539053854142314031532154903250215021309184526332505263)) = box35051_14_gram96_run8 := by decide +kernel

private def box35051_14_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram96_run8.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695a3655263925390538541423140315321))).map Grid.toRows)
private def box35051_14_gram96_run16 : Option (Grid 11) := box35051_14_gram96_run16Rows.map Grid.ofRows
private theorem box35051_14_gram96_run16_eq : (box35051_14_gram96_run8.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695a3655263925390538541423140315321)) = box35051_14_gram96_run16 := by decide +kernel

private def box35051_14_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram96_run16.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695))).map Grid.toRows)
private def box35051_14_gram96_run24 : Option (Grid 11) := box35051_14_gram96_run24Rows.map Grid.ofRows
private theorem box35051_14_gram96_run24_eq : (box35051_14_gram96_run16.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695)) = box35051_14_gram96_run24 := by decide +kernel

private def box35051_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram96_run24.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a98352639762764261325091))).map Grid.toRows)
private def box35051_14_gram96_run32 : Option (Grid 11) := box35051_14_gram96_run32Rows.map Grid.ofRows
private theorem box35051_14_gram96_run32_eq : (box35051_14_gram96_run24.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a98352639762764261325091)) = box35051_14_gram96_run32 := by decide +kernel

private def box35051_14_gram96_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram96_run32.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a165))).map Grid.toRows)
private def box35051_14_gram96_run40 : Option (Grid 11) := box35051_14_gram96_run40Rows.map Grid.ofRows
private theorem box35051_14_gram96_run40_eq : (box35051_14_gram96_run32.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a165)) = box35051_14_gram96_run40 := by decide +kernel

private def box35051_14_gram96_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram96_run40.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532))).map Grid.toRows)
private def box35051_14_gram96_run48 : Option (Grid 11) := box35051_14_gram96_run48Rows.map Grid.ofRows
private theorem box35051_14_gram96_run48_eq : (box35051_14_gram96_run40.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532)) = box35051_14_gram96_run48 := by decide +kernel

private def box35051_14_gram96_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram96_run48.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5))).map Grid.toRows)
private def box35051_14_gram96_run56 : Option (Grid 11) := box35051_14_gram96_run56Rows.map Grid.ofRows
private theorem box35051_14_gram96_run56_eq : (box35051_14_gram96_run48.bind (run row35051Orientation.signs 8 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5)) = box35051_14_gram96_run56 := by decide +kernel

private def box35051_14_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram96_run56.bind (run row35051Orientation.signs 6 0xa273a2537382a372734287a1))).map Grid.toRows)
private def box35051_14_gram96_run64 : Option (Grid 11) := box35051_14_gram96_run64Rows.map Grid.ofRows
private theorem box35051_14_gram96_run64_eq : (box35051_14_gram96_run56.bind (run row35051Orientation.signs 6 0xa273a2537382a372734287a1)) = box35051_14_gram96_run64 := by decide +kernel

private theorem box35051_14_gram96_run : box35051_14_gram95_left.bind (run row35051Orientation.signs 70 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695a36552639253905385414231403153215490325021502130918452633250526384914391325091845263325052105091) = box35051_14_gram96_run64 :=
  run_from_eq row35051Orientation.signs 8 62 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695a36552639253905385414231403153215490325021502130918452633250526384914391325091845263325052105091 box35051_14_gram96_run0_eq (run_from_eq row35051Orientation.signs 8 54 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695a365526392539053854142314031532154903250215021309184526332505263 box35051_14_gram96_run8_eq (run_from_eq row35051Orientation.signs 8 46 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695a3655263925390538541423140315321 box35051_14_gram96_run16_eq (run_from_eq row35051Orientation.signs 8 38 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695 box35051_14_gram96_run24_eq (run_from_eq row35051Orientation.signs 8 30 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a98352639762764261325091 box35051_14_gram96_run32_eq (run_from_eq row35051Orientation.signs 8 22 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a165 box35051_14_gram96_run40_eq (run_from_eq row35051Orientation.signs 8 14 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532 box35051_14_gram96_run48_eq (run_from_eq row35051Orientation.signs 8 6 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5 box35051_14_gram96_run56_eq (box35051_14_gram96_run64_eq))))))))

def box35051_14_gram96 : Tree 11 := .close 70 0xa273a2537382a372734287a1a231423132502130a39842a7829687a5a295a195736471548593526376327532a981a48153215490325021502130a16573948193a9835263976276426132509164515321549032502130a39861988695a36552639253905385414231403153215490325021502130918452633250526384914391325091845263325052105091
private theorem box35051_14_gram96_checked : box35051_14_gram96.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram96_run (by decide +kernel)

private def box35051_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram95_right.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653a481a398a395a195a193a983a398a395a983a398a395a9839563a398a983a398a3655341403154908193439150919031))).map Grid.toRows)
private def box35051_14_gram97_run0 : Option (Grid 11) := box35051_14_gram97_run0Rows.map Grid.ofRows
private theorem box35051_14_gram97_run0_eq : (box35051_14_gram95_right.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653a481a398a395a195a193a983a398a395a983a398a395a9839563a398a983a398a3655341403154908193439150919031)) = box35051_14_gram97_run0 := by decide +kernel

private def box35051_14_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram97_run0.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653a481a398a395a195a193a983a398a395a983a398a395a9839563a398a983a398))).map Grid.toRows)
private def box35051_14_gram97_run8 : Option (Grid 11) := box35051_14_gram97_run8Rows.map Grid.ofRows
private theorem box35051_14_gram97_run8_eq : (box35051_14_gram97_run0.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653a481a398a395a195a193a983a398a395a983a398a395a9839563a398a983a398)) = box35051_14_gram97_run8 := by decide +kernel

private def box35051_14_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram97_run8.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653a481a398a395a195a193a983a398a395))).map Grid.toRows)
private def box35051_14_gram97_run16 : Option (Grid 11) := box35051_14_gram97_run16Rows.map Grid.ofRows
private theorem box35051_14_gram97_run16_eq : (box35051_14_gram97_run8.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653a481a398a395a195a193a983a398a395)) = box35051_14_gram97_run16 := by decide +kernel

private def box35051_14_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram97_run16.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653))).map Grid.toRows)
private def box35051_14_gram97_run24 : Option (Grid 11) := box35051_14_gram97_run24Rows.map Grid.ofRows
private theorem box35051_14_gram97_run24_eq : (box35051_14_gram97_run16.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653)) = box35051_14_gram97_run24 := by decide +kernel

private def box35051_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram97_run24.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398))).map Grid.toRows)
private def box35051_14_gram97_run32 : Option (Grid 11) := box35051_14_gram97_run32Rows.map Grid.ofRows
private theorem box35051_14_gram97_run32_eq : (box35051_14_gram97_run24.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398)) = box35051_14_gram97_run32 := by decide +kernel

private def box35051_14_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram97_run32.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a6536053))).map Grid.toRows)
private def box35051_14_gram97_run40 : Option (Grid 11) := box35051_14_gram97_run40Rows.map Grid.ofRows
private theorem box35051_14_gram97_run40_eq : (box35051_14_gram97_run32.bind (run row35051Orientation.signs 8 0x50636072706276a170947184a6536053)) = box35051_14_gram97_run40 := by decide +kernel

private theorem box35051_14_gram97_run : box35051_14_gram95_right.bind (run row35051Orientation.signs 48 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653a481a398a395a195a193a983a398a395a983a398a395a9839563a398a983a398a3655341403154908193439150919031) = box35051_14_gram97_run40 :=
  run_from_eq row35051Orientation.signs 8 40 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653a481a398a395a195a193a983a398a395a983a398a395a9839563a398a983a398a3655341403154908193439150919031 box35051_14_gram97_run0_eq (run_from_eq row35051Orientation.signs 8 32 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653a481a398a395a195a193a983a398a395a983a398a395a9839563a398a983a398 box35051_14_gram97_run8_eq (run_from_eq row35051Orientation.signs 8 24 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653a481a398a395a195a193a983a398a395 box35051_14_gram97_run16_eq (run_from_eq row35051Orientation.signs 8 16 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653 box35051_14_gram97_run24_eq (run_from_eq row35051Orientation.signs 8 8 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398 box35051_14_gram97_run32_eq (box35051_14_gram97_run40_eq)))))

def box35051_14_gram97 : Tree 11 := .close 48 0x50636072706276a170947184a653605397a187a17194a193a98397a1a981a398619861a5a395a19571a4a193a983a653a481a398a395a195a193a983a398a395a983a398a395a9839563a398a983a398a3655341403154908193439150919031
private theorem box35051_14_gram97_checked : box35051_14_gram97.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram97_run (by decide +kernel)

def box35051_14_gram95 : Tree 11 := .split 1 0xa695 1 9 (76939914855572) box35051_14_gram96 box35051_14_gram97
private theorem box35051_14_gram95_checked : box35051_14_gram95.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram95_run box35051_14_gram95_left_eq box35051_14_gram95_right_eq box35051_14_gram96_checked box35051_14_gram97_checked

def box35051_14_gram73 : Tree 11 := .split 0 0x0 5 9 (-52435255225252) box35051_14_gram74 box35051_14_gram95
private theorem box35051_14_gram73_checked : box35051_14_gram73.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram73_run box35051_14_gram73_left_eq box35051_14_gram73_right_eq box35051_14_gram74_checked box35051_14_gram95_checked

private def box35051_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram72_right.bind (run row35051Orientation.signs 1 0x7194))).map Grid.toRows)
private def box35051_14_gram98_run0 : Option (Grid 11) := box35051_14_gram98_run0Rows.map Grid.ofRows
private theorem box35051_14_gram98_run0_eq : (box35051_14_gram72_right.bind (run row35051Orientation.signs 1 0x7194)) = box35051_14_gram98_run0 := by decide +kernel

private theorem box35051_14_gram98_run : box35051_14_gram72_right.bind (run row35051Orientation.signs 1 0x7194) = box35051_14_gram98_run0 :=
  box35051_14_gram98_run0_eq

private def box35051_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram98_run0 0 0 5 9 (-52435255225252) false).map Grid.toRows)
private def box35051_14_gram98_left : Option (Grid 11) := box35051_14_gram98_leftRows.map Grid.ofRows
private theorem box35051_14_gram98_left_eq : splitChild? row35051Orientation.signs box35051_14_gram98_run0 0 0 5 9 (-52435255225252) false = box35051_14_gram98_left := by decide +kernel

private def box35051_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram98_run0 0 0 5 9 (-52435255225252) true).map Grid.toRows)
private def box35051_14_gram98_right : Option (Grid 11) := box35051_14_gram98_rightRows.map Grid.ofRows
private theorem box35051_14_gram98_right_eq : splitChild? row35051Orientation.signs box35051_14_gram98_run0 0 0 5 9 (-52435255225252) true = box35051_14_gram98_right := by decide +kernel

private theorem box35051_14_gram99_run : box35051_14_gram98_left.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram98_left :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram98_left

private def box35051_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram98_left 0 0 1 9 (153516757195466) false).map Grid.toRows)
private def box35051_14_gram99_left : Option (Grid 11) := box35051_14_gram99_leftRows.map Grid.ofRows
private theorem box35051_14_gram99_left_eq : splitChild? row35051Orientation.signs box35051_14_gram98_left 0 0 1 9 (153516757195466) false = box35051_14_gram99_left := by decide +kernel

private def box35051_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram98_left 0 0 1 9 (153516757195466) true).map Grid.toRows)
private def box35051_14_gram99_right : Option (Grid 11) := box35051_14_gram99_rightRows.map Grid.ofRows
private theorem box35051_14_gram99_right_eq : splitChild? row35051Orientation.signs box35051_14_gram98_left 0 0 1 9 (153516757195466) true = box35051_14_gram99_right := by decide +kernel

private theorem box35051_14_gram100_run : box35051_14_gram99_left.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram99_left :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram99_left

private def box35051_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram99_left 0 0 5 9 (-76946470733361) false).map Grid.toRows)
private def box35051_14_gram100_left : Option (Grid 11) := box35051_14_gram100_leftRows.map Grid.ofRows
private theorem box35051_14_gram100_left_eq : splitChild? row35051Orientation.signs box35051_14_gram99_left 0 0 5 9 (-76946470733361) false = box35051_14_gram100_left := by decide +kernel

private def box35051_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram99_left 0 0 5 9 (-76946470733361) true).map Grid.toRows)
private def box35051_14_gram100_right : Option (Grid 11) := box35051_14_gram100_rightRows.map Grid.ofRows
private theorem box35051_14_gram100_right_eq : splitChild? row35051Orientation.signs box35051_14_gram99_left 0 0 5 9 (-76946470733361) true = box35051_14_gram100_right := by decide +kernel

private def box35051_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram100_left.bind (run row35051Orientation.signs 2 0x60316195))).map Grid.toRows)
private def box35051_14_gram101_run0 : Option (Grid 11) := box35051_14_gram101_run0Rows.map Grid.ofRows
private theorem box35051_14_gram101_run0_eq : (box35051_14_gram100_left.bind (run row35051Orientation.signs 2 0x60316195)) = box35051_14_gram101_run0 := by decide +kernel

private theorem box35051_14_gram101_run : box35051_14_gram100_left.bind (run row35051Orientation.signs 2 0x60316195) = box35051_14_gram101_run0 :=
  box35051_14_gram101_run0_eq

private def box35051_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram101_run0 0 0 1 9 (135849301869637) false).map Grid.toRows)
private def box35051_14_gram101_left : Option (Grid 11) := box35051_14_gram101_leftRows.map Grid.ofRows
private theorem box35051_14_gram101_left_eq : splitChild? row35051Orientation.signs box35051_14_gram101_run0 0 0 1 9 (135849301869637) false = box35051_14_gram101_left := by decide +kernel

private def box35051_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram101_run0 0 0 1 9 (135849301869637) true).map Grid.toRows)
private def box35051_14_gram101_right : Option (Grid 11) := box35051_14_gram101_rightRows.map Grid.ofRows
private theorem box35051_14_gram101_right_eq : splitChild? row35051Orientation.signs box35051_14_gram101_run0 0 0 1 9 (135849301869637) true = box35051_14_gram101_right := by decide +kernel

private def box35051_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram101_left.bind (run row35051Orientation.signs 8 0x84904031a0838043438181938093439150919031))).map Grid.toRows)
private def box35051_14_gram102_run0 : Option (Grid 11) := box35051_14_gram102_run0Rows.map Grid.ofRows
private theorem box35051_14_gram102_run0_eq : (box35051_14_gram101_left.bind (run row35051Orientation.signs 8 0x84904031a0838043438181938093439150919031)) = box35051_14_gram102_run0 := by decide +kernel

private def box35051_14_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram102_run0.bind (run row35051Orientation.signs 2 0x84904031))).map Grid.toRows)
private def box35051_14_gram102_run8 : Option (Grid 11) := box35051_14_gram102_run8Rows.map Grid.ofRows
private theorem box35051_14_gram102_run8_eq : (box35051_14_gram102_run0.bind (run row35051Orientation.signs 2 0x84904031)) = box35051_14_gram102_run8 := by decide +kernel

private theorem box35051_14_gram102_run : box35051_14_gram101_left.bind (run row35051Orientation.signs 10 0x84904031a0838043438181938093439150919031) = box35051_14_gram102_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x84904031a0838043438181938093439150919031 box35051_14_gram102_run0_eq (box35051_14_gram102_run8_eq)

private def box35051_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram102_run8 0 0 5 9 (-89202078487416) false).map Grid.toRows)
private def box35051_14_gram102_left : Option (Grid 11) := box35051_14_gram102_leftRows.map Grid.ofRows
private theorem box35051_14_gram102_left_eq : splitChild? row35051Orientation.signs box35051_14_gram102_run8 0 0 5 9 (-89202078487416) false = box35051_14_gram102_left := by decide +kernel

private def box35051_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram102_run8 0 0 5 9 (-89202078487416) true).map Grid.toRows)
private def box35051_14_gram102_right : Option (Grid 11) := box35051_14_gram102_rightRows.map Grid.ofRows
private theorem box35051_14_gram102_right_eq : splitChild? row35051Orientation.signs box35051_14_gram102_run8 0 0 5 9 (-89202078487416) true = box35051_14_gram102_right := by decide +kernel

private def box35051_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram102_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4908740a398a6956395a09570625341a980a0956095a985859354915091))).map Grid.toRows)
private def box35051_14_gram103_run0 : Option (Grid 11) := box35051_14_gram103_run0Rows.map Grid.ofRows
private theorem box35051_14_gram103_run0_eq : (box35051_14_gram102_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4908740a398a6956395a09570625341a980a0956095a985859354915091)) = box35051_14_gram103_run0 := by decide +kernel

private def box35051_14_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram103_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4908740a398a6956395a0957062))).map Grid.toRows)
private def box35051_14_gram103_run8 : Option (Grid 11) := box35051_14_gram103_run8Rows.map Grid.ofRows
private theorem box35051_14_gram103_run8_eq : (box35051_14_gram103_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4908740a398a6956395a0957062)) = box35051_14_gram103_run8 := by decide +kernel

private def box35051_14_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram103_run8.bind (run row35051Orientation.signs 5 0x32808240324082a742a7))).map Grid.toRows)
private def box35051_14_gram103_run16 : Option (Grid 11) := box35051_14_gram103_run16Rows.map Grid.ofRows
private theorem box35051_14_gram103_run16_eq : (box35051_14_gram103_run8.bind (run row35051Orientation.signs 5 0x32808240324082a742a7)) = box35051_14_gram103_run16 := by decide +kernel

private theorem box35051_14_gram103_run : box35051_14_gram102_left.bind (run row35051Orientation.signs 21 0x32808240324082a742a7a263a4908740a398a6956395a09570625341a980a0956095a985859354915091) = box35051_14_gram103_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x32808240324082a742a7a263a4908740a398a6956395a09570625341a980a0956095a985859354915091 box35051_14_gram103_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x32808240324082a742a7a263a4908740a398a6956395a0957062 box35051_14_gram103_run8_eq (box35051_14_gram103_run16_eq))

def box35051_14_gram103 : Tree 11 := .close 21 0x32808240324082a742a7a263a4908740a398a6956395a09570625341a980a0956095a985859354915091
private theorem box35051_14_gram103_checked : box35051_14_gram103.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram103_run (by decide +kernel)

private def box35051_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram102_right.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9a09770629740762070a960a9a6957062a980974060a9a695a0959784a9808740a395a0957062a980a0956095a9858593))).map Grid.toRows)
private def box35051_14_gram104_run0 : Option (Grid 11) := box35051_14_gram104_run0Rows.map Grid.ofRows
private theorem box35051_14_gram104_run0_eq : (box35051_14_gram102_right.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9a09770629740762070a960a9a6957062a980974060a9a695a0959784a9808740a395a0957062a980a0956095a9858593)) = box35051_14_gram104_run0 := by decide +kernel

private def box35051_14_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram104_run0.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9a09770629740762070a960a9a6957062a980974060a9a695a0959784a9808740))).map Grid.toRows)
private def box35051_14_gram104_run8 : Option (Grid 11) := box35051_14_gram104_run8Rows.map Grid.ofRows
private theorem box35051_14_gram104_run8_eq : (box35051_14_gram104_run0.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9a09770629740762070a960a9a6957062a980974060a9a695a0959784a9808740)) = box35051_14_gram104_run8 := by decide +kernel

private def box35051_14_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram104_run8.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9a09770629740762070a960a9a6957062))).map Grid.toRows)
private def box35051_14_gram104_run16 : Option (Grid 11) := box35051_14_gram104_run16Rows.map Grid.ofRows
private theorem box35051_14_gram104_run16_eq : (box35051_14_gram104_run8.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9a09770629740762070a960a9a6957062)) = box35051_14_gram104_run16 := by decide +kernel

private def box35051_14_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram104_run16.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9))).map Grid.toRows)
private def box35051_14_gram104_run24 : Option (Grid 11) := box35051_14_gram104_run24Rows.map Grid.ofRows
private theorem box35051_14_gram104_run24_eq : (box35051_14_gram104_run16.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9)) = box35051_14_gram104_run24 := by decide +kernel

private def box35051_14_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram104_run24.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740))).map Grid.toRows)
private def box35051_14_gram104_run32 : Option (Grid 11) := box35051_14_gram104_run32Rows.map Grid.ofRows
private theorem box35051_14_gram104_run32_eq : (box35051_14_gram104_run24.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740)) = box35051_14_gram104_run32 := by decide +kernel

private def box35051_14_gram104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram104_run32.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a9))).map Grid.toRows)
private def box35051_14_gram104_run40 : Option (Grid 11) := box35051_14_gram104_run40Rows.map Grid.ofRows
private theorem box35051_14_gram104_run40_eq : (box35051_14_gram104_run32.bind (run row35051Orientation.signs 8 0x432042a732a773a6a296a6957395927097407340762075a970a960a9)) = box35051_14_gram104_run40 := by decide +kernel

private def box35051_14_gram104_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram104_run40.bind (run row35051Orientation.signs 6 0x432042a732a773a6a296a695))).map Grid.toRows)
private def box35051_14_gram104_run48 : Option (Grid 11) := box35051_14_gram104_run48Rows.map Grid.ofRows
private theorem box35051_14_gram104_run48_eq : (box35051_14_gram104_run40.bind (run row35051Orientation.signs 6 0x432042a732a773a6a296a695)) = box35051_14_gram104_run48 := by decide +kernel

private theorem box35051_14_gram104_run : box35051_14_gram102_right.bind (run row35051Orientation.signs 54 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9a09770629740762070a960a9a6957062a980974060a9a695a0959784a9808740a395a0957062a980a0956095a9858593) = box35051_14_gram104_run48 :=
  run_from_eq row35051Orientation.signs 8 46 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9a09770629740762070a960a9a6957062a980974060a9a695a0959784a9808740a395a0957062a980a0956095a9858593 box35051_14_gram104_run0_eq (run_from_eq row35051Orientation.signs 8 38 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9a09770629740762070a960a9a6957062a980974060a9a695a0959784a9808740 box35051_14_gram104_run8_eq (run_from_eq row35051Orientation.signs 8 30 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9a09770629740762070a960a9a6957062 box35051_14_gram104_run16_eq (run_from_eq row35051Orientation.signs 8 22 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9 box35051_14_gram104_run24_eq (run_from_eq row35051Orientation.signs 8 14 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740 box35051_14_gram104_run32_eq (run_from_eq row35051Orientation.signs 8 6 0x432042a732a773a6a296a6957395927097407340762075a970a960a9 box35051_14_gram104_run40_eq (box35051_14_gram104_run48_eq))))))

def box35051_14_gram104 : Tree 11 := .close 54 0x432042a732a773a6a296a6957395927097407340762075a970a960a975a8a398a0747062a490a98097408740762060a9a0747062a490739070a960a9a09770629740762070a960a9a6957062a980974060a9a695a0959784a9808740a395a0957062a980a0956095a9858593
private theorem box35051_14_gram104_checked : box35051_14_gram104.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram104_run (by decide +kernel)

def box35051_14_gram102 : Tree 11 := .split 10 0x84904031a0838043438181938093439150919031 5 9 (-89202078487416) box35051_14_gram103 box35051_14_gram104
private theorem box35051_14_gram102_checked : box35051_14_gram102.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram102_run box35051_14_gram102_left_eq box35051_14_gram102_right_eq box35051_14_gram103_checked box35051_14_gram104_checked

private def box35051_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram101_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_14_gram105_run0 : Option (Grid 11) := box35051_14_gram105_run0Rows.map Grid.ofRows
private theorem box35051_14_gram105_run0_eq : (box35051_14_gram101_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_14_gram105_run0 := by decide +kernel

private theorem box35051_14_gram105_run : box35051_14_gram101_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_14_gram105_run0 :=
  box35051_14_gram105_run0_eq

def box35051_14_gram105 : Tree 11 := .close 1 0x9051
private theorem box35051_14_gram105_checked : box35051_14_gram105.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram105_run (by decide +kernel)

def box35051_14_gram101 : Tree 11 := .split 2 0x60316195 1 9 (135849301869637) box35051_14_gram102 box35051_14_gram105
private theorem box35051_14_gram101_checked : box35051_14_gram101.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram100_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram101_run box35051_14_gram101_left_eq box35051_14_gram101_right_eq box35051_14_gram102_checked box35051_14_gram105_checked

private def box35051_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram100_right.bind (run row35051Orientation.signs 8 0xa395a983a083a398a395a983a395a983a398a983a398a395a9858593))).map Grid.toRows)
private def box35051_14_gram106_run0 : Option (Grid 11) := box35051_14_gram106_run0Rows.map Grid.ofRows
private theorem box35051_14_gram106_run0_eq : (box35051_14_gram100_right.bind (run row35051Orientation.signs 8 0xa395a983a083a398a395a983a395a983a398a983a398a395a9858593)) = box35051_14_gram106_run0 := by decide +kernel

private def box35051_14_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram106_run0.bind (run row35051Orientation.signs 6 0xa395a983a083a398a395a983))).map Grid.toRows)
private def box35051_14_gram106_run8 : Option (Grid 11) := box35051_14_gram106_run8Rows.map Grid.ofRows
private theorem box35051_14_gram106_run8_eq : (box35051_14_gram106_run0.bind (run row35051Orientation.signs 6 0xa395a983a083a398a395a983)) = box35051_14_gram106_run8 := by decide +kernel

private theorem box35051_14_gram106_run : box35051_14_gram100_right.bind (run row35051Orientation.signs 14 0xa395a983a083a398a395a983a395a983a398a983a398a395a9858593) = box35051_14_gram106_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0xa395a983a083a398a395a983a395a983a398a983a398a395a9858593 box35051_14_gram106_run0_eq (box35051_14_gram106_run8_eq)

private def box35051_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram106_run8 0 0 1 9 (135849301869637) false).map Grid.toRows)
private def box35051_14_gram106_left : Option (Grid 11) := box35051_14_gram106_leftRows.map Grid.ofRows
private theorem box35051_14_gram106_left_eq : splitChild? row35051Orientation.signs box35051_14_gram106_run8 0 0 1 9 (135849301869637) false = box35051_14_gram106_left := by decide +kernel

private def box35051_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram106_run8 0 0 1 9 (135849301869637) true).map Grid.toRows)
private def box35051_14_gram106_right : Option (Grid 11) := box35051_14_gram106_rightRows.map Grid.ofRows
private theorem box35051_14_gram106_right_eq : splitChild? row35051Orientation.signs box35051_14_gram106_run8 0 0 1 9 (135849301869637) true = box35051_14_gram106_right := by decide +kernel

private def box35051_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram106_left.bind (run row35051Orientation.signs 8 0x8490a98060988695a09580314031a980a0958193a9838043439150919031))).map Grid.toRows)
private def box35051_14_gram107_run0 : Option (Grid 11) := box35051_14_gram107_run0Rows.map Grid.ofRows
private theorem box35051_14_gram107_run0_eq : (box35051_14_gram106_left.bind (run row35051Orientation.signs 8 0x8490a98060988695a09580314031a980a0958193a9838043439150919031)) = box35051_14_gram107_run0 := by decide +kernel

private def box35051_14_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram107_run0.bind (run row35051Orientation.signs 7 0x8490a98060988695a09580314031))).map Grid.toRows)
private def box35051_14_gram107_run8 : Option (Grid 11) := box35051_14_gram107_run8Rows.map Grid.ofRows
private theorem box35051_14_gram107_run8_eq : (box35051_14_gram107_run0.bind (run row35051Orientation.signs 7 0x8490a98060988695a09580314031)) = box35051_14_gram107_run8 := by decide +kernel

private theorem box35051_14_gram107_run : box35051_14_gram106_left.bind (run row35051Orientation.signs 15 0x8490a98060988695a09580314031a980a0958193a9838043439150919031) = box35051_14_gram107_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x8490a98060988695a09580314031a980a0958193a9838043439150919031 box35051_14_gram107_run0_eq (box35051_14_gram107_run8_eq)

private def box35051_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram107_run8 0 0 5 9 (-64690862979307) false).map Grid.toRows)
private def box35051_14_gram107_left : Option (Grid 11) := box35051_14_gram107_leftRows.map Grid.ofRows
private theorem box35051_14_gram107_left_eq : splitChild? row35051Orientation.signs box35051_14_gram107_run8 0 0 5 9 (-64690862979307) false = box35051_14_gram107_left := by decide +kernel

private def box35051_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram107_run8 0 0 5 9 (-64690862979307) true).map Grid.toRows)
private def box35051_14_gram107_right : Option (Grid 11) := box35051_14_gram107_rightRows.map Grid.ofRows
private theorem box35051_14_gram107_right_eq : splitChild? row35051Orientation.signs box35051_14_gram107_run8 0 0 5 9 (-64690862979307) true = box35051_14_gram107_right := by decide +kernel

private def box35051_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram107_left.bind (run row35051Orientation.signs 1 0x5490))).map Grid.toRows)
private def box35051_14_gram108_run0 : Option (Grid 11) := box35051_14_gram108_run0Rows.map Grid.ofRows
private theorem box35051_14_gram108_run0_eq : (box35051_14_gram107_left.bind (run row35051Orientation.signs 1 0x5490)) = box35051_14_gram108_run0 := by decide +kernel

private theorem box35051_14_gram108_run : box35051_14_gram107_left.bind (run row35051Orientation.signs 1 0x5490) = box35051_14_gram108_run0 :=
  box35051_14_gram108_run0_eq

private def box35051_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram108_run0 0 0 1 9 (127015574206723) false).map Grid.toRows)
private def box35051_14_gram108_left : Option (Grid 11) := box35051_14_gram108_leftRows.map Grid.ofRows
private theorem box35051_14_gram108_left_eq : splitChild? row35051Orientation.signs box35051_14_gram108_run0 0 0 1 9 (127015574206723) false = box35051_14_gram108_left := by decide +kernel

private def box35051_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram108_run0 0 0 1 9 (127015574206723) true).map Grid.toRows)
private def box35051_14_gram108_right : Option (Grid 11) := box35051_14_gram108_rightRows.map Grid.ofRows
private theorem box35051_14_gram108_right_eq : splitChild? row35051Orientation.signs box35051_14_gram108_run0 0 0 1 9 (127015574206723) true = box35051_14_gram108_right := by decide +kernel

private def box35051_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram108_left.bind (run row35051Orientation.signs 8 0x642042a7a296a695428182614031a980a480216092508230619886956495a09560958493859154914391809150919031))).map Grid.toRows)
private def box35051_14_gram109_run0 : Option (Grid 11) := box35051_14_gram109_run0Rows.map Grid.ofRows
private theorem box35051_14_gram109_run0_eq : (box35051_14_gram108_left.bind (run row35051Orientation.signs 8 0x642042a7a296a695428182614031a980a480216092508230619886956495a09560958493859154914391809150919031)) = box35051_14_gram109_run0 := by decide +kernel

private def box35051_14_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram109_run0.bind (run row35051Orientation.signs 8 0x642042a7a296a695428182614031a980a480216092508230619886956495a095))).map Grid.toRows)
private def box35051_14_gram109_run8 : Option (Grid 11) := box35051_14_gram109_run8Rows.map Grid.ofRows
private theorem box35051_14_gram109_run8_eq : (box35051_14_gram109_run0.bind (run row35051Orientation.signs 8 0x642042a7a296a695428182614031a980a480216092508230619886956495a095)) = box35051_14_gram109_run8 := by decide +kernel

private def box35051_14_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram109_run8.bind (run row35051Orientation.signs 8 0x642042a7a296a695428182614031a980))).map Grid.toRows)
private def box35051_14_gram109_run16 : Option (Grid 11) := box35051_14_gram109_run16Rows.map Grid.ofRows
private theorem box35051_14_gram109_run16_eq : (box35051_14_gram109_run8.bind (run row35051Orientation.signs 8 0x642042a7a296a695428182614031a980)) = box35051_14_gram109_run16 := by decide +kernel

private theorem box35051_14_gram109_run : box35051_14_gram108_left.bind (run row35051Orientation.signs 24 0x642042a7a296a695428182614031a980a480216092508230619886956495a09560958493859154914391809150919031) = box35051_14_gram109_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x642042a7a296a695428182614031a980a480216092508230619886956495a09560958493859154914391809150919031 box35051_14_gram109_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x642042a7a296a695428182614031a980a480216092508230619886956495a095 box35051_14_gram109_run8_eq (box35051_14_gram109_run16_eq))

def box35051_14_gram109 : Tree 11 := .close 24 0x642042a7a296a695428182614031a980a480216092508230619886956495a09560958493859154914391809150919031
private theorem box35051_14_gram109_checked : box35051_14_gram109.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram108_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram109_run (by decide +kernel)

private def box35051_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram108_right.bind (run row35051Orientation.signs 8 0x762076a970a960a9a695a0747062a980a4809740762060a9a69570a497847062803140318490a980a480a095609581934391809150919031))).map Grid.toRows)
private def box35051_14_gram110_run0 : Option (Grid 11) := box35051_14_gram110_run0Rows.map Grid.ofRows
private theorem box35051_14_gram110_run0_eq : (box35051_14_gram108_right.bind (run row35051Orientation.signs 8 0x762076a970a960a9a695a0747062a980a4809740762060a9a69570a497847062803140318490a980a480a095609581934391809150919031)) = box35051_14_gram110_run0 := by decide +kernel

private def box35051_14_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram110_run0.bind (run row35051Orientation.signs 8 0x762076a970a960a9a695a0747062a980a4809740762060a9a69570a497847062803140318490a980))).map Grid.toRows)
private def box35051_14_gram110_run8 : Option (Grid 11) := box35051_14_gram110_run8Rows.map Grid.ofRows
private theorem box35051_14_gram110_run8_eq : (box35051_14_gram110_run0.bind (run row35051Orientation.signs 8 0x762076a970a960a9a695a0747062a980a4809740762060a9a69570a497847062803140318490a980)) = box35051_14_gram110_run8 := by decide +kernel

private def box35051_14_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram110_run8.bind (run row35051Orientation.signs 8 0x762076a970a960a9a695a0747062a980a4809740762060a9))).map Grid.toRows)
private def box35051_14_gram110_run16 : Option (Grid 11) := box35051_14_gram110_run16Rows.map Grid.ofRows
private theorem box35051_14_gram110_run16_eq : (box35051_14_gram110_run8.bind (run row35051Orientation.signs 8 0x762076a970a960a9a695a0747062a980a4809740762060a9)) = box35051_14_gram110_run16 := by decide +kernel

private def box35051_14_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram110_run16.bind (run row35051Orientation.signs 4 0x762076a970a960a9))).map Grid.toRows)
private def box35051_14_gram110_run24 : Option (Grid 11) := box35051_14_gram110_run24Rows.map Grid.ofRows
private theorem box35051_14_gram110_run24_eq : (box35051_14_gram110_run16.bind (run row35051Orientation.signs 4 0x762076a970a960a9)) = box35051_14_gram110_run24 := by decide +kernel

private theorem box35051_14_gram110_run : box35051_14_gram108_right.bind (run row35051Orientation.signs 28 0x762076a970a960a9a695a0747062a980a4809740762060a9a69570a497847062803140318490a980a480a095609581934391809150919031) = box35051_14_gram110_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x762076a970a960a9a695a0747062a980a4809740762060a9a69570a497847062803140318490a980a480a095609581934391809150919031 box35051_14_gram110_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x762076a970a960a9a695a0747062a980a4809740762060a9a69570a497847062803140318490a980 box35051_14_gram110_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x762076a970a960a9a695a0747062a980a4809740762060a9 box35051_14_gram110_run16_eq (box35051_14_gram110_run24_eq)))

def box35051_14_gram110 : Tree 11 := .close 28 0x762076a970a960a9a695a0747062a980a4809740762060a9a69570a497847062803140318490a980a480a095609581934391809150919031
private theorem box35051_14_gram110_checked : box35051_14_gram110.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram108_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram110_run (by decide +kernel)

def box35051_14_gram108 : Tree 11 := .split 1 0x5490 1 9 (127015574206723) box35051_14_gram109 box35051_14_gram110
private theorem box35051_14_gram108_checked : box35051_14_gram108.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram107_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram108_run box35051_14_gram108_left_eq box35051_14_gram108_right_eq box35051_14_gram109_checked box35051_14_gram110_checked

private def box35051_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram107_right.bind (run row35051Orientation.signs 8 0x40a77094a074706297a176a161a5a69571a4a193a983a480a398a395a195a095a98585415341a1906195a0956095549150915490))).map Grid.toRows)
private def box35051_14_gram111_run0 : Option (Grid 11) := box35051_14_gram111_run0Rows.map Grid.ofRows
private theorem box35051_14_gram111_run0_eq : (box35051_14_gram107_right.bind (run row35051Orientation.signs 8 0x40a77094a074706297a176a161a5a69571a4a193a983a480a398a395a195a095a98585415341a1906195a0956095549150915490)) = box35051_14_gram111_run0 := by decide +kernel

private def box35051_14_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram111_run0.bind (run row35051Orientation.signs 8 0x40a77094a074706297a176a161a5a69571a4a193a983a480a398a395a195a095a9858541))).map Grid.toRows)
private def box35051_14_gram111_run8 : Option (Grid 11) := box35051_14_gram111_run8Rows.map Grid.ofRows
private theorem box35051_14_gram111_run8_eq : (box35051_14_gram111_run0.bind (run row35051Orientation.signs 8 0x40a77094a074706297a176a161a5a69571a4a193a983a480a398a395a195a095a9858541)) = box35051_14_gram111_run8 := by decide +kernel

private def box35051_14_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram111_run8.bind (run row35051Orientation.signs 8 0x40a77094a074706297a176a161a5a69571a4a193))).map Grid.toRows)
private def box35051_14_gram111_run16 : Option (Grid 11) := box35051_14_gram111_run16Rows.map Grid.ofRows
private theorem box35051_14_gram111_run16_eq : (box35051_14_gram111_run8.bind (run row35051Orientation.signs 8 0x40a77094a074706297a176a161a5a69571a4a193)) = box35051_14_gram111_run16 := by decide +kernel

private def box35051_14_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram111_run16.bind (run row35051Orientation.signs 2 0x40a77094))).map Grid.toRows)
private def box35051_14_gram111_run24 : Option (Grid 11) := box35051_14_gram111_run24Rows.map Grid.ofRows
private theorem box35051_14_gram111_run24_eq : (box35051_14_gram111_run16.bind (run row35051Orientation.signs 2 0x40a77094)) = box35051_14_gram111_run24 := by decide +kernel

private theorem box35051_14_gram111_run : box35051_14_gram107_right.bind (run row35051Orientation.signs 26 0x40a77094a074706297a176a161a5a69571a4a193a983a480a398a395a195a095a98585415341a1906195a0956095549150915490) = box35051_14_gram111_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x40a77094a074706297a176a161a5a69571a4a193a983a480a398a395a195a095a98585415341a1906195a0956095549150915490 box35051_14_gram111_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x40a77094a074706297a176a161a5a69571a4a193a983a480a398a395a195a095a9858541 box35051_14_gram111_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x40a77094a074706297a176a161a5a69571a4a193 box35051_14_gram111_run16_eq (box35051_14_gram111_run24_eq)))

def box35051_14_gram111 : Tree 11 := .close 26 0x40a77094a074706297a176a161a5a69571a4a193a983a480a398a395a195a095a98585415341a1906195a0956095549150915490
private theorem box35051_14_gram111_checked : box35051_14_gram111.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram107_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram111_run (by decide +kernel)

def box35051_14_gram107 : Tree 11 := .split 15 0x8490a98060988695a09580314031a980a0958193a9838043439150919031 5 9 (-64690862979307) box35051_14_gram108 box35051_14_gram111
private theorem box35051_14_gram107_checked : box35051_14_gram107.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram106_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram107_run box35051_14_gram107_left_eq box35051_14_gram107_right_eq box35051_14_gram108_checked box35051_14_gram111_checked

private def box35051_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram106_right.bind (run row35051Orientation.signs 8 0x7062762076a970a9a9809740a695a09560949784706240818490a98060988695a095859340815341803184938193a98354914391809150919031))).map Grid.toRows)
private def box35051_14_gram112_run0 : Option (Grid 11) := box35051_14_gram112_run0Rows.map Grid.ofRows
private theorem box35051_14_gram112_run0_eq : (box35051_14_gram106_right.bind (run row35051Orientation.signs 8 0x7062762076a970a9a9809740a695a09560949784706240818490a98060988695a095859340815341803184938193a98354914391809150919031)) = box35051_14_gram112_run0 := by decide +kernel

private def box35051_14_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram112_run0.bind (run row35051Orientation.signs 8 0x7062762076a970a9a9809740a695a09560949784706240818490a98060988695a0958593408153418031))).map Grid.toRows)
private def box35051_14_gram112_run8 : Option (Grid 11) := box35051_14_gram112_run8Rows.map Grid.ofRows
private theorem box35051_14_gram112_run8_eq : (box35051_14_gram112_run0.bind (run row35051Orientation.signs 8 0x7062762076a970a9a9809740a695a09560949784706240818490a98060988695a0958593408153418031)) = box35051_14_gram112_run8 := by decide +kernel

private def box35051_14_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram112_run8.bind (run row35051Orientation.signs 8 0x7062762076a970a9a9809740a695a09560949784706240818490))).map Grid.toRows)
private def box35051_14_gram112_run16 : Option (Grid 11) := box35051_14_gram112_run16Rows.map Grid.ofRows
private theorem box35051_14_gram112_run16_eq : (box35051_14_gram112_run8.bind (run row35051Orientation.signs 8 0x7062762076a970a9a9809740a695a09560949784706240818490)) = box35051_14_gram112_run16 := by decide +kernel

private def box35051_14_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram112_run16.bind (run row35051Orientation.signs 5 0x7062762076a970a9a980))).map Grid.toRows)
private def box35051_14_gram112_run24 : Option (Grid 11) := box35051_14_gram112_run24Rows.map Grid.ofRows
private theorem box35051_14_gram112_run24_eq : (box35051_14_gram112_run16.bind (run row35051Orientation.signs 5 0x7062762076a970a9a980)) = box35051_14_gram112_run24 := by decide +kernel

private theorem box35051_14_gram112_run : box35051_14_gram106_right.bind (run row35051Orientation.signs 29 0x7062762076a970a9a9809740a695a09560949784706240818490a98060988695a095859340815341803184938193a98354914391809150919031) = box35051_14_gram112_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x7062762076a970a9a9809740a695a09560949784706240818490a98060988695a095859340815341803184938193a98354914391809150919031 box35051_14_gram112_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x7062762076a970a9a9809740a695a09560949784706240818490a98060988695a0958593408153418031 box35051_14_gram112_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x7062762076a970a9a9809740a695a09560949784706240818490 box35051_14_gram112_run16_eq (box35051_14_gram112_run24_eq)))

def box35051_14_gram112 : Tree 11 := .close 29 0x7062762076a970a9a9809740a695a09560949784706240818490a98060988695a095859340815341803184938193a98354914391809150919031
private theorem box35051_14_gram112_checked : box35051_14_gram112.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram112_run (by decide +kernel)

def box35051_14_gram106 : Tree 11 := .split 14 0xa395a983a083a398a395a983a395a983a398a983a398a395a9858593 1 9 (135849301869637) box35051_14_gram107 box35051_14_gram112
private theorem box35051_14_gram106_checked : box35051_14_gram106.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram100_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram106_run box35051_14_gram106_left_eq box35051_14_gram106_right_eq box35051_14_gram107_checked box35051_14_gram112_checked

def box35051_14_gram100 : Tree 11 := .split 0 0x0 5 9 (-76946470733361) box35051_14_gram101 box35051_14_gram106
private theorem box35051_14_gram100_checked : box35051_14_gram100.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram99_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram100_run box35051_14_gram100_left_eq box35051_14_gram100_right_eq box35051_14_gram101_checked box35051_14_gram106_checked

private def box35051_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram99_right.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094859370625491438140818541543190318031603184906195a0658193a653915340819531803160315310a6956195a98585938193804354914391509195319031))).map Grid.toRows)
private def box35051_14_gram113_run0 : Option (Grid 11) := box35051_14_gram113_run0Rows.map Grid.ofRows
private theorem box35051_14_gram113_run0_eq : (box35051_14_gram99_right.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094859370625491438140818541543190318031603184906195a0658193a653915340819531803160315310a6956195a98585938193804354914391509195319031)) = box35051_14_gram113_run0 := by decide +kernel

private def box35051_14_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram113_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094859370625491438140818541543190318031603184906195a0658193a653915340819531803160315310a6956195a985))).map Grid.toRows)
private def box35051_14_gram113_run8 : Option (Grid 11) := box35051_14_gram113_run8Rows.map Grid.ofRows
private theorem box35051_14_gram113_run8_eq : (box35051_14_gram113_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094859370625491438140818541543190318031603184906195a0658193a653915340819531803160315310a6956195a985)) = box35051_14_gram113_run8 := by decide +kernel

private def box35051_14_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram113_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094859370625491438140818541543190318031603184906195a0658193a6539153))).map Grid.toRows)
private def box35051_14_gram113_run16 : Option (Grid 11) := box35051_14_gram113_run16Rows.map Grid.ofRows
private theorem box35051_14_gram113_run16_eq : (box35051_14_gram113_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094859370625491438140818541543190318031603184906195a0658193a6539153)) = box35051_14_gram113_run16 := by decide +kernel

private def box35051_14_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram113_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a985609485937062549143814081854154319031))).map Grid.toRows)
private def box35051_14_gram113_run24 : Option (Grid 11) := box35051_14_gram113_run24Rows.map Grid.ofRows
private theorem box35051_14_gram113_run24_eq : (box35051_14_gram113_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a985609485937062549143814081854154319031)) = box35051_14_gram113_run24 := by decide +kernel

private def box35051_14_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram113_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094))).map Grid.toRows)
private def box35051_14_gram113_run32 : Option (Grid 11) := box35051_14_gram113_run32Rows.map Grid.ofRows
private theorem box35051_14_gram113_run32_eq : (box35051_14_gram113_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094)) = box35051_14_gram113_run32 := by decide +kernel

private def box35051_14_gram113_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram113_run32.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a0958193915386915341))).map Grid.toRows)
private def box35051_14_gram113_run40 : Option (Grid 11) := box35051_14_gram113_run40Rows.map Grid.ofRows
private theorem box35051_14_gram113_run40_eq : (box35051_14_gram113_run32.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a0958193915386915341)) = box35051_14_gram113_run40 := by decide +kernel

private def box35051_14_gram113_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram113_run40.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210))).map Grid.toRows)
private def box35051_14_gram113_run48 : Option (Grid 11) := box35051_14_gram113_run48Rows.map Grid.ofRows
private theorem box35051_14_gram113_run48_eq : (box35051_14_gram113_run40.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210)) = box35051_14_gram113_run48 := by decide +kernel

private def box35051_14_gram113_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram113_run48.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281))).map Grid.toRows)
private def box35051_14_gram113_run56 : Option (Grid 11) := box35051_14_gram113_run56Rows.map Grid.ofRows
private theorem box35051_14_gram113_run56_eq : (box35051_14_gram113_run48.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a395a27443814281)) = box35051_14_gram113_run56 := by decide +kernel

private def box35051_14_gram113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram113_run56.bind (run row35051Orientation.signs 1 0x4320))).map Grid.toRows)
private def box35051_14_gram113_run64 : Option (Grid 11) := box35051_14_gram113_run64Rows.map Grid.ofRows
private theorem box35051_14_gram113_run64_eq : (box35051_14_gram113_run56.bind (run row35051Orientation.signs 1 0x4320)) = box35051_14_gram113_run64 := by decide +kernel

private theorem box35051_14_gram113_run : box35051_14_gram99_right.bind (run row35051Orientation.signs 65 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094859370625491438140818541543190318031603184906195a0658193a653915340819531803160315310a6956195a98585938193804354914391509195319031) = box35051_14_gram113_run64 :=
  run_from_eq row35051Orientation.signs 8 57 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094859370625491438140818541543190318031603184906195a0658193a653915340819531803160315310a6956195a98585938193804354914391509195319031 box35051_14_gram113_run0_eq (run_from_eq row35051Orientation.signs 8 49 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094859370625491438140818541543190318031603184906195a0658193a653915340819531803160315310a6956195a985 box35051_14_gram113_run8_eq (run_from_eq row35051Orientation.signs 8 41 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094859370625491438140818541543190318031603184906195a0658193a6539153 box35051_14_gram113_run16_eq (run_from_eq row35051Orientation.signs 8 33 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a985609485937062549143814081854154319031 box35051_14_gram113_run24_eq (run_from_eq row35051Orientation.signs 8 25 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094 box35051_14_gram113_run32_eq (run_from_eq row35051Orientation.signs 8 17 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a0958193915386915341 box35051_14_gram113_run40_eq (run_from_eq row35051Orientation.signs 8 9 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210 box35051_14_gram113_run48_eq (run_from_eq row35051Orientation.signs 8 1 0x4320321042a732a6a695a395a27443814281 box35051_14_gram113_run56_eq (box35051_14_gram113_run64_eq))))))))

def box35051_14_gram113 : Tree 11 := .close 65 0x4320321042a732a6a695a395a27443814281408182619531a980a480218082303210a39882a742a7a09581939153869153418490a980a48021608740a095a9856094859370625491438140818541543190318031603184906195a0658193a653915340819531803160315310a6956195a98585938193804354914391509195319031
private theorem box35051_14_gram113_checked : box35051_14_gram113.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram99_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram113_run (by decide +kernel)

def box35051_14_gram99 : Tree 11 := .split 0 0x0 1 9 (153516757195466) box35051_14_gram100 box35051_14_gram113
private theorem box35051_14_gram99_checked : box35051_14_gram99.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram99_run box35051_14_gram99_left_eq box35051_14_gram99_right_eq box35051_14_gram100_checked box35051_14_gram113_checked

private def box35051_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram98_right.bind (run row35051Orientation.signs 1 0xa695))).map Grid.toRows)
private def box35051_14_gram114_run0 : Option (Grid 11) := box35051_14_gram114_run0Rows.map Grid.ofRows
private theorem box35051_14_gram114_run0_eq : (box35051_14_gram98_right.bind (run row35051Orientation.signs 1 0xa695)) = box35051_14_gram114_run0 := by decide +kernel

private theorem box35051_14_gram114_run : box35051_14_gram98_right.bind (run row35051Orientation.signs 1 0xa695) = box35051_14_gram114_run0 :=
  box35051_14_gram114_run0_eq

private def box35051_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram114_run0 0 0 1 9 (159423778232045) false).map Grid.toRows)
private def box35051_14_gram114_left : Option (Grid 11) := box35051_14_gram114_leftRows.map Grid.ofRows
private theorem box35051_14_gram114_left_eq : splitChild? row35051Orientation.signs box35051_14_gram114_run0 0 0 1 9 (159423778232045) false = box35051_14_gram114_left := by decide +kernel

private def box35051_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram114_run0 0 0 1 9 (159423778232045) true).map Grid.toRows)
private def box35051_14_gram114_right : Option (Grid 11) := box35051_14_gram114_rightRows.map Grid.ofRows
private theorem box35051_14_gram114_right_eq : splitChild? row35051Orientation.signs box35051_14_gram114_run0 0 0 1 9 (159423778232045) true = box35051_14_gram114_right := by decide +kernel

private theorem box35051_14_gram115_run : box35051_14_gram114_left.bind (run row35051Orientation.signs 0 0x0) = box35051_14_gram114_left :=
  run_from_zero row35051Orientation.signs 0 box35051_14_gram114_left

private def box35051_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram114_left 0 0 5 9 (-27924039717143) false).map Grid.toRows)
private def box35051_14_gram115_left : Option (Grid 11) := box35051_14_gram115_leftRows.map Grid.ofRows
private theorem box35051_14_gram115_left_eq : splitChild? row35051Orientation.signs box35051_14_gram114_left 0 0 5 9 (-27924039717143) false = box35051_14_gram115_left := by decide +kernel

private def box35051_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram114_left 0 0 5 9 (-27924039717143) true).map Grid.toRows)
private def box35051_14_gram115_right : Option (Grid 11) := box35051_14_gram115_rightRows.map Grid.ofRows
private theorem box35051_14_gram115_right_eq : splitChild? row35051Orientation.signs box35051_14_gram114_left 0 0 5 9 (-27924039717143) true = box35051_14_gram115_right := by decide +kernel

private def box35051_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram115_left.bind (run row35051Orientation.signs 8 0xa398a395a983a398a695a395a9835490a398a395a9858593))).map Grid.toRows)
private def box35051_14_gram116_run0 : Option (Grid 11) := box35051_14_gram116_run0Rows.map Grid.ofRows
private theorem box35051_14_gram116_run0_eq : (box35051_14_gram115_left.bind (run row35051Orientation.signs 8 0xa398a395a983a398a695a395a9835490a398a395a9858593)) = box35051_14_gram116_run0 := by decide +kernel

private def box35051_14_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram116_run0.bind (run row35051Orientation.signs 4 0xa398a395a983a398))).map Grid.toRows)
private def box35051_14_gram116_run8 : Option (Grid 11) := box35051_14_gram116_run8Rows.map Grid.ofRows
private theorem box35051_14_gram116_run8_eq : (box35051_14_gram116_run0.bind (run row35051Orientation.signs 4 0xa398a395a983a398)) = box35051_14_gram116_run8 := by decide +kernel

private theorem box35051_14_gram116_run : box35051_14_gram115_left.bind (run row35051Orientation.signs 12 0xa398a395a983a398a695a395a9835490a398a395a9858593) = box35051_14_gram116_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0xa398a395a983a398a695a395a9835490a398a395a9858593 box35051_14_gram116_run0_eq (box35051_14_gram116_run8_eq)

private def box35051_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram116_run8 0 0 1 9 (138802812387927) false).map Grid.toRows)
private def box35051_14_gram116_left : Option (Grid 11) := box35051_14_gram116_leftRows.map Grid.ofRows
private theorem box35051_14_gram116_left_eq : splitChild? row35051Orientation.signs box35051_14_gram116_run8 0 0 1 9 (138802812387927) false = box35051_14_gram116_left := by decide +kernel

private def box35051_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram116_run8 0 0 1 9 (138802812387927) true).map Grid.toRows)
private def box35051_14_gram116_right : Option (Grid 11) := box35051_14_gram116_rightRows.map Grid.ofRows
private theorem box35051_14_gram116_right_eq : splitChild? row35051Orientation.signs box35051_14_gram116_run8 0 0 1 9 (138802812387927) true = box35051_14_gram116_right := by decide +kernel

private def box35051_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram116_left.bind (run row35051Orientation.signs 8 0x706276a1609861a5869571947094a193a653804397a1a981534180314031a398a195a1938193a983549143919031))).map Grid.toRows)
private def box35051_14_gram117_run0 : Option (Grid 11) := box35051_14_gram117_run0Rows.map Grid.ofRows
private theorem box35051_14_gram117_run0_eq : (box35051_14_gram116_left.bind (run row35051Orientation.signs 8 0x706276a1609861a5869571947094a193a653804397a1a981534180314031a398a195a1938193a983549143919031)) = box35051_14_gram117_run0 := by decide +kernel

private def box35051_14_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram117_run0.bind (run row35051Orientation.signs 8 0x706276a1609861a5869571947094a193a653804397a1a981534180314031))).map Grid.toRows)
private def box35051_14_gram117_run8 : Option (Grid 11) := box35051_14_gram117_run8Rows.map Grid.ofRows
private theorem box35051_14_gram117_run8_eq : (box35051_14_gram117_run0.bind (run row35051Orientation.signs 8 0x706276a1609861a5869571947094a193a653804397a1a981534180314031)) = box35051_14_gram117_run8 := by decide +kernel

private def box35051_14_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram117_run8.bind (run row35051Orientation.signs 7 0x706276a1609861a5869571947094))).map Grid.toRows)
private def box35051_14_gram117_run16 : Option (Grid 11) := box35051_14_gram117_run16Rows.map Grid.ofRows
private theorem box35051_14_gram117_run16_eq : (box35051_14_gram117_run8.bind (run row35051Orientation.signs 7 0x706276a1609861a5869571947094)) = box35051_14_gram117_run16 := by decide +kernel

private theorem box35051_14_gram117_run : box35051_14_gram116_left.bind (run row35051Orientation.signs 23 0x706276a1609861a5869571947094a193a653804397a1a981534180314031a398a195a1938193a983549143919031) = box35051_14_gram117_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x706276a1609861a5869571947094a193a653804397a1a981534180314031a398a195a1938193a983549143919031 box35051_14_gram117_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x706276a1609861a5869571947094a193a653804397a1a981534180314031 box35051_14_gram117_run8_eq (box35051_14_gram117_run16_eq))

def box35051_14_gram117 : Tree 11 := .close 23 0x706276a1609861a5869571947094a193a653804397a1a981534180314031a398a195a1938193a983549143919031
private theorem box35051_14_gram117_checked : box35051_14_gram117.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram116_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram117_run (by decide +kernel)

private def box35051_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram116_right.bind (run row35051Orientation.signs 8 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a49784706240818261854184905490a980a480609861a58695a08140818541803184905490a095a1938193a983a083804343919031))).map Grid.toRows)
private def box35051_14_gram118_run0 : Option (Grid 11) := box35051_14_gram118_run0Rows.map Grid.ofRows
private theorem box35051_14_gram118_run0_eq : (box35051_14_gram116_right.bind (run row35051Orientation.signs 8 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a49784706240818261854184905490a980a480609861a58695a08140818541803184905490a095a1938193a983a083804343919031)) = box35051_14_gram118_run0 := by decide +kernel

private def box35051_14_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram118_run0.bind (run row35051Orientation.signs 8 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a49784706240818261854184905490a980a480609861a58695a08140818541803184905490))).map Grid.toRows)
private def box35051_14_gram118_run8 : Option (Grid 11) := box35051_14_gram118_run8Rows.map Grid.ofRows
private theorem box35051_14_gram118_run8_eq : (box35051_14_gram118_run0.bind (run row35051Orientation.signs 8 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a49784706240818261854184905490a980a480609861a58695a08140818541803184905490)) = box35051_14_gram118_run8 := by decide +kernel

private def box35051_14_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram118_run8.bind (run row35051Orientation.signs 8 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a49784706240818261854184905490a980a4806098))).map Grid.toRows)
private def box35051_14_gram118_run16 : Option (Grid 11) := box35051_14_gram118_run16Rows.map Grid.ofRows
private theorem box35051_14_gram118_run16_eq : (box35051_14_gram118_run8.bind (run row35051Orientation.signs 8 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a49784706240818261854184905490a980a4806098)) = box35051_14_gram118_run16 := by decide +kernel

private def box35051_14_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram118_run16.bind (run row35051Orientation.signs 8 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a497847062))).map Grid.toRows)
private def box35051_14_gram118_run24 : Option (Grid 11) := box35051_14_gram118_run24Rows.map Grid.ofRows
private theorem box35051_14_gram118_run24_eq : (box35051_14_gram118_run16.bind (run row35051Orientation.signs 8 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a497847062)) = box35051_14_gram118_run24 := by decide +kernel

private def box35051_14_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram118_run24.bind (run row35051Orientation.signs 8 0x7062704242818261218076a970a9609882a742a7a29661a58695))).map Grid.toRows)
private def box35051_14_gram118_run32 : Option (Grid 11) := box35051_14_gram118_run32Rows.map Grid.ofRows
private theorem box35051_14_gram118_run32_eq : (box35051_14_gram118_run24.bind (run row35051Orientation.signs 8 0x7062704242818261218076a970a9609882a742a7a29661a58695)) = box35051_14_gram118_run32 := by decide +kernel

private def box35051_14_gram118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram118_run32.bind (run row35051Orientation.signs 5 0x70627042428182612180))).map Grid.toRows)
private def box35051_14_gram118_run40 : Option (Grid 11) := box35051_14_gram118_run40Rows.map Grid.ofRows
private theorem box35051_14_gram118_run40_eq : (box35051_14_gram118_run32.bind (run row35051Orientation.signs 5 0x70627042428182612180)) = box35051_14_gram118_run40 := by decide +kernel

private theorem box35051_14_gram118_run : box35051_14_gram116_right.bind (run row35051Orientation.signs 45 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a49784706240818261854184905490a980a480609861a58695a08140818541803184905490a095a1938193a983a083804343919031) = box35051_14_gram118_run40 :=
  run_from_eq row35051Orientation.signs 8 37 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a49784706240818261854184905490a980a480609861a58695a08140818541803184905490a095a1938193a983a083804343919031 box35051_14_gram118_run0_eq (run_from_eq row35051Orientation.signs 8 29 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a49784706240818261854184905490a980a480609861a58695a08140818541803184905490 box35051_14_gram118_run8_eq (run_from_eq row35051Orientation.signs 8 21 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a49784706240818261854184905490a980a4806098 box35051_14_gram118_run16_eq (run_from_eq row35051Orientation.signs 8 13 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a497847062 box35051_14_gram118_run24_eq (run_from_eq row35051Orientation.signs 8 5 0x7062704242818261218076a970a9609882a742a7a29661a58695 box35051_14_gram118_run32_eq (box35051_14_gram118_run40_eq)))))

def box35051_14_gram118 : Tree 11 := .close 45 0x7062704242818261218076a970a9609882a742a7a29661a58695a193a65397408740a39870a49784706240818261854184905490a980a480609861a58695a08140818541803184905490a095a1938193a983a083804343919031
private theorem box35051_14_gram118_checked : box35051_14_gram118.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram116_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram118_run (by decide +kernel)

def box35051_14_gram116 : Tree 11 := .split 12 0xa398a395a983a398a695a395a9835490a398a395a9858593 1 9 (138802812387927) box35051_14_gram117 box35051_14_gram118
private theorem box35051_14_gram116_checked : box35051_14_gram116.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram115_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram116_run box35051_14_gram116_left_eq box35051_14_gram116_right_eq box35051_14_gram117_checked box35051_14_gram118_checked

private def box35051_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram115_right.bind (run row35051Orientation.signs 2 0x95315396))).map Grid.toRows)
private def box35051_14_gram119_run0 : Option (Grid 11) := box35051_14_gram119_run0Rows.map Grid.ofRows
private theorem box35051_14_gram119_run0_eq : (box35051_14_gram115_right.bind (run row35051Orientation.signs 2 0x95315396)) = box35051_14_gram119_run0 := by decide +kernel

private theorem box35051_14_gram119_run : box35051_14_gram115_right.bind (run row35051Orientation.signs 2 0x95315396) = box35051_14_gram119_run0 :=
  box35051_14_gram119_run0_eq

def box35051_14_gram119 : Tree 11 := .close 2 0x95315396
private theorem box35051_14_gram119_checked : box35051_14_gram119.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram115_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram119_run (by decide +kernel)

def box35051_14_gram115 : Tree 11 := .split 0 0x0 5 9 (-27924039717143) box35051_14_gram116 box35051_14_gram119
private theorem box35051_14_gram115_checked : box35051_14_gram115.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box35051_14_gram115_run box35051_14_gram115_left_eq box35051_14_gram115_right_eq box35051_14_gram116_checked box35051_14_gram119_checked

private def box35051_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram114_right.bind (run row35051Orientation.signs 8 0x8490408180316031819361934391809150919031))).map Grid.toRows)
private def box35051_14_gram120_run0 : Option (Grid 11) := box35051_14_gram120_run0Rows.map Grid.ofRows
private theorem box35051_14_gram120_run0_eq : (box35051_14_gram114_right.bind (run row35051Orientation.signs 8 0x8490408180316031819361934391809150919031)) = box35051_14_gram120_run0 := by decide +kernel

private def box35051_14_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram120_run0.bind (run row35051Orientation.signs 2 0x84904081))).map Grid.toRows)
private def box35051_14_gram120_run8 : Option (Grid 11) := box35051_14_gram120_run8Rows.map Grid.ofRows
private theorem box35051_14_gram120_run8_eq : (box35051_14_gram120_run0.bind (run row35051Orientation.signs 2 0x84904081)) = box35051_14_gram120_run8 := by decide +kernel

private theorem box35051_14_gram120_run : box35051_14_gram114_right.bind (run row35051Orientation.signs 10 0x8490408180316031819361934391809150919031) = box35051_14_gram120_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x8490408180316031819361934391809150919031 box35051_14_gram120_run0_eq (box35051_14_gram120_run8_eq)

private def box35051_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram120_run8 0 0 5 9 (-27924039717143) false).map Grid.toRows)
private def box35051_14_gram120_left : Option (Grid 11) := box35051_14_gram120_leftRows.map Grid.ofRows
private theorem box35051_14_gram120_left_eq : splitChild? row35051Orientation.signs box35051_14_gram120_run8 0 0 5 9 (-27924039717143) false = box35051_14_gram120_left := by decide +kernel

private def box35051_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_14_gram120_run8 0 0 5 9 (-27924039717143) true).map Grid.toRows)
private def box35051_14_gram120_right : Option (Grid 11) := box35051_14_gram120_rightRows.map Grid.ofRows
private theorem box35051_14_gram120_right_eq : splitChild? row35051Orientation.signs box35051_14_gram120_run8 0 0 5 9 (-27924039717143) true = box35051_14_gram120_right := by decide +kernel

private def box35051_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram120_left.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983a0839031a39891a5a395a095a193a983a398a395a983a398a39570626031a9806195a095a985a0658593509185415490))).map Grid.toRows)
private def box35051_14_gram121_run0 : Option (Grid 11) := box35051_14_gram121_run0Rows.map Grid.ofRows
private theorem box35051_14_gram121_run0_eq : (box35051_14_gram120_left.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983a0839031a39891a5a395a095a193a983a398a395a983a398a39570626031a9806195a095a985a0658593509185415490)) = box35051_14_gram121_run0 := by decide +kernel

private def box35051_14_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram121_run0.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983a0839031a39891a5a395a095a193a983a398a395a983a398a39570626031a980))).map Grid.toRows)
private def box35051_14_gram121_run8 : Option (Grid 11) := box35051_14_gram121_run8Rows.map Grid.ofRows
private theorem box35051_14_gram121_run8_eq : (box35051_14_gram121_run0.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983a0839031a39891a5a395a095a193a983a398a395a983a398a39570626031a980)) = box35051_14_gram121_run8 := by decide +kernel

private def box35051_14_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram121_run8.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983a0839031a39891a5a395a095a193a983))).map Grid.toRows)
private def box35051_14_gram121_run16 : Option (Grid 11) := box35051_14_gram121_run16Rows.map Grid.ofRows
private theorem box35051_14_gram121_run16_eq : (box35051_14_gram121_run8.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983a0839031a39891a5a395a095a193a983)) = box35051_14_gram121_run16 := by decide +kernel

private def box35051_14_gram121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram121_run16.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983))).map Grid.toRows)
private def box35051_14_gram121_run24 : Option (Grid 11) := box35051_14_gram121_run24Rows.map Grid.ofRows
private theorem box35051_14_gram121_run24_eq : (box35051_14_gram121_run16.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983)) = box35051_14_gram121_run24 := by decide +kernel

private def box35051_14_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram121_run24.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a08340819031))).map Grid.toRows)
private def box35051_14_gram121_run32 : Option (Grid 11) := box35051_14_gram121_run32Rows.map Grid.ofRows
private theorem box35051_14_gram121_run32_eq : (box35051_14_gram121_run24.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a08340819031)) = box35051_14_gram121_run32 := by decide +kernel

private def box35051_14_gram121_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram121_run32.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a4))).map Grid.toRows)
private def box35051_14_gram121_run40 : Option (Grid 11) := box35051_14_gram121_run40Rows.map Grid.ofRows
private theorem box35051_14_gram121_run40_eq : (box35051_14_gram121_run32.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a4)) = box35051_14_gram121_run40 := by decide +kernel

private def box35051_14_gram121_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram121_run40.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a0934381408190318031))).map Grid.toRows)
private def box35051_14_gram121_run48 : Option (Grid 11) := box35051_14_gram121_run48Rows.map Grid.ofRows
private theorem box35051_14_gram121_run48_eq : (box35051_14_gram121_run40.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a0934381408190318031)) = box35051_14_gram121_run48 := by decide +kernel

private def box35051_14_gram121_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram121_run48.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a46094))).map Grid.toRows)
private def box35051_14_gram121_run56 : Option (Grid 11) := box35051_14_gram121_run56Rows.map Grid.ofRows
private theorem box35051_14_gram121_run56_eq : (box35051_14_gram121_run48.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a46094)) = box35051_14_gram121_run56 := by decide +kernel

private def box35051_14_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram121_run56.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a480428021608740))).map Grid.toRows)
private def box35051_14_gram121_run64 : Option (Grid 11) := box35051_14_gram121_run64Rows.map Grid.ofRows
private theorem box35051_14_gram121_run64_eq : (box35051_14_gram121_run56.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a480428021608740)) = box35051_14_gram121_run64 := by decide +kernel

private def box35051_14_gram121_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram121_run64.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a2748193))).map Grid.toRows)
private def box35051_14_gram121_run72 : Option (Grid 11) := box35051_14_gram121_run72Rows.map Grid.ofRows
private theorem box35051_14_gram121_run72_eq : (box35051_14_gram121_run64.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280218032408230321082a742a7a2748193)) = box35051_14_gram121_run72 := by decide +kernel

private def box35051_14_gram121_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram121_run72.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280))).map Grid.toRows)
private def box35051_14_gram121_run80 : Option (Grid 11) := box35051_14_gram121_run80Rows.map Grid.ofRows
private theorem box35051_14_gram121_run80_eq : (box35051_14_gram121_run72.bind (run row35051Orientation.signs 8 0x21a5a274a193526342632163613232614280)) = box35051_14_gram121_run80 := by decide +kernel

private def box35051_14_gram121_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram121_run80.bind (run row35051Orientation.signs 1 0x21a5))).map Grid.toRows)
private def box35051_14_gram121_run88 : Option (Grid 11) := box35051_14_gram121_run88Rows.map Grid.ofRows
private theorem box35051_14_gram121_run88_eq : (box35051_14_gram121_run80.bind (run row35051Orientation.signs 1 0x21a5)) = box35051_14_gram121_run88 := by decide +kernel

private theorem box35051_14_gram121_run : box35051_14_gram120_left.bind (run row35051Orientation.signs 89 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983a0839031a39891a5a395a095a193a983a398a395a983a398a39570626031a9806195a095a985a0658593509185415490) = box35051_14_gram121_run88 :=
  run_from_eq row35051Orientation.signs 8 81 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983a0839031a39891a5a395a095a193a983a398a395a983a398a39570626031a9806195a095a985a0658593509185415490 box35051_14_gram121_run0_eq (run_from_eq row35051Orientation.signs 8 73 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983a0839031a39891a5a395a095a193a983a398a395a983a398a39570626031a980 box35051_14_gram121_run8_eq (run_from_eq row35051Orientation.signs 8 65 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983a0839031a39891a5a395a095a193a983 box35051_14_gram121_run16_eq (run_from_eq row35051Orientation.signs 8 57 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983 box35051_14_gram121_run24_eq (run_from_eq row35051Orientation.signs 8 49 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a08340819031 box35051_14_gram121_run32_eq (run_from_eq row35051Orientation.signs 8 41 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a4 box35051_14_gram121_run40_eq (run_from_eq row35051Orientation.signs 8 33 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a0934381408190318031 box35051_14_gram121_run48_eq (run_from_eq row35051Orientation.signs 8 25 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a46094 box35051_14_gram121_run56_eq (run_from_eq row35051Orientation.signs 8 17 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a480428021608740 box35051_14_gram121_run64_eq (run_from_eq row35051Orientation.signs 8 9 0x21a5a274a193526342632163613232614280218032408230321082a742a7a2748193 box35051_14_gram121_run72_eq (run_from_eq row35051Orientation.signs 8 1 0x21a5a274a193526342632163613232614280 box35051_14_gram121_run80_eq (box35051_14_gram121_run88_eq)))))))))))

def box35051_14_gram121 : Tree 11 := .close 89 0x21a5a274a193526342632163613232614280218032408230321082a742a7a27481934381408180318490a4804280216087408230321082a742a791a5649570a460946493a1938193a09343814081903180318490a980a48021608740a39891a570a46094a1938193a093a983a0834081903180318490a480a39891a5a1938193a983a0839031a39891a5a395a095a193a983a398a395a983a398a39570626031a9806195a095a985a0658593509185415490
private theorem box35051_14_gram121_checked : box35051_14_gram121.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram120_left = true :=
  Tree.checkToFrom_close_eq box35051_14_gram121_run (by decide +kernel)

private def box35051_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram120_right.bind (run row35051Orientation.signs 8 0x842042a7a2744281826182a0a480215052108695a095a985859350315396))).map Grid.toRows)
private def box35051_14_gram122_run0 : Option (Grid 11) := box35051_14_gram122_run0Rows.map Grid.ofRows
private theorem box35051_14_gram122_run0_eq : (box35051_14_gram120_right.bind (run row35051Orientation.signs 8 0x842042a7a2744281826182a0a480215052108695a095a985859350315396)) = box35051_14_gram122_run0 := by decide +kernel

private def box35051_14_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_14_gram122_run0.bind (run row35051Orientation.signs 7 0x842042a7a2744281826182a0a480))).map Grid.toRows)
private def box35051_14_gram122_run8 : Option (Grid 11) := box35051_14_gram122_run8Rows.map Grid.ofRows
private theorem box35051_14_gram122_run8_eq : (box35051_14_gram122_run0.bind (run row35051Orientation.signs 7 0x842042a7a2744281826182a0a480)) = box35051_14_gram122_run8 := by decide +kernel

private theorem box35051_14_gram122_run : box35051_14_gram120_right.bind (run row35051Orientation.signs 15 0x842042a7a2744281826182a0a480215052108695a095a985859350315396) = box35051_14_gram122_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x842042a7a2744281826182a0a480215052108695a095a985859350315396 box35051_14_gram122_run0_eq (box35051_14_gram122_run8_eq)

def box35051_14_gram122 : Tree 11 := .close 15 0x842042a7a2744281826182a0a480215052108695a095a985859350315396
private theorem box35051_14_gram122_checked : box35051_14_gram122.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram120_right = true :=
  Tree.checkToFrom_close_eq box35051_14_gram122_run (by decide +kernel)

def box35051_14_gram120 : Tree 11 := .split 10 0x8490408180316031819361934391809150919031 5 9 (-27924039717143) box35051_14_gram121 box35051_14_gram122
private theorem box35051_14_gram120_checked : box35051_14_gram120.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram114_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram120_run box35051_14_gram120_left_eq box35051_14_gram120_right_eq box35051_14_gram121_checked box35051_14_gram122_checked

def box35051_14_gram114 : Tree 11 := .split 1 0xa695 1 9 (159423778232045) box35051_14_gram115 box35051_14_gram120
private theorem box35051_14_gram114_checked : box35051_14_gram114.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram98_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram114_run box35051_14_gram114_left_eq box35051_14_gram114_right_eq box35051_14_gram115_checked box35051_14_gram120_checked

def box35051_14_gram98 : Tree 11 := .split 1 0x7194 5 9 (-52435255225252) box35051_14_gram99 box35051_14_gram114
private theorem box35051_14_gram98_checked : box35051_14_gram98.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram98_run box35051_14_gram98_left_eq box35051_14_gram98_right_eq box35051_14_gram99_checked box35051_14_gram114_checked

def box35051_14_gram72 : Tree 11 := .split 0 0x0 1 9 (118181846543809) box35051_14_gram73 box35051_14_gram98
private theorem box35051_14_gram72_checked : box35051_14_gram72.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_14_gram72_run box35051_14_gram72_left_eq box35051_14_gram72_right_eq box35051_14_gram73_checked box35051_14_gram98_checked

def box35051_14_gram0 : Tree 11 := .split 8 0x21303210213032102130321021305263 5 9 (-101457686241470) box35051_14_gram1 box35051_14_gram72
private theorem box35051_14_gram0_checked : box35051_14_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_14_start = true :=
  Tree.checkToFrom_split_eq box35051_14_gram0_run box35051_14_gram0_left_eq box35051_14_gram0_right_eq box35051_14_gram1_checked box35051_14_gram72_checked

def box35051_14 : CoherenceTree 11 := .box box35051_14_gram0

theorem box35051_14_checked : box35051_14.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (200235844854287, 200665709920282) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (200235844854287, 200665709920282)) (t := box35051_14_gram0)
    box35051_14_start_eq box35051_14_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
