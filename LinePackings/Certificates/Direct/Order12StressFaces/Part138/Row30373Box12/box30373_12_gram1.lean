module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.Bounds

/-! # Gram checks for row 30373 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram0_left.bind (run row30373Orientation.signs 1 0x7093))).map Grid.toRows)
private def box30373_12_gram1_run0 : Option (Grid 12) := box30373_12_gram1_run0Rows.map Grid.ofRows
private theorem box30373_12_gram1_run0_eq : (box30373_12_gram0_left.bind (run row30373Orientation.signs 1 0x7093)) = box30373_12_gram1_run0 := by decide +kernel

private theorem box30373_12_gram1_run : box30373_12_gram0_left.bind (run row30373Orientation.signs 1 0x7093) = box30373_12_gram1_run0 :=
  box30373_12_gram1_run0_eq

private def box30373_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram1_run0 0 0 0 5 (73703363075919) false).map Grid.toRows)
private def box30373_12_gram1_left : Option (Grid 12) := box30373_12_gram1_leftRows.map Grid.ofRows
private theorem box30373_12_gram1_left_eq : splitChild? row30373Orientation.signs box30373_12_gram1_run0 0 0 0 5 (73703363075919) false = box30373_12_gram1_left := by decide +kernel

private def box30373_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram1_run0 0 0 0 5 (73703363075919) true).map Grid.toRows)
private def box30373_12_gram1_right : Option (Grid 12) := box30373_12_gram1_rightRows.map Grid.ofRows
private theorem box30373_12_gram1_right_eq : splitChild? row30373Orientation.signs box30373_12_gram1_run0 0 0 0 5 (73703363075919) true = box30373_12_gram1_right := by decide +kernel

private def box30373_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram1_left.bind (run row30373Orientation.signs 2 0x72307053))).map Grid.toRows)
private def box30373_12_gram2_run0 : Option (Grid 12) := box30373_12_gram2_run0Rows.map Grid.ofRows
private theorem box30373_12_gram2_run0_eq : (box30373_12_gram1_left.bind (run row30373Orientation.signs 2 0x72307053)) = box30373_12_gram2_run0 := by decide +kernel

private theorem box30373_12_gram2_run : box30373_12_gram1_left.bind (run row30373Orientation.signs 2 0x72307053) = box30373_12_gram2_run0 :=
  box30373_12_gram2_run0_eq

def box30373_12_gram2 : Tree 12 := .close 2 0x72307053
private theorem box30373_12_gram2_checked : box30373_12_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram2_run (by decide +kernel)

private def box30373_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram1_right.bind (run row30373Orientation.signs 9 0x821092b72150509395839870807390537053))).map Grid.toRows)
private def box30373_12_gram3_run0 : Option (Grid 12) := box30373_12_gram3_run0Rows.map Grid.ofRows
private theorem box30373_12_gram3_run0_eq : (box30373_12_gram1_right.bind (run row30373Orientation.signs 9 0x821092b72150509395839870807390537053)) = box30373_12_gram3_run0 := by decide +kernel

private theorem box30373_12_gram3_run : box30373_12_gram1_right.bind (run row30373Orientation.signs 9 0x821092b72150509395839870807390537053) = box30373_12_gram3_run0 :=
  box30373_12_gram3_run0_eq

private def box30373_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram3_run0 0 0 0 9 (99961546438663) false).map Grid.toRows)
private def box30373_12_gram3_left : Option (Grid 12) := box30373_12_gram3_leftRows.map Grid.ofRows
private theorem box30373_12_gram3_left_eq : splitChild? row30373Orientation.signs box30373_12_gram3_run0 0 0 0 9 (99961546438663) false = box30373_12_gram3_left := by decide +kernel

private def box30373_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram3_run0 0 0 0 9 (99961546438663) true).map Grid.toRows)
private def box30373_12_gram3_right : Option (Grid 12) := box30373_12_gram3_rightRows.map Grid.ofRows
private theorem box30373_12_gram3_right_eq : splitChild? row30373Orientation.signs box30373_12_gram3_run0 0 0 0 9 (99961546438663) true = box30373_12_gram3_right := by decide +kernel

private def box30373_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram3_left.bind (run row30373Orientation.signs 32 0x5093958398b0b062b29760b5b062b58092b7b297b097728597839853825365b2b062953292303210b597b29797838073985360729250315021509530723070935093319091209210))).map Grid.toRows)
private def box30373_12_gram4_run0 : Option (Grid 12) := box30373_12_gram4_run0Rows.map Grid.ofRows
private theorem box30373_12_gram4_run0_eq : (box30373_12_gram3_left.bind (run row30373Orientation.signs 32 0x5093958398b0b062b29760b5b062b58092b7b297b097728597839853825365b2b062953292303210b597b29797838073985360729250315021509530723070935093319091209210)) = box30373_12_gram4_run0 := by decide +kernel

private def box30373_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram4_run0.bind (run row30373Orientation.signs 4 0x5093958398b0b062))).map Grid.toRows)
private def box30373_12_gram4_run32 : Option (Grid 12) := box30373_12_gram4_run32Rows.map Grid.ofRows
private theorem box30373_12_gram4_run32_eq : (box30373_12_gram4_run0.bind (run row30373Orientation.signs 4 0x5093958398b0b062)) = box30373_12_gram4_run32 := by decide +kernel

private theorem box30373_12_gram4_run : box30373_12_gram3_left.bind (run row30373Orientation.signs 36 0x5093958398b0b062b29760b5b062b58092b7b297b097728597839853825365b2b062953292303210b597b29797838073985360729250315021509530723070935093319091209210) = box30373_12_gram4_run32 :=
  run_from_eq row30373Orientation.signs 32 4 0x5093958398b0b062b29760b5b062b58092b7b297b097728597839853825365b2b062953292303210b597b29797838073985360729250315021509530723070935093319091209210 box30373_12_gram4_run0_eq (box30373_12_gram4_run32_eq)

def box30373_12_gram4 : Tree 12 := .close 36 0x5093958398b0b062b29760b5b062b58092b7b297b097728597839853825365b2b062953292303210b597b29797838073985360729250315021509530723070935093319091209210
private theorem box30373_12_gram4_checked : box30373_12_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram4_run (by decide +kernel)

private def box30373_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram3_right.bind (run row30373Orientation.signs 2 0x91809210))).map Grid.toRows)
private def box30373_12_gram5_run0 : Option (Grid 12) := box30373_12_gram5_run0Rows.map Grid.ofRows
private theorem box30373_12_gram5_run0_eq : (box30373_12_gram3_right.bind (run row30373Orientation.signs 2 0x91809210)) = box30373_12_gram5_run0 := by decide +kernel

private theorem box30373_12_gram5_run : box30373_12_gram3_right.bind (run row30373Orientation.signs 2 0x91809210) = box30373_12_gram5_run0 :=
  box30373_12_gram5_run0_eq

private def box30373_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram5_run0 0 0 0 5 (97146826149100) false).map Grid.toRows)
private def box30373_12_gram5_left : Option (Grid 12) := box30373_12_gram5_leftRows.map Grid.ofRows
private theorem box30373_12_gram5_left_eq : splitChild? row30373Orientation.signs box30373_12_gram5_run0 0 0 0 5 (97146826149100) false = box30373_12_gram5_left := by decide +kernel

private def box30373_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram5_run0 0 0 0 5 (97146826149100) true).map Grid.toRows)
private def box30373_12_gram5_right : Option (Grid 12) := box30373_12_gram5_rightRows.map Grid.ofRows
private theorem box30373_12_gram5_right_eq : splitChild? row30373Orientation.signs box30373_12_gram5_run0 0 0 0 5 (97146826149100) true = box30373_12_gram5_right := by decide +kernel

private def box30373_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram5_left.bind (run row30373Orientation.signs 32 0x92b7b297b097b062b78060b5b062b58060b5b062b58060b5b062a081b5808150b297b09760b580736582b172b0627032b58092b7b297b0977285978380739853825386b2b06295327032923071303120321092b7b2974051549092303120321060724051549031503120841092b77285825331524051549032503210b19770534051549031909150315021509530))).map Grid.toRows)
private def box30373_12_gram6_run0 : Option (Grid 12) := box30373_12_gram6_run0Rows.map Grid.ofRows
private theorem box30373_12_gram6_run0_eq : (box30373_12_gram5_left.bind (run row30373Orientation.signs 32 0x92b7b297b097b062b78060b5b062b58060b5b062b58060b5b062a081b5808150b297b09760b580736582b172b0627032b58092b7b297b0977285978380739853825386b2b06295327032923071303120321092b7b2974051549092303120321060724051549031503120841092b77285825331524051549032503210b19770534051549031909150315021509530)) = box30373_12_gram6_run0 := by decide +kernel

private def box30373_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram6_run0.bind (run row30373Orientation.signs 32 0x92b7b297b097b062b78060b5b062b58060b5b062b58060b5b062a081b5808150b297b09760b580736582b172b0627032b58092b7b297b0977285978380739853825386b2b0629532703292307130))).map Grid.toRows)
private def box30373_12_gram6_run32 : Option (Grid 12) := box30373_12_gram6_run32Rows.map Grid.ofRows
private theorem box30373_12_gram6_run32_eq : (box30373_12_gram6_run0.bind (run row30373Orientation.signs 32 0x92b7b297b097b062b78060b5b062b58060b5b062b58060b5b062a081b5808150b297b09760b580736582b172b0627032b58092b7b297b0977285978380739853825386b2b0629532703292307130)) = box30373_12_gram6_run32 := by decide +kernel

private def box30373_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram6_run32.bind (run row30373Orientation.signs 7 0x92b7b297b097b062b78060b5b062))).map Grid.toRows)
private def box30373_12_gram6_run64 : Option (Grid 12) := box30373_12_gram6_run64Rows.map Grid.ofRows
private theorem box30373_12_gram6_run64_eq : (box30373_12_gram6_run32.bind (run row30373Orientation.signs 7 0x92b7b297b097b062b78060b5b062)) = box30373_12_gram6_run64 := by decide +kernel

private theorem box30373_12_gram6_run : box30373_12_gram5_left.bind (run row30373Orientation.signs 71 0x92b7b297b097b062b78060b5b062b58060b5b062b58060b5b062a081b5808150b297b09760b580736582b172b0627032b58092b7b297b0977285978380739853825386b2b06295327032923071303120321092b7b2974051549092303120321060724051549031503120841092b77285825331524051549032503210b19770534051549031909150315021509530) = box30373_12_gram6_run64 :=
  run_from_eq row30373Orientation.signs 32 39 0x92b7b297b097b062b78060b5b062b58060b5b062b58060b5b062a081b5808150b297b09760b580736582b172b0627032b58092b7b297b0977285978380739853825386b2b06295327032923071303120321092b7b2974051549092303120321060724051549031503120841092b77285825331524051549032503210b19770534051549031909150315021509530 box30373_12_gram6_run0_eq (run_from_eq row30373Orientation.signs 32 7 0x92b7b297b097b062b78060b5b062b58060b5b062b58060b5b062a081b5808150b297b09760b580736582b172b0627032b58092b7b297b0977285978380739853825386b2b0629532703292307130 box30373_12_gram6_run32_eq (box30373_12_gram6_run64_eq))

private def box30373_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram6_run64 0 0 0 9 (113593616209467) false).map Grid.toRows)
private def box30373_12_gram6_left : Option (Grid 12) := box30373_12_gram6_leftRows.map Grid.ofRows
private theorem box30373_12_gram6_left_eq : splitChild? row30373Orientation.signs box30373_12_gram6_run64 0 0 0 9 (113593616209467) false = box30373_12_gram6_left := by decide +kernel

private def box30373_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram6_run64 0 0 0 9 (113593616209467) true).map Grid.toRows)
private def box30373_12_gram6_right : Option (Grid 12) := box30373_12_gram6_rightRows.map Grid.ofRows
private theorem box30373_12_gram6_right_eq : splitChild? row30373Orientation.signs box30373_12_gram6_run64 0 0 0 9 (113593616209467) true = box30373_12_gram6_right := by decide +kernel

private def box30373_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram6_left.bind (run row30373Orientation.signs 32 0xb785b5a3b583a573b7a2b3a2a372ba62a53232a1a271a180a870a3203120321021a7b297a2b6b395a19471a2ba72a972a372a172a072ba62a081a871b780b58092b7b297b097a2b6a19471a2ba72a972ba62b062b78092b7b297b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba80b78092b7b297b097a2b6a084b0628490ba80b78092b7b297b097a08497839853b0629532405184905490b78092309130))).map Grid.toRows)
private def box30373_12_gram7_run0 : Option (Grid 12) := box30373_12_gram7_run0Rows.map Grid.ofRows
private theorem box30373_12_gram7_run0_eq : (box30373_12_gram6_left.bind (run row30373Orientation.signs 32 0xb785b5a3b583a573b7a2b3a2a372ba62a53232a1a271a180a870a3203120321021a7b297a2b6b395a19471a2ba72a972a372a172a072ba62a081a871b780b58092b7b297b097a2b6a19471a2ba72a972ba62b062b78092b7b297b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba80b78092b7b297b097a2b6a084b0628490ba80b78092b7b297b097a08497839853b0629532405184905490b78092309130)) = box30373_12_gram7_run0 := by decide +kernel

private def box30373_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram7_run0.bind (run row30373Orientation.signs 32 0xb785b5a3b583a573b7a2b3a2a372ba62a53232a1a271a180a870a3203120321021a7b297a2b6b395a19471a2ba72a972a372a172a072ba62a081a871b780b58092b7b297b097a2b6a19471a2ba72a972ba62b062b78092b7b297b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba72ba62b062))).map Grid.toRows)
private def box30373_12_gram7_run32 : Option (Grid 12) := box30373_12_gram7_run32Rows.map Grid.ofRows
private theorem box30373_12_gram7_run32_eq : (box30373_12_gram7_run0.bind (run row30373Orientation.signs 32 0xb785b5a3b583a573b7a2b3a2a372ba62a53232a1a271a180a870a3203120321021a7b297a2b6b395a19471a2ba72a972a372a172a072ba62a081a871b780b58092b7b297b097a2b6a19471a2ba72a972ba62b062b78092b7b297b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba72ba62b062)) = box30373_12_gram7_run32 := by decide +kernel

private def box30373_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram7_run32.bind (run row30373Orientation.signs 32 0xb785b5a3b583a573b7a2b3a2a372ba62a53232a1a271a180a870a3203120321021a7b297a2b6b395a19471a2ba72a972a372a172a072ba62a081a871b780b58092b7b297b097a2b6))).map Grid.toRows)
private def box30373_12_gram7_run64 : Option (Grid 12) := box30373_12_gram7_run64Rows.map Grid.ofRows
private theorem box30373_12_gram7_run64_eq : (box30373_12_gram7_run32.bind (run row30373Orientation.signs 32 0xb785b5a3b583a573b7a2b3a2a372ba62a53232a1a271a180a870a3203120321021a7b297a2b6b395a19471a2ba72a972a372a172a072ba62a081a871b780b58092b7b297b097a2b6)) = box30373_12_gram7_run64 := by decide +kernel

private def box30373_12_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram7_run64.bind (run row30373Orientation.signs 4 0xb785b5a3b583a573))).map Grid.toRows)
private def box30373_12_gram7_run96 : Option (Grid 12) := box30373_12_gram7_run96Rows.map Grid.ofRows
private theorem box30373_12_gram7_run96_eq : (box30373_12_gram7_run64.bind (run row30373Orientation.signs 4 0xb785b5a3b583a573)) = box30373_12_gram7_run96 := by decide +kernel

private theorem box30373_12_gram7_run : box30373_12_gram6_left.bind (run row30373Orientation.signs 100 0xb785b5a3b583a573b7a2b3a2a372ba62a53232a1a271a180a870a3203120321021a7b297a2b6b395a19471a2ba72a972a372a172a072ba62a081a871b780b58092b7b297b097a2b6a19471a2ba72a972ba62b062b78092b7b297b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba80b78092b7b297b097a2b6a084b0628490ba80b78092b7b297b097a08497839853b0629532405184905490b78092309130) = box30373_12_gram7_run96 :=
  run_from_eq row30373Orientation.signs 32 68 0xb785b5a3b583a573b7a2b3a2a372ba62a53232a1a271a180a870a3203120321021a7b297a2b6b395a19471a2ba72a972a372a172a072ba62a081a871b780b58092b7b297b097a2b6a19471a2ba72a972ba62b062b78092b7b297b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba80b78092b7b297b097a2b6a084b0628490ba80b78092b7b297b097a08497839853b0629532405184905490b78092309130 box30373_12_gram7_run0_eq (run_from_eq row30373Orientation.signs 32 36 0xb785b5a3b583a573b7a2b3a2a372ba62a53232a1a271a180a870a3203120321021a7b297a2b6b395a19471a2ba72a972a372a172a072ba62a081a871b780b58092b7b297b097a2b6a19471a2ba72a972ba62b062b78092b7b297b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba72ba62b062 box30373_12_gram7_run32_eq (run_from_eq row30373Orientation.signs 32 4 0xb785b5a3b583a573b7a2b3a2a372ba62a53232a1a271a180a870a3203120321021a7b297a2b6b395a19471a2ba72a972a372a172a072ba62a081a871b780b58092b7b297b097a2b6 box30373_12_gram7_run64_eq (box30373_12_gram7_run96_eq)))

def box30373_12_gram7 : Tree 12 := .close 100 0xb785b5a3b583a573b7a2b3a2a372ba62a53232a1a271a180a870a3203120321021a7b297a2b6b395a19471a2ba72a972a372a172a072ba62a081a871b780b58092b7b297b097a2b6a19471a2ba72a972ba62b062b78092b7b297b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba80b78092b7b297b097a2b6a084b0628490ba80b78092b7b297b097a08497839853b0629532405184905490b78092309130
private theorem box30373_12_gram7_checked : box30373_12_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram7_run (by decide +kernel)

private def box30373_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram6_right.bind (run row30373Orientation.signs 25 0xa194a972b297b097a2b6ba80b780b06292b7b297b097a08484904390b78092b7b297b0979783985340515490b78095309130))).map Grid.toRows)
private def box30373_12_gram8_run0 : Option (Grid 12) := box30373_12_gram8_run0Rows.map Grid.ofRows
private theorem box30373_12_gram8_run0_eq : (box30373_12_gram6_right.bind (run row30373Orientation.signs 25 0xa194a972b297b097a2b6ba80b780b06292b7b297b097a08484904390b78092b7b297b0979783985340515490b78095309130)) = box30373_12_gram8_run0 := by decide +kernel

private theorem box30373_12_gram8_run : box30373_12_gram6_right.bind (run row30373Orientation.signs 25 0xa194a972b297b097a2b6ba80b780b06292b7b297b097a08484904390b78092b7b297b0979783985340515490b78095309130) = box30373_12_gram8_run0 :=
  box30373_12_gram8_run0_eq

private def box30373_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram8_run0 0 0 0 5 (85425094612509) false).map Grid.toRows)
private def box30373_12_gram8_left : Option (Grid 12) := box30373_12_gram8_leftRows.map Grid.ofRows
private theorem box30373_12_gram8_left_eq : splitChild? row30373Orientation.signs box30373_12_gram8_run0 0 0 0 5 (85425094612509) false = box30373_12_gram8_left := by decide +kernel

private def box30373_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram8_run0 0 0 0 5 (85425094612509) true).map Grid.toRows)
private def box30373_12_gram8_right : Option (Grid 12) := box30373_12_gram8_rightRows.map Grid.ofRows
private theorem box30373_12_gram8_right_eq : splitChild? row30373Orientation.signs box30373_12_gram8_run0 0 0 0 5 (85425094612509) true = box30373_12_gram8_right := by decide +kernel

private def box30373_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram8_left.bind (run row30373Orientation.signs 32 0x42a7a29696b596537492a972b5729572a942973265324231b580965092307230213063203120b297a2b660b563957285978380739853925382537053703242515490ba80b58096503250315021509530))).map Grid.toRows)
private def box30373_12_gram9_run0 : Option (Grid 12) := box30373_12_gram9_run0Rows.map Grid.ofRows
private theorem box30373_12_gram9_run0_eq : (box30373_12_gram8_left.bind (run row30373Orientation.signs 32 0x42a7a29696b596537492a972b5729572a942973265324231b580965092307230213063203120b297a2b660b563957285978380739853925382537053703242515490ba80b58096503250315021509530)) = box30373_12_gram9_run0 := by decide +kernel

private def box30373_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram9_run0.bind (run row30373Orientation.signs 8 0x42a7a29696b596537492a972b5729572))).map Grid.toRows)
private def box30373_12_gram9_run32 : Option (Grid 12) := box30373_12_gram9_run32Rows.map Grid.ofRows
private theorem box30373_12_gram9_run32_eq : (box30373_12_gram9_run0.bind (run row30373Orientation.signs 8 0x42a7a29696b596537492a972b5729572)) = box30373_12_gram9_run32 := by decide +kernel

private theorem box30373_12_gram9_run : box30373_12_gram8_left.bind (run row30373Orientation.signs 40 0x42a7a29696b596537492a972b5729572a942973265324231b580965092307230213063203120b297a2b660b563957285978380739853925382537053703242515490ba80b58096503250315021509530) = box30373_12_gram9_run32 :=
  run_from_eq row30373Orientation.signs 32 8 0x42a7a29696b596537492a972b5729572a942973265324231b580965092307230213063203120b297a2b660b563957285978380739853925382537053703242515490ba80b58096503250315021509530 box30373_12_gram9_run0_eq (box30373_12_gram9_run32_eq)

def box30373_12_gram9 : Tree 12 := .close 40 0x42a7a29696b596537492a972b5729572a942973265324231b580965092307230213063203120b297a2b660b563957285978380739853925382537053703242515490ba80b58096503250315021509530
private theorem box30373_12_gram9_checked : box30373_12_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram9_run (by decide +kernel)

private def box30373_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram8_right.bind (run row30373Orientation.signs 32 0xb27676a2a271b780b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b67285a194978398538253a972b172b0629532ba81b780b1807180a9708150923091307130321092b7b297b097a2b67285a184a08497838073985382537053b062ba81405142315490b780b18032508150315021509530))).map Grid.toRows)
private def box30373_12_gram10_run0 : Option (Grid 12) := box30373_12_gram10_run0Rows.map Grid.ofRows
private theorem box30373_12_gram10_run0_eq : (box30373_12_gram8_right.bind (run row30373Orientation.signs 32 0xb27676a2a271b780b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b67285a194978398538253a972b172b0629532ba81b780b1807180a9708150923091307130321092b7b297b097a2b67285a184a08497838073985382537053b062ba81405142315490b780b18032508150315021509530)) = box30373_12_gram10_run0 := by decide +kernel

private def box30373_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram10_run0.bind (run row30373Orientation.signs 30 0xb27676a2a271b780b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b67285a194978398538253a972b172b0629532ba81b780))).map Grid.toRows)
private def box30373_12_gram10_run32 : Option (Grid 12) := box30373_12_gram10_run32Rows.map Grid.ofRows
private theorem box30373_12_gram10_run32_eq : (box30373_12_gram10_run0.bind (run row30373Orientation.signs 30 0xb27676a2a271b780b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b67285a194978398538253a972b172b0629532ba81b780)) = box30373_12_gram10_run32 := by decide +kernel

private theorem box30373_12_gram10_run : box30373_12_gram8_right.bind (run row30373Orientation.signs 62 0xb27676a2a271b780b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b67285a194978398538253a972b172b0629532ba81b780b1807180a9708150923091307130321092b7b297b097a2b67285a184a08497838073985382537053b062ba81405142315490b780b18032508150315021509530) = box30373_12_gram10_run32 :=
  run_from_eq row30373Orientation.signs 32 30 0xb27676a2a271b780b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b67285a194978398538253a972b172b0629532ba81b780b1807180a9708150923091307130321092b7b297b097a2b67285a184a08497838073985382537053b062ba81405142315490b780b18032508150315021509530 box30373_12_gram10_run0_eq (box30373_12_gram10_run32_eq)

def box30373_12_gram10 : Tree 12 := .close 62 0xb27676a2a271b780b297b097a2b6a194a972ba62b062a942ba71b780b18092b7b297b097a2b67285a194978398538253a972b172b0629532ba81b780b1807180a9708150923091307130321092b7b297b097a2b67285a184a08497838073985382537053b062ba81405142315490b780b18032508150315021509530
private theorem box30373_12_gram10_checked : box30373_12_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram10_run (by decide +kernel)

def box30373_12_gram8 : Tree 12 := .split 25 0xa194a972b297b097a2b6ba80b780b06292b7b297b097a08484904390b78092b7b297b0979783985340515490b78095309130 0 5 (85425094612509) box30373_12_gram9 box30373_12_gram10
private theorem box30373_12_gram8_checked : box30373_12_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram8_run box30373_12_gram8_left_eq box30373_12_gram8_right_eq box30373_12_gram9_checked box30373_12_gram10_checked

def box30373_12_gram6 : Tree 12 := .split 71 0x92b7b297b097b062b78060b5b062b58060b5b062b58060b5b062a081b5808150b297b09760b580736582b172b0627032b58092b7b297b0977285978380739853825386b2b06295327032923071303120321092b7b2974051549092303120321060724051549031503120841092b77285825331524051549032503210b19770534051549031909150315021509530 0 9 (113593616209467) box30373_12_gram7 box30373_12_gram8
private theorem box30373_12_gram6_checked : box30373_12_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram6_run box30373_12_gram6_left_eq box30373_12_gram6_right_eq box30373_12_gram7_checked box30373_12_gram8_checked

private def box30373_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram5_right.bind (run row30373Orientation.signs 32 0xb297b097b072b78092b7b297b097b78092b7b097b072927072858253405154903250b0524051549032708410b29772858253a0814051549032708250815091308210b5979783807398537053409192509150315021509530))).map Grid.toRows)
private def box30373_12_gram11_run0 : Option (Grid 12) := box30373_12_gram11_run0Rows.map Grid.ofRows
private theorem box30373_12_gram11_run0_eq : (box30373_12_gram5_right.bind (run row30373Orientation.signs 32 0xb297b097b072b78092b7b297b097b78092b7b097b072927072858253405154903250b0524051549032708410b29772858253a0814051549032708250815091308210b5979783807398537053409192509150315021509530)) = box30373_12_gram11_run0 := by decide +kernel

private def box30373_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram11_run0.bind (run row30373Orientation.signs 12 0xb297b097b072b78092b7b297b097b78092b7b097b0729270))).map Grid.toRows)
private def box30373_12_gram11_run32 : Option (Grid 12) := box30373_12_gram11_run32Rows.map Grid.ofRows
private theorem box30373_12_gram11_run32_eq : (box30373_12_gram11_run0.bind (run row30373Orientation.signs 12 0xb297b097b072b78092b7b297b097b78092b7b097b0729270)) = box30373_12_gram11_run32 := by decide +kernel

private theorem box30373_12_gram11_run : box30373_12_gram5_right.bind (run row30373Orientation.signs 44 0xb297b097b072b78092b7b297b097b78092b7b097b072927072858253405154903250b0524051549032708410b29772858253a0814051549032708250815091308210b5979783807398537053409192509150315021509530) = box30373_12_gram11_run32 :=
  run_from_eq row30373Orientation.signs 32 12 0xb297b097b072b78092b7b297b097b78092b7b097b072927072858253405154903250b0524051549032708410b29772858253a0814051549032708250815091308210b5979783807398537053409192509150315021509530 box30373_12_gram11_run0_eq (box30373_12_gram11_run32_eq)

private def box30373_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram11_run32 0 0 0 9 (113593616209467) false).map Grid.toRows)
private def box30373_12_gram11_left : Option (Grid 12) := box30373_12_gram11_leftRows.map Grid.ofRows
private theorem box30373_12_gram11_left_eq : splitChild? row30373Orientation.signs box30373_12_gram11_run32 0 0 0 9 (113593616209467) false = box30373_12_gram11_left := by decide +kernel

private def box30373_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram11_run32 0 0 0 9 (113593616209467) true).map Grid.toRows)
private def box30373_12_gram11_right : Option (Grid 12) := box30373_12_gram11_rightRows.map Grid.ofRows
private theorem box30373_12_gram11_right_eq : splitChild? row30373Orientation.signs box30373_12_gram11_run32 0 0 0 9 (113593616209467) true = box30373_12_gram11_right := by decide +kernel

private def box30373_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram11_left.bind (run row30373Orientation.signs 30 0x9052953092b7b29772855093978398538253b780925032509530952092b7b297b0977285709350939783985382539053805350923290925095309520))).map Grid.toRows)
private def box30373_12_gram12_run0 : Option (Grid 12) := box30373_12_gram12_run0Rows.map Grid.ofRows
private theorem box30373_12_gram12_run0_eq : (box30373_12_gram11_left.bind (run row30373Orientation.signs 30 0x9052953092b7b29772855093978398538253b780925032509530952092b7b297b0977285709350939783985382539053805350923290925095309520)) = box30373_12_gram12_run0 := by decide +kernel

private theorem box30373_12_gram12_run : box30373_12_gram11_left.bind (run row30373Orientation.signs 30 0x9052953092b7b29772855093978398538253b780925032509530952092b7b297b0977285709350939783985382539053805350923290925095309520) = box30373_12_gram12_run0 :=
  box30373_12_gram12_run0_eq

def box30373_12_gram12 : Tree 12 := .close 30 0x9052953092b7b29772855093978398538253b780925032509530952092b7b297b0977285709350939783985382539053805350923290925095309520
private theorem box30373_12_gram12_checked : box30373_12_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram12_run (by decide +kernel)

private def box30373_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram11_right.bind (run row30373Orientation.signs 32 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180a870a2b6a194a972a072ba62a081ba80a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972a072ba62a081ba80b78092b7b097a2b6a194a972b072a072ba62ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6a0847153b072a081423184904390ba80b78071808150315092b7b297b097a0848093b07242514051849054903190b78092709150))).map Grid.toRows)
private def box30373_12_gram13_run0 : Option (Grid 12) := box30373_12_gram13_run0Rows.map Grid.ofRows
private theorem box30373_12_gram13_run0_eq : (box30373_12_gram11_right.bind (run row30373Orientation.signs 32 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180a870a2b6a194a972a072ba62a081ba80a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972a072ba62a081ba80b78092b7b097a2b6a194a972b072a072ba62ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6a0847153b072a081423184904390ba80b78071808150315092b7b297b097a0848093b07242514051849054903190b78092709150)) = box30373_12_gram13_run0 := by decide +kernel

private def box30373_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram13_run0.bind (run row30373Orientation.signs 32 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180a870a2b6a194a972a072ba62a081ba80a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972a072ba62a081ba80b78092b7b097a2b6a194a972b072a072ba62ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072))).map Grid.toRows)
private def box30373_12_gram13_run32 : Option (Grid 12) := box30373_12_gram13_run32Rows.map Grid.ofRows
private theorem box30373_12_gram13_run32_eq : (box30373_12_gram13_run0.bind (run row30373Orientation.signs 32 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180a870a2b6a194a972a072ba62a081ba80a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972a072ba62a081ba80b78092b7b097a2b6a194a972b072a072ba62ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072)) = box30373_12_gram13_run32 := by decide +kernel

private def box30373_12_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram13_run32.bind (run row30373Orientation.signs 32 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180a870a2b6a194a972a072ba62a081ba80a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972a072ba62a081ba80b78092b7b097a2b6a194a972b072))).map Grid.toRows)
private def box30373_12_gram13_run64 : Option (Grid 12) := box30373_12_gram13_run64Rows.map Grid.ofRows
private theorem box30373_12_gram13_run64_eq : (box30373_12_gram13_run32.bind (run row30373Orientation.signs 32 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180a870a2b6a194a972a072ba62a081ba80a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972a072ba62a081ba80b78092b7b097a2b6a194a972b072)) = box30373_12_gram13_run64 := by decide +kernel

private def box30373_12_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram13_run64.bind (run row30373Orientation.signs 24 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180))).map Grid.toRows)
private def box30373_12_gram13_run96 : Option (Grid 12) := box30373_12_gram13_run96Rows.map Grid.ofRows
private theorem box30373_12_gram13_run96_eq : (box30373_12_gram13_run64.bind (run row30373Orientation.signs 24 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180)) = box30373_12_gram13_run96 := by decide +kernel

private theorem box30373_12_gram13_run : box30373_12_gram11_right.bind (run row30373Orientation.signs 120 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180a870a2b6a194a972a072ba62a081ba80a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972a072ba62a081ba80b78092b7b097a2b6a194a972b072a072ba62ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6a0847153b072a081423184904390ba80b78071808150315092b7b297b097a0848093b07242514051849054903190b78092709150) = box30373_12_gram13_run96 :=
  run_from_eq row30373Orientation.signs 32 88 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180a870a2b6a194a972a072ba62a081ba80a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972a072ba62a081ba80b78092b7b097a2b6a194a972b072a072ba62ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6a0847153b072a081423184904390ba80b78071808150315092b7b297b097a0848093b07242514051849054903190b78092709150 box30373_12_gram13_run0_eq (run_from_eq row30373Orientation.signs 32 56 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180a870a2b6a194a972a072ba62a081ba80a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972a072ba62a081ba80b78092b7b097a2b6a194a972b072a072ba62ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072 box30373_12_gram13_run32_eq (run_from_eq row30373Orientation.signs 32 24 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180a870a2b6a194a972a072ba62a081ba80a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972a072ba62a081ba80b78092b7b097a2b6a194a972b072 box30373_12_gram13_run64_eq (box30373_12_gram13_run96_eq)))

private def box30373_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram13_run96 0 0 0 5 (108868557685691) false).map Grid.toRows)
private def box30373_12_gram13_left : Option (Grid 12) := box30373_12_gram13_leftRows.map Grid.ofRows
private theorem box30373_12_gram13_left_eq : splitChild? row30373Orientation.signs box30373_12_gram13_run96 0 0 0 5 (108868557685691) false = box30373_12_gram13_left := by decide +kernel

private def box30373_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram13_run96 0 0 0 5 (108868557685691) true).map Grid.toRows)
private def box30373_12_gram13_right : Option (Grid 12) := box30373_12_gram13_rightRows.map Grid.ofRows
private theorem box30373_12_gram13_right_eq : splitChild? row30373Orientation.signs box30373_12_gram13_run96 0 0 0 5 (108868557685691) true = box30373_12_gram13_right := by decide +kernel

private def box30373_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram13_left.bind (run row30373Orientation.signs 12 0xa972a94272a1a231423131907180815031502150a1209210))).map Grid.toRows)
private def box30373_12_gram14_run0 : Option (Grid 12) := box30373_12_gram14_run0Rows.map Grid.ofRows
private theorem box30373_12_gram14_run0_eq : (box30373_12_gram13_left.bind (run row30373Orientation.signs 12 0xa972a94272a1a231423131907180815031502150a1209210)) = box30373_12_gram14_run0 := by decide +kernel

private theorem box30373_12_gram14_run : box30373_12_gram13_left.bind (run row30373Orientation.signs 12 0xa972a94272a1a231423131907180815031502150a1209210) = box30373_12_gram14_run0 :=
  box30373_12_gram14_run0_eq

def box30373_12_gram14 : Tree 12 := .close 12 0xa972a94272a1a231423131907180815031502150a1209210
private theorem box30373_12_gram14_checked : box30373_12_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram14_run (by decide +kernel)

private def box30373_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram13_right.bind (run row30373Orientation.signs 9 0xa9212190a27092509150215095309520a120))).map Grid.toRows)
private def box30373_12_gram15_run0 : Option (Grid 12) := box30373_12_gram15_run0Rows.map Grid.ofRows
private theorem box30373_12_gram15_run0_eq : (box30373_12_gram13_right.bind (run row30373Orientation.signs 9 0xa9212190a27092509150215095309520a120)) = box30373_12_gram15_run0 := by decide +kernel

private theorem box30373_12_gram15_run : box30373_12_gram13_right.bind (run row30373Orientation.signs 9 0xa9212190a27092509150215095309520a120) = box30373_12_gram15_run0 :=
  box30373_12_gram15_run0_eq

def box30373_12_gram15 : Tree 12 := .close 9 0xa9212190a27092509150215095309520a120
private theorem box30373_12_gram15_checked : box30373_12_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram15_run (by decide +kernel)

def box30373_12_gram13 : Tree 12 := .split 120 0x42a721a7a2b691a4a1947492a972a372a072ba62a942a081ba80a870a120a2b691a4a194a972a072ba62a081ba80a180a870a2b6a194a972a072ba62a081ba80a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972a072ba62a081ba80b78092b7b097a2b6a194a972b072a072ba62ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b780b297b097a2b6a0847153b072a081423184904390ba80b78071808150315092b7b297b097a0848093b07242514051849054903190b78092709150 0 5 (108868557685691) box30373_12_gram14 box30373_12_gram15
private theorem box30373_12_gram13_checked : box30373_12_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram13_run box30373_12_gram13_left_eq box30373_12_gram13_right_eq box30373_12_gram14_checked box30373_12_gram15_checked

def box30373_12_gram11 : Tree 12 := .split 44 0xb297b097b072b78092b7b297b097b78092b7b097b072927072858253405154903250b0524051549032708410b29772858253a0814051549032708250815091308210b5979783807398537053409192509150315021509530 0 9 (113593616209467) box30373_12_gram12 box30373_12_gram13
private theorem box30373_12_gram11_checked : box30373_12_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram11_run box30373_12_gram11_left_eq box30373_12_gram11_right_eq box30373_12_gram12_checked box30373_12_gram13_checked

def box30373_12_gram5 : Tree 12 := .split 2 0x91809210 0 5 (97146826149100) box30373_12_gram6 box30373_12_gram11
private theorem box30373_12_gram5_checked : box30373_12_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram5_run box30373_12_gram5_left_eq box30373_12_gram5_right_eq box30373_12_gram6_checked box30373_12_gram11_checked

def box30373_12_gram3 : Tree 12 := .split 9 0x821092b72150509395839870807390537053 0 9 (99961546438663) box30373_12_gram4 box30373_12_gram5
private theorem box30373_12_gram3_checked : box30373_12_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram3_run box30373_12_gram3_left_eq box30373_12_gram3_right_eq box30373_12_gram4_checked box30373_12_gram5_checked

def box30373_12_gram1 : Tree 12 := .split 1 0x7093 0 5 (73703363075919) box30373_12_gram2 box30373_12_gram3
theorem box30373_12_gram1_checked : box30373_12_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram1_run box30373_12_gram1_left_eq box30373_12_gram1_right_eq box30373_12_gram2_checked box30373_12_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
