module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19929_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box19929_6_start : Option (Grid 12) := box19929_6_startRows.map Grid.ofRows
private theorem box19929_6_start_eq : (some (angleStart row19929Pattern row19929Cuts (206373934487043, 206743370393976))) = box19929_6_start := by decide +kernel

private def box19929_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_start.bind (run row19929Orientation.signs 27 0x215321303210a5326032a2b3b253215363b221303210a387b253215390412130321086b963b8b2659174a8b3b0832153325175312130))).map Grid.toRows)
private def box19929_6_gram0_run0 : Option (Grid 12) := box19929_6_gram0_run0Rows.map Grid.ofRows
private theorem box19929_6_gram0_run0_eq : (box19929_6_start.bind (run row19929Orientation.signs 27 0x215321303210a5326032a2b3b253215363b221303210a387b253215390412130321086b963b8b2659174a8b3b0832153325175312130)) = box19929_6_gram0_run0 := by decide +kernel

private theorem box19929_6_gram0_run : box19929_6_start.bind (run row19929Orientation.signs 27 0x215321303210a5326032a2b3b253215363b221303210a387b253215390412130321086b963b8b2659174a8b3b0832153325175312130) = box19929_6_gram0_run0 :=
  box19929_6_gram0_run0_eq

private def box19929_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_6_gram0_run0 0 0 0 10 (-74665178335346) false).map Grid.toRows)
private def box19929_6_gram0_left : Option (Grid 12) := box19929_6_gram0_leftRows.map Grid.ofRows
private theorem box19929_6_gram0_left_eq : splitChild? row19929Orientation.signs box19929_6_gram0_run0 0 0 0 10 (-74665178335346) false = box19929_6_gram0_left := by decide +kernel

private def box19929_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_6_gram0_run0 0 0 0 10 (-74665178335346) true).map Grid.toRows)
private def box19929_6_gram0_right : Option (Grid 12) := box19929_6_gram0_rightRows.map Grid.ofRows
private theorem box19929_6_gram0_right_eq : splitChild? row19929Orientation.signs box19929_6_gram0_run0 0 0 0 10 (-74665178335346) true = box19929_6_gram0_right := by decide +kernel

private def box19929_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram0_left.bind (run row19929Orientation.signs 32 0xa38772a6b0a370a3a873a253a387a8b3a5b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a8738230213042103210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a873215321303210a387a8b3215321303210))).map Grid.toRows)
private def box19929_6_gram1_run0 : Option (Grid 12) := box19929_6_gram1_run0Rows.map Grid.ofRows
private theorem box19929_6_gram1_run0_eq : (box19929_6_gram0_left.bind (run row19929Orientation.signs 32 0xa38772a6b0a370a3a873a253a387a8b3a5b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a8738230213042103210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a873215321303210a387a8b3215321303210)) = box19929_6_gram1_run0 := by decide +kernel

private def box19929_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram1_run0.bind (run row19929Orientation.signs 20 0xa38772a6b0a370a3a873a253a387a8b3a5b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387))).map Grid.toRows)
private def box19929_6_gram1_run32 : Option (Grid 12) := box19929_6_gram1_run32Rows.map Grid.ofRows
private theorem box19929_6_gram1_run32_eq : (box19929_6_gram1_run0.bind (run row19929Orientation.signs 20 0xa38772a6b0a370a3a873a253a387a8b3a5b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387)) = box19929_6_gram1_run32 := by decide +kernel

private theorem box19929_6_gram1_run : box19929_6_gram0_left.bind (run row19929Orientation.signs 52 0xa38772a6b0a370a3a873a253a387a8b3a5b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a8738230213042103210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a873215321303210a387a8b3215321303210) = box19929_6_gram1_run32 :=
  run_from_eq row19929Orientation.signs 32 20 0xa38772a6b0a370a3a873a253a387a8b3a5b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a8738230213042103210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a873215321303210a387a8b3215321303210 box19929_6_gram1_run0_eq (box19929_6_gram1_run32_eq)

private def box19929_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_6_gram1_run32 0 0 0 7 (136536208793098) false).map Grid.toRows)
private def box19929_6_gram1_left : Option (Grid 12) := box19929_6_gram1_leftRows.map Grid.ofRows
private theorem box19929_6_gram1_left_eq : splitChild? row19929Orientation.signs box19929_6_gram1_run32 0 0 0 7 (136536208793098) false = box19929_6_gram1_left := by decide +kernel

private def box19929_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_6_gram1_run32 0 0 0 7 (136536208793098) true).map Grid.toRows)
private def box19929_6_gram1_right : Option (Grid 12) := box19929_6_gram1_rightRows.map Grid.ofRows
private theorem box19929_6_gram1_right_eq : splitChild? row19929Orientation.signs box19929_6_gram1_run32 0 0 0 7 (136536208793098) true = box19929_6_gram1_right := by decide +kernel

private def box19929_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram1_left.bind (run row19929Orientation.signs 10 0x30a7a387a087a8b0a870b087a0738073b7327230))).map Grid.toRows)
private def box19929_6_gram2_run0 : Option (Grid 12) := box19929_6_gram2_run0Rows.map Grid.ofRows
private theorem box19929_6_gram2_run0_eq : (box19929_6_gram1_left.bind (run row19929Orientation.signs 10 0x30a7a387a087a8b0a870b087a0738073b7327230)) = box19929_6_gram2_run0 := by decide +kernel

private theorem box19929_6_gram2_run : box19929_6_gram1_left.bind (run row19929Orientation.signs 10 0x30a7a387a087a8b0a870b087a0738073b7327230) = box19929_6_gram2_run0 :=
  box19929_6_gram2_run0_eq

def box19929_6_gram2 : Tree 12 := .close 10 0x30a7a387a087a8b0a870b087a0738073b7327230
private theorem box19929_6_gram2_checked : box19929_6_gram2.checkToFrom row19929Orientation.signs (fun _ => false) box19929_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box19929_6_gram2_run (by decide +kernel)

private def box19929_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram1_right.bind (run row19929Orientation.signs 8 0xa2b36480a387a8b3a87360b272306120))).map Grid.toRows)
private def box19929_6_gram3_run0 : Option (Grid 12) := box19929_6_gram3_run0Rows.map Grid.ofRows
private theorem box19929_6_gram3_run0_eq : (box19929_6_gram1_right.bind (run row19929Orientation.signs 8 0xa2b36480a387a8b3a87360b272306120)) = box19929_6_gram3_run0 := by decide +kernel

private theorem box19929_6_gram3_run : box19929_6_gram1_right.bind (run row19929Orientation.signs 8 0xa2b36480a387a8b3a87360b272306120) = box19929_6_gram3_run0 :=
  box19929_6_gram3_run0_eq

private def box19929_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_6_gram3_run0 0 0 0 10 (-140704274364661) false).map Grid.toRows)
private def box19929_6_gram3_left : Option (Grid 12) := box19929_6_gram3_leftRows.map Grid.ofRows
private theorem box19929_6_gram3_left_eq : splitChild? row19929Orientation.signs box19929_6_gram3_run0 0 0 0 10 (-140704274364661) false = box19929_6_gram3_left := by decide +kernel

private def box19929_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_6_gram3_run0 0 0 0 10 (-140704274364661) true).map Grid.toRows)
private def box19929_6_gram3_right : Option (Grid 12) := box19929_6_gram3_rightRows.map Grid.ofRows
private theorem box19929_6_gram3_right_eq : splitChild? row19929Orientation.signs box19929_6_gram3_run0 0 0 0 10 (-140704274364661) true = box19929_6_gram3_right := by decide +kernel

private def box19929_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram3_left.bind (run row19929Orientation.signs 15 0xb094b93292719321321093b8219792a6b9a4725375a1a971b4a0a180a230))).map Grid.toRows)
private def box19929_6_gram4_run0 : Option (Grid 12) := box19929_6_gram4_run0Rows.map Grid.ofRows
private theorem box19929_6_gram4_run0_eq : (box19929_6_gram3_left.bind (run row19929Orientation.signs 15 0xb094b93292719321321093b8219792a6b9a4725375a1a971b4a0a180a230)) = box19929_6_gram4_run0 := by decide +kernel

private theorem box19929_6_gram4_run : box19929_6_gram3_left.bind (run row19929Orientation.signs 15 0xb094b93292719321321093b8219792a6b9a4725375a1a971b4a0a180a230) = box19929_6_gram4_run0 :=
  box19929_6_gram4_run0_eq

def box19929_6_gram4 : Tree 12 := .close 15 0xb094b93292719321321093b8219792a6b9a4725375a1a971b4a0a180a230
private theorem box19929_6_gram4_checked : box19929_6_gram4.checkToFrom row19929Orientation.signs (fun _ => false) box19929_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box19929_6_gram4_run (by decide +kernel)

private theorem box19929_6_gram5_run : box19929_6_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_6_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_6_gram3_right

private def box19929_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_6_gram3_right 0 0 0 7 (171639789593537) false).map Grid.toRows)
private def box19929_6_gram5_left : Option (Grid 12) := box19929_6_gram5_leftRows.map Grid.ofRows
private theorem box19929_6_gram5_left_eq : splitChild? row19929Orientation.signs box19929_6_gram3_right 0 0 0 7 (171639789593537) false = box19929_6_gram5_left := by decide +kernel

private def box19929_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_6_gram3_right 0 0 0 7 (171639789593537) true).map Grid.toRows)
private def box19929_6_gram5_right : Option (Grid 12) := box19929_6_gram5_rightRows.map Grid.ofRows
private theorem box19929_6_gram5_right_eq : splitChild? row19929Orientation.signs box19929_6_gram3_right 0 0 0 7 (171639789593537) true = box19929_6_gram5_right := by decide +kernel

private def box19929_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram5_left.bind (run row19929Orientation.signs 30 0x90866074906276918690861090a661746074a9837691647176a061806120a387a087619460b29271a8b06480a870817091749074b083807372307130))).map Grid.toRows)
private def box19929_6_gram6_run0 : Option (Grid 12) := box19929_6_gram6_run0Rows.map Grid.ofRows
private theorem box19929_6_gram6_run0_eq : (box19929_6_gram5_left.bind (run row19929Orientation.signs 30 0x90866074906276918690861090a661746074a9837691647176a061806120a387a087619460b29271a8b06480a870817091749074b083807372307130)) = box19929_6_gram6_run0 := by decide +kernel

private theorem box19929_6_gram6_run : box19929_6_gram5_left.bind (run row19929Orientation.signs 30 0x90866074906276918690861090a661746074a9837691647176a061806120a387a087619460b29271a8b06480a870817091749074b083807372307130) = box19929_6_gram6_run0 :=
  box19929_6_gram6_run0_eq

def box19929_6_gram6 : Tree 12 := .close 30 0x90866074906276918690861090a661746074a9837691647176a061806120a387a087619460b29271a8b06480a870817091749074b083807372307130
private theorem box19929_6_gram6_checked : box19929_6_gram6.checkToFrom row19929Orientation.signs (fun _ => false) box19929_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box19929_6_gram6_run (by decide +kernel)

private def box19929_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram5_right.bind (run row19929Orientation.signs 32 0x4031432143808460864021308410321042a62196409660946184916490628691408192b084906490b9809180a26060946184b062906292b084906490b9806094b062906292b06490b98061806094b062906292816490824082b642a6b986609490628691928160819271427164806180824082b642a6869172816081427164806180824042a68691728164806180824042a660b2b062869160814271423164806180619486916481438172819081847161808130821090876194917481738073817072307130))).map Grid.toRows)
private def box19929_6_gram7_run0 : Option (Grid 12) := box19929_6_gram7_run0Rows.map Grid.ofRows
private theorem box19929_6_gram7_run0_eq : (box19929_6_gram5_right.bind (run row19929Orientation.signs 32 0x4031432143808460864021308410321042a62196409660946184916490628691408192b084906490b9809180a26060946184b062906292b084906490b9806094b062906292b06490b98061806094b062906292816490824082b642a6b986609490628691928160819271427164806180824082b642a6869172816081427164806180824042a68691728164806180824042a660b2b062869160814271423164806180619486916481438172819081847161808130821090876194917481738073817072307130)) = box19929_6_gram7_run0 := by decide +kernel

private def box19929_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram7_run0.bind (run row19929Orientation.signs 32 0x4031432143808460864021308410321042a62196409660946184916490628691408192b084906490b9809180a26060946184b062906292b084906490b9806094b062906292b06490b98061806094b062906292816490824082b642a6b986609490628691928160819271427164806180824082b642a6869172816081427164806180824042a6))).map Grid.toRows)
private def box19929_6_gram7_run32 : Option (Grid 12) := box19929_6_gram7_run32Rows.map Grid.ofRows
private theorem box19929_6_gram7_run32_eq : (box19929_6_gram7_run0.bind (run row19929Orientation.signs 32 0x4031432143808460864021308410321042a62196409660946184916490628691408192b084906490b9809180a26060946184b062906292b084906490b9806094b062906292b06490b98061806094b062906292816490824082b642a6b986609490628691928160819271427164806180824082b642a6869172816081427164806180824042a6)) = box19929_6_gram7_run32 := by decide +kernel

private def box19929_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram7_run32.bind (run row19929Orientation.signs 32 0x4031432143808460864021308410321042a62196409660946184916490628691408192b084906490b9809180a26060946184b062906292b084906490b9806094b062906292b0))).map Grid.toRows)
private def box19929_6_gram7_run64 : Option (Grid 12) := box19929_6_gram7_run64Rows.map Grid.ofRows
private theorem box19929_6_gram7_run64_eq : (box19929_6_gram7_run32.bind (run row19929Orientation.signs 32 0x4031432143808460864021308410321042a62196409660946184916490628691408192b084906490b9809180a26060946184b062906292b084906490b9806094b062906292b0)) = box19929_6_gram7_run64 := by decide +kernel

private def box19929_6_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram7_run64.bind (run row19929Orientation.signs 3 0x403143214380))).map Grid.toRows)
private def box19929_6_gram7_run96 : Option (Grid 12) := box19929_6_gram7_run96Rows.map Grid.ofRows
private theorem box19929_6_gram7_run96_eq : (box19929_6_gram7_run64.bind (run row19929Orientation.signs 3 0x403143214380)) = box19929_6_gram7_run96 := by decide +kernel

private theorem box19929_6_gram7_run : box19929_6_gram5_right.bind (run row19929Orientation.signs 99 0x4031432143808460864021308410321042a62196409660946184916490628691408192b084906490b9809180a26060946184b062906292b084906490b9806094b062906292b06490b98061806094b062906292816490824082b642a6b986609490628691928160819271427164806180824082b642a6869172816081427164806180824042a68691728164806180824042a660b2b062869160814271423164806180619486916481438172819081847161808130821090876194917481738073817072307130) = box19929_6_gram7_run96 :=
  run_from_eq row19929Orientation.signs 32 67 0x4031432143808460864021308410321042a62196409660946184916490628691408192b084906490b9809180a26060946184b062906292b084906490b9806094b062906292b06490b98061806094b062906292816490824082b642a6b986609490628691928160819271427164806180824082b642a6869172816081427164806180824042a68691728164806180824042a660b2b062869160814271423164806180619486916481438172819081847161808130821090876194917481738073817072307130 box19929_6_gram7_run0_eq (run_from_eq row19929Orientation.signs 32 35 0x4031432143808460864021308410321042a62196409660946184916490628691408192b084906490b9809180a26060946184b062906292b084906490b9806094b062906292b06490b98061806094b062906292816490824082b642a6b986609490628691928160819271427164806180824082b642a6869172816081427164806180824042a6 box19929_6_gram7_run32_eq (run_from_eq row19929Orientation.signs 32 3 0x4031432143808460864021308410321042a62196409660946184916490628691408192b084906490b9809180a26060946184b062906292b084906490b9806094b062906292b0 box19929_6_gram7_run64_eq (box19929_6_gram7_run96_eq)))

def box19929_6_gram7 : Tree 12 := .close 99 0x4031432143808460864021308410321042a62196409660946184916490628691408192b084906490b9809180a26060946184b062906292b084906490b9806094b062906292b06490b98061806094b062906292816490824082b642a6b986609490628691928160819271427164806180824082b642a6869172816081427164806180824042a68691728164806180824042a660b2b062869160814271423164806180619486916481438172819081847161808130821090876194917481738073817072307130
private theorem box19929_6_gram7_checked : box19929_6_gram7.checkToFrom row19929Orientation.signs (fun _ => false) box19929_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box19929_6_gram7_run (by decide +kernel)

def box19929_6_gram5 : Tree 12 := .split 0 0x0 0 7 (171639789593537) box19929_6_gram6 box19929_6_gram7
private theorem box19929_6_gram5_checked : box19929_6_gram5.checkToFrom row19929Orientation.signs (fun _ => false) box19929_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_6_gram5_run box19929_6_gram5_left_eq box19929_6_gram5_right_eq box19929_6_gram6_checked box19929_6_gram7_checked

def box19929_6_gram3 : Tree 12 := .split 8 0xa2b36480a387a8b3a87360b272306120 0 10 (-140704274364661) box19929_6_gram4 box19929_6_gram5
private theorem box19929_6_gram3_checked : box19929_6_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_6_gram3_run box19929_6_gram3_left_eq box19929_6_gram3_right_eq box19929_6_gram4_checked box19929_6_gram5_checked

def box19929_6_gram1 : Tree 12 := .split 52 0xa38772a6b0a370a3a873a253a387a8b3a5b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a8738230213042103210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a873215321303210a387a8b3215321303210 0 7 (136536208793098) box19929_6_gram2 box19929_6_gram3
private theorem box19929_6_gram1_checked : box19929_6_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_6_gram1_run box19929_6_gram1_left_eq box19929_6_gram1_right_eq box19929_6_gram2_checked box19929_6_gram3_checked

private def box19929_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram0_right.bind (run row19929Orientation.signs 32 0x72a6a5b3a2b376a3a153a05184a063a0a387a8b3a873a153a051a38770a3a873a153a5b3a387a8b3a873a387a8b3a873a387a8b3a87360b2b051a387a8b3a87363b2b1325021a387a8b3a873b2533210a387a8b3a873215321303210a387a8b3a873215321303210))).map Grid.toRows)
private def box19929_6_gram8_run0 : Option (Grid 12) := box19929_6_gram8_run0Rows.map Grid.ofRows
private theorem box19929_6_gram8_run0_eq : (box19929_6_gram0_right.bind (run row19929Orientation.signs 32 0x72a6a5b3a2b376a3a153a05184a063a0a387a8b3a873a153a051a38770a3a873a153a5b3a387a8b3a873a387a8b3a873a387a8b3a87360b2b051a387a8b3a87363b2b1325021a387a8b3a873b2533210a387a8b3a873215321303210a387a8b3a873215321303210)) = box19929_6_gram8_run0 := by decide +kernel

private def box19929_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram8_run0.bind (run row19929Orientation.signs 20 0x72a6a5b3a2b376a3a153a05184a063a0a387a8b3a873a153a051a38770a3a873a153a5b3a387a8b3))).map Grid.toRows)
private def box19929_6_gram8_run32 : Option (Grid 12) := box19929_6_gram8_run32Rows.map Grid.ofRows
private theorem box19929_6_gram8_run32_eq : (box19929_6_gram8_run0.bind (run row19929Orientation.signs 20 0x72a6a5b3a2b376a3a153a05184a063a0a387a8b3a873a153a051a38770a3a873a153a5b3a387a8b3)) = box19929_6_gram8_run32 := by decide +kernel

private theorem box19929_6_gram8_run : box19929_6_gram0_right.bind (run row19929Orientation.signs 52 0x72a6a5b3a2b376a3a153a05184a063a0a387a8b3a873a153a051a38770a3a873a153a5b3a387a8b3a873a387a8b3a873a387a8b3a87360b2b051a387a8b3a87363b2b1325021a387a8b3a873b2533210a387a8b3a873215321303210a387a8b3a873215321303210) = box19929_6_gram8_run32 :=
  run_from_eq row19929Orientation.signs 32 20 0x72a6a5b3a2b376a3a153a05184a063a0a387a8b3a873a153a051a38770a3a873a153a5b3a387a8b3a873a387a8b3a873a387a8b3a87360b2b051a387a8b3a87363b2b1325021a387a8b3a873b2533210a387a8b3a873215321303210a387a8b3a873215321303210 box19929_6_gram8_run0_eq (box19929_6_gram8_run32_eq)

private def box19929_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_6_gram8_run32 0 0 0 7 (110750417472825) false).map Grid.toRows)
private def box19929_6_gram8_left : Option (Grid 12) := box19929_6_gram8_leftRows.map Grid.ofRows
private theorem box19929_6_gram8_left_eq : splitChild? row19929Orientation.signs box19929_6_gram8_run32 0 0 0 7 (110750417472825) false = box19929_6_gram8_left := by decide +kernel

private def box19929_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_6_gram8_run32 0 0 0 7 (110750417472825) true).map Grid.toRows)
private def box19929_6_gram8_right : Option (Grid 12) := box19929_6_gram8_rightRows.map Grid.ofRows
private theorem box19929_6_gram8_right_eq : splitChild? row19929Orientation.signs box19929_6_gram8_run32 0 0 0 7 (110750417472825) true = box19929_6_gram8_right := by decide +kernel

private def box19929_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram8_left.bind (run row19929Orientation.signs 26 0x7430431043ba40a660a4a0b360b2a062b051b420a387b187b08742a6a29660a4a8b3b732b1329271a051a8706470817021707230))).map Grid.toRows)
private def box19929_6_gram9_run0 : Option (Grid 12) := box19929_6_gram9_run0Rows.map Grid.ofRows
private theorem box19929_6_gram9_run0_eq : (box19929_6_gram8_left.bind (run row19929Orientation.signs 26 0x7430431043ba40a660a4a0b360b2a062b051b420a387b187b08742a6a29660a4a8b3b732b1329271a051a8706470817021707230)) = box19929_6_gram9_run0 := by decide +kernel

private theorem box19929_6_gram9_run : box19929_6_gram8_left.bind (run row19929Orientation.signs 26 0x7430431043ba40a660a4a0b360b2a062b051b420a387b187b08742a6a29660a4a8b3b732b1329271a051a8706470817021707230) = box19929_6_gram9_run0 :=
  box19929_6_gram9_run0_eq

def box19929_6_gram9 : Tree 12 := .close 26 0x7430431043ba40a660a4a0b360b2a062b051b420a387b187b08742a6a29660a4a8b3b732b1329271a051a8706470817021707230
private theorem box19929_6_gram9_checked : box19929_6_gram9.checkToFrom row19929Orientation.signs (fun _ => false) box19929_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box19929_6_gram9_run (by decide +kernel)

private def box19929_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_6_gram8_right.bind (run row19929Orientation.signs 18 0x20a660a460b2b062a0626480a26060a4b0a360b2a062648060a4b0a3b083a07380736480))).map Grid.toRows)
private def box19929_6_gram10_run0 : Option (Grid 12) := box19929_6_gram10_run0Rows.map Grid.ofRows
private theorem box19929_6_gram10_run0_eq : (box19929_6_gram8_right.bind (run row19929Orientation.signs 18 0x20a660a460b2b062a0626480a26060a4b0a360b2a062648060a4b0a3b083a07380736480)) = box19929_6_gram10_run0 := by decide +kernel

private theorem box19929_6_gram10_run : box19929_6_gram8_right.bind (run row19929Orientation.signs 18 0x20a660a460b2b062a0626480a26060a4b0a360b2a062648060a4b0a3b083a07380736480) = box19929_6_gram10_run0 :=
  box19929_6_gram10_run0_eq

def box19929_6_gram10 : Tree 12 := .close 18 0x20a660a460b2b062a0626480a26060a4b0a360b2a062648060a4b0a3b083a07380736480
private theorem box19929_6_gram10_checked : box19929_6_gram10.checkToFrom row19929Orientation.signs (fun _ => false) box19929_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box19929_6_gram10_run (by decide +kernel)

def box19929_6_gram8 : Tree 12 := .split 52 0x72a6a5b3a2b376a3a153a05184a063a0a387a8b3a873a153a051a38770a3a873a153a5b3a387a8b3a873a387a8b3a873a387a8b3a87360b2b051a387a8b3a87363b2b1325021a387a8b3a873b2533210a387a8b3a873215321303210a387a8b3a873215321303210 0 7 (110750417472825) box19929_6_gram9 box19929_6_gram10
private theorem box19929_6_gram8_checked : box19929_6_gram8.checkToFrom row19929Orientation.signs (fun _ => false) box19929_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box19929_6_gram8_run box19929_6_gram8_left_eq box19929_6_gram8_right_eq box19929_6_gram9_checked box19929_6_gram10_checked

def box19929_6_gram0 : Tree 12 := .split 27 0x215321303210a5326032a2b3b253215363b221303210a387b253215390412130321086b963b8b2659174a8b3b0832153325175312130 0 10 (-74665178335346) box19929_6_gram1 box19929_6_gram8
private theorem box19929_6_gram0_checked : box19929_6_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_6_start = true :=
  Tree.checkToFrom_split_eq box19929_6_gram0_run box19929_6_gram0_left_eq box19929_6_gram0_right_eq box19929_6_gram1_checked box19929_6_gram8_checked

def box19929_6 : CoherenceTree 12 := .box box19929_6_gram0

theorem box19929_6_checked : box19929_6.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box19929_6_gram0)
    box19929_6_start_eq box19929_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
