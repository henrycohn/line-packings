module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12446_7_start : Option (Grid 12) := box12446_7_startRows.map Grid.ofRows
private theorem box12446_7_start_eq : (some (angleStart row12446Pattern row12446Cuts (206373934487043, 206743370393976))) = box12446_7_start := by decide +kernel

private def box12446_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_start.bind (run row12446Orientation.signs 7 0x213063b4b1a461a4a372a0723270))).map Grid.toRows)
private def box12446_7_gram0_run0 : Option (Grid 12) := box12446_7_gram0_run0Rows.map Grid.ofRows
private theorem box12446_7_gram0_run0_eq : (box12446_7_start.bind (run row12446Orientation.signs 7 0x213063b4b1a461a4a372a0723270)) = box12446_7_gram0_run0 := by decide +kernel

private theorem box12446_7_gram0_run : box12446_7_start.bind (run row12446Orientation.signs 7 0x213063b4b1a461a4a372a0723270) = box12446_7_gram0_run0 :=
  box12446_7_gram0_run0_eq

private def box12446_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram0_run0 0 0 3 4 (104235779372519) false).map Grid.toRows)
private def box12446_7_gram0_left : Option (Grid 12) := box12446_7_gram0_leftRows.map Grid.ofRows
private theorem box12446_7_gram0_left_eq : splitChild? row12446Orientation.signs box12446_7_gram0_run0 0 0 3 4 (104235779372519) false = box12446_7_gram0_left := by decide +kernel

private def box12446_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram0_run0 0 0 3 4 (104235779372519) true).map Grid.toRows)
private def box12446_7_gram0_right : Option (Grid 12) := box12446_7_gram0_rightRows.map Grid.ofRows
private theorem box12446_7_gram0_right_eq : splitChild? row12446Orientation.signs box12446_7_gram0_run0 0 0 3 4 (104235779372519) true = box12446_7_gram0_right := by decide +kernel

private theorem box12446_7_gram1_run : box12446_7_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_7_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_7_gram0_left

private def box12446_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram0_left 0 0 3 10 (-104752209949254) false).map Grid.toRows)
private def box12446_7_gram1_left : Option (Grid 12) := box12446_7_gram1_leftRows.map Grid.ofRows
private theorem box12446_7_gram1_left_eq : splitChild? row12446Orientation.signs box12446_7_gram0_left 0 0 3 10 (-104752209949254) false = box12446_7_gram1_left := by decide +kernel

private def box12446_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram0_left 0 0 3 10 (-104752209949254) true).map Grid.toRows)
private def box12446_7_gram1_right : Option (Grid 12) := box12446_7_gram1_rightRows.map Grid.ofRows
private theorem box12446_7_gram1_right_eq : splitChild? row12446Orientation.signs box12446_7_gram0_left 0 0 3 10 (-104752209949254) true = box12446_7_gram1_right := by decide +kernel

private def box12446_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram1_left.bind (run row12446Orientation.signs 2 0xb3a4a083))).map Grid.toRows)
private def box12446_7_gram2_run0 : Option (Grid 12) := box12446_7_gram2_run0Rows.map Grid.ofRows
private theorem box12446_7_gram2_run0_eq : (box12446_7_gram1_left.bind (run row12446Orientation.signs 2 0xb3a4a083)) = box12446_7_gram2_run0 := by decide +kernel

private theorem box12446_7_gram2_run : box12446_7_gram1_left.bind (run row12446Orientation.signs 2 0xb3a4a083) = box12446_7_gram2_run0 :=
  box12446_7_gram2_run0_eq

private def box12446_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram2_run0 0 0 3 4 (62691190422649) false).map Grid.toRows)
private def box12446_7_gram2_left : Option (Grid 12) := box12446_7_gram2_leftRows.map Grid.ofRows
private theorem box12446_7_gram2_left_eq : splitChild? row12446Orientation.signs box12446_7_gram2_run0 0 0 3 4 (62691190422649) false = box12446_7_gram2_left := by decide +kernel

private def box12446_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram2_run0 0 0 3 4 (62691190422649) true).map Grid.toRows)
private def box12446_7_gram2_right : Option (Grid 12) := box12446_7_gram2_rightRows.map Grid.ofRows
private theorem box12446_7_gram2_right_eq : splitChild? row12446Orientation.signs box12446_7_gram2_run0 0 0 3 4 (62691190422649) true = box12446_7_gram2_right := by decide +kernel

private def box12446_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram2_left.bind (run row12446Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12446_7_gram3_run0 : Option (Grid 12) := box12446_7_gram3_run0Rows.map Grid.ofRows
private theorem box12446_7_gram3_run0_eq : (box12446_7_gram2_left.bind (run row12446Orientation.signs 1 0xa394)) = box12446_7_gram3_run0 := by decide +kernel

private theorem box12446_7_gram3_run : box12446_7_gram2_left.bind (run row12446Orientation.signs 1 0xa394) = box12446_7_gram3_run0 :=
  box12446_7_gram3_run0_eq

private def box12446_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram3_run0 0 0 3 10 (-136970116989458) false).map Grid.toRows)
private def box12446_7_gram3_left : Option (Grid 12) := box12446_7_gram3_leftRows.map Grid.ofRows
private theorem box12446_7_gram3_left_eq : splitChild? row12446Orientation.signs box12446_7_gram3_run0 0 0 3 10 (-136970116989458) false = box12446_7_gram3_left := by decide +kernel

private def box12446_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram3_run0 0 0 3 10 (-136970116989458) true).map Grid.toRows)
private def box12446_7_gram3_right : Option (Grid 12) := box12446_7_gram3_rightRows.map Grid.ofRows
private theorem box12446_7_gram3_right_eq : splitChild? row12446Orientation.signs box12446_7_gram3_run0 0 0 3 10 (-136970116989458) true = box12446_7_gram3_right := by decide +kernel

private def box12446_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram3_left.bind (run row12446Orientation.signs 19 0x312021bab1a8a27632b5a89476a3b2a184a9b1a853a7a276b3a463a484a381a3ba43a543a831))).map Grid.toRows)
private def box12446_7_gram4_run0 : Option (Grid 12) := box12446_7_gram4_run0Rows.map Grid.ofRows
private theorem box12446_7_gram4_run0_eq : (box12446_7_gram3_left.bind (run row12446Orientation.signs 19 0x312021bab1a8a27632b5a89476a3b2a184a9b1a853a7a276b3a463a484a381a3ba43a543a831)) = box12446_7_gram4_run0 := by decide +kernel

private theorem box12446_7_gram4_run : box12446_7_gram3_left.bind (run row12446Orientation.signs 19 0x312021bab1a8a27632b5a89476a3b2a184a9b1a853a7a276b3a463a484a381a3ba43a543a831) = box12446_7_gram4_run0 :=
  box12446_7_gram4_run0_eq

def box12446_7_gram4 : Tree 12 := .close 19 0x312021bab1a8a27632b5a89476a3b2a184a9b1a853a7a276b3a463a484a381a3ba43a543a831
private theorem box12446_7_gram4_checked : box12446_7_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_7_gram4_run (by decide +kernel)

private theorem box12446_7_gram5_run : box12446_7_gram3_right.bind (run row12446Orientation.signs 0 0x0) = box12446_7_gram3_right :=
  run_from_zero row12446Orientation.signs 0 box12446_7_gram3_right

private def box12446_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram3_right 0 0 3 4 (41918895947714) false).map Grid.toRows)
private def box12446_7_gram5_left : Option (Grid 12) := box12446_7_gram5_leftRows.map Grid.ofRows
private theorem box12446_7_gram5_left_eq : splitChild? row12446Orientation.signs box12446_7_gram3_right 0 0 3 4 (41918895947714) false = box12446_7_gram5_left := by decide +kernel

private def box12446_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram3_right 0 0 3 4 (41918895947714) true).map Grid.toRows)
private def box12446_7_gram5_right : Option (Grid 12) := box12446_7_gram5_rightRows.map Grid.ofRows
private theorem box12446_7_gram5_right_eq : splitChild? row12446Orientation.signs box12446_7_gram3_right 0 0 3 4 (41918895947714) true = box12446_7_gram5_right := by decide +kernel

private def box12446_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram5_left.bind (run row12446Orientation.signs 9 0x84a9a84384a9b064a843604384a963a44031))).map Grid.toRows)
private def box12446_7_gram6_run0 : Option (Grid 12) := box12446_7_gram6_run0Rows.map Grid.ofRows
private theorem box12446_7_gram6_run0_eq : (box12446_7_gram5_left.bind (run row12446Orientation.signs 9 0x84a9a84384a9b064a843604384a963a44031)) = box12446_7_gram6_run0 := by decide +kernel

private theorem box12446_7_gram6_run : box12446_7_gram5_left.bind (run row12446Orientation.signs 9 0x84a9a84384a9b064a843604384a963a44031) = box12446_7_gram6_run0 :=
  box12446_7_gram6_run0_eq

private def box12446_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram6_run0 0 0 3 10 (-120861163469356) false).map Grid.toRows)
private def box12446_7_gram6_left : Option (Grid 12) := box12446_7_gram6_leftRows.map Grid.ofRows
private theorem box12446_7_gram6_left_eq : splitChild? row12446Orientation.signs box12446_7_gram6_run0 0 0 3 10 (-120861163469356) false = box12446_7_gram6_left := by decide +kernel

private def box12446_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram6_run0 0 0 3 10 (-120861163469356) true).map Grid.toRows)
private def box12446_7_gram6_right : Option (Grid 12) := box12446_7_gram6_rightRows.map Grid.ofRows
private theorem box12446_7_gram6_right_eq : splitChild? row12446Orientation.signs box12446_7_gram6_run0 0 0 3 10 (-120861163469356) true = box12446_7_gram6_right := by decide +kernel

private def box12446_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram6_left.bind (run row12446Orientation.signs 32 0xb652653263403240421040535062605265436043634063b46043b34063b4b062b2a1b340b1a8a27676a3b1a3ba43a843b062b2a1b34065a984a9b1a8a27663b476a3b1a3ba43a8439643b062b2a1b34084a9b1a863b4b1a3ba43a843b043b062b2a1b34084a9b1a8a843b062b2a1213084a9b1a8a276b2a595a4b36476a3a843a543b143b0435043327084a953a7b3a493a463a484a381a370a3ba43a843a543a031))).map Grid.toRows)
private def box12446_7_gram7_run0 : Option (Grid 12) := box12446_7_gram7_run0Rows.map Grid.ofRows
private theorem box12446_7_gram7_run0_eq : (box12446_7_gram6_left.bind (run row12446Orientation.signs 32 0xb652653263403240421040535062605265436043634063b46043b34063b4b062b2a1b340b1a8a27676a3b1a3ba43a843b062b2a1b34065a984a9b1a8a27663b476a3b1a3ba43a8439643b062b2a1b34084a9b1a863b4b1a3ba43a843b043b062b2a1b34084a9b1a8a843b062b2a1213084a9b1a8a276b2a595a4b36476a3a843a543b143b0435043327084a953a7b3a493a463a484a381a370a3ba43a843a543a031)) = box12446_7_gram7_run0 := by decide +kernel

private def box12446_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram7_run0.bind (run row12446Orientation.signs 32 0xb652653263403240421040535062605265436043634063b46043b34063b4b062b2a1b340b1a8a27676a3b1a3ba43a843b062b2a1b34065a984a9b1a8a27663b476a3b1a3ba43a8439643b062b2a1b34084a9b1a863b4b1a3ba43a843b043b062b2a1))).map Grid.toRows)
private def box12446_7_gram7_run32 : Option (Grid 12) := box12446_7_gram7_run32Rows.map Grid.ofRows
private theorem box12446_7_gram7_run32_eq : (box12446_7_gram7_run0.bind (run row12446Orientation.signs 32 0xb652653263403240421040535062605265436043634063b46043b34063b4b062b2a1b340b1a8a27676a3b1a3ba43a843b062b2a1b34065a984a9b1a8a27663b476a3b1a3ba43a8439643b062b2a1b34084a9b1a863b4b1a3ba43a843b043b062b2a1)) = box12446_7_gram7_run32 := by decide +kernel

private def box12446_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram7_run32.bind (run row12446Orientation.signs 17 0xb652653263403240421040535062605265436043634063b46043b34063b4b062b2a1))).map Grid.toRows)
private def box12446_7_gram7_run64 : Option (Grid 12) := box12446_7_gram7_run64Rows.map Grid.ofRows
private theorem box12446_7_gram7_run64_eq : (box12446_7_gram7_run32.bind (run row12446Orientation.signs 17 0xb652653263403240421040535062605265436043634063b46043b34063b4b062b2a1)) = box12446_7_gram7_run64 := by decide +kernel

private theorem box12446_7_gram7_run : box12446_7_gram6_left.bind (run row12446Orientation.signs 81 0xb652653263403240421040535062605265436043634063b46043b34063b4b062b2a1b340b1a8a27676a3b1a3ba43a843b062b2a1b34065a984a9b1a8a27663b476a3b1a3ba43a8439643b062b2a1b34084a9b1a863b4b1a3ba43a843b043b062b2a1b34084a9b1a8a843b062b2a1213084a9b1a8a276b2a595a4b36476a3a843a543b143b0435043327084a953a7b3a493a463a484a381a370a3ba43a843a543a031) = box12446_7_gram7_run64 :=
  run_from_eq row12446Orientation.signs 32 49 0xb652653263403240421040535062605265436043634063b46043b34063b4b062b2a1b340b1a8a27676a3b1a3ba43a843b062b2a1b34065a984a9b1a8a27663b476a3b1a3ba43a8439643b062b2a1b34084a9b1a863b4b1a3ba43a843b043b062b2a1b34084a9b1a8a843b062b2a1213084a9b1a8a276b2a595a4b36476a3a843a543b143b0435043327084a953a7b3a493a463a484a381a370a3ba43a843a543a031 box12446_7_gram7_run0_eq (run_from_eq row12446Orientation.signs 32 17 0xb652653263403240421040535062605265436043634063b46043b34063b4b062b2a1b340b1a8a27676a3b1a3ba43a843b062b2a1b34065a984a9b1a8a27663b476a3b1a3ba43a8439643b062b2a1b34084a9b1a863b4b1a3ba43a843b043b062b2a1 box12446_7_gram7_run32_eq (box12446_7_gram7_run64_eq))

def box12446_7_gram7 : Tree 12 := .close 81 0xb652653263403240421040535062605265436043634063b46043b34063b4b062b2a1b340b1a8a27676a3b1a3ba43a843b062b2a1b34065a984a9b1a8a27663b476a3b1a3ba43a8439643b062b2a1b34084a9b1a863b4b1a3ba43a843b043b062b2a1b34084a9b1a8a843b062b2a1213084a9b1a8a276b2a595a4b36476a3a843a543b143b0435043327084a953a7b3a493a463a484a381a370a3ba43a843a543a031
private theorem box12446_7_gram7_checked : box12446_7_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12446_7_gram7_run (by decide +kernel)

private def box12446_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram6_right.bind (run row12446Orientation.signs 9 0x213053a74253a5433270a27676a370a3a043))).map Grid.toRows)
private def box12446_7_gram8_run0 : Option (Grid 12) := box12446_7_gram8_run0Rows.map Grid.ofRows
private theorem box12446_7_gram8_run0_eq : (box12446_7_gram6_right.bind (run row12446Orientation.signs 9 0x213053a74253a5433270a27676a370a3a043)) = box12446_7_gram8_run0 := by decide +kernel

private theorem box12446_7_gram8_run : box12446_7_gram6_right.bind (run row12446Orientation.signs 9 0x213053a74253a5433270a27676a370a3a043) = box12446_7_gram8_run0 :=
  box12446_7_gram8_run0_eq

private def box12446_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram8_run0 0 0 3 4 (31532748710247) false).map Grid.toRows)
private def box12446_7_gram8_left : Option (Grid 12) := box12446_7_gram8_leftRows.map Grid.ofRows
private theorem box12446_7_gram8_left_eq : splitChild? row12446Orientation.signs box12446_7_gram8_run0 0 0 3 4 (31532748710247) false = box12446_7_gram8_left := by decide +kernel

private def box12446_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram8_run0 0 0 3 4 (31532748710247) true).map Grid.toRows)
private def box12446_7_gram8_right : Option (Grid 12) := box12446_7_gram8_rightRows.map Grid.ofRows
private theorem box12446_7_gram8_right_eq : splitChild? row12446Orientation.signs box12446_7_gram8_run0 0 0 3 4 (31532748710247) true = box12446_7_gram8_right := by decide +kernel

private def box12446_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram8_left.bind (run row12446Orientation.signs 32 0x3021324021404230213042b632b54253b243b340324053a7b384b08484934253a543b043b052b2a132404210b1a853a7b2a593a4ba43a843a543b143814350434031))).map Grid.toRows)
private def box12446_7_gram9_run0 : Option (Grid 12) := box12446_7_gram9_run0Rows.map Grid.ofRows
private theorem box12446_7_gram9_run0_eq : (box12446_7_gram8_left.bind (run row12446Orientation.signs 32 0x3021324021404230213042b632b54253b243b340324053a7b384b08484934253a543b043b052b2a132404210b1a853a7b2a593a4ba43a843a543b143814350434031)) = box12446_7_gram9_run0 := by decide +kernel

private def box12446_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram9_run0.bind (run row12446Orientation.signs 1 0x3021))).map Grid.toRows)
private def box12446_7_gram9_run32 : Option (Grid 12) := box12446_7_gram9_run32Rows.map Grid.ofRows
private theorem box12446_7_gram9_run32_eq : (box12446_7_gram9_run0.bind (run row12446Orientation.signs 1 0x3021)) = box12446_7_gram9_run32 := by decide +kernel

private theorem box12446_7_gram9_run : box12446_7_gram8_left.bind (run row12446Orientation.signs 33 0x3021324021404230213042b632b54253b243b340324053a7b384b08484934253a543b043b052b2a132404210b1a853a7b2a593a4ba43a843a543b143814350434031) = box12446_7_gram9_run32 :=
  run_from_eq row12446Orientation.signs 32 1 0x3021324021404230213042b632b54253b243b340324053a7b384b08484934253a543b043b052b2a132404210b1a853a7b2a593a4ba43a843a543b143814350434031 box12446_7_gram9_run0_eq (box12446_7_gram9_run32_eq)

def box12446_7_gram9 : Tree 12 := .close 33 0x3021324021404230213042b632b54253b243b340324053a7b384b08484934253a543b043b052b2a132404210b1a853a7b2a593a4ba43a843a543b143814350434031
private theorem box12446_7_gram9_checked : box12446_7_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box12446_7_gram9_run (by decide +kernel)

private def box12446_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram8_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031))).map Grid.toRows)
private def box12446_7_gram10_run0 : Option (Grid 12) := box12446_7_gram10_run0Rows.map Grid.ofRows
private theorem box12446_7_gram10_run0_eq : (box12446_7_gram8_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031)) = box12446_7_gram10_run0 := by decide +kernel

private theorem box12446_7_gram10_run : box12446_7_gram8_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031) = box12446_7_gram10_run0 :=
  box12446_7_gram10_run0_eq

def box12446_7_gram10 : Tree 12 := .close 8 0x6043603263403240421063a460434031
private theorem box12446_7_gram10_checked : box12446_7_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box12446_7_gram10_run (by decide +kernel)

def box12446_7_gram8 : Tree 12 := .split 9 0x213053a74253a5433270a27676a370a3a043 3 4 (31532748710247) box12446_7_gram9 box12446_7_gram10
private theorem box12446_7_gram8_checked : box12446_7_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_7_gram8_run box12446_7_gram8_left_eq box12446_7_gram8_right_eq box12446_7_gram9_checked box12446_7_gram10_checked

def box12446_7_gram6 : Tree 12 := .split 9 0x84a9a84384a9b064a843604384a963a44031 3 10 (-120861163469356) box12446_7_gram7 box12446_7_gram8
private theorem box12446_7_gram6_checked : box12446_7_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_7_gram6_run box12446_7_gram6_left_eq box12446_7_gram6_right_eq box12446_7_gram7_checked box12446_7_gram8_checked

private def box12446_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12446_7_gram11_run0 : Option (Grid 12) := box12446_7_gram11_run0Rows.map Grid.ofRows
private theorem box12446_7_gram11_run0_eq : (box12446_7_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031)) = box12446_7_gram11_run0 := by decide +kernel

private theorem box12446_7_gram11_run : box12446_7_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031) = box12446_7_gram11_run0 :=
  box12446_7_gram11_run0_eq

def box12446_7_gram11 : Tree 12 := .close 3 0x432042534031
private theorem box12446_7_gram11_checked : box12446_7_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_7_gram11_run (by decide +kernel)

def box12446_7_gram5 : Tree 12 := .split 0 0x0 3 4 (41918895947714) box12446_7_gram6 box12446_7_gram11
private theorem box12446_7_gram5_checked : box12446_7_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_7_gram5_run box12446_7_gram5_left_eq box12446_7_gram5_right_eq box12446_7_gram6_checked box12446_7_gram11_checked

def box12446_7_gram3 : Tree 12 := .split 1 0xa394 3 10 (-136970116989458) box12446_7_gram4 box12446_7_gram5
private theorem box12446_7_gram3_checked : box12446_7_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_7_gram3_run box12446_7_gram3_left_eq box12446_7_gram3_right_eq box12446_7_gram4_checked box12446_7_gram5_checked

private def box12446_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram2_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_7_gram12_run0 : Option (Grid 12) := box12446_7_gram12_run0Rows.map Grid.ofRows
private theorem box12446_7_gram12_run0_eq : (box12446_7_gram2_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_7_gram12_run0 := by decide +kernel

private theorem box12446_7_gram12_run : box12446_7_gram2_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_7_gram12_run0 :=
  box12446_7_gram12_run0_eq

def box12446_7_gram12 : Tree 12 := .close 2 0x43204031
private theorem box12446_7_gram12_checked : box12446_7_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_7_gram12_run (by decide +kernel)

def box12446_7_gram2 : Tree 12 := .split 2 0xb3a4a083 3 4 (62691190422649) box12446_7_gram3 box12446_7_gram12
private theorem box12446_7_gram2_checked : box12446_7_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_7_gram2_run box12446_7_gram2_left_eq box12446_7_gram2_right_eq box12446_7_gram3_checked box12446_7_gram12_checked

private theorem box12446_7_gram13_run : box12446_7_gram1_right.bind (run row12446Orientation.signs 0 0x0) = box12446_7_gram1_right :=
  run_from_zero row12446Orientation.signs 0 box12446_7_gram1_right

private def box12446_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram1_right 0 0 3 4 (62691190422649) false).map Grid.toRows)
private def box12446_7_gram13_left : Option (Grid 12) := box12446_7_gram13_leftRows.map Grid.ofRows
private theorem box12446_7_gram13_left_eq : splitChild? row12446Orientation.signs box12446_7_gram1_right 0 0 3 4 (62691190422649) false = box12446_7_gram13_left := by decide +kernel

private def box12446_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram1_right 0 0 3 4 (62691190422649) true).map Grid.toRows)
private def box12446_7_gram13_right : Option (Grid 12) := box12446_7_gram13_rightRows.map Grid.ofRows
private theorem box12446_7_gram13_right_eq : splitChild? row12446Orientation.signs box12446_7_gram1_right 0 0 3 4 (62691190422649) true = box12446_7_gram13_right := by decide +kernel

private theorem box12446_7_gram14_run : box12446_7_gram13_left.bind (run row12446Orientation.signs 0 0x0) = box12446_7_gram13_left :=
  run_from_zero row12446Orientation.signs 0 box12446_7_gram13_left

private def box12446_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram13_left 0 0 3 10 (-67748846630492) false).map Grid.toRows)
private def box12446_7_gram14_left : Option (Grid 12) := box12446_7_gram14_leftRows.map Grid.ofRows
private theorem box12446_7_gram14_left_eq : splitChild? row12446Orientation.signs box12446_7_gram13_left 0 0 3 10 (-67748846630492) false = box12446_7_gram14_left := by decide +kernel

private def box12446_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram13_left 0 0 3 10 (-67748846630492) true).map Grid.toRows)
private def box12446_7_gram14_right : Option (Grid 12) := box12446_7_gram14_rightRows.map Grid.ofRows
private theorem box12446_7_gram14_right_eq : splitChild? row12446Orientation.signs box12446_7_gram13_left 0 0 3 10 (-67748846630492) true = box12446_7_gram14_right := by decide +kernel

private def box12446_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram14_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_7_gram15_run0 : Option (Grid 12) := box12446_7_gram15_run0Rows.map Grid.ofRows
private theorem box12446_7_gram15_run0_eq : (box12446_7_gram14_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_7_gram15_run0 := by decide +kernel

private theorem box12446_7_gram15_run : box12446_7_gram14_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_7_gram15_run0 :=
  box12446_7_gram15_run0_eq

private def box12446_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram15_run0 0 0 3 4 (41918895947714) false).map Grid.toRows)
private def box12446_7_gram15_left : Option (Grid 12) := box12446_7_gram15_leftRows.map Grid.ofRows
private theorem box12446_7_gram15_left_eq : splitChild? row12446Orientation.signs box12446_7_gram15_run0 0 0 3 4 (41918895947714) false = box12446_7_gram15_left := by decide +kernel

private def box12446_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram15_run0 0 0 3 4 (41918895947714) true).map Grid.toRows)
private def box12446_7_gram15_right : Option (Grid 12) := box12446_7_gram15_rightRows.map Grid.ofRows
private theorem box12446_7_gram15_right_eq : splitChild? row12446Orientation.signs box12446_7_gram15_run0 0 0 3 4 (41918895947714) true = box12446_7_gram15_right := by decide +kernel

private def box12446_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031))).map Grid.toRows)
private def box12446_7_gram16_run0 : Option (Grid 12) := box12446_7_gram16_run0Rows.map Grid.ofRows
private theorem box12446_7_gram16_run0_eq : (box12446_7_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031)) = box12446_7_gram16_run0 := by decide +kernel

private theorem box12446_7_gram16_run : box12446_7_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031) = box12446_7_gram16_run0 :=
  box12446_7_gram16_run0_eq

private def box12446_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram16_run0 0 0 3 10 (-86250528289873) false).map Grid.toRows)
private def box12446_7_gram16_left : Option (Grid 12) := box12446_7_gram16_leftRows.map Grid.ofRows
private theorem box12446_7_gram16_left_eq : splitChild? row12446Orientation.signs box12446_7_gram16_run0 0 0 3 10 (-86250528289873) false = box12446_7_gram16_left := by decide +kernel

private def box12446_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram16_run0 0 0 3 10 (-86250528289873) true).map Grid.toRows)
private def box12446_7_gram16_right : Option (Grid 12) := box12446_7_gram16_rightRows.map Grid.ofRows
private theorem box12446_7_gram16_right_eq : splitChild? row12446Orientation.signs box12446_7_gram16_run0 0 0 3 10 (-86250528289873) true = box12446_7_gram16_right := by decide +kernel

private def box12446_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram16_left.bind (run row12446Orientation.signs 3 0xa27693a4a031))).map Grid.toRows)
private def box12446_7_gram17_run0 : Option (Grid 12) := box12446_7_gram17_run0Rows.map Grid.ofRows
private theorem box12446_7_gram17_run0_eq : (box12446_7_gram16_left.bind (run row12446Orientation.signs 3 0xa27693a4a031)) = box12446_7_gram17_run0 := by decide +kernel

private theorem box12446_7_gram17_run : box12446_7_gram16_left.bind (run row12446Orientation.signs 3 0xa27693a4a031) = box12446_7_gram17_run0 :=
  box12446_7_gram17_run0_eq

private def box12446_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram17_run0 0 0 3 4 (31532748710247) false).map Grid.toRows)
private def box12446_7_gram17_left : Option (Grid 12) := box12446_7_gram17_leftRows.map Grid.ofRows
private theorem box12446_7_gram17_left_eq : splitChild? row12446Orientation.signs box12446_7_gram17_run0 0 0 3 4 (31532748710247) false = box12446_7_gram17_left := by decide +kernel

private def box12446_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_7_gram17_run0 0 0 3 4 (31532748710247) true).map Grid.toRows)
private def box12446_7_gram17_right : Option (Grid 12) := box12446_7_gram17_rightRows.map Grid.ofRows
private theorem box12446_7_gram17_right_eq : splitChild? row12446Orientation.signs box12446_7_gram17_run0 0 0 3 4 (31532748710247) true = box12446_7_gram17_right := by decide +kernel

private def box12446_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram17_left.bind (run row12446Orientation.signs 25 0xb043b062b2404210b398b943b0436043b06263a02130b384b0648493b243604363a032a04210b39893a463a4b943a0434031))).map Grid.toRows)
private def box12446_7_gram18_run0 : Option (Grid 12) := box12446_7_gram18_run0Rows.map Grid.ofRows
private theorem box12446_7_gram18_run0_eq : (box12446_7_gram17_left.bind (run row12446Orientation.signs 25 0xb043b062b2404210b398b943b0436043b06263a02130b384b0648493b243604363a032a04210b39893a463a4b943a0434031)) = box12446_7_gram18_run0 := by decide +kernel

private theorem box12446_7_gram18_run : box12446_7_gram17_left.bind (run row12446Orientation.signs 25 0xb043b062b2404210b398b943b0436043b06263a02130b384b0648493b243604363a032a04210b39893a463a4b943a0434031) = box12446_7_gram18_run0 :=
  box12446_7_gram18_run0_eq

def box12446_7_gram18 : Tree 12 := .close 25 0xb043b062b2404210b398b943b0436043b06263a02130b384b0648493b243604363a032a04210b39893a463a4b943a0434031
private theorem box12446_7_gram18_checked : box12446_7_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box12446_7_gram18_run (by decide +kernel)

private def box12446_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram17_right.bind (run row12446Orientation.signs 11 0x32a663b4b38484933240a2304210b3a493a4a0434031))).map Grid.toRows)
private def box12446_7_gram19_run0 : Option (Grid 12) := box12446_7_gram19_run0Rows.map Grid.ofRows
private theorem box12446_7_gram19_run0_eq : (box12446_7_gram17_right.bind (run row12446Orientation.signs 11 0x32a663b4b38484933240a2304210b3a493a4a0434031)) = box12446_7_gram19_run0 := by decide +kernel

private theorem box12446_7_gram19_run : box12446_7_gram17_right.bind (run row12446Orientation.signs 11 0x32a663b4b38484933240a2304210b3a493a4a0434031) = box12446_7_gram19_run0 :=
  box12446_7_gram19_run0_eq

def box12446_7_gram19 : Tree 12 := .close 11 0x32a663b4b38484933240a2304210b3a493a4a0434031
private theorem box12446_7_gram19_checked : box12446_7_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_7_gram19_run (by decide +kernel)

def box12446_7_gram17 : Tree 12 := .split 3 0xa27693a4a031 3 4 (31532748710247) box12446_7_gram18 box12446_7_gram19
private theorem box12446_7_gram17_checked : box12446_7_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_7_gram17_run box12446_7_gram17_left_eq box12446_7_gram17_right_eq box12446_7_gram18_checked box12446_7_gram19_checked

private def box12446_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram16_right.bind (run row12446Orientation.signs 29 0xa162a261a23121306120321021a621a3a261a23121306120321021a3a2302130321021a36043a03163a032a0a230213032a7a276a143a043a031))).map Grid.toRows)
private def box12446_7_gram20_run0 : Option (Grid 12) := box12446_7_gram20_run0Rows.map Grid.ofRows
private theorem box12446_7_gram20_run0_eq : (box12446_7_gram16_right.bind (run row12446Orientation.signs 29 0xa162a261a23121306120321021a621a3a261a23121306120321021a3a2302130321021a36043a03163a032a0a230213032a7a276a143a043a031)) = box12446_7_gram20_run0 := by decide +kernel

private theorem box12446_7_gram20_run : box12446_7_gram16_right.bind (run row12446Orientation.signs 29 0xa162a261a23121306120321021a621a3a261a23121306120321021a3a2302130321021a36043a03163a032a0a230213032a7a276a143a043a031) = box12446_7_gram20_run0 :=
  box12446_7_gram20_run0_eq

def box12446_7_gram20 : Tree 12 := .close 29 0xa162a261a23121306120321021a621a3a261a23121306120321021a3a2302130321021a36043a03163a032a0a230213032a7a276a143a043a031
private theorem box12446_7_gram20_checked : box12446_7_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box12446_7_gram20_run (by decide +kernel)

def box12446_7_gram16 : Tree 12 := .split 2 0x63a44031 3 10 (-86250528289873) box12446_7_gram17 box12446_7_gram20
private theorem box12446_7_gram16_checked : box12446_7_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_7_gram16_run box12446_7_gram16_left_eq box12446_7_gram16_right_eq box12446_7_gram17_checked box12446_7_gram20_checked

private def box12446_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram15_right.bind (run row12446Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12446_7_gram21_run0 : Option (Grid 12) := box12446_7_gram21_run0Rows.map Grid.ofRows
private theorem box12446_7_gram21_run0_eq : (box12446_7_gram15_right.bind (run row12446Orientation.signs 3 0x432042534031)) = box12446_7_gram21_run0 := by decide +kernel

private theorem box12446_7_gram21_run : box12446_7_gram15_right.bind (run row12446Orientation.signs 3 0x432042534031) = box12446_7_gram21_run0 :=
  box12446_7_gram21_run0_eq

def box12446_7_gram21 : Tree 12 := .close 3 0x432042534031
private theorem box12446_7_gram21_checked : box12446_7_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_7_gram21_run (by decide +kernel)

def box12446_7_gram15 : Tree 12 := .split 1 0xa083 3 4 (41918895947714) box12446_7_gram16 box12446_7_gram21
private theorem box12446_7_gram15_checked : box12446_7_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box12446_7_gram15_run box12446_7_gram15_left_eq box12446_7_gram15_right_eq box12446_7_gram16_checked box12446_7_gram21_checked

private def box12446_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram14_right.bind (run row12446Orientation.signs 11 0x72a6a2317621723021306120321021a370a3a273a031))).map Grid.toRows)
private def box12446_7_gram22_run0 : Option (Grid 12) := box12446_7_gram22_run0Rows.map Grid.ofRows
private theorem box12446_7_gram22_run0_eq : (box12446_7_gram14_right.bind (run row12446Orientation.signs 11 0x72a6a2317621723021306120321021a370a3a273a031)) = box12446_7_gram22_run0 := by decide +kernel

private theorem box12446_7_gram22_run : box12446_7_gram14_right.bind (run row12446Orientation.signs 11 0x72a6a2317621723021306120321021a370a3a273a031) = box12446_7_gram22_run0 :=
  box12446_7_gram22_run0_eq

def box12446_7_gram22 : Tree 12 := .close 11 0x72a6a2317621723021306120321021a370a3a273a031
private theorem box12446_7_gram22_checked : box12446_7_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box12446_7_gram22_run (by decide +kernel)

def box12446_7_gram14 : Tree 12 := .split 0 0x0 3 10 (-67748846630492) box12446_7_gram15 box12446_7_gram22
private theorem box12446_7_gram14_checked : box12446_7_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box12446_7_gram14_run box12446_7_gram14_left_eq box12446_7_gram14_right_eq box12446_7_gram15_checked box12446_7_gram22_checked

private def box12446_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram13_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_7_gram23_run0 : Option (Grid 12) := box12446_7_gram23_run0Rows.map Grid.ofRows
private theorem box12446_7_gram23_run0_eq : (box12446_7_gram13_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_7_gram23_run0 := by decide +kernel

private theorem box12446_7_gram23_run : box12446_7_gram13_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_7_gram23_run0 :=
  box12446_7_gram23_run0_eq

def box12446_7_gram23 : Tree 12 := .close 2 0x43204031
private theorem box12446_7_gram23_checked : box12446_7_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box12446_7_gram23_run (by decide +kernel)

def box12446_7_gram13 : Tree 12 := .split 0 0x0 3 4 (62691190422649) box12446_7_gram14 box12446_7_gram23
private theorem box12446_7_gram13_checked : box12446_7_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_7_gram13_run box12446_7_gram13_left_eq box12446_7_gram13_right_eq box12446_7_gram14_checked box12446_7_gram23_checked

def box12446_7_gram1 : Tree 12 := .split 0 0x0 3 10 (-104752209949254) box12446_7_gram2 box12446_7_gram13
private theorem box12446_7_gram1_checked : box12446_7_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_7_gram1_run box12446_7_gram1_left_eq box12446_7_gram1_right_eq box12446_7_gram2_checked box12446_7_gram13_checked

private def box12446_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_7_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_7_gram24_run0 : Option (Grid 12) := box12446_7_gram24_run0Rows.map Grid.ofRows
private theorem box12446_7_gram24_run0_eq : (box12446_7_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_7_gram24_run0 := by decide +kernel

private theorem box12446_7_gram24_run : box12446_7_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_7_gram24_run0 :=
  box12446_7_gram24_run0_eq

def box12446_7_gram24 : Tree 12 := .close 1 0x3041
private theorem box12446_7_gram24_checked : box12446_7_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_7_gram24_run (by decide +kernel)

def box12446_7_gram0 : Tree 12 := .split 7 0x213063b4b1a461a4a372a0723270 3 4 (104235779372519) box12446_7_gram1 box12446_7_gram24
private theorem box12446_7_gram0_checked : box12446_7_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_7_start = true :=
  Tree.checkToFrom_split_eq box12446_7_gram0_run box12446_7_gram0_left_eq box12446_7_gram0_right_eq box12446_7_gram1_checked box12446_7_gram24_checked

def box12446_7 : CoherenceTree 12 := .box box12446_7_gram0

theorem box12446_7_checked : box12446_7.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12446_7_gram0)
    box12446_7_start_eq box12446_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
