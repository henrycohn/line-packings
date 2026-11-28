module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12446_8_start : Option (Grid 12) := box12446_8_startRows.map Grid.ofRows
private theorem box12446_8_start_eq : (some (angleStart row12446Pattern row12446Cuts (206743370393976, 207112806300908))) = box12446_8_start := by decide +kernel

private def box12446_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_start.bind (run row12446Orientation.signs 7 0xa27663b4b1a461a4a07221303210))).map Grid.toRows)
private def box12446_8_gram0_run0 : Option (Grid 12) := box12446_8_gram0_run0Rows.map Grid.ofRows
private theorem box12446_8_gram0_run0_eq : (box12446_8_start.bind (run row12446Orientation.signs 7 0xa27663b4b1a461a4a07221303210)) = box12446_8_gram0_run0 := by decide +kernel

private theorem box12446_8_gram0_run : box12446_8_start.bind (run row12446Orientation.signs 7 0xa27663b4b1a461a4a07221303210) = box12446_8_gram0_run0 :=
  box12446_8_gram0_run0_eq

private def box12446_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram0_run0 0 0 3 4 (104340977294766) false).map Grid.toRows)
private def box12446_8_gram0_left : Option (Grid 12) := box12446_8_gram0_leftRows.map Grid.ofRows
private theorem box12446_8_gram0_left_eq : splitChild? row12446Orientation.signs box12446_8_gram0_run0 0 0 3 4 (104340977294766) false = box12446_8_gram0_left := by decide +kernel

private def box12446_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram0_run0 0 0 3 4 (104340977294766) true).map Grid.toRows)
private def box12446_8_gram0_right : Option (Grid 12) := box12446_8_gram0_rightRows.map Grid.ofRows
private theorem box12446_8_gram0_right_eq : splitChild? row12446Orientation.signs box12446_8_gram0_run0 0 0 3 4 (104340977294766) true = box12446_8_gram0_right := by decide +kernel

private theorem box12446_8_gram1_run : box12446_8_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_8_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_8_gram0_left

private def box12446_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram0_left 0 0 3 10 (-104859493136864) false).map Grid.toRows)
private def box12446_8_gram1_left : Option (Grid 12) := box12446_8_gram1_leftRows.map Grid.ofRows
private theorem box12446_8_gram1_left_eq : splitChild? row12446Orientation.signs box12446_8_gram0_left 0 0 3 10 (-104859493136864) false = box12446_8_gram1_left := by decide +kernel

private def box12446_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram0_left 0 0 3 10 (-104859493136864) true).map Grid.toRows)
private def box12446_8_gram1_right : Option (Grid 12) := box12446_8_gram1_rightRows.map Grid.ofRows
private theorem box12446_8_gram1_right_eq : splitChild? row12446Orientation.signs box12446_8_gram0_left 0 0 3 10 (-104859493136864) true = box12446_8_gram1_right := by decide +kernel

private def box12446_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram1_left.bind (run row12446Orientation.signs 5 0x84a953a7b3a4a543a831))).map Grid.toRows)
private def box12446_8_gram2_run0 : Option (Grid 12) := box12446_8_gram2_run0Rows.map Grid.ofRows
private theorem box12446_8_gram2_run0_eq : (box12446_8_gram1_left.bind (run row12446Orientation.signs 5 0x84a953a7b3a4a543a831)) = box12446_8_gram2_run0 := by decide +kernel

private theorem box12446_8_gram2_run : box12446_8_gram1_left.bind (run row12446Orientation.signs 5 0x84a953a7b3a4a543a831) = box12446_8_gram2_run0 :=
  box12446_8_gram2_run0_eq

private def box12446_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram2_run0 0 0 3 4 (63286005846429) false).map Grid.toRows)
private def box12446_8_gram2_left : Option (Grid 12) := box12446_8_gram2_leftRows.map Grid.ofRows
private theorem box12446_8_gram2_left_eq : splitChild? row12446Orientation.signs box12446_8_gram2_run0 0 0 3 4 (63286005846429) false = box12446_8_gram2_left := by decide +kernel

private def box12446_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram2_run0 0 0 3 4 (63286005846429) true).map Grid.toRows)
private def box12446_8_gram2_right : Option (Grid 12) := box12446_8_gram2_rightRows.map Grid.ofRows
private theorem box12446_8_gram2_right_eq : splitChild? row12446Orientation.signs box12446_8_gram2_run0 0 0 3 4 (63286005846429) true = box12446_8_gram2_right := by decide +kernel

private def box12446_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram2_left.bind (run row12446Orientation.signs 2 0x63a4a394))).map Grid.toRows)
private def box12446_8_gram3_run0 : Option (Grid 12) := box12446_8_gram3_run0Rows.map Grid.ofRows
private theorem box12446_8_gram3_run0_eq : (box12446_8_gram2_left.bind (run row12446Orientation.signs 2 0x63a4a394)) = box12446_8_gram3_run0 := by decide +kernel

private theorem box12446_8_gram3_run : box12446_8_gram2_left.bind (run row12446Orientation.signs 2 0x63a4a394) = box12446_8_gram3_run0 :=
  box12446_8_gram3_run0_eq

private def box12446_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram3_run0 0 0 3 10 (-136273168256467) false).map Grid.toRows)
private def box12446_8_gram3_left : Option (Grid 12) := box12446_8_gram3_leftRows.map Grid.ofRows
private theorem box12446_8_gram3_left_eq : splitChild? row12446Orientation.signs box12446_8_gram3_run0 0 0 3 10 (-136273168256467) false = box12446_8_gram3_left := by decide +kernel

private def box12446_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram3_run0 0 0 3 10 (-136273168256467) true).map Grid.toRows)
private def box12446_8_gram3_right : Option (Grid 12) := box12446_8_gram3_rightRows.map Grid.ofRows
private theorem box12446_8_gram3_right_eq : splitChild? row12446Orientation.signs box12446_8_gram3_run0 0 0 3 10 (-136273168256467) true = box12446_8_gram3_right := by decide +kernel

private def box12446_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram3_left.bind (run row12446Orientation.signs 20 0x312021bab1a8a27632b5a89476a3b2a184a9b1a853a7a276b3a463a4a89476a384a381a3ba43a543))).map Grid.toRows)
private def box12446_8_gram4_run0 : Option (Grid 12) := box12446_8_gram4_run0Rows.map Grid.ofRows
private theorem box12446_8_gram4_run0_eq : (box12446_8_gram3_left.bind (run row12446Orientation.signs 20 0x312021bab1a8a27632b5a89476a3b2a184a9b1a853a7a276b3a463a4a89476a384a381a3ba43a543)) = box12446_8_gram4_run0 := by decide +kernel

private theorem box12446_8_gram4_run : box12446_8_gram3_left.bind (run row12446Orientation.signs 20 0x312021bab1a8a27632b5a89476a3b2a184a9b1a853a7a276b3a463a4a89476a384a381a3ba43a543) = box12446_8_gram4_run0 :=
  box12446_8_gram4_run0_eq

def box12446_8_gram4 : Tree 12 := .close 20 0x312021bab1a8a27632b5a89476a3b2a184a9b1a853a7a276b3a463a4a89476a384a381a3ba43a543
private theorem box12446_8_gram4_checked : box12446_8_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_8_gram4_run (by decide +kernel)

private def box12446_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram3_right.bind (run row12446Orientation.signs 1 0x3270))).map Grid.toRows)
private def box12446_8_gram5_run0 : Option (Grid 12) := box12446_8_gram5_run0Rows.map Grid.ofRows
private theorem box12446_8_gram5_run0_eq : (box12446_8_gram3_right.bind (run row12446Orientation.signs 1 0x3270)) = box12446_8_gram5_run0 := by decide +kernel

private theorem box12446_8_gram5_run : box12446_8_gram3_right.bind (run row12446Orientation.signs 1 0x3270) = box12446_8_gram5_run0 :=
  box12446_8_gram5_run0_eq

private def box12446_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram5_run0 0 0 3 4 (42758520122260) false).map Grid.toRows)
private def box12446_8_gram5_left : Option (Grid 12) := box12446_8_gram5_leftRows.map Grid.ofRows
private theorem box12446_8_gram5_left_eq : splitChild? row12446Orientation.signs box12446_8_gram5_run0 0 0 3 4 (42758520122260) false = box12446_8_gram5_left := by decide +kernel

private def box12446_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram5_run0 0 0 3 4 (42758520122260) true).map Grid.toRows)
private def box12446_8_gram5_right : Option (Grid 12) := box12446_8_gram5_rightRows.map Grid.ofRows
private theorem box12446_8_gram5_right_eq : splitChild? row12446Orientation.signs box12446_8_gram5_run0 0 0 3 4 (42758520122260) true = box12446_8_gram5_right := by decide +kernel

private def box12446_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram5_left.bind (run row12446Orientation.signs 3 0xb06460434031))).map Grid.toRows)
private def box12446_8_gram6_run0 : Option (Grid 12) := box12446_8_gram6_run0Rows.map Grid.ofRows
private theorem box12446_8_gram6_run0_eq : (box12446_8_gram5_left.bind (run row12446Orientation.signs 3 0xb06460434031)) = box12446_8_gram6_run0 := by decide +kernel

private theorem box12446_8_gram6_run : box12446_8_gram5_left.bind (run row12446Orientation.signs 3 0xb06460434031) = box12446_8_gram6_run0 :=
  box12446_8_gram6_run0_eq

private def box12446_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram6_run0 0 0 3 10 (-120566330696666) false).map Grid.toRows)
private def box12446_8_gram6_left : Option (Grid 12) := box12446_8_gram6_leftRows.map Grid.ofRows
private theorem box12446_8_gram6_left_eq : splitChild? row12446Orientation.signs box12446_8_gram6_run0 0 0 3 10 (-120566330696666) false = box12446_8_gram6_left := by decide +kernel

private def box12446_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram6_run0 0 0 3 10 (-120566330696666) true).map Grid.toRows)
private def box12446_8_gram6_right : Option (Grid 12) := box12446_8_gram6_rightRows.map Grid.ofRows
private theorem box12446_8_gram6_right_eq : splitChild? row12446Orientation.signs box12446_8_gram6_run0 0 0 3 10 (-120566330696666) true = box12446_8_gram6_right := by decide +kernel

private def box12446_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram6_left.bind (run row12446Orientation.signs 32 0x326432544263425363403240425340535062321021bab1a8a27676a3b1a3ba43a84365436043b340634063b46043b052b34063b4b0625062b2a1b34065a984a9b1a8a27676a3b1a3ba43a8436043b062b2a1b34084a9b1a863b4b1a3ba43a843b062b2a1b340a27676a3b062b2a184a9b1a863b4b1a3ba43a843b340b062b2a1213084a9b1a8a276b2a576a3a843a543b04360435043327084a953a7b3a463a484a381a370a3a083ba43a843a543a031))).map Grid.toRows)
private def box12446_8_gram7_run0 : Option (Grid 12) := box12446_8_gram7_run0Rows.map Grid.ofRows
private theorem box12446_8_gram7_run0_eq : (box12446_8_gram6_left.bind (run row12446Orientation.signs 32 0x326432544263425363403240425340535062321021bab1a8a27676a3b1a3ba43a84365436043b340634063b46043b052b34063b4b0625062b2a1b34065a984a9b1a8a27676a3b1a3ba43a8436043b062b2a1b34084a9b1a863b4b1a3ba43a843b062b2a1b340a27676a3b062b2a184a9b1a863b4b1a3ba43a843b340b062b2a1213084a9b1a8a276b2a576a3a843a543b04360435043327084a953a7b3a463a484a381a370a3a083ba43a843a543a031)) = box12446_8_gram7_run0 := by decide +kernel

private def box12446_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram7_run0.bind (run row12446Orientation.signs 32 0x326432544263425363403240425340535062321021bab1a8a27676a3b1a3ba43a84365436043b340634063b46043b052b34063b4b0625062b2a1b34065a984a9b1a8a27676a3b1a3ba43a8436043b062b2a1b34084a9b1a863b4b1a3ba43a843b062b2a1b340a27676a3b062b2a184a9))).map Grid.toRows)
private def box12446_8_gram7_run32 : Option (Grid 12) := box12446_8_gram7_run32Rows.map Grid.ofRows
private theorem box12446_8_gram7_run32_eq : (box12446_8_gram7_run0.bind (run row12446Orientation.signs 32 0x326432544263425363403240425340535062321021bab1a8a27676a3b1a3ba43a84365436043b340634063b46043b052b34063b4b0625062b2a1b34065a984a9b1a8a27676a3b1a3ba43a8436043b062b2a1b34084a9b1a863b4b1a3ba43a843b062b2a1b340a27676a3b062b2a184a9)) = box12446_8_gram7_run32 := by decide +kernel

private def box12446_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram7_run32.bind (run row12446Orientation.signs 24 0x326432544263425363403240425340535062321021bab1a8a27676a3b1a3ba43a84365436043b340634063b46043b052))).map Grid.toRows)
private def box12446_8_gram7_run64 : Option (Grid 12) := box12446_8_gram7_run64Rows.map Grid.ofRows
private theorem box12446_8_gram7_run64_eq : (box12446_8_gram7_run32.bind (run row12446Orientation.signs 24 0x326432544263425363403240425340535062321021bab1a8a27676a3b1a3ba43a84365436043b340634063b46043b052)) = box12446_8_gram7_run64 := by decide +kernel

private theorem box12446_8_gram7_run : box12446_8_gram6_left.bind (run row12446Orientation.signs 88 0x326432544263425363403240425340535062321021bab1a8a27676a3b1a3ba43a84365436043b340634063b46043b052b34063b4b0625062b2a1b34065a984a9b1a8a27676a3b1a3ba43a8436043b062b2a1b34084a9b1a863b4b1a3ba43a843b062b2a1b340a27676a3b062b2a184a9b1a863b4b1a3ba43a843b340b062b2a1213084a9b1a8a276b2a576a3a843a543b04360435043327084a953a7b3a463a484a381a370a3a083ba43a843a543a031) = box12446_8_gram7_run64 :=
  run_from_eq row12446Orientation.signs 32 56 0x326432544263425363403240425340535062321021bab1a8a27676a3b1a3ba43a84365436043b340634063b46043b052b34063b4b0625062b2a1b34065a984a9b1a8a27676a3b1a3ba43a8436043b062b2a1b34084a9b1a863b4b1a3ba43a843b062b2a1b340a27676a3b062b2a184a9b1a863b4b1a3ba43a843b340b062b2a1213084a9b1a8a276b2a576a3a843a543b04360435043327084a953a7b3a463a484a381a370a3a083ba43a843a543a031 box12446_8_gram7_run0_eq (run_from_eq row12446Orientation.signs 32 24 0x326432544263425363403240425340535062321021bab1a8a27676a3b1a3ba43a84365436043b340634063b46043b052b34063b4b0625062b2a1b34065a984a9b1a8a27676a3b1a3ba43a8436043b062b2a1b34084a9b1a863b4b1a3ba43a843b062b2a1b340a27676a3b062b2a184a9 box12446_8_gram7_run32_eq (box12446_8_gram7_run64_eq))

def box12446_8_gram7 : Tree 12 := .close 88 0x326432544263425363403240425340535062321021bab1a8a27676a3b1a3ba43a84365436043b340634063b46043b052b34063b4b0625062b2a1b34065a984a9b1a8a27676a3b1a3ba43a8436043b062b2a1b34084a9b1a863b4b1a3ba43a843b062b2a1b340a27676a3b062b2a184a9b1a863b4b1a3ba43a843b340b062b2a1213084a9b1a8a276b2a576a3a843a543b04360435043327084a953a7b3a463a484a381a370a3a083ba43a843a543a031
private theorem box12446_8_gram7_checked : box12446_8_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box12446_8_gram7_run (by decide +kernel)

private def box12446_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram6_right.bind (run row12446Orientation.signs 8 0x84a9a843213084a9a843a27693a476a3))).map Grid.toRows)
private def box12446_8_gram8_run0 : Option (Grid 12) := box12446_8_gram8_run0Rows.map Grid.ofRows
private theorem box12446_8_gram8_run0_eq : (box12446_8_gram6_right.bind (run row12446Orientation.signs 8 0x84a9a843213084a9a843a27693a476a3)) = box12446_8_gram8_run0 := by decide +kernel

private theorem box12446_8_gram8_run : box12446_8_gram6_right.bind (run row12446Orientation.signs 8 0x84a9a843213084a9a843a27693a476a3) = box12446_8_gram8_run0 :=
  box12446_8_gram8_run0_eq

private def box12446_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram8_run0 0 0 3 4 (32494777260176) false).map Grid.toRows)
private def box12446_8_gram8_left : Option (Grid 12) := box12446_8_gram8_leftRows.map Grid.ofRows
private theorem box12446_8_gram8_left_eq : splitChild? row12446Orientation.signs box12446_8_gram8_run0 0 0 3 4 (32494777260176) false = box12446_8_gram8_left := by decide +kernel

private def box12446_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram8_run0 0 0 3 4 (32494777260176) true).map Grid.toRows)
private def box12446_8_gram8_right : Option (Grid 12) := box12446_8_gram8_rightRows.map Grid.ofRows
private theorem box12446_8_gram8_right_eq : splitChild? row12446Orientation.signs box12446_8_gram8_run0 0 0 3 4 (32494777260176) true = box12446_8_gram8_right := by decide +kernel

private def box12446_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram8_left.bind (run row12446Orientation.signs 32 0x4320421042b632b5b24342a1b3402130b39853a732b5b943a543b243b062b340324053a7a194b384b08484934253a543b2439143b043b052b2a132404210b1a8b39853a7b2a593a4ba43b943a843a543b143a143814350434031))).map Grid.toRows)
private def box12446_8_gram9_run0 : Option (Grid 12) := box12446_8_gram9_run0Rows.map Grid.ofRows
private theorem box12446_8_gram9_run0_eq : (box12446_8_gram8_left.bind (run row12446Orientation.signs 32 0x4320421042b632b5b24342a1b3402130b39853a732b5b943a543b243b062b340324053a7a194b384b08484934253a543b2439143b043b052b2a132404210b1a8b39853a7b2a593a4ba43b943a843a543b143a143814350434031)) = box12446_8_gram9_run0 := by decide +kernel

private def box12446_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram9_run0.bind (run row12446Orientation.signs 13 0x4320421042b632b5b24342a1b3402130b39853a732b5b943a543))).map Grid.toRows)
private def box12446_8_gram9_run32 : Option (Grid 12) := box12446_8_gram9_run32Rows.map Grid.ofRows
private theorem box12446_8_gram9_run32_eq : (box12446_8_gram9_run0.bind (run row12446Orientation.signs 13 0x4320421042b632b5b24342a1b3402130b39853a732b5b943a543)) = box12446_8_gram9_run32 := by decide +kernel

private theorem box12446_8_gram9_run : box12446_8_gram8_left.bind (run row12446Orientation.signs 45 0x4320421042b632b5b24342a1b3402130b39853a732b5b943a543b243b062b340324053a7a194b384b08484934253a543b2439143b043b052b2a132404210b1a8b39853a7b2a593a4ba43b943a843a543b143a143814350434031) = box12446_8_gram9_run32 :=
  run_from_eq row12446Orientation.signs 32 13 0x4320421042b632b5b24342a1b3402130b39853a732b5b943a543b243b062b340324053a7a194b384b08484934253a543b2439143b043b052b2a132404210b1a8b39853a7b2a593a4ba43b943a843a543b143a143814350434031 box12446_8_gram9_run0_eq (box12446_8_gram9_run32_eq)

def box12446_8_gram9 : Tree 12 := .close 45 0x4320421042b632b5b24342a1b3402130b39853a732b5b943a543b243b062b340324053a7a194b384b08484934253a543b2439143b043b052b2a132404210b1a8b39853a7b2a593a4ba43b943a843a543b143a143814350434031
private theorem box12446_8_gram9_checked : box12446_8_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box12446_8_gram9_run (by decide +kernel)

private def box12446_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram8_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031))).map Grid.toRows)
private def box12446_8_gram10_run0 : Option (Grid 12) := box12446_8_gram10_run0Rows.map Grid.ofRows
private theorem box12446_8_gram10_run0_eq : (box12446_8_gram8_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031)) = box12446_8_gram10_run0 := by decide +kernel

private theorem box12446_8_gram10_run : box12446_8_gram8_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031) = box12446_8_gram10_run0 :=
  box12446_8_gram10_run0_eq

def box12446_8_gram10 : Tree 12 := .close 8 0x6043603263403240421063a460434031
private theorem box12446_8_gram10_checked : box12446_8_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box12446_8_gram10_run (by decide +kernel)

def box12446_8_gram8 : Tree 12 := .split 8 0x84a9a843213084a9a843a27693a476a3 3 4 (32494777260176) box12446_8_gram9 box12446_8_gram10
private theorem box12446_8_gram8_checked : box12446_8_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_8_gram8_run box12446_8_gram8_left_eq box12446_8_gram8_right_eq box12446_8_gram9_checked box12446_8_gram10_checked

def box12446_8_gram6 : Tree 12 := .split 3 0xb06460434031 3 10 (-120566330696666) box12446_8_gram7 box12446_8_gram8
private theorem box12446_8_gram6_checked : box12446_8_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_8_gram6_run box12446_8_gram6_left_eq box12446_8_gram6_right_eq box12446_8_gram7_checked box12446_8_gram8_checked

private def box12446_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12446_8_gram11_run0 : Option (Grid 12) := box12446_8_gram11_run0Rows.map Grid.ofRows
private theorem box12446_8_gram11_run0_eq : (box12446_8_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031)) = box12446_8_gram11_run0 := by decide +kernel

private theorem box12446_8_gram11_run : box12446_8_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031) = box12446_8_gram11_run0 :=
  box12446_8_gram11_run0_eq

def box12446_8_gram11 : Tree 12 := .close 3 0x432042534031
private theorem box12446_8_gram11_checked : box12446_8_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_8_gram11_run (by decide +kernel)

def box12446_8_gram5 : Tree 12 := .split 1 0x3270 3 4 (42758520122260) box12446_8_gram6 box12446_8_gram11
private theorem box12446_8_gram5_checked : box12446_8_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_8_gram5_run box12446_8_gram5_left_eq box12446_8_gram5_right_eq box12446_8_gram6_checked box12446_8_gram11_checked

def box12446_8_gram3 : Tree 12 := .split 2 0x63a4a394 3 10 (-136273168256467) box12446_8_gram4 box12446_8_gram5
private theorem box12446_8_gram3_checked : box12446_8_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_8_gram3_run box12446_8_gram3_left_eq box12446_8_gram3_right_eq box12446_8_gram4_checked box12446_8_gram5_checked

private def box12446_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram2_right.bind (run row12446Orientation.signs 3 0x432042104031))).map Grid.toRows)
private def box12446_8_gram12_run0 : Option (Grid 12) := box12446_8_gram12_run0Rows.map Grid.ofRows
private theorem box12446_8_gram12_run0_eq : (box12446_8_gram2_right.bind (run row12446Orientation.signs 3 0x432042104031)) = box12446_8_gram12_run0 := by decide +kernel

private theorem box12446_8_gram12_run : box12446_8_gram2_right.bind (run row12446Orientation.signs 3 0x432042104031) = box12446_8_gram12_run0 :=
  box12446_8_gram12_run0_eq

def box12446_8_gram12 : Tree 12 := .close 3 0x432042104031
private theorem box12446_8_gram12_checked : box12446_8_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_8_gram12_run (by decide +kernel)

def box12446_8_gram2 : Tree 12 := .split 5 0x84a953a7b3a4a543a831 3 4 (63286005846429) box12446_8_gram3 box12446_8_gram12
private theorem box12446_8_gram2_checked : box12446_8_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_8_gram2_run box12446_8_gram2_left_eq box12446_8_gram2_right_eq box12446_8_gram3_checked box12446_8_gram12_checked

private def box12446_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram1_right.bind (run row12446Orientation.signs 1 0x32a7))).map Grid.toRows)
private def box12446_8_gram13_run0 : Option (Grid 12) := box12446_8_gram13_run0Rows.map Grid.ofRows
private theorem box12446_8_gram13_run0_eq : (box12446_8_gram1_right.bind (run row12446Orientation.signs 1 0x32a7)) = box12446_8_gram13_run0 := by decide +kernel

private theorem box12446_8_gram13_run : box12446_8_gram1_right.bind (run row12446Orientation.signs 1 0x32a7) = box12446_8_gram13_run0 :=
  box12446_8_gram13_run0_eq

private def box12446_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram13_run0 0 0 3 4 (63286005846429) false).map Grid.toRows)
private def box12446_8_gram13_left : Option (Grid 12) := box12446_8_gram13_leftRows.map Grid.ofRows
private theorem box12446_8_gram13_left_eq : splitChild? row12446Orientation.signs box12446_8_gram13_run0 0 0 3 4 (63286005846429) false = box12446_8_gram13_left := by decide +kernel

private def box12446_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram13_run0 0 0 3 4 (63286005846429) true).map Grid.toRows)
private def box12446_8_gram13_right : Option (Grid 12) := box12446_8_gram13_rightRows.map Grid.ofRows
private theorem box12446_8_gram13_right_eq : splitChild? row12446Orientation.signs box12446_8_gram13_run0 0 0 3 4 (63286005846429) true = box12446_8_gram13_right := by decide +kernel

private theorem box12446_8_gram14_run : box12446_8_gram13_left.bind (run row12446Orientation.signs 0 0x0) = box12446_8_gram13_left :=
  run_from_zero row12446Orientation.signs 0 box12446_8_gram13_left

private def box12446_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram13_left 0 0 3 10 (-68860783523590) false).map Grid.toRows)
private def box12446_8_gram14_left : Option (Grid 12) := box12446_8_gram14_leftRows.map Grid.ofRows
private theorem box12446_8_gram14_left_eq : splitChild? row12446Orientation.signs box12446_8_gram13_left 0 0 3 10 (-68860783523590) false = box12446_8_gram14_left := by decide +kernel

private def box12446_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram13_left 0 0 3 10 (-68860783523590) true).map Grid.toRows)
private def box12446_8_gram14_right : Option (Grid 12) := box12446_8_gram14_rightRows.map Grid.ofRows
private theorem box12446_8_gram14_right_eq : splitChild? row12446Orientation.signs box12446_8_gram13_left 0 0 3 10 (-68860783523590) true = box12446_8_gram14_right := by decide +kernel

private def box12446_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram14_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_8_gram15_run0 : Option (Grid 12) := box12446_8_gram15_run0Rows.map Grid.ofRows
private theorem box12446_8_gram15_run0_eq : (box12446_8_gram14_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_8_gram15_run0 := by decide +kernel

private theorem box12446_8_gram15_run : box12446_8_gram14_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_8_gram15_run0 :=
  box12446_8_gram15_run0_eq

private def box12446_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram15_run0 0 0 3 4 (42758520122260) false).map Grid.toRows)
private def box12446_8_gram15_left : Option (Grid 12) := box12446_8_gram15_leftRows.map Grid.ofRows
private theorem box12446_8_gram15_left_eq : splitChild? row12446Orientation.signs box12446_8_gram15_run0 0 0 3 4 (42758520122260) false = box12446_8_gram15_left := by decide +kernel

private def box12446_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram15_run0 0 0 3 4 (42758520122260) true).map Grid.toRows)
private def box12446_8_gram15_right : Option (Grid 12) := box12446_8_gram15_rightRows.map Grid.ofRows
private theorem box12446_8_gram15_right_eq : splitChild? row12446Orientation.signs box12446_8_gram15_run0 0 0 3 4 (42758520122260) true = box12446_8_gram15_right := by decide +kernel

private def box12446_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031))).map Grid.toRows)
private def box12446_8_gram16_run0 : Option (Grid 12) := box12446_8_gram16_run0Rows.map Grid.ofRows
private theorem box12446_8_gram16_run0_eq : (box12446_8_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031)) = box12446_8_gram16_run0 := by decide +kernel

private theorem box12446_8_gram16_run : box12446_8_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031) = box12446_8_gram16_run0 :=
  box12446_8_gram16_run0_eq

private def box12446_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram16_run0 0 0 3 10 (-86860138330227) false).map Grid.toRows)
private def box12446_8_gram16_left : Option (Grid 12) := box12446_8_gram16_leftRows.map Grid.ofRows
private theorem box12446_8_gram16_left_eq : splitChild? row12446Orientation.signs box12446_8_gram16_run0 0 0 3 10 (-86860138330227) false = box12446_8_gram16_left := by decide +kernel

private def box12446_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram16_run0 0 0 3 10 (-86860138330227) true).map Grid.toRows)
private def box12446_8_gram16_right : Option (Grid 12) := box12446_8_gram16_rightRows.map Grid.ofRows
private theorem box12446_8_gram16_right_eq : splitChild? row12446Orientation.signs box12446_8_gram16_run0 0 0 3 10 (-86860138330227) true = box12446_8_gram16_right := by decide +kernel

private def box12446_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram16_left.bind (run row12446Orientation.signs 6 0x213032a0b3a493a4a043a031))).map Grid.toRows)
private def box12446_8_gram17_run0 : Option (Grid 12) := box12446_8_gram17_run0Rows.map Grid.ofRows
private theorem box12446_8_gram17_run0_eq : (box12446_8_gram16_left.bind (run row12446Orientation.signs 6 0x213032a0b3a493a4a043a031)) = box12446_8_gram17_run0 := by decide +kernel

private theorem box12446_8_gram17_run : box12446_8_gram16_left.bind (run row12446Orientation.signs 6 0x213032a0b3a493a4a043a031) = box12446_8_gram17_run0 :=
  box12446_8_gram17_run0_eq

private def box12446_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram17_run0 0 0 3 4 (32494777260176) false).map Grid.toRows)
private def box12446_8_gram17_left : Option (Grid 12) := box12446_8_gram17_leftRows.map Grid.ofRows
private theorem box12446_8_gram17_left_eq : splitChild? row12446Orientation.signs box12446_8_gram17_run0 0 0 3 4 (32494777260176) false = box12446_8_gram17_left := by decide +kernel

private def box12446_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_8_gram17_run0 0 0 3 4 (32494777260176) true).map Grid.toRows)
private def box12446_8_gram17_right : Option (Grid 12) := box12446_8_gram17_rightRows.map Grid.ofRows
private theorem box12446_8_gram17_right_eq : splitChild? row12446Orientation.signs box12446_8_gram17_run0 0 0 3 4 (32494777260176) true = box12446_8_gram17_right := by decide +kernel

private def box12446_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram17_left.bind (run row12446Orientation.signs 27 0x40b3b043b062b340b2404210b39860b4b943b043b0622130b384b0648493b243604363a032a04210b39893a463a4b943a04360434031))).map Grid.toRows)
private def box12446_8_gram18_run0 : Option (Grid 12) := box12446_8_gram18_run0Rows.map Grid.ofRows
private theorem box12446_8_gram18_run0_eq : (box12446_8_gram17_left.bind (run row12446Orientation.signs 27 0x40b3b043b062b340b2404210b39860b4b943b043b0622130b384b0648493b243604363a032a04210b39893a463a4b943a04360434031)) = box12446_8_gram18_run0 := by decide +kernel

private theorem box12446_8_gram18_run : box12446_8_gram17_left.bind (run row12446Orientation.signs 27 0x40b3b043b062b340b2404210b39860b4b943b043b0622130b384b0648493b243604363a032a04210b39893a463a4b943a04360434031) = box12446_8_gram18_run0 :=
  box12446_8_gram18_run0_eq

def box12446_8_gram18 : Tree 12 := .close 27 0x40b3b043b062b340b2404210b39860b4b943b043b0622130b384b0648493b243604363a032a04210b39893a463a4b943a04360434031
private theorem box12446_8_gram18_checked : box12446_8_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box12446_8_gram18_run (by decide +kernel)

private def box12446_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram17_right.bind (run row12446Orientation.signs 9 0x32a663b4b3423240a230421063a4a0434031))).map Grid.toRows)
private def box12446_8_gram19_run0 : Option (Grid 12) := box12446_8_gram19_run0Rows.map Grid.ofRows
private theorem box12446_8_gram19_run0_eq : (box12446_8_gram17_right.bind (run row12446Orientation.signs 9 0x32a663b4b3423240a230421063a4a0434031)) = box12446_8_gram19_run0 := by decide +kernel

private theorem box12446_8_gram19_run : box12446_8_gram17_right.bind (run row12446Orientation.signs 9 0x32a663b4b3423240a230421063a4a0434031) = box12446_8_gram19_run0 :=
  box12446_8_gram19_run0_eq

def box12446_8_gram19 : Tree 12 := .close 9 0x32a663b4b3423240a230421063a4a0434031
private theorem box12446_8_gram19_checked : box12446_8_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_8_gram19_run (by decide +kernel)

def box12446_8_gram17 : Tree 12 := .split 6 0x213032a0b3a493a4a043a031 3 4 (32494777260176) box12446_8_gram18 box12446_8_gram19
private theorem box12446_8_gram17_checked : box12446_8_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_8_gram17_run box12446_8_gram17_left_eq box12446_8_gram17_right_eq box12446_8_gram18_checked box12446_8_gram19_checked

private def box12446_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram16_right.bind (run row12446Orientation.signs 32 0xa63263a1a231632163a021306120321021a6a07360a2a13270326071a261a23121306120321021a3a073703276a1a26121306120321021a321303210a276a19421a370a39143604376a263a032a0a230213032a793a4a043a031))).map Grid.toRows)
private def box12446_8_gram20_run0 : Option (Grid 12) := box12446_8_gram20_run0Rows.map Grid.ofRows
private theorem box12446_8_gram20_run0_eq : (box12446_8_gram16_right.bind (run row12446Orientation.signs 32 0xa63263a1a231632163a021306120321021a6a07360a2a13270326071a261a23121306120321021a3a073703276a1a26121306120321021a321303210a276a19421a370a39143604376a263a032a0a230213032a793a4a043a031)) = box12446_8_gram20_run0 := by decide +kernel

private def box12446_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram20_run0.bind (run row12446Orientation.signs 13 0xa63263a1a231632163a021306120321021a6a07360a2a1327032))).map Grid.toRows)
private def box12446_8_gram20_run32 : Option (Grid 12) := box12446_8_gram20_run32Rows.map Grid.ofRows
private theorem box12446_8_gram20_run32_eq : (box12446_8_gram20_run0.bind (run row12446Orientation.signs 13 0xa63263a1a231632163a021306120321021a6a07360a2a1327032)) = box12446_8_gram20_run32 := by decide +kernel

private theorem box12446_8_gram20_run : box12446_8_gram16_right.bind (run row12446Orientation.signs 45 0xa63263a1a231632163a021306120321021a6a07360a2a13270326071a261a23121306120321021a3a073703276a1a26121306120321021a321303210a276a19421a370a39143604376a263a032a0a230213032a793a4a043a031) = box12446_8_gram20_run32 :=
  run_from_eq row12446Orientation.signs 32 13 0xa63263a1a231632163a021306120321021a6a07360a2a13270326071a261a23121306120321021a3a073703276a1a26121306120321021a321303210a276a19421a370a39143604376a263a032a0a230213032a793a4a043a031 box12446_8_gram20_run0_eq (box12446_8_gram20_run32_eq)

def box12446_8_gram20 : Tree 12 := .close 45 0xa63263a1a231632163a021306120321021a6a07360a2a13270326071a261a23121306120321021a3a073703276a1a26121306120321021a321303210a276a19421a370a39143604376a263a032a0a230213032a793a4a043a031
private theorem box12446_8_gram20_checked : box12446_8_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box12446_8_gram20_run (by decide +kernel)

def box12446_8_gram16 : Tree 12 := .split 2 0x63a44031 3 10 (-86860138330227) box12446_8_gram17 box12446_8_gram20
private theorem box12446_8_gram16_checked : box12446_8_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_8_gram16_run box12446_8_gram16_left_eq box12446_8_gram16_right_eq box12446_8_gram17_checked box12446_8_gram20_checked

private def box12446_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram15_right.bind (run row12446Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12446_8_gram21_run0 : Option (Grid 12) := box12446_8_gram21_run0Rows.map Grid.ofRows
private theorem box12446_8_gram21_run0_eq : (box12446_8_gram15_right.bind (run row12446Orientation.signs 3 0x432042534031)) = box12446_8_gram21_run0 := by decide +kernel

private theorem box12446_8_gram21_run : box12446_8_gram15_right.bind (run row12446Orientation.signs 3 0x432042534031) = box12446_8_gram21_run0 :=
  box12446_8_gram21_run0_eq

def box12446_8_gram21 : Tree 12 := .close 3 0x432042534031
private theorem box12446_8_gram21_checked : box12446_8_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_8_gram21_run (by decide +kernel)

def box12446_8_gram15 : Tree 12 := .split 1 0xa083 3 4 (42758520122260) box12446_8_gram16 box12446_8_gram21
private theorem box12446_8_gram15_checked : box12446_8_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box12446_8_gram15_run box12446_8_gram15_left_eq box12446_8_gram15_right_eq box12446_8_gram16_checked box12446_8_gram21_checked

private def box12446_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram14_right.bind (run row12446Orientation.signs 15 0xa261a23121306120321021a3a273a372607272302130321021a370a3a031))).map Grid.toRows)
private def box12446_8_gram22_run0 : Option (Grid 12) := box12446_8_gram22_run0Rows.map Grid.ofRows
private theorem box12446_8_gram22_run0_eq : (box12446_8_gram14_right.bind (run row12446Orientation.signs 15 0xa261a23121306120321021a3a273a372607272302130321021a370a3a031)) = box12446_8_gram22_run0 := by decide +kernel

private theorem box12446_8_gram22_run : box12446_8_gram14_right.bind (run row12446Orientation.signs 15 0xa261a23121306120321021a3a273a372607272302130321021a370a3a031) = box12446_8_gram22_run0 :=
  box12446_8_gram22_run0_eq

def box12446_8_gram22 : Tree 12 := .close 15 0xa261a23121306120321021a3a273a372607272302130321021a370a3a031
private theorem box12446_8_gram22_checked : box12446_8_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box12446_8_gram22_run (by decide +kernel)

def box12446_8_gram14 : Tree 12 := .split 0 0x0 3 10 (-68860783523590) box12446_8_gram15 box12446_8_gram22
private theorem box12446_8_gram14_checked : box12446_8_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box12446_8_gram14_run box12446_8_gram14_left_eq box12446_8_gram14_right_eq box12446_8_gram15_checked box12446_8_gram22_checked

private def box12446_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram13_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_8_gram23_run0 : Option (Grid 12) := box12446_8_gram23_run0Rows.map Grid.ofRows
private theorem box12446_8_gram23_run0_eq : (box12446_8_gram13_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_8_gram23_run0 := by decide +kernel

private theorem box12446_8_gram23_run : box12446_8_gram13_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_8_gram23_run0 :=
  box12446_8_gram23_run0_eq

def box12446_8_gram23 : Tree 12 := .close 2 0x43204031
private theorem box12446_8_gram23_checked : box12446_8_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box12446_8_gram23_run (by decide +kernel)

def box12446_8_gram13 : Tree 12 := .split 1 0x32a7 3 4 (63286005846429) box12446_8_gram14 box12446_8_gram23
private theorem box12446_8_gram13_checked : box12446_8_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_8_gram13_run box12446_8_gram13_left_eq box12446_8_gram13_right_eq box12446_8_gram14_checked box12446_8_gram23_checked

def box12446_8_gram1 : Tree 12 := .split 0 0x0 3 10 (-104859493136864) box12446_8_gram2 box12446_8_gram13
private theorem box12446_8_gram1_checked : box12446_8_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_8_gram1_run box12446_8_gram1_left_eq box12446_8_gram1_right_eq box12446_8_gram2_checked box12446_8_gram13_checked

private def box12446_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_8_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_8_gram24_run0 : Option (Grid 12) := box12446_8_gram24_run0Rows.map Grid.ofRows
private theorem box12446_8_gram24_run0_eq : (box12446_8_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_8_gram24_run0 := by decide +kernel

private theorem box12446_8_gram24_run : box12446_8_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_8_gram24_run0 :=
  box12446_8_gram24_run0_eq

def box12446_8_gram24 : Tree 12 := .close 1 0x3041
private theorem box12446_8_gram24_checked : box12446_8_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_8_gram24_run (by decide +kernel)

def box12446_8_gram0 : Tree 12 := .split 7 0xa27663b4b1a461a4a07221303210 3 4 (104340977294766) box12446_8_gram1 box12446_8_gram24
private theorem box12446_8_gram0_checked : box12446_8_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_8_start = true :=
  Tree.checkToFrom_split_eq box12446_8_gram0_run box12446_8_gram0_left_eq box12446_8_gram0_right_eq box12446_8_gram1_checked box12446_8_gram24_checked

def box12446_8 : CoherenceTree 12 := .box box12446_8_gram0

theorem box12446_8_checked : box12446_8.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12446_8_gram0)
    box12446_8_start_eq box12446_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
