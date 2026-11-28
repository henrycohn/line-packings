module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12446_9_start : Option (Grid 12) := box12446_9_startRows.map Grid.ofRows
private theorem box12446_9_start_eq : (some (angleStart row12446Pattern row12446Cuts (207112806300908, 207482242207841))) = box12446_9_start := by decide +kernel

private def box12446_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_start.bind (run row12446Orientation.signs 7 0xa276a3b463b4b1a461a44253a072))).map Grid.toRows)
private def box12446_9_gram0_run0 : Option (Grid 12) := box12446_9_gram0_run0Rows.map Grid.ofRows
private theorem box12446_9_gram0_run0_eq : (box12446_9_start.bind (run row12446Orientation.signs 7 0xa276a3b463b4b1a461a44253a072)) = box12446_9_gram0_run0 := by decide +kernel

private theorem box12446_9_gram0_run : box12446_9_start.bind (run row12446Orientation.signs 7 0xa276a3b463b4b1a461a44253a072) = box12446_9_gram0_run0 :=
  box12446_9_gram0_run0_eq

private def box12446_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram0_run0 0 0 3 4 (104440445573127) false).map Grid.toRows)
private def box12446_9_gram0_left : Option (Grid 12) := box12446_9_gram0_leftRows.map Grid.ofRows
private theorem box12446_9_gram0_left_eq : splitChild? row12446Orientation.signs box12446_9_gram0_run0 0 0 3 4 (104440445573127) false = box12446_9_gram0_left := by decide +kernel

private def box12446_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram0_run0 0 0 3 4 (104440445573127) true).map Grid.toRows)
private def box12446_9_gram0_right : Option (Grid 12) := box12446_9_gram0_rightRows.map Grid.ofRows
private theorem box12446_9_gram0_right_eq : splitChild? row12446Orientation.signs box12446_9_gram0_run0 0 0 3 4 (104440445573127) true = box12446_9_gram0_right := by decide +kernel

private theorem box12446_9_gram1_run : box12446_9_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_9_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_9_gram0_left

private def box12446_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram0_left 0 0 3 10 (-104965365732326) false).map Grid.toRows)
private def box12446_9_gram1_left : Option (Grid 12) := box12446_9_gram1_leftRows.map Grid.ofRows
private theorem box12446_9_gram1_left_eq : splitChild? row12446Orientation.signs box12446_9_gram0_left 0 0 3 10 (-104965365732326) false = box12446_9_gram1_left := by decide +kernel

private def box12446_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram0_left 0 0 3 10 (-104965365732326) true).map Grid.toRows)
private def box12446_9_gram1_right : Option (Grid 12) := box12446_9_gram1_rightRows.map Grid.ofRows
private theorem box12446_9_gram1_right_eq : splitChild? row12446Orientation.signs box12446_9_gram0_left 0 0 3 10 (-104965365732326) true = box12446_9_gram1_right := by decide +kernel

private def box12446_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a481a3a083a543a831))).map Grid.toRows)
private def box12446_9_gram2_run0 : Option (Grid 12) := box12446_9_gram2_run0Rows.map Grid.ofRows
private theorem box12446_9_gram2_run0_eq : (box12446_9_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a481a3a083a543a831)) = box12446_9_gram2_run0 := by decide +kernel

private theorem box12446_9_gram2_run : box12446_9_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a481a3a083a543a831) = box12446_9_gram2_run0 :=
  box12446_9_gram2_run0_eq

private def box12446_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram2_run0 0 0 3 4 (63878926217520) false).map Grid.toRows)
private def box12446_9_gram2_left : Option (Grid 12) := box12446_9_gram2_leftRows.map Grid.ofRows
private theorem box12446_9_gram2_left_eq : splitChild? row12446Orientation.signs box12446_9_gram2_run0 0 0 3 4 (63878926217520) false = box12446_9_gram2_left := by decide +kernel

private def box12446_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram2_run0 0 0 3 4 (63878926217520) true).map Grid.toRows)
private def box12446_9_gram2_right : Option (Grid 12) := box12446_9_gram2_rightRows.map Grid.ofRows
private theorem box12446_9_gram2_right_eq : splitChild? row12446Orientation.signs box12446_9_gram2_run0 0 0 3 4 (63878926217520) true = box12446_9_gram2_right := by decide +kernel

private def box12446_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram2_left.bind (run row12446Orientation.signs 2 0x63a4a394))).map Grid.toRows)
private def box12446_9_gram3_run0 : Option (Grid 12) := box12446_9_gram3_run0Rows.map Grid.ofRows
private theorem box12446_9_gram3_run0_eq : (box12446_9_gram2_left.bind (run row12446Orientation.signs 2 0x63a4a394)) = box12446_9_gram3_run0 := by decide +kernel

private theorem box12446_9_gram3_run : box12446_9_gram2_left.bind (run row12446Orientation.signs 2 0x63a4a394) = box12446_9_gram3_run0 :=
  box12446_9_gram3_run0_eq

private def box12446_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram3_run0 0 0 3 10 (-135570898700980) false).map Grid.toRows)
private def box12446_9_gram3_left : Option (Grid 12) := box12446_9_gram3_leftRows.map Grid.ofRows
private theorem box12446_9_gram3_left_eq : splitChild? row12446Orientation.signs box12446_9_gram3_run0 0 0 3 10 (-135570898700980) false = box12446_9_gram3_left := by decide +kernel

private def box12446_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram3_run0 0 0 3 10 (-135570898700980) true).map Grid.toRows)
private def box12446_9_gram3_right : Option (Grid 12) := box12446_9_gram3_rightRows.map Grid.ofRows
private theorem box12446_9_gram3_right_eq : splitChild? row12446Orientation.signs box12446_9_gram3_run0 0 0 3 10 (-135570898700980) true = box12446_9_gram3_right := by decide +kernel

private def box12446_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram3_left.bind (run row12446Orientation.signs 21 0x312021bab1a832b5a894b2a12130321021ba84a9b1a853a7a276b2a5b3a4a89476a384a381a3ba43a543))).map Grid.toRows)
private def box12446_9_gram4_run0 : Option (Grid 12) := box12446_9_gram4_run0Rows.map Grid.ofRows
private theorem box12446_9_gram4_run0_eq : (box12446_9_gram3_left.bind (run row12446Orientation.signs 21 0x312021bab1a832b5a894b2a12130321021ba84a9b1a853a7a276b2a5b3a4a89476a384a381a3ba43a543)) = box12446_9_gram4_run0 := by decide +kernel

private theorem box12446_9_gram4_run : box12446_9_gram3_left.bind (run row12446Orientation.signs 21 0x312021bab1a832b5a894b2a12130321021ba84a9b1a853a7a276b2a5b3a4a89476a384a381a3ba43a543) = box12446_9_gram4_run0 :=
  box12446_9_gram4_run0_eq

def box12446_9_gram4 : Tree 12 := .close 21 0x312021bab1a832b5a894b2a12130321021ba84a9b1a853a7a276b2a5b3a4a89476a384a381a3ba43a543
private theorem box12446_9_gram4_checked : box12446_9_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_9_gram4_run (by decide +kernel)

private def box12446_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram3_right.bind (run row12446Orientation.signs 2 0x21303270))).map Grid.toRows)
private def box12446_9_gram5_run0 : Option (Grid 12) := box12446_9_gram5_run0Rows.map Grid.ofRows
private theorem box12446_9_gram5_run0_eq : (box12446_9_gram3_right.bind (run row12446Orientation.signs 2 0x21303270)) = box12446_9_gram5_run0 := by decide +kernel

private theorem box12446_9_gram5_run : box12446_9_gram3_right.bind (run row12446Orientation.signs 2 0x21303270) = box12446_9_gram5_run0 :=
  box12446_9_gram5_run0_eq

private def box12446_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram5_run0 0 0 3 4 (43598166539717) false).map Grid.toRows)
private def box12446_9_gram5_left : Option (Grid 12) := box12446_9_gram5_leftRows.map Grid.ofRows
private theorem box12446_9_gram5_left_eq : splitChild? row12446Orientation.signs box12446_9_gram5_run0 0 0 3 4 (43598166539717) false = box12446_9_gram5_left := by decide +kernel

private def box12446_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram5_run0 0 0 3 4 (43598166539717) true).map Grid.toRows)
private def box12446_9_gram5_right : Option (Grid 12) := box12446_9_gram5_rightRows.map Grid.ofRows
private theorem box12446_9_gram5_right_eq : splitChild? row12446Orientation.signs box12446_9_gram5_run0 0 0 3 4 (43598166539717) true = box12446_9_gram5_right := by decide +kernel

private def box12446_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram5_left.bind (run row12446Orientation.signs 6 0x84a9a84363a4b06460434031))).map Grid.toRows)
private def box12446_9_gram6_run0 : Option (Grid 12) := box12446_9_gram6_run0Rows.map Grid.ofRows
private theorem box12446_9_gram6_run0_eq : (box12446_9_gram5_left.bind (run row12446Orientation.signs 6 0x84a9a84363a4b06460434031)) = box12446_9_gram6_run0 := by decide +kernel

private theorem box12446_9_gram6_run : box12446_9_gram5_left.bind (run row12446Orientation.signs 6 0x84a9a84363a4b06460434031) = box12446_9_gram6_run0 :=
  box12446_9_gram6_run0_eq

private def box12446_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram6_run0 0 0 3 10 (-120268132216653) false).map Grid.toRows)
private def box12446_9_gram6_left : Option (Grid 12) := box12446_9_gram6_leftRows.map Grid.ofRows
private theorem box12446_9_gram6_left_eq : splitChild? row12446Orientation.signs box12446_9_gram6_run0 0 0 3 10 (-120268132216653) false = box12446_9_gram6_left := by decide +kernel

private def box12446_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram6_run0 0 0 3 10 (-120268132216653) true).map Grid.toRows)
private def box12446_9_gram6_right : Option (Grid 12) := box12446_9_gram6_rightRows.map Grid.ofRows
private theorem box12446_9_gram6_right_eq : splitChild? row12446Orientation.signs box12446_9_gram6_run0 0 0 3 10 (-120268132216653) true = box12446_9_gram6_right := by decide +kernel

private def box12446_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram6_left.bind (run row12446Orientation.signs 32 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130321021bab1a8a27663b476a3b1a3ba43a843b0625062b2a1b34084a9b1a8a27663b476a365a3b1a3ba43a843b0436043b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a863b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b04360435043b062b2a1327084a9b1a853a7a276b2a5b3a463a476a384a3b1a381a370a3ba43a843a543a031))).map Grid.toRows)
private def box12446_9_gram7_run0 : Option (Grid 12) := box12446_9_gram7_run0Rows.map Grid.ofRows
private theorem box12446_9_gram7_run0_eq : (box12446_9_gram6_left.bind (run row12446Orientation.signs 32 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130321021bab1a8a27663b476a3b1a3ba43a843b0625062b2a1b34084a9b1a8a27663b476a365a3b1a3ba43a843b0436043b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a863b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b04360435043b062b2a1327084a9b1a853a7a276b2a5b3a463a476a384a3b1a381a370a3ba43a843a543a031)) = box12446_9_gram7_run0 := by decide +kernel

private def box12446_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram7_run0.bind (run row12446Orientation.signs 32 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130321021bab1a8a27663b476a3b1a3ba43a843b0625062b2a1b34084a9b1a8a27663b476a365a3b1a3ba43a843b0436043b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a863b4ba43))).map Grid.toRows)
private def box12446_9_gram7_run32 : Option (Grid 12) := box12446_9_gram7_run32Rows.map Grid.ofRows
private theorem box12446_9_gram7_run32_eq : (box12446_9_gram7_run0.bind (run row12446Orientation.signs 32 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130321021bab1a8a27663b476a3b1a3ba43a843b0625062b2a1b34084a9b1a8a27663b476a365a3b1a3ba43a843b0436043b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a863b4ba43)) = box12446_9_gram7_run32 := by decide +kernel

private def box12446_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram7_run32.bind (run row12446Orientation.signs 32 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130321021bab1a8a27663b476a3b1a3ba43a843b0625062b2a1b34084a9b1a8a27663b476a365a3b1a3ba43a843b0436043b062b2a1b34084a9b1a8a27663b476a3))).map Grid.toRows)
private def box12446_9_gram7_run64 : Option (Grid 12) := box12446_9_gram7_run64Rows.map Grid.ofRows
private theorem box12446_9_gram7_run64_eq : (box12446_9_gram7_run32.bind (run row12446Orientation.signs 32 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130321021bab1a8a27663b476a3b1a3ba43a843b0625062b2a1b34084a9b1a8a27663b476a365a3b1a3ba43a843b0436043b062b2a1b34084a9b1a8a27663b476a3)) = box12446_9_gram7_run64 := by decide +kernel

private def box12446_9_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram7_run64.bind (run row12446Orientation.signs 32 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130))).map Grid.toRows)
private def box12446_9_gram7_run96 : Option (Grid 12) := box12446_9_gram7_run96Rows.map Grid.ofRows
private theorem box12446_9_gram7_run96_eq : (box12446_9_gram7_run64.bind (run row12446Orientation.signs 32 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130)) = box12446_9_gram7_run96 := by decide +kernel

private def box12446_9_gram7_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram7_run96.bind (run row12446Orientation.signs 17 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263))).map Grid.toRows)
private def box12446_9_gram7_run128 : Option (Grid 12) := box12446_9_gram7_run128Rows.map Grid.ofRows
private theorem box12446_9_gram7_run128_eq : (box12446_9_gram7_run96.bind (run row12446Orientation.signs 17 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263)) = box12446_9_gram7_run128 := by decide +kernel

private theorem box12446_9_gram7_run : box12446_9_gram6_left.bind (run row12446Orientation.signs 145 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130321021bab1a8a27663b476a3b1a3ba43a843b0625062b2a1b34084a9b1a8a27663b476a365a3b1a3ba43a843b0436043b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a863b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b04360435043b062b2a1327084a9b1a853a7a276b2a5b3a463a476a384a3b1a381a370a3ba43a843a543a031) = box12446_9_gram7_run128 :=
  run_from_eq row12446Orientation.signs 32 113 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130321021bab1a8a27663b476a3b1a3ba43a843b0625062b2a1b34084a9b1a8a27663b476a365a3b1a3ba43a843b0436043b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a863b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b04360435043b062b2a1327084a9b1a853a7a276b2a5b3a463a476a384a3b1a381a370a3ba43a843a543a031 box12446_9_gram7_run0_eq (run_from_eq row12446Orientation.signs 32 81 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130321021bab1a8a27663b476a3b1a3ba43a843b0625062b2a1b34084a9b1a8a27663b476a365a3b1a3ba43a843b0436043b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a863b4ba43 box12446_9_gram7_run32_eq (run_from_eq row12446Orientation.signs 32 49 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130321021bab1a8a27663b476a3b1a3ba43a843b0625062b2a1b34084a9b1a8a27663b476a365a3b1a3ba43a843b0436043b062b2a1b34084a9b1a8a27663b476a3 box12446_9_gram7_run64_eq (run_from_eq row12446Orientation.signs 32 17 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130 box12446_9_gram7_run96_eq (box12446_9_gram7_run128_eq))))

private def box12446_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram7_run128 0 0 3 4 (33457786700815) false).map Grid.toRows)
private def box12446_9_gram7_left : Option (Grid 12) := box12446_9_gram7_leftRows.map Grid.ofRows
private theorem box12446_9_gram7_left_eq : splitChild? row12446Orientation.signs box12446_9_gram7_run128 0 0 3 4 (33457786700815) false = box12446_9_gram7_left := by decide +kernel

private def box12446_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram7_run128 0 0 3 4 (33457786700815) true).map Grid.toRows)
private def box12446_9_gram7_right : Option (Grid 12) := box12446_9_gram7_rightRows.map Grid.ofRows
private theorem box12446_9_gram7_right_eq : splitChild? row12446Orientation.signs box12446_9_gram7_run128 0 0 3 4 (33457786700815) true = box12446_9_gram7_right := by decide +kernel

private def box12446_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram7_left.bind (run row12446Orientation.signs 1 0x3120))).map Grid.toRows)
private def box12446_9_gram8_run0 : Option (Grid 12) := box12446_9_gram8_run0Rows.map Grid.ofRows
private theorem box12446_9_gram8_run0_eq : (box12446_9_gram7_left.bind (run row12446Orientation.signs 1 0x3120)) = box12446_9_gram8_run0 := by decide +kernel

private theorem box12446_9_gram8_run : box12446_9_gram7_left.bind (run row12446Orientation.signs 1 0x3120) = box12446_9_gram8_run0 :=
  box12446_9_gram8_run0_eq

def box12446_9_gram8 : Tree 12 := .close 1 0x3120
private theorem box12446_9_gram8_checked : box12446_9_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box12446_9_gram8_run (by decide +kernel)

private def box12446_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram7_right.bind (run row12446Orientation.signs 1 0x3120))).map Grid.toRows)
private def box12446_9_gram9_run0 : Option (Grid 12) := box12446_9_gram9_run0Rows.map Grid.ofRows
private theorem box12446_9_gram9_run0_eq : (box12446_9_gram7_right.bind (run row12446Orientation.signs 1 0x3120)) = box12446_9_gram9_run0 := by decide +kernel

private theorem box12446_9_gram9_run : box12446_9_gram7_right.bind (run row12446Orientation.signs 1 0x3120) = box12446_9_gram9_run0 :=
  box12446_9_gram9_run0_eq

def box12446_9_gram9 : Tree 12 := .close 1 0x3120
private theorem box12446_9_gram9_checked : box12446_9_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box12446_9_gram9_run (by decide +kernel)

def box12446_9_gram7 : Tree 12 := .split 145 0x21bab1a832a6b265a263ba43b1a2b3526532a2b1b2a12130321021bab1a8b1a3a263ba43b340634032402130321021bab1a8a27676a3b1a34253ba436043b062b2a1b34021304210321021bab1a8a27632b563b476a3b1a3ba43b052b2a1b3402130321021bab1a8a27663b476a3b1a3ba43a843b0625062b2a1b34084a9b1a8a27663b476a365a3b1a3ba43a843b0436043b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34084a9b1a863b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b04360435043b062b2a1327084a9b1a853a7a276b2a5b3a463a476a384a3b1a381a370a3ba43a843a543a031 3 4 (33457786700815) box12446_9_gram8 box12446_9_gram9
private theorem box12446_9_gram7_checked : box12446_9_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box12446_9_gram7_run box12446_9_gram7_left_eq box12446_9_gram7_right_eq box12446_9_gram8_checked box12446_9_gram9_checked

private def box12446_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram6_right.bind (run row12446Orientation.signs 6 0x21303270a27676a370a3a043))).map Grid.toRows)
private def box12446_9_gram10_run0 : Option (Grid 12) := box12446_9_gram10_run0Rows.map Grid.ofRows
private theorem box12446_9_gram10_run0_eq : (box12446_9_gram6_right.bind (run row12446Orientation.signs 6 0x21303270a27676a370a3a043)) = box12446_9_gram10_run0 := by decide +kernel

private theorem box12446_9_gram10_run : box12446_9_gram6_right.bind (run row12446Orientation.signs 6 0x21303270a27676a370a3a043) = box12446_9_gram10_run0 :=
  box12446_9_gram10_run0_eq

private def box12446_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram10_run0 0 0 3 4 (33457786700815) false).map Grid.toRows)
private def box12446_9_gram10_left : Option (Grid 12) := box12446_9_gram10_leftRows.map Grid.ofRows
private theorem box12446_9_gram10_left_eq : splitChild? row12446Orientation.signs box12446_9_gram10_run0 0 0 3 4 (33457786700815) false = box12446_9_gram10_left := by decide +kernel

private def box12446_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram10_run0 0 0 3 4 (33457786700815) true).map Grid.toRows)
private def box12446_9_gram10_right : Option (Grid 12) := box12446_9_gram10_rightRows.map Grid.ofRows
private theorem box12446_9_gram10_right_eq : splitChild? row12446Orientation.signs box12446_9_gram10_run0 0 0 3 4 (33457786700815) true = box12446_9_gram10_right := by decide +kernel

private def box12446_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram10_left.bind (run row12446Orientation.signs 32 0x432042b632b5b2534253b2433240b39853a74253b943a543b340324053a7b384b08484934253a543b043b052b2a132404210b1a853a793a4ba43a843a543b14350434031))).map Grid.toRows)
private def box12446_9_gram11_run0 : Option (Grid 12) := box12446_9_gram11_run0Rows.map Grid.ofRows
private theorem box12446_9_gram11_run0_eq : (box12446_9_gram10_left.bind (run row12446Orientation.signs 32 0x432042b632b5b2534253b2433240b39853a74253b943a543b340324053a7b384b08484934253a543b043b052b2a132404210b1a853a793a4ba43a843a543b14350434031)) = box12446_9_gram11_run0 := by decide +kernel

private def box12446_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram11_run0.bind (run row12446Orientation.signs 2 0x432042b6))).map Grid.toRows)
private def box12446_9_gram11_run32 : Option (Grid 12) := box12446_9_gram11_run32Rows.map Grid.ofRows
private theorem box12446_9_gram11_run32_eq : (box12446_9_gram11_run0.bind (run row12446Orientation.signs 2 0x432042b6)) = box12446_9_gram11_run32 := by decide +kernel

private theorem box12446_9_gram11_run : box12446_9_gram10_left.bind (run row12446Orientation.signs 34 0x432042b632b5b2534253b2433240b39853a74253b943a543b340324053a7b384b08484934253a543b043b052b2a132404210b1a853a793a4ba43a843a543b14350434031) = box12446_9_gram11_run32 :=
  run_from_eq row12446Orientation.signs 32 2 0x432042b632b5b2534253b2433240b39853a74253b943a543b340324053a7b384b08484934253a543b043b052b2a132404210b1a853a793a4ba43a843a543b14350434031 box12446_9_gram11_run0_eq (box12446_9_gram11_run32_eq)

def box12446_9_gram11 : Tree 12 := .close 34 0x432042b632b5b2534253b2433240b39853a74253b943a543b340324053a7b384b08484934253a543b043b052b2a132404210b1a853a793a4ba43a843a543b14350434031
private theorem box12446_9_gram11_checked : box12446_9_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box12446_9_gram11_run (by decide +kernel)

private def box12446_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram10_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031))).map Grid.toRows)
private def box12446_9_gram12_run0 : Option (Grid 12) := box12446_9_gram12_run0Rows.map Grid.ofRows
private theorem box12446_9_gram12_run0_eq : (box12446_9_gram10_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031)) = box12446_9_gram12_run0 := by decide +kernel

private theorem box12446_9_gram12_run : box12446_9_gram10_right.bind (run row12446Orientation.signs 8 0x6043603263403240421063a460434031) = box12446_9_gram12_run0 :=
  box12446_9_gram12_run0_eq

def box12446_9_gram12 : Tree 12 := .close 8 0x6043603263403240421063a460434031
private theorem box12446_9_gram12_checked : box12446_9_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box12446_9_gram12_run (by decide +kernel)

def box12446_9_gram10 : Tree 12 := .split 6 0x21303270a27676a370a3a043 3 4 (33457786700815) box12446_9_gram11 box12446_9_gram12
private theorem box12446_9_gram10_checked : box12446_9_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_9_gram10_run box12446_9_gram10_left_eq box12446_9_gram10_right_eq box12446_9_gram11_checked box12446_9_gram12_checked

def box12446_9_gram6 : Tree 12 := .split 6 0x84a9a84363a4b06460434031 3 10 (-120268132216653) box12446_9_gram7 box12446_9_gram10
private theorem box12446_9_gram6_checked : box12446_9_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_9_gram6_run box12446_9_gram6_left_eq box12446_9_gram6_right_eq box12446_9_gram7_checked box12446_9_gram10_checked

private def box12446_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12446_9_gram13_run0 : Option (Grid 12) := box12446_9_gram13_run0Rows.map Grid.ofRows
private theorem box12446_9_gram13_run0_eq : (box12446_9_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031)) = box12446_9_gram13_run0 := by decide +kernel

private theorem box12446_9_gram13_run : box12446_9_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031) = box12446_9_gram13_run0 :=
  box12446_9_gram13_run0_eq

def box12446_9_gram13 : Tree 12 := .close 3 0x432042534031
private theorem box12446_9_gram13_checked : box12446_9_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_9_gram13_run (by decide +kernel)

def box12446_9_gram5 : Tree 12 := .split 2 0x21303270 3 4 (43598166539717) box12446_9_gram6 box12446_9_gram13
private theorem box12446_9_gram5_checked : box12446_9_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_9_gram5_run box12446_9_gram5_left_eq box12446_9_gram5_right_eq box12446_9_gram6_checked box12446_9_gram13_checked

def box12446_9_gram3 : Tree 12 := .split 2 0x63a4a394 3 10 (-135570898700980) box12446_9_gram4 box12446_9_gram5
private theorem box12446_9_gram3_checked : box12446_9_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_9_gram3_run box12446_9_gram3_left_eq box12446_9_gram3_right_eq box12446_9_gram4_checked box12446_9_gram5_checked

private def box12446_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram2_right.bind (run row12446Orientation.signs 12 0x312021bab1a832b5b2a5a275b3a4a89484a3ba43a5438143))).map Grid.toRows)
private def box12446_9_gram14_run0 : Option (Grid 12) := box12446_9_gram14_run0Rows.map Grid.ofRows
private theorem box12446_9_gram14_run0_eq : (box12446_9_gram2_right.bind (run row12446Orientation.signs 12 0x312021bab1a832b5b2a5a275b3a4a89484a3ba43a5438143)) = box12446_9_gram14_run0 := by decide +kernel

private theorem box12446_9_gram14_run : box12446_9_gram2_right.bind (run row12446Orientation.signs 12 0x312021bab1a832b5b2a5a275b3a4a89484a3ba43a5438143) = box12446_9_gram14_run0 :=
  box12446_9_gram14_run0_eq

def box12446_9_gram14 : Tree 12 := .close 12 0x312021bab1a832b5b2a5a275b3a4a89484a3ba43a5438143
private theorem box12446_9_gram14_checked : box12446_9_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_9_gram14_run (by decide +kernel)

def box12446_9_gram2 : Tree 12 := .split 7 0x84a953a7b3a481a3a083a543a831 3 4 (63878926217520) box12446_9_gram3 box12446_9_gram14
private theorem box12446_9_gram2_checked : box12446_9_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_9_gram2_run box12446_9_gram2_left_eq box12446_9_gram2_right_eq box12446_9_gram3_checked box12446_9_gram14_checked

private def box12446_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7))).map Grid.toRows)
private def box12446_9_gram15_run0 : Option (Grid 12) := box12446_9_gram15_run0Rows.map Grid.ofRows
private theorem box12446_9_gram15_run0_eq : (box12446_9_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7)) = box12446_9_gram15_run0 := by decide +kernel

private theorem box12446_9_gram15_run : box12446_9_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7) = box12446_9_gram15_run0 :=
  box12446_9_gram15_run0_eq

private def box12446_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram15_run0 0 0 3 4 (63878926217520) false).map Grid.toRows)
private def box12446_9_gram15_left : Option (Grid 12) := box12446_9_gram15_leftRows.map Grid.ofRows
private theorem box12446_9_gram15_left_eq : splitChild? row12446Orientation.signs box12446_9_gram15_run0 0 0 3 4 (63878926217520) false = box12446_9_gram15_left := by decide +kernel

private def box12446_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram15_run0 0 0 3 4 (63878926217520) true).map Grid.toRows)
private def box12446_9_gram15_right : Option (Grid 12) := box12446_9_gram15_rightRows.map Grid.ofRows
private theorem box12446_9_gram15_right_eq : splitChild? row12446Orientation.signs box12446_9_gram15_run0 0 0 3 4 (63878926217520) true = box12446_9_gram15_right := by decide +kernel

private theorem box12446_9_gram16_run : box12446_9_gram15_left.bind (run row12446Orientation.signs 0 0x0) = box12446_9_gram15_left :=
  run_from_zero row12446Orientation.signs 0 box12446_9_gram15_left

private def box12446_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram15_left 0 0 3 10 (-70001647068899) false).map Grid.toRows)
private def box12446_9_gram16_left : Option (Grid 12) := box12446_9_gram16_leftRows.map Grid.ofRows
private theorem box12446_9_gram16_left_eq : splitChild? row12446Orientation.signs box12446_9_gram15_left 0 0 3 10 (-70001647068899) false = box12446_9_gram16_left := by decide +kernel

private def box12446_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram15_left 0 0 3 10 (-70001647068899) true).map Grid.toRows)
private def box12446_9_gram16_right : Option (Grid 12) := box12446_9_gram16_rightRows.map Grid.ofRows
private theorem box12446_9_gram16_right_eq : splitChild? row12446Orientation.signs box12446_9_gram15_left 0 0 3 10 (-70001647068899) true = box12446_9_gram16_right := by decide +kernel

private def box12446_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram16_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_9_gram17_run0 : Option (Grid 12) := box12446_9_gram17_run0Rows.map Grid.ofRows
private theorem box12446_9_gram17_run0_eq : (box12446_9_gram16_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_9_gram17_run0 := by decide +kernel

private theorem box12446_9_gram17_run : box12446_9_gram16_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_9_gram17_run0 :=
  box12446_9_gram17_run0_eq

private def box12446_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram17_run0 0 0 3 4 (43598166539717) false).map Grid.toRows)
private def box12446_9_gram17_left : Option (Grid 12) := box12446_9_gram17_leftRows.map Grid.ofRows
private theorem box12446_9_gram17_left_eq : splitChild? row12446Orientation.signs box12446_9_gram17_run0 0 0 3 4 (43598166539717) false = box12446_9_gram17_left := by decide +kernel

private def box12446_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram17_run0 0 0 3 4 (43598166539717) true).map Grid.toRows)
private def box12446_9_gram17_right : Option (Grid 12) := box12446_9_gram17_rightRows.map Grid.ofRows
private theorem box12446_9_gram17_right_eq : splitChild? row12446Orientation.signs box12446_9_gram17_run0 0 0 3 4 (43598166539717) true = box12446_9_gram17_right := by decide +kernel

private def box12446_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram17_left.bind (run row12446Orientation.signs 2 0x63a44031))).map Grid.toRows)
private def box12446_9_gram18_run0 : Option (Grid 12) := box12446_9_gram18_run0Rows.map Grid.ofRows
private theorem box12446_9_gram18_run0_eq : (box12446_9_gram17_left.bind (run row12446Orientation.signs 2 0x63a44031)) = box12446_9_gram18_run0 := by decide +kernel

private theorem box12446_9_gram18_run : box12446_9_gram17_left.bind (run row12446Orientation.signs 2 0x63a44031) = box12446_9_gram18_run0 :=
  box12446_9_gram18_run0_eq

private def box12446_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram18_run0 0 0 3 10 (-87483506400613) false).map Grid.toRows)
private def box12446_9_gram18_left : Option (Grid 12) := box12446_9_gram18_leftRows.map Grid.ofRows
private theorem box12446_9_gram18_left_eq : splitChild? row12446Orientation.signs box12446_9_gram18_run0 0 0 3 10 (-87483506400613) false = box12446_9_gram18_left := by decide +kernel

private def box12446_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram18_run0 0 0 3 10 (-87483506400613) true).map Grid.toRows)
private def box12446_9_gram18_right : Option (Grid 12) := box12446_9_gram18_rightRows.map Grid.ofRows
private theorem box12446_9_gram18_right_eq : splitChild? row12446Orientation.signs box12446_9_gram18_run0 0 0 3 10 (-87483506400613) true = box12446_9_gram18_right := by decide +kernel

private def box12446_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram18_left.bind (run row12446Orientation.signs 6 0x213032a0b3a493a4a043a031))).map Grid.toRows)
private def box12446_9_gram19_run0 : Option (Grid 12) := box12446_9_gram19_run0Rows.map Grid.ofRows
private theorem box12446_9_gram19_run0_eq : (box12446_9_gram18_left.bind (run row12446Orientation.signs 6 0x213032a0b3a493a4a043a031)) = box12446_9_gram19_run0 := by decide +kernel

private theorem box12446_9_gram19_run : box12446_9_gram18_left.bind (run row12446Orientation.signs 6 0x213032a0b3a493a4a043a031) = box12446_9_gram19_run0 :=
  box12446_9_gram19_run0_eq

private def box12446_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram19_run0 0 0 3 4 (33457786700815) false).map Grid.toRows)
private def box12446_9_gram19_left : Option (Grid 12) := box12446_9_gram19_leftRows.map Grid.ofRows
private theorem box12446_9_gram19_left_eq : splitChild? row12446Orientation.signs box12446_9_gram19_run0 0 0 3 4 (33457786700815) false = box12446_9_gram19_left := by decide +kernel

private def box12446_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_9_gram19_run0 0 0 3 4 (33457786700815) true).map Grid.toRows)
private def box12446_9_gram19_right : Option (Grid 12) := box12446_9_gram19_rightRows.map Grid.ofRows
private theorem box12446_9_gram19_right_eq : splitChild? row12446Orientation.signs box12446_9_gram19_run0 0 0 3 4 (33457786700815) true = box12446_9_gram19_right := by decide +kernel

private def box12446_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram19_left.bind (run row12446Orientation.signs 25 0x40b840b3b062b2404210b398b943b0436043b062213063b4b3848493b243604332404210b39893a463a4b064b94360434031))).map Grid.toRows)
private def box12446_9_gram20_run0 : Option (Grid 12) := box12446_9_gram20_run0Rows.map Grid.ofRows
private theorem box12446_9_gram20_run0_eq : (box12446_9_gram19_left.bind (run row12446Orientation.signs 25 0x40b840b3b062b2404210b398b943b0436043b062213063b4b3848493b243604332404210b39893a463a4b064b94360434031)) = box12446_9_gram20_run0 := by decide +kernel

private theorem box12446_9_gram20_run : box12446_9_gram19_left.bind (run row12446Orientation.signs 25 0x40b840b3b062b2404210b398b943b0436043b062213063b4b3848493b243604332404210b39893a463a4b064b94360434031) = box12446_9_gram20_run0 :=
  box12446_9_gram20_run0_eq

def box12446_9_gram20 : Tree 12 := .close 25 0x40b840b3b062b2404210b398b943b0436043b062213063b4b3848493b243604332404210b39893a463a4b064b94360434031
private theorem box12446_9_gram20_checked : box12446_9_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box12446_9_gram20_run (by decide +kernel)

private def box12446_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram19_right.bind (run row12446Orientation.signs 8 0x32a663a03240a230421063a4a0434031))).map Grid.toRows)
private def box12446_9_gram21_run0 : Option (Grid 12) := box12446_9_gram21_run0Rows.map Grid.ofRows
private theorem box12446_9_gram21_run0_eq : (box12446_9_gram19_right.bind (run row12446Orientation.signs 8 0x32a663a03240a230421063a4a0434031)) = box12446_9_gram21_run0 := by decide +kernel

private theorem box12446_9_gram21_run : box12446_9_gram19_right.bind (run row12446Orientation.signs 8 0x32a663a03240a230421063a4a0434031) = box12446_9_gram21_run0 :=
  box12446_9_gram21_run0_eq

def box12446_9_gram21 : Tree 12 := .close 8 0x32a663a03240a230421063a4a0434031
private theorem box12446_9_gram21_checked : box12446_9_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box12446_9_gram21_run (by decide +kernel)

def box12446_9_gram19 : Tree 12 := .split 6 0x213032a0b3a493a4a043a031 3 4 (33457786700815) box12446_9_gram20 box12446_9_gram21
private theorem box12446_9_gram19_checked : box12446_9_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box12446_9_gram19_run box12446_9_gram19_left_eq box12446_9_gram19_right_eq box12446_9_gram20_checked box12446_9_gram21_checked

private def box12446_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram18_right.bind (run row12446Orientation.signs 32 0x32a6632163a021306120321021a36071a261a23121306120321021a3a073703276a16071a26121306120321021a36043703276a1a230213061203210a27671a321a370a376a1a03163a0a230213061203210a276a19421a39143604376a2a03163a032a0a230213032a793a471a3a143a043a031))).map Grid.toRows)
private def box12446_9_gram22_run0 : Option (Grid 12) := box12446_9_gram22_run0Rows.map Grid.ofRows
private theorem box12446_9_gram22_run0_eq : (box12446_9_gram18_right.bind (run row12446Orientation.signs 32 0x32a6632163a021306120321021a36071a261a23121306120321021a3a073703276a16071a26121306120321021a36043703276a1a230213061203210a27671a321a370a376a1a03163a0a230213061203210a276a19421a39143604376a2a03163a032a0a230213032a793a471a3a143a043a031)) = box12446_9_gram22_run0 := by decide +kernel

private def box12446_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram22_run0.bind (run row12446Orientation.signs 26 0x32a6632163a021306120321021a36071a261a23121306120321021a3a073703276a16071a26121306120321021a36043703276a1))).map Grid.toRows)
private def box12446_9_gram22_run32 : Option (Grid 12) := box12446_9_gram22_run32Rows.map Grid.ofRows
private theorem box12446_9_gram22_run32_eq : (box12446_9_gram22_run0.bind (run row12446Orientation.signs 26 0x32a6632163a021306120321021a36071a261a23121306120321021a3a073703276a16071a26121306120321021a36043703276a1)) = box12446_9_gram22_run32 := by decide +kernel

private theorem box12446_9_gram22_run : box12446_9_gram18_right.bind (run row12446Orientation.signs 58 0x32a6632163a021306120321021a36071a261a23121306120321021a3a073703276a16071a26121306120321021a36043703276a1a230213061203210a27671a321a370a376a1a03163a0a230213061203210a276a19421a39143604376a2a03163a032a0a230213032a793a471a3a143a043a031) = box12446_9_gram22_run32 :=
  run_from_eq row12446Orientation.signs 32 26 0x32a6632163a021306120321021a36071a261a23121306120321021a3a073703276a16071a26121306120321021a36043703276a1a230213061203210a27671a321a370a376a1a03163a0a230213061203210a276a19421a39143604376a2a03163a032a0a230213032a793a471a3a143a043a031 box12446_9_gram22_run0_eq (box12446_9_gram22_run32_eq)

def box12446_9_gram22 : Tree 12 := .close 58 0x32a6632163a021306120321021a36071a261a23121306120321021a3a073703276a16071a26121306120321021a36043703276a1a230213061203210a27671a321a370a376a1a03163a0a230213061203210a276a19421a39143604376a2a03163a032a0a230213032a793a471a3a143a043a031
private theorem box12446_9_gram22_checked : box12446_9_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box12446_9_gram22_run (by decide +kernel)

def box12446_9_gram18 : Tree 12 := .split 2 0x63a44031 3 10 (-87483506400613) box12446_9_gram19 box12446_9_gram22
private theorem box12446_9_gram18_checked : box12446_9_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box12446_9_gram18_run box12446_9_gram18_left_eq box12446_9_gram18_right_eq box12446_9_gram19_checked box12446_9_gram22_checked

private def box12446_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram17_right.bind (run row12446Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12446_9_gram23_run0 : Option (Grid 12) := box12446_9_gram23_run0Rows.map Grid.ofRows
private theorem box12446_9_gram23_run0_eq : (box12446_9_gram17_right.bind (run row12446Orientation.signs 3 0x432042534031)) = box12446_9_gram23_run0 := by decide +kernel

private theorem box12446_9_gram23_run : box12446_9_gram17_right.bind (run row12446Orientation.signs 3 0x432042534031) = box12446_9_gram23_run0 :=
  box12446_9_gram23_run0_eq

def box12446_9_gram23 : Tree 12 := .close 3 0x432042534031
private theorem box12446_9_gram23_checked : box12446_9_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_9_gram23_run (by decide +kernel)

def box12446_9_gram17 : Tree 12 := .split 1 0xa083 3 4 (43598166539717) box12446_9_gram18 box12446_9_gram23
private theorem box12446_9_gram17_checked : box12446_9_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_9_gram17_run box12446_9_gram17_left_eq box12446_9_gram17_right_eq box12446_9_gram18_checked box12446_9_gram23_checked

private def box12446_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram16_right.bind (run row12446Orientation.signs 14 0xa261a23121306120321021a3a27360722130321021a370a3a273a031))).map Grid.toRows)
private def box12446_9_gram24_run0 : Option (Grid 12) := box12446_9_gram24_run0Rows.map Grid.ofRows
private theorem box12446_9_gram24_run0_eq : (box12446_9_gram16_right.bind (run row12446Orientation.signs 14 0xa261a23121306120321021a3a27360722130321021a370a3a273a031)) = box12446_9_gram24_run0 := by decide +kernel

private theorem box12446_9_gram24_run : box12446_9_gram16_right.bind (run row12446Orientation.signs 14 0xa261a23121306120321021a3a27360722130321021a370a3a273a031) = box12446_9_gram24_run0 :=
  box12446_9_gram24_run0_eq

def box12446_9_gram24 : Tree 12 := .close 14 0xa261a23121306120321021a3a27360722130321021a370a3a273a031
private theorem box12446_9_gram24_checked : box12446_9_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box12446_9_gram24_run (by decide +kernel)

def box12446_9_gram16 : Tree 12 := .split 0 0x0 3 10 (-70001647068899) box12446_9_gram17 box12446_9_gram24
private theorem box12446_9_gram16_checked : box12446_9_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_9_gram16_run box12446_9_gram16_left_eq box12446_9_gram16_right_eq box12446_9_gram17_checked box12446_9_gram24_checked

private def box12446_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram15_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_9_gram25_run0 : Option (Grid 12) := box12446_9_gram25_run0Rows.map Grid.ofRows
private theorem box12446_9_gram25_run0_eq : (box12446_9_gram15_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_9_gram25_run0 := by decide +kernel

private theorem box12446_9_gram25_run : box12446_9_gram15_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_9_gram25_run0 :=
  box12446_9_gram25_run0_eq

def box12446_9_gram25 : Tree 12 := .close 2 0x43204031
private theorem box12446_9_gram25_checked : box12446_9_gram25.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_9_gram25_run (by decide +kernel)

def box12446_9_gram15 : Tree 12 := .split 2 0x213032a7 3 4 (63878926217520) box12446_9_gram16 box12446_9_gram25
private theorem box12446_9_gram15_checked : box12446_9_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_9_gram15_run box12446_9_gram15_left_eq box12446_9_gram15_right_eq box12446_9_gram16_checked box12446_9_gram25_checked

def box12446_9_gram1 : Tree 12 := .split 0 0x0 3 10 (-104965365732326) box12446_9_gram2 box12446_9_gram15
private theorem box12446_9_gram1_checked : box12446_9_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_9_gram1_run box12446_9_gram1_left_eq box12446_9_gram1_right_eq box12446_9_gram2_checked box12446_9_gram15_checked

private def box12446_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_9_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_9_gram26_run0 : Option (Grid 12) := box12446_9_gram26_run0Rows.map Grid.ofRows
private theorem box12446_9_gram26_run0_eq : (box12446_9_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_9_gram26_run0 := by decide +kernel

private theorem box12446_9_gram26_run : box12446_9_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_9_gram26_run0 :=
  box12446_9_gram26_run0_eq

def box12446_9_gram26 : Tree 12 := .close 1 0x3041
private theorem box12446_9_gram26_checked : box12446_9_gram26.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_9_gram26_run (by decide +kernel)

def box12446_9_gram0 : Tree 12 := .split 7 0xa276a3b463b4b1a461a44253a072 3 4 (104440445573127) box12446_9_gram1 box12446_9_gram26
private theorem box12446_9_gram0_checked : box12446_9_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_9_start = true :=
  Tree.checkToFrom_split_eq box12446_9_gram0_run box12446_9_gram0_left_eq box12446_9_gram0_right_eq box12446_9_gram1_checked box12446_9_gram26_checked

def box12446_9 : CoherenceTree 12 := .box box12446_9_gram0

theorem box12446_9_checked : box12446_9.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12446_9_gram0)
    box12446_9_start_eq box12446_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
