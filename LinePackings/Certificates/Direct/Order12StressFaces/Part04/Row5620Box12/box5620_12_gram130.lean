module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

/-! # Gram checks for row 5620 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram110_right.bind (run row5620Orientation.signs 3 0xa39776939073))).map Grid.toRows)
private def box5620_12_gram130_run0 : Option (Grid 12) := box5620_12_gram130_run0Rows.map Grid.ofRows
private theorem box5620_12_gram130_run0_eq : (box5620_12_gram110_right.bind (run row5620Orientation.signs 3 0xa39776939073)) = box5620_12_gram130_run0 := by decide +kernel

private theorem box5620_12_gram130_run : box5620_12_gram110_right.bind (run row5620Orientation.signs 3 0xa39776939073) = box5620_12_gram130_run0 :=
  box5620_12_gram130_run0_eq

private def box5620_12_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram130_run0 0 0 1 9 (47069595765130) false).map Grid.toRows)
private def box5620_12_gram130_left : Option (Grid 12) := box5620_12_gram130_leftRows.map Grid.ofRows
private theorem box5620_12_gram130_left_eq : splitChild? row5620Orientation.signs box5620_12_gram130_run0 0 0 1 9 (47069595765130) false = box5620_12_gram130_left := by decide +kernel

private def box5620_12_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram130_run0 0 0 1 9 (47069595765130) true).map Grid.toRows)
private def box5620_12_gram130_right : Option (Grid 12) := box5620_12_gram130_rightRows.map Grid.ofRows
private theorem box5620_12_gram130_right_eq : splitChild? row5620Orientation.signs box5620_12_gram130_run0 0 0 1 9 (47069595765130) true = box5620_12_gram130_right := by decide +kernel

private def box5620_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram130_left.bind (run row5620Orientation.signs 8 0x926121903210a29595a2a29595a2a2919261a1977196a295a17371902190))).map Grid.toRows)
private def box5620_12_gram131_run0 : Option (Grid 12) := box5620_12_gram131_run0Rows.map Grid.ofRows
private theorem box5620_12_gram131_run0_eq : (box5620_12_gram130_left.bind (run row5620Orientation.signs 8 0x926121903210a29595a2a29595a2a2919261a1977196a295a17371902190)) = box5620_12_gram131_run0 := by decide +kernel

private def box5620_12_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram131_run0.bind (run row5620Orientation.signs 7 0x926121903210a29595a2a29595a2))).map Grid.toRows)
private def box5620_12_gram131_run8 : Option (Grid 12) := box5620_12_gram131_run8Rows.map Grid.ofRows
private theorem box5620_12_gram131_run8_eq : (box5620_12_gram131_run0.bind (run row5620Orientation.signs 7 0x926121903210a29595a2a29595a2)) = box5620_12_gram131_run8 := by decide +kernel

private theorem box5620_12_gram131_run : box5620_12_gram130_left.bind (run row5620Orientation.signs 15 0x926121903210a29595a2a29595a2a2919261a1977196a295a17371902190) = box5620_12_gram131_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x926121903210a29595a2a29595a2a2919261a1977196a295a17371902190 box5620_12_gram131_run0_eq (box5620_12_gram131_run8_eq)

private def box5620_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram131_run8 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram131_left : Option (Grid 12) := box5620_12_gram131_leftRows.map Grid.ofRows
private theorem box5620_12_gram131_left_eq : splitChild? row5620Orientation.signs box5620_12_gram131_run8 0 0 3 9 (-149302714259704) false = box5620_12_gram131_left := by decide +kernel

private def box5620_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram131_run8 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram131_right : Option (Grid 12) := box5620_12_gram131_rightRows.map Grid.ofRows
private theorem box5620_12_gram131_right_eq : splitChild? row5620Orientation.signs box5620_12_gram131_run8 0 0 3 9 (-149302714259704) true = box5620_12_gram131_right := by decide +kernel

private def box5620_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram131_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2a29595a2a29595a25062a29172902190659292612190a173a06392612190a697a397609790739063))).map Grid.toRows)
private def box5620_12_gram132_run0 : Option (Grid 12) := box5620_12_gram132_run0Rows.map Grid.ofRows
private theorem box5620_12_gram132_run0_eq : (box5620_12_gram131_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2a29595a2a29595a25062a29172902190659292612190a173a06392612190a697a397609790739063)) = box5620_12_gram132_run0 := by decide +kernel

private def box5620_12_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram132_run0.bind (run row5620Orientation.signs 8 0x95a2a29595a2a29595a2a29595a25062a29172902190659292612190a173))).map Grid.toRows)
private def box5620_12_gram132_run8 : Option (Grid 12) := box5620_12_gram132_run8Rows.map Grid.ofRows
private theorem box5620_12_gram132_run8_eq : (box5620_12_gram132_run0.bind (run row5620Orientation.signs 8 0x95a2a29595a2a29595a2a29595a25062a29172902190659292612190a173)) = box5620_12_gram132_run8 := by decide +kernel

private def box5620_12_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram132_run8.bind (run row5620Orientation.signs 7 0x95a2a29595a2a29595a2a29595a2))).map Grid.toRows)
private def box5620_12_gram132_run16 : Option (Grid 12) := box5620_12_gram132_run16Rows.map Grid.ofRows
private theorem box5620_12_gram132_run16_eq : (box5620_12_gram132_run8.bind (run row5620Orientation.signs 7 0x95a2a29595a2a29595a2a29595a2)) = box5620_12_gram132_run16 := by decide +kernel

private theorem box5620_12_gram132_run : box5620_12_gram131_left.bind (run row5620Orientation.signs 23 0x95a2a29595a2a29595a2a29595a25062a29172902190659292612190a173a06392612190a697a397609790739063) = box5620_12_gram132_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x95a2a29595a2a29595a2a29595a25062a29172902190659292612190a173a06392612190a697a397609790739063 box5620_12_gram132_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x95a2a29595a2a29595a2a29595a25062a29172902190659292612190a173 box5620_12_gram132_run8_eq (box5620_12_gram132_run16_eq))

private def box5620_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram132_run16 0 0 7 9 (-83463907873266) false).map Grid.toRows)
private def box5620_12_gram132_left : Option (Grid 12) := box5620_12_gram132_leftRows.map Grid.ofRows
private theorem box5620_12_gram132_left_eq : splitChild? row5620Orientation.signs box5620_12_gram132_run16 0 0 7 9 (-83463907873266) false = box5620_12_gram132_left := by decide +kernel

private def box5620_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram132_run16 0 0 7 9 (-83463907873266) true).map Grid.toRows)
private def box5620_12_gram132_right : Option (Grid 12) := box5620_12_gram132_rightRows.map Grid.ofRows
private theorem box5620_12_gram132_right_eq : splitChild? row5620Orientation.signs box5620_12_gram132_run16 0 0 7 9 (-83463907873266) true = box5620_12_gram132_right := by decide +kernel

private def box5620_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram132_left.bind (run row5620Orientation.signs 8 0x312032a72197927672a5a29595a27590a29772a5a29595a250a2a397a297a09772a576937590))).map Grid.toRows)
private def box5620_12_gram133_run0 : Option (Grid 12) := box5620_12_gram133_run0Rows.map Grid.ofRows
private theorem box5620_12_gram133_run0_eq : (box5620_12_gram132_left.bind (run row5620Orientation.signs 8 0x312032a72197927672a5a29595a27590a29772a5a29595a250a2a397a297a09772a576937590)) = box5620_12_gram133_run0 := by decide +kernel

private def box5620_12_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram133_run0.bind (run row5620Orientation.signs 8 0x312032a72197927672a5a29595a27590a29772a5a295))).map Grid.toRows)
private def box5620_12_gram133_run8 : Option (Grid 12) := box5620_12_gram133_run8Rows.map Grid.ofRows
private theorem box5620_12_gram133_run8_eq : (box5620_12_gram133_run0.bind (run row5620Orientation.signs 8 0x312032a72197927672a5a29595a27590a29772a5a295)) = box5620_12_gram133_run8 := by decide +kernel

private def box5620_12_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram133_run8.bind (run row5620Orientation.signs 3 0x312032a72197))).map Grid.toRows)
private def box5620_12_gram133_run16 : Option (Grid 12) := box5620_12_gram133_run16Rows.map Grid.ofRows
private theorem box5620_12_gram133_run16_eq : (box5620_12_gram133_run8.bind (run row5620Orientation.signs 3 0x312032a72197)) = box5620_12_gram133_run16 := by decide +kernel

private theorem box5620_12_gram133_run : box5620_12_gram132_left.bind (run row5620Orientation.signs 19 0x312032a72197927672a5a29595a27590a29772a5a29595a250a2a397a297a09772a576937590) = box5620_12_gram133_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x312032a72197927672a5a29595a27590a29772a5a29595a250a2a397a297a09772a576937590 box5620_12_gram133_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x312032a72197927672a5a29595a27590a29772a5a295 box5620_12_gram133_run8_eq (box5620_12_gram133_run16_eq))

def box5620_12_gram133 : Tree 12 := .close 19 0x312032a72197927672a5a29595a27590a29772a5a29595a250a2a397a297a09772a576937590
private theorem box5620_12_gram133_checked : box5620_12_gram133.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram132_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram133_run (by decide +kernel)

private def box5620_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram132_right.bind (run row5620Orientation.signs 8 0x72a57590729050a2a297a09772a5907375907290))).map Grid.toRows)
private def box5620_12_gram134_run0 : Option (Grid 12) := box5620_12_gram134_run0Rows.map Grid.ofRows
private theorem box5620_12_gram134_run0_eq : (box5620_12_gram132_right.bind (run row5620Orientation.signs 8 0x72a57590729050a2a297a09772a5907375907290)) = box5620_12_gram134_run0 := by decide +kernel

private def box5620_12_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram134_run0.bind (run row5620Orientation.signs 2 0x72a57590))).map Grid.toRows)
private def box5620_12_gram134_run8 : Option (Grid 12) := box5620_12_gram134_run8Rows.map Grid.ofRows
private theorem box5620_12_gram134_run8_eq : (box5620_12_gram134_run0.bind (run row5620Orientation.signs 2 0x72a57590)) = box5620_12_gram134_run8 := by decide +kernel

private theorem box5620_12_gram134_run : box5620_12_gram132_right.bind (run row5620Orientation.signs 10 0x72a57590729050a2a297a09772a5907375907290) = box5620_12_gram134_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x72a57590729050a2a297a09772a5907375907290 box5620_12_gram134_run0_eq (box5620_12_gram134_run8_eq)

def box5620_12_gram134 : Tree 12 := .close 10 0x72a57590729050a2a297a09772a5907375907290
private theorem box5620_12_gram134_checked : box5620_12_gram134.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram132_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram134_run (by decide +kernel)

def box5620_12_gram132 : Tree 12 := .split 23 0x95a2a29595a2a29595a2a29595a25062a29172902190659292612190a173a06392612190a697a397609790739063 7 9 (-83463907873266) box5620_12_gram133 box5620_12_gram134
private theorem box5620_12_gram132_checked : box5620_12_gram132.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram131_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram132_run box5620_12_gram132_left_eq box5620_12_gram132_right_eq box5620_12_gram133_checked box5620_12_gram134_checked

private def box5620_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram131_right.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a295729395a2659250626032a2919261759021903210a295a17395a2659250626032a291926190312190a397a197329691739063))).map Grid.toRows)
private def box5620_12_gram135_run0 : Option (Grid 12) := box5620_12_gram135_run0Rows.map Grid.ofRows
private theorem box5620_12_gram135_run0_eq : (box5620_12_gram131_right.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a295729395a2659250626032a2919261759021903210a295a17395a2659250626032a291926190312190a397a197329691739063)) = box5620_12_gram135_run0 := by decide +kernel

private def box5620_12_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram135_run0.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a295729395a2659250626032a2919261759021903210a295a17395a2659250626032a291))).map Grid.toRows)
private def box5620_12_gram135_run8 : Option (Grid 12) := box5620_12_gram135_run8Rows.map Grid.ofRows
private theorem box5620_12_gram135_run8_eq : (box5620_12_gram135_run0.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a295729395a2659250626032a2919261759021903210a295a17395a2659250626032a291)) = box5620_12_gram135_run8 := by decide +kernel

private def box5620_12_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram135_run8.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a295729395a2659250626032a291926175902190))).map Grid.toRows)
private def box5620_12_gram135_run16 : Option (Grid 12) := box5620_12_gram135_run16Rows.map Grid.ofRows
private theorem box5620_12_gram135_run16_eq : (box5620_12_gram135_run8.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a295729395a2659250626032a291926175902190)) = box5620_12_gram135_run16 := by decide +kernel

private def box5620_12_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram135_run16.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a2957293))).map Grid.toRows)
private def box5620_12_gram135_run24 : Option (Grid 12) := box5620_12_gram135_run24Rows.map Grid.ofRows
private theorem box5620_12_gram135_run24_eq : (box5620_12_gram135_run16.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a2957293)) = box5620_12_gram135_run24 := by decide +kernel

private def box5620_12_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram135_run24.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032))).map Grid.toRows)
private def box5620_12_gram135_run32 : Option (Grid 12) := box5620_12_gram135_run32Rows.map Grid.ofRows
private theorem box5620_12_gram135_run32_eq : (box5620_12_gram135_run24.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032)) = box5620_12_gram135_run32 := by decide +kernel

private def box5620_12_gram135_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram135_run32.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a291926175909270213032103297))).map Grid.toRows)
private def box5620_12_gram135_run40 : Option (Grid 12) := box5620_12_gram135_run40Rows.map Grid.ofRows
private theorem box5620_12_gram135_run40_eq : (box5620_12_gram135_run32.bind (run row5620Orientation.signs 8 0x31203297219772a5a295927395a2a291926175909270213032103297)) = box5620_12_gram135_run40 := by decide +kernel

private def box5620_12_gram135_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram135_run40.bind (run row5620Orientation.signs 6 0x31203297219772a5a2959273))).map Grid.toRows)
private def box5620_12_gram135_run48 : Option (Grid 12) := box5620_12_gram135_run48Rows.map Grid.ofRows
private theorem box5620_12_gram135_run48_eq : (box5620_12_gram135_run40.bind (run row5620Orientation.signs 6 0x31203297219772a5a2959273)) = box5620_12_gram135_run48 := by decide +kernel

private theorem box5620_12_gram135_run : box5620_12_gram131_right.bind (run row5620Orientation.signs 54 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a295729395a2659250626032a2919261759021903210a295a17395a2659250626032a291926190312190a397a197329691739063) = box5620_12_gram135_run48 :=
  run_from_eq row5620Orientation.signs 8 46 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a295729395a2659250626032a2919261759021903210a295a17395a2659250626032a291926190312190a397a197329691739063 box5620_12_gram135_run0_eq (run_from_eq row5620Orientation.signs 8 38 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a295729395a2659250626032a2919261759021903210a295a17395a2659250626032a291 box5620_12_gram135_run8_eq (run_from_eq row5620Orientation.signs 8 30 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a295729395a2659250626032a291926175902190 box5620_12_gram135_run16_eq (run_from_eq row5620Orientation.signs 8 22 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a2957293 box5620_12_gram135_run24_eq (run_from_eq row5620Orientation.signs 8 14 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032 box5620_12_gram135_run32_eq (run_from_eq row5620Orientation.signs 8 6 0x31203297219772a5a295927395a2a291926175909270213032103297 box5620_12_gram135_run40_eq (box5620_12_gram135_run48_eq))))))

def box5620_12_gram135 : Tree 12 := .close 54 0x31203297219772a5a295927395a2a29192617590927021303210329772a5a2957293917395a2719250626032a291926175902190321072a5a295729395a2659250626032a2919261759021903210a295a17395a2659250626032a291926190312190a397a197329691739063
private theorem box5620_12_gram135_checked : box5620_12_gram135.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram131_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram135_run (by decide +kernel)

def box5620_12_gram131 : Tree 12 := .split 15 0x926121903210a29595a2a29595a2a2919261a1977196a295a17371902190 3 9 (-149302714259704) box5620_12_gram132 box5620_12_gram135
private theorem box5620_12_gram131_checked : box5620_12_gram131.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram130_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram131_run box5620_12_gram131_left_eq box5620_12_gram131_right_eq box5620_12_gram132_checked box5620_12_gram135_checked

private def box5620_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram130_right.bind (run row5620Orientation.signs 1 0x4091))).map Grid.toRows)
private def box5620_12_gram136_run0 : Option (Grid 12) := box5620_12_gram136_run0Rows.map Grid.ofRows
private theorem box5620_12_gram136_run0_eq : (box5620_12_gram130_right.bind (run row5620Orientation.signs 1 0x4091)) = box5620_12_gram136_run0 := by decide +kernel

private theorem box5620_12_gram136_run : box5620_12_gram130_right.bind (run row5620Orientation.signs 1 0x4091) = box5620_12_gram136_run0 :=
  box5620_12_gram136_run0_eq

private def box5620_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram136_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram136_left : Option (Grid 12) := box5620_12_gram136_leftRows.map Grid.ofRows
private theorem box5620_12_gram136_left_eq : splitChild? row5620Orientation.signs box5620_12_gram136_run0 0 0 3 9 (-149302714259704) false = box5620_12_gram136_left := by decide +kernel

private def box5620_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram136_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram136_right : Option (Grid 12) := box5620_12_gram136_rightRows.map Grid.ofRows
private theorem box5620_12_gram136_right_eq : splitChild? row5620Orientation.signs box5620_12_gram136_run0 0 0 3 9 (-149302714259704) true = box5620_12_gram136_right := by decide +kernel

private def box5620_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram136_left.bind (run row5620Orientation.signs 8 0x31203296928621944283984132408130839632969286829481944283408380628291429198414290813032108043806282914091326121906097839681949063984343919031))).map Grid.toRows)
private def box5620_12_gram137_run0 : Option (Grid 12) := box5620_12_gram137_run0Rows.map Grid.ofRows
private theorem box5620_12_gram137_run0_eq : (box5620_12_gram136_left.bind (run row5620Orientation.signs 8 0x31203296928621944283984132408130839632969286829481944283408380628291429198414290813032108043806282914091326121906097839681949063984343919031)) = box5620_12_gram137_run0 := by decide +kernel

private def box5620_12_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram137_run0.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140913261))).map Grid.toRows)
private def box5620_12_gram137_run8 : Option (Grid 12) := box5620_12_gram137_run8Rows.map Grid.ofRows
private theorem box5620_12_gram137_run8_eq : (box5620_12_gram137_run0.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140913261)) = box5620_12_gram137_run8 := by decide +kernel

private def box5620_12_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram137_run8.bind (run row5620Orientation.signs 8 0x3120329692862194428398413240813083963296928682948194428340838062829142919841))).map Grid.toRows)
private def box5620_12_gram137_run16 : Option (Grid 12) := box5620_12_gram137_run16Rows.map Grid.ofRows
private theorem box5620_12_gram137_run16_eq : (box5620_12_gram137_run8.bind (run row5620Orientation.signs 8 0x3120329692862194428398413240813083963296928682948194428340838062829142919841)) = box5620_12_gram137_run16 := by decide +kernel

private def box5620_12_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram137_run16.bind (run row5620Orientation.signs 8 0x31203296928621944283984132408130839632969286))).map Grid.toRows)
private def box5620_12_gram137_run24 : Option (Grid 12) := box5620_12_gram137_run24Rows.map Grid.ofRows
private theorem box5620_12_gram137_run24_eq : (box5620_12_gram137_run16.bind (run row5620Orientation.signs 8 0x31203296928621944283984132408130839632969286)) = box5620_12_gram137_run24 := by decide +kernel

private def box5620_12_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram137_run24.bind (run row5620Orientation.signs 3 0x312032969286))).map Grid.toRows)
private def box5620_12_gram137_run32 : Option (Grid 12) := box5620_12_gram137_run32Rows.map Grid.ofRows
private theorem box5620_12_gram137_run32_eq : (box5620_12_gram137_run24.bind (run row5620Orientation.signs 3 0x312032969286)) = box5620_12_gram137_run32 := by decide +kernel

private theorem box5620_12_gram137_run : box5620_12_gram136_left.bind (run row5620Orientation.signs 35 0x31203296928621944283984132408130839632969286829481944283408380628291429198414290813032108043806282914091326121906097839681949063984343919031) = box5620_12_gram137_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x31203296928621944283984132408130839632969286829481944283408380628291429198414290813032108043806282914091326121906097839681949063984343919031 box5620_12_gram137_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140913261 box5620_12_gram137_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x3120329692862194428398413240813083963296928682948194428340838062829142919841 box5620_12_gram137_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x31203296928621944283984132408130839632969286 box5620_12_gram137_run24_eq (box5620_12_gram137_run32_eq))))

def box5620_12_gram137 : Tree 12 := .close 35 0x31203296928621944283984132408130839632969286829481944283408380628291429198414290813032108043806282914091326121906097839681949063984343919031
private theorem box5620_12_gram137_checked : box5620_12_gram137.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram137_run (by decide +kernel)

private def box5620_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram136_right.bind (run row5620Orientation.signs 8 0x819481625062983260328031321083968194829321303210213032104290213032969063))).map Grid.toRows)
private def box5620_12_gram138_run0 : Option (Grid 12) := box5620_12_gram138_run0Rows.map Grid.ofRows
private theorem box5620_12_gram138_run0_eq : (box5620_12_gram136_right.bind (run row5620Orientation.signs 8 0x819481625062983260328031321083968194829321303210213032104290213032969063)) = box5620_12_gram138_run0 := by decide +kernel

private def box5620_12_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram138_run0.bind (run row5620Orientation.signs 8 0x8194816250629832603280313210839681948293))).map Grid.toRows)
private def box5620_12_gram138_run8 : Option (Grid 12) := box5620_12_gram138_run8Rows.map Grid.ofRows
private theorem box5620_12_gram138_run8_eq : (box5620_12_gram138_run0.bind (run row5620Orientation.signs 8 0x8194816250629832603280313210839681948293)) = box5620_12_gram138_run8 := by decide +kernel

private def box5620_12_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram138_run8.bind (run row5620Orientation.signs 2 0x81948162))).map Grid.toRows)
private def box5620_12_gram138_run16 : Option (Grid 12) := box5620_12_gram138_run16Rows.map Grid.ofRows
private theorem box5620_12_gram138_run16_eq : (box5620_12_gram138_run8.bind (run row5620Orientation.signs 2 0x81948162)) = box5620_12_gram138_run16 := by decide +kernel

private theorem box5620_12_gram138_run : box5620_12_gram136_right.bind (run row5620Orientation.signs 18 0x819481625062983260328031321083968194829321303210213032104290213032969063) = box5620_12_gram138_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x819481625062983260328031321083968194829321303210213032104290213032969063 box5620_12_gram138_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x8194816250629832603280313210839681948293 box5620_12_gram138_run8_eq (box5620_12_gram138_run16_eq))

private def box5620_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram138_run16 0 0 7 9 (-83463907873266) false).map Grid.toRows)
private def box5620_12_gram138_left : Option (Grid 12) := box5620_12_gram138_leftRows.map Grid.ofRows
private theorem box5620_12_gram138_left_eq : splitChild? row5620Orientation.signs box5620_12_gram138_run16 0 0 7 9 (-83463907873266) false = box5620_12_gram138_left := by decide +kernel

private def box5620_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram138_run16 0 0 7 9 (-83463907873266) true).map Grid.toRows)
private def box5620_12_gram138_right : Option (Grid 12) := box5620_12_gram138_rightRows.map Grid.ofRows
private theorem box5620_12_gram138_right_eq : splitChild? row5620Orientation.signs box5620_12_gram138_run16 0 0 7 9 (-83463907873266) true = box5620_12_gram138_right := by decide +kernel

private def box5620_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram138_left.bind (run row5620Orientation.signs 3 0xa1737163a397))).map Grid.toRows)
private def box5620_12_gram139_run0 : Option (Grid 12) := box5620_12_gram139_run0Rows.map Grid.ofRows
private theorem box5620_12_gram139_run0_eq : (box5620_12_gram138_left.bind (run row5620Orientation.signs 3 0xa1737163a397)) = box5620_12_gram139_run0 := by decide +kernel

private theorem box5620_12_gram139_run : box5620_12_gram138_left.bind (run row5620Orientation.signs 3 0xa1737163a397) = box5620_12_gram139_run0 :=
  box5620_12_gram139_run0_eq

private def box5620_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram139_run0 0 0 1 9 (57310312905466) false).map Grid.toRows)
private def box5620_12_gram139_left : Option (Grid 12) := box5620_12_gram139_leftRows.map Grid.ofRows
private theorem box5620_12_gram139_left_eq : splitChild? row5620Orientation.signs box5620_12_gram139_run0 0 0 1 9 (57310312905466) false = box5620_12_gram139_left := by decide +kernel

private def box5620_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram139_run0 0 0 1 9 (57310312905466) true).map Grid.toRows)
private def box5620_12_gram139_right : Option (Grid 12) := box5620_12_gram139_rightRows.map Grid.ofRows
private theorem box5620_12_gram139_right_eq : splitChild? row5620Orientation.signs box5620_12_gram139_run0 0 0 1 9 (57310312905466) true = box5620_12_gram139_right := by decide +kernel

private def box5620_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram139_left.bind (run row5620Orientation.signs 5 0x95a2a29595a2a295a291))).map Grid.toRows)
private def box5620_12_gram140_run0 : Option (Grid 12) := box5620_12_gram140_run0Rows.map Grid.ofRows
private theorem box5620_12_gram140_run0_eq : (box5620_12_gram139_left.bind (run row5620Orientation.signs 5 0x95a2a29595a2a295a291)) = box5620_12_gram140_run0 := by decide +kernel

private theorem box5620_12_gram140_run : box5620_12_gram139_left.bind (run row5620Orientation.signs 5 0x95a2a29595a2a295a291) = box5620_12_gram140_run0 :=
  box5620_12_gram140_run0_eq

private def box5620_12_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram140_run0 0 0 3 9 (-139421408314881) false).map Grid.toRows)
private def box5620_12_gram140_left : Option (Grid 12) := box5620_12_gram140_leftRows.map Grid.ofRows
private theorem box5620_12_gram140_left_eq : splitChild? row5620Orientation.signs box5620_12_gram140_run0 0 0 3 9 (-139421408314881) false = box5620_12_gram140_left := by decide +kernel

private def box5620_12_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram140_run0 0 0 3 9 (-139421408314881) true).map Grid.toRows)
private def box5620_12_gram140_right : Option (Grid 12) := box5620_12_gram140_rightRows.map Grid.ofRows
private theorem box5620_12_gram140_right_eq : splitChild? row5620Orientation.signs box5620_12_gram140_run0 0 0 3 9 (-139421408314881) true = box5620_12_gram140_right := by decide +kernel

private def box5620_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram140_left.bind (run row5620Orientation.signs 8 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a295829472934283804395a280625062a291829142914091926175904290219065a7a697839681947693609390739063984343914091))).map Grid.toRows)
private def box5620_12_gram141_run0 : Option (Grid 12) := box5620_12_gram141_run0Rows.map Grid.ofRows
private theorem box5620_12_gram141_run0_eq : (box5620_12_gram140_left.bind (run row5620Orientation.signs 8 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a295829472934283804395a280625062a291829142914091926175904290219065a7a697839681947693609390739063984343914091)) = box5620_12_gram141_run0 := by decide +kernel

private def box5620_12_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram141_run0.bind (run row5620Orientation.signs 8 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a295829472934283804395a280625062a291829142914091926175904290219065a7a6978396))).map Grid.toRows)
private def box5620_12_gram141_run8 : Option (Grid 12) := box5620_12_gram141_run8Rows.map Grid.ofRows
private theorem box5620_12_gram141_run8_eq : (box5620_12_gram141_run0.bind (run row5620Orientation.signs 8 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a295829472934283804395a280625062a291829142914091926175904290219065a7a6978396)) = box5620_12_gram141_run8 := by decide +kernel

private def box5620_12_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram141_run8.bind (run row5620Orientation.signs 8 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a295829472934283804395a280625062a29182914291))).map Grid.toRows)
private def box5620_12_gram141_run16 : Option (Grid 12) := box5620_12_gram141_run16Rows.map Grid.ofRows
private theorem box5620_12_gram141_run16_eq : (box5620_12_gram141_run8.bind (run row5620Orientation.signs 8 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a295829472934283804395a280625062a29182914291)) = box5620_12_gram141_run16 := by decide +kernel

private def box5620_12_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram141_run16.bind (run row5620Orientation.signs 8 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a29582947293))).map Grid.toRows)
private def box5620_12_gram141_run24 : Option (Grid 12) := box5620_12_gram141_run24Rows.map Grid.ofRows
private theorem box5620_12_gram141_run24_eq : (box5620_12_gram141_run16.bind (run row5620Orientation.signs 8 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a29582947293)) = box5620_12_gram141_run24 := by decide +kernel

private def box5620_12_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram141_run24.bind (run row5620Orientation.signs 8 0x814282914291984192419821927081302130321032978396928672a581948062))).map Grid.toRows)
private def box5620_12_gram141_run32 : Option (Grid 12) := box5620_12_gram141_run32Rows.map Grid.ofRows
private theorem box5620_12_gram141_run32_eq : (box5620_12_gram141_run24.bind (run row5620Orientation.signs 8 0x814282914291984192419821927081302130321032978396928672a581948062)) = box5620_12_gram141_run32 := by decide +kernel

private def box5620_12_gram141_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram141_run32.bind (run row5620Orientation.signs 8 0x81428291429198419241982192708130))).map Grid.toRows)
private def box5620_12_gram141_run40 : Option (Grid 12) := box5620_12_gram141_run40Rows.map Grid.ofRows
private theorem box5620_12_gram141_run40_eq : (box5620_12_gram141_run32.bind (run row5620Orientation.signs 8 0x81428291429198419241982192708130)) = box5620_12_gram141_run40 := by decide +kernel

private theorem box5620_12_gram141_run : box5620_12_gram140_left.bind (run row5620Orientation.signs 48 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a295829472934283804395a280625062a291829142914091926175904290219065a7a697839681947693609390739063984343914091) = box5620_12_gram141_run40 :=
  run_from_eq row5620Orientation.signs 8 40 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a295829472934283804395a280625062a291829142914091926175904290219065a7a697839681947693609390739063984343914091 box5620_12_gram141_run0_eq (run_from_eq row5620Orientation.signs 8 32 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a295829472934283804395a280625062a291829142914091926175904290219065a7a6978396 box5620_12_gram141_run8_eq (run_from_eq row5620Orientation.signs 8 24 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a295829472934283804395a280625062a29182914291 box5620_12_gram141_run16_eq (run_from_eq row5620Orientation.signs 8 16 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a29582947293 box5620_12_gram141_run24_eq (run_from_eq row5620Orientation.signs 8 8 0x814282914291984192419821927081302130321032978396928672a581948062 box5620_12_gram141_run32_eq (box5620_12_gram141_run40_eq)))))

def box5620_12_gram141 : Tree 12 := .close 48 0x814282914291984192419821927081302130321032978396928672a581948062984175908130a29772a5a295829472934283804395a280625062a291829142914091926175904290219065a7a697839681947693609390739063984343914091
private theorem box5620_12_gram141_checked : box5620_12_gram141.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram140_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram141_run (by decide +kernel)

private def box5620_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram140_right.bind (run row5620Orientation.signs 8 0x31203297927672a5a295a293729395a2a2913291926175902190a3973296769361939031))).map Grid.toRows)
private def box5620_12_gram142_run0 : Option (Grid 12) := box5620_12_gram142_run0Rows.map Grid.ofRows
private theorem box5620_12_gram142_run0_eq : (box5620_12_gram140_right.bind (run row5620Orientation.signs 8 0x31203297927672a5a295a293729395a2a2913291926175902190a3973296769361939031)) = box5620_12_gram142_run0 := by decide +kernel

private def box5620_12_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram142_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5a295a293729395a2a2913291))).map Grid.toRows)
private def box5620_12_gram142_run8 : Option (Grid 12) := box5620_12_gram142_run8Rows.map Grid.ofRows
private theorem box5620_12_gram142_run8_eq : (box5620_12_gram142_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5a295a293729395a2a2913291)) = box5620_12_gram142_run8 := by decide +kernel

private def box5620_12_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram142_run8.bind (run row5620Orientation.signs 2 0x31203297))).map Grid.toRows)
private def box5620_12_gram142_run16 : Option (Grid 12) := box5620_12_gram142_run16Rows.map Grid.ofRows
private theorem box5620_12_gram142_run16_eq : (box5620_12_gram142_run8.bind (run row5620Orientation.signs 2 0x31203297)) = box5620_12_gram142_run16 := by decide +kernel

private theorem box5620_12_gram142_run : box5620_12_gram140_right.bind (run row5620Orientation.signs 18 0x31203297927672a5a295a293729395a2a2913291926175902190a3973296769361939031) = box5620_12_gram142_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x31203297927672a5a295a293729395a2a2913291926175902190a3973296769361939031 box5620_12_gram142_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x31203297927672a5a295a293729395a2a2913291 box5620_12_gram142_run8_eq (box5620_12_gram142_run16_eq))

def box5620_12_gram142 : Tree 12 := .close 18 0x31203297927672a5a295a293729395a2a2913291926175902190a3973296769361939031
private theorem box5620_12_gram142_checked : box5620_12_gram142.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram140_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram142_run (by decide +kernel)

def box5620_12_gram140 : Tree 12 := .split 5 0x95a2a29595a2a295a291 3 9 (-139421408314881) box5620_12_gram141 box5620_12_gram142
private theorem box5620_12_gram140_checked : box5620_12_gram140.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram139_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram140_run box5620_12_gram140_left_eq box5620_12_gram140_right_eq box5620_12_gram141_checked box5620_12_gram142_checked

private def box5620_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram139_right.bind (run row5620Orientation.signs 8 0x312032969286219442839832829142919841423081302130839632969286819480438062983243918291809140919841))).map Grid.toRows)
private def box5620_12_gram143_run0 : Option (Grid 12) := box5620_12_gram143_run0Rows.map Grid.ofRows
private theorem box5620_12_gram143_run0_eq : (box5620_12_gram139_right.bind (run row5620Orientation.signs 8 0x312032969286219442839832829142919841423081302130839632969286819480438062983243918291809140919841)) = box5620_12_gram143_run0 := by decide +kernel

private def box5620_12_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram143_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428398328291429198414230813021308396329692868194))).map Grid.toRows)
private def box5620_12_gram143_run8 : Option (Grid 12) := box5620_12_gram143_run8Rows.map Grid.ofRows
private theorem box5620_12_gram143_run8_eq : (box5620_12_gram143_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428398328291429198414230813021308396329692868194)) = box5620_12_gram143_run8 := by decide +kernel

private def box5620_12_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram143_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283983282914291))).map Grid.toRows)
private def box5620_12_gram143_run16 : Option (Grid 12) := box5620_12_gram143_run16Rows.map Grid.ofRows
private theorem box5620_12_gram143_run16_eq : (box5620_12_gram143_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283983282914291)) = box5620_12_gram143_run16 := by decide +kernel

private theorem box5620_12_gram143_run : box5620_12_gram139_right.bind (run row5620Orientation.signs 24 0x312032969286219442839832829142919841423081302130839632969286819480438062983243918291809140919841) = box5620_12_gram143_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x312032969286219442839832829142919841423081302130839632969286819480438062983243918291809140919841 box5620_12_gram143_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x3120329692862194428398328291429198414230813021308396329692868194 box5620_12_gram143_run8_eq (box5620_12_gram143_run16_eq))

def box5620_12_gram143 : Tree 12 := .close 24 0x312032969286219442839832829142919841423081302130839632969286819480438062983243918291809140919841
private theorem box5620_12_gram143_checked : box5620_12_gram143.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram139_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram143_run (by decide +kernel)

def box5620_12_gram139 : Tree 12 := .split 3 0xa1737163a397 1 9 (57310312905466) box5620_12_gram140 box5620_12_gram143
private theorem box5620_12_gram139_checked : box5620_12_gram139.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram138_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram139_run box5620_12_gram139_left_eq box5620_12_gram139_right_eq box5620_12_gram140_checked box5620_12_gram143_checked

private def box5620_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram138_right.bind (run row5620Orientation.signs 8 0x4290a1735062409165a7a697a3976097719676939073))).map Grid.toRows)
private def box5620_12_gram144_run0 : Option (Grid 12) := box5620_12_gram144_run0Rows.map Grid.ofRows
private theorem box5620_12_gram144_run0_eq : (box5620_12_gram138_right.bind (run row5620Orientation.signs 8 0x4290a1735062409165a7a697a3976097719676939073)) = box5620_12_gram144_run0 := by decide +kernel

private def box5620_12_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram144_run0.bind (run row5620Orientation.signs 3 0x4290a1735062))).map Grid.toRows)
private def box5620_12_gram144_run8 : Option (Grid 12) := box5620_12_gram144_run8Rows.map Grid.ofRows
private theorem box5620_12_gram144_run8_eq : (box5620_12_gram144_run0.bind (run row5620Orientation.signs 3 0x4290a1735062)) = box5620_12_gram144_run8 := by decide +kernel

private theorem box5620_12_gram144_run : box5620_12_gram138_right.bind (run row5620Orientation.signs 11 0x4290a1735062409165a7a697a3976097719676939073) = box5620_12_gram144_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x4290a1735062409165a7a697a3976097719676939073 box5620_12_gram144_run0_eq (box5620_12_gram144_run8_eq)

private def box5620_12_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram144_run8 0 0 1 9 (57310312905466) false).map Grid.toRows)
private def box5620_12_gram144_left : Option (Grid 12) := box5620_12_gram144_leftRows.map Grid.ofRows
private theorem box5620_12_gram144_left_eq : splitChild? row5620Orientation.signs box5620_12_gram144_run8 0 0 1 9 (57310312905466) false = box5620_12_gram144_left := by decide +kernel

private def box5620_12_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram144_run8 0 0 1 9 (57310312905466) true).map Grid.toRows)
private def box5620_12_gram144_right : Option (Grid 12) := box5620_12_gram144_rightRows.map Grid.ofRows
private theorem box5620_12_gram144_right_eq : splitChild? row5620Orientation.signs box5620_12_gram144_run8 0 0 1 9 (57310312905466) true = box5620_12_gram144_right := by decide +kernel

private def box5620_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram144_left.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a2806298329841432181308396a295829481944283804395a2806298328396a29582944291423032104391a291809140912190))).map Grid.toRows)
private def box5620_12_gram145_run0 : Option (Grid 12) := box5620_12_gram145_run0Rows.map Grid.ofRows
private theorem box5620_12_gram145_run0_eq : (box5620_12_gram144_left.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a2806298329841432181308396a295829481944283804395a2806298328396a29582944291423032104391a291809140912190)) = box5620_12_gram145_run0 := by decide +kernel

private def box5620_12_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram145_run0.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a2806298329841432181308396a295829481944283804395a2806298328396a2958294))).map Grid.toRows)
private def box5620_12_gram145_run8 : Option (Grid 12) := box5620_12_gram145_run8Rows.map Grid.ofRows
private theorem box5620_12_gram145_run8_eq : (box5620_12_gram145_run0.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a2806298329841432181308396a295829481944283804395a2806298328396a2958294)) = box5620_12_gram145_run8 := by decide +kernel

private def box5620_12_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram145_run8.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a2806298329841432181308396a29582948194))).map Grid.toRows)
private def box5620_12_gram145_run16 : Option (Grid 12) := box5620_12_gram145_run16Rows.map Grid.ofRows
private theorem box5620_12_gram145_run16_eq : (box5620_12_gram145_run8.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a2806298329841432181308396a29582948194)) = box5620_12_gram145_run16 := by decide +kernel

private def box5620_12_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram145_run16.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a28062))).map Grid.toRows)
private def box5620_12_gram145_run24 : Option (Grid 12) := box5620_12_gram145_run24Rows.map Grid.ofRows
private theorem box5620_12_gram145_run24_eq : (box5620_12_gram145_run16.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a28062)) = box5620_12_gram145_run24 := by decide +kernel

private def box5620_12_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram145_run24.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a291429198414321759081302130))).map Grid.toRows)
private def box5620_12_gram145_run32 : Option (Grid 12) := box5620_12_gram145_run32Rows.map Grid.ofRows
private theorem box5620_12_gram145_run32_eq : (box5620_12_gram145_run24.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a291429198414321759081302130)) = box5620_12_gram145_run32 := by decide +kernel

private def box5620_12_gram145_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram145_run32.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a28062))).map Grid.toRows)
private def box5620_12_gram145_run40 : Option (Grid 12) := box5620_12_gram145_run40Rows.map Grid.ofRows
private theorem box5620_12_gram145_run40_eq : (box5620_12_gram145_run32.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a28062)) = box5620_12_gram145_run40 := by decide +kernel

private def box5620_12_gram145_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram145_run40.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a7))).map Grid.toRows)
private def box5620_12_gram145_run48 : Option (Grid 12) := box5620_12_gram145_run48Rows.map Grid.ofRows
private theorem box5620_12_gram145_run48_eq : (box5620_12_gram145_run40.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a7)) = box5620_12_gram145_run48 := by decide +kernel

private def box5620_12_gram145_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram145_run48.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291))).map Grid.toRows)
private def box5620_12_gram145_run56 : Option (Grid 12) := box5620_12_gram145_run56Rows.map Grid.ofRows
private theorem box5620_12_gram145_run56_eq : (box5620_12_gram145_run48.bind (run row5620Orientation.signs 8 0x72a5a2959284759395a2538285629832a291)) = box5620_12_gram145_run56 := by decide +kernel

private def box5620_12_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram145_run56.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_12_gram145_run64 : Option (Grid 12) := box5620_12_gram145_run64Rows.map Grid.ofRows
private theorem box5620_12_gram145_run64_eq : (box5620_12_gram145_run56.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_12_gram145_run64 := by decide +kernel

private theorem box5620_12_gram145_run : box5620_12_gram144_left.bind (run row5620Orientation.signs 65 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a2806298329841432181308396a295829481944283804395a2806298328396a29582944291423032104391a291809140912190) = box5620_12_gram145_run64 :=
  run_from_eq row5620Orientation.signs 8 57 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a2806298329841432181308396a295829481944283804395a2806298328396a29582944291423032104391a291809140912190 box5620_12_gram145_run0_eq (run_from_eq row5620Orientation.signs 8 49 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a2806298329841432181308396a295829481944283804395a2806298328396a2958294 box5620_12_gram145_run8_eq (run_from_eq row5620Orientation.signs 8 41 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a2806298329841432181308396a29582948194 box5620_12_gram145_run16_eq (run_from_eq row5620Orientation.signs 8 33 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a28062 box5620_12_gram145_run24_eq (run_from_eq row5620Orientation.signs 8 25 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a291429198414321759081302130 box5620_12_gram145_run32_eq (run_from_eq row5620Orientation.signs 8 17 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a28062 box5620_12_gram145_run40_eq (run_from_eq row5620Orientation.signs 8 9 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a7 box5620_12_gram145_run48_eq (run_from_eq row5620Orientation.signs 8 1 0x72a5a2959284759395a2538285629832a291 box5620_12_gram145_run56_eq (box5620_12_gram145_run64_eq))))))))

def box5620_12_gram145 : Tree 12 := .close 65 0x72a5a2959284759395a2538285629832a291429198417290813021305320321053a732969286a29582944283804395a280629832a29142919841432175908130213083963296928682948194804395a2806298329841432181308396a295829481944283804395a2806298328396a29582944291423032104391a291809140912190
private theorem box5620_12_gram145_checked : box5620_12_gram145.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram144_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram145_run (by decide +kernel)

private def box5620_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram144_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398328291429198418130839632969286819480438062983243918291809140919841))).map Grid.toRows)
private def box5620_12_gram146_run0 : Option (Grid 12) := box5620_12_gram146_run0Rows.map Grid.ofRows
private theorem box5620_12_gram146_run0_eq : (box5620_12_gram144_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398328291429198418130839632969286819480438062983243918291809140919841)) = box5620_12_gram146_run0 := by decide +kernel

private def box5620_12_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram146_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283983282914291984181308396329692868194))).map Grid.toRows)
private def box5620_12_gram146_run8 : Option (Grid 12) := box5620_12_gram146_run8Rows.map Grid.ofRows
private theorem box5620_12_gram146_run8_eq : (box5620_12_gram146_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283983282914291984181308396329692868194)) = box5620_12_gram146_run8 := by decide +kernel

private def box5620_12_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram146_run8.bind (run row5620Orientation.signs 6 0x312032969286219442839832))).map Grid.toRows)
private def box5620_12_gram146_run16 : Option (Grid 12) := box5620_12_gram146_run16Rows.map Grid.ofRows
private theorem box5620_12_gram146_run16_eq : (box5620_12_gram146_run8.bind (run row5620Orientation.signs 6 0x312032969286219442839832)) = box5620_12_gram146_run16 := by decide +kernel

private theorem box5620_12_gram146_run : box5620_12_gram144_right.bind (run row5620Orientation.signs 22 0x3120329692862194428398328291429198418130839632969286819480438062983243918291809140919841) = box5620_12_gram146_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x3120329692862194428398328291429198418130839632969286819480438062983243918291809140919841 box5620_12_gram146_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x31203296928621944283983282914291984181308396329692868194 box5620_12_gram146_run8_eq (box5620_12_gram146_run16_eq))

def box5620_12_gram146 : Tree 12 := .close 22 0x3120329692862194428398328291429198418130839632969286819480438062983243918291809140919841
private theorem box5620_12_gram146_checked : box5620_12_gram146.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram144_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram146_run (by decide +kernel)

def box5620_12_gram144 : Tree 12 := .split 11 0x4290a1735062409165a7a697a3976097719676939073 1 9 (57310312905466) box5620_12_gram145 box5620_12_gram146
private theorem box5620_12_gram144_checked : box5620_12_gram144.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram138_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram144_run box5620_12_gram144_left_eq box5620_12_gram144_right_eq box5620_12_gram145_checked box5620_12_gram146_checked

def box5620_12_gram138 : Tree 12 := .split 18 0x819481625062983260328031321083968194829321303210213032104290213032969063 7 9 (-83463907873266) box5620_12_gram139 box5620_12_gram144
private theorem box5620_12_gram138_checked : box5620_12_gram138.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram136_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram138_run box5620_12_gram138_left_eq box5620_12_gram138_right_eq box5620_12_gram139_checked box5620_12_gram144_checked

def box5620_12_gram136 : Tree 12 := .split 1 0x4091 3 9 (-149302714259704) box5620_12_gram137 box5620_12_gram138
private theorem box5620_12_gram136_checked : box5620_12_gram136.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram130_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram136_run box5620_12_gram136_left_eq box5620_12_gram136_right_eq box5620_12_gram137_checked box5620_12_gram138_checked

def box5620_12_gram130 : Tree 12 := .split 3 0xa39776939073 1 9 (47069595765130) box5620_12_gram131 box5620_12_gram136
theorem box5620_12_gram130_checked : box5620_12_gram130.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram110_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram130_run box5620_12_gram130_left_eq box5620_12_gram130_right_eq box5620_12_gram131_checked box5620_12_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
