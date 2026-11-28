module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.Bounds

/-! # Gram checks for row 12077 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_14_gram22_run : box12077_14_gram21_left.bind (run row12077Orientation.signs 0 0x0) = box12077_14_gram21_left :=
  run_from_zero row12077Orientation.signs 0 box12077_14_gram21_left

private def box12077_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram21_left 0 0 8 10 (-72029283308754) false).map Grid.toRows)
private def box12077_14_gram22_left : Option (Grid 12) := box12077_14_gram22_leftRows.map Grid.ofRows
private theorem box12077_14_gram22_left_eq : splitChild? row12077Orientation.signs box12077_14_gram21_left 0 0 8 10 (-72029283308754) false = box12077_14_gram22_left := by decide +kernel

private def box12077_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram21_left 0 0 8 10 (-72029283308754) true).map Grid.toRows)
private def box12077_14_gram22_right : Option (Grid 12) := box12077_14_gram22_rightRows.map Grid.ofRows
private theorem box12077_14_gram22_right_eq : splitChild? row12077Orientation.signs box12077_14_gram21_left 0 0 8 10 (-72029283308754) true = box12077_14_gram22_right := by decide +kernel

private theorem box12077_14_gram23_run : box12077_14_gram22_left.bind (run row12077Orientation.signs 0 0x0) = box12077_14_gram22_left :=
  run_from_zero row12077Orientation.signs 0 box12077_14_gram22_left

private def box12077_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram22_left 0 0 10 11 (-186760539307032) false).map Grid.toRows)
private def box12077_14_gram23_left : Option (Grid 12) := box12077_14_gram23_leftRows.map Grid.ofRows
private theorem box12077_14_gram23_left_eq : splitChild? row12077Orientation.signs box12077_14_gram22_left 0 0 10 11 (-186760539307032) false = box12077_14_gram23_left := by decide +kernel

private def box12077_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram22_left 0 0 10 11 (-186760539307032) true).map Grid.toRows)
private def box12077_14_gram23_right : Option (Grid 12) := box12077_14_gram23_rightRows.map Grid.ofRows
private theorem box12077_14_gram23_right_eq : splitChild? row12077Orientation.signs box12077_14_gram22_left 0 0 10 11 (-186760539307032) true = box12077_14_gram23_right := by decide +kernel

private theorem box12077_14_gram24_run : box12077_14_gram23_left.bind (run row12077Orientation.signs 0 0x0) = box12077_14_gram23_left :=
  run_from_zero row12077Orientation.signs 0 box12077_14_gram23_left

private def box12077_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram23_left 0 0 8 10 (-93654743833776) false).map Grid.toRows)
private def box12077_14_gram24_left : Option (Grid 12) := box12077_14_gram24_leftRows.map Grid.ofRows
private theorem box12077_14_gram24_left_eq : splitChild? row12077Orientation.signs box12077_14_gram23_left 0 0 8 10 (-93654743833776) false = box12077_14_gram24_left := by decide +kernel

private def box12077_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram23_left 0 0 8 10 (-93654743833776) true).map Grid.toRows)
private def box12077_14_gram24_right : Option (Grid 12) := box12077_14_gram24_rightRows.map Grid.ofRows
private theorem box12077_14_gram24_right_eq : splitChild? row12077Orientation.signs box12077_14_gram23_left 0 0 8 10 (-93654743833776) true = box12077_14_gram24_right := by decide +kernel

private def box12077_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram24_left.bind (run row12077Orientation.signs 9 0x97baa9b7a3b7b3a797baa9b7a3b7a9b8a3b8))).map Grid.toRows)
private def box12077_14_gram25_run0 : Option (Grid 12) := box12077_14_gram25_run0Rows.map Grid.ofRows
private theorem box12077_14_gram25_run0_eq : (box12077_14_gram24_left.bind (run row12077Orientation.signs 9 0x97baa9b7a3b7b3a797baa9b7a3b7a9b8a3b8)) = box12077_14_gram25_run0 := by decide +kernel

private theorem box12077_14_gram25_run : box12077_14_gram24_left.bind (run row12077Orientation.signs 9 0x97baa9b7a3b7b3a797baa9b7a3b7a9b8a3b8) = box12077_14_gram25_run0 :=
  box12077_14_gram25_run0_eq

private def box12077_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram25_run0 0 0 10 11 (-198044980524769) false).map Grid.toRows)
private def box12077_14_gram25_left : Option (Grid 12) := box12077_14_gram25_leftRows.map Grid.ofRows
private theorem box12077_14_gram25_left_eq : splitChild? row12077Orientation.signs box12077_14_gram25_run0 0 0 10 11 (-198044980524769) false = box12077_14_gram25_left := by decide +kernel

private def box12077_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram25_run0 0 0 10 11 (-198044980524769) true).map Grid.toRows)
private def box12077_14_gram25_right : Option (Grid 12) := box12077_14_gram25_rightRows.map Grid.ofRows
private theorem box12077_14_gram25_right_eq : splitChild? row12077Orientation.signs box12077_14_gram25_run0 0 0 10 11 (-198044980524769) true = box12077_14_gram25_right := by decide +kernel

private def box12077_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram25_left.bind (run row12077Orientation.signs 32 0xb1a7b1a47194a1647461613061a963986198a1b7b1a791a7b1947194a16491836183b17360323260613097baa6b993b86398a9b7b3a776b3819397ba93b863b8a9b7a3b7b3a793b6817397ba87ba74ba64b9a9b8a6b8a3b863b8b4a8a9b7a3b7b3a7))).map Grid.toRows)
private def box12077_14_gram26_run0 : Option (Grid 12) := box12077_14_gram26_run0Rows.map Grid.ofRows
private theorem box12077_14_gram26_run0_eq : (box12077_14_gram25_left.bind (run row12077Orientation.signs 32 0xb1a7b1a47194a1647461613061a963986198a1b7b1a791a7b1947194a16491836183b17360323260613097baa6b993b86398a9b7b3a776b3819397ba93b863b8a9b7a3b7b3a793b6817397ba87ba74ba64b9a9b8a6b8a3b863b8b4a8a9b7a3b7b3a7)) = box12077_14_gram26_run0 := by decide +kernel

private def box12077_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram26_run0.bind (run row12077Orientation.signs 17 0xb1a7b1a47194a1647461613061a963986198a1b7b1a791a7b1947194a16491836183))).map Grid.toRows)
private def box12077_14_gram26_run32 : Option (Grid 12) := box12077_14_gram26_run32Rows.map Grid.ofRows
private theorem box12077_14_gram26_run32_eq : (box12077_14_gram26_run0.bind (run row12077Orientation.signs 17 0xb1a7b1a47194a1647461613061a963986198a1b7b1a791a7b1947194a16491836183)) = box12077_14_gram26_run32 := by decide +kernel

private theorem box12077_14_gram26_run : box12077_14_gram25_left.bind (run row12077Orientation.signs 49 0xb1a7b1a47194a1647461613061a963986198a1b7b1a791a7b1947194a16491836183b17360323260613097baa6b993b86398a9b7b3a776b3819397ba93b863b8a9b7a3b7b3a793b6817397ba87ba74ba64b9a9b8a6b8a3b863b8b4a8a9b7a3b7b3a7) = box12077_14_gram26_run32 :=
  run_from_eq row12077Orientation.signs 32 17 0xb1a7b1a47194a1647461613061a963986198a1b7b1a791a7b1947194a16491836183b17360323260613097baa6b993b86398a9b7b3a776b3819397ba93b863b8a9b7a3b7b3a793b6817397ba87ba74ba64b9a9b8a6b8a3b863b8b4a8a9b7a3b7b3a7 box12077_14_gram26_run0_eq (box12077_14_gram26_run32_eq)

def box12077_14_gram26 : Tree 12 := .close 49 0xb1a7b1a47194a1647461613061a963986198a1b7b1a791a7b1947194a16491836183b17360323260613097baa6b993b86398a9b7b3a776b3819397ba93b863b8a9b7a3b7b3a793b6817397ba87ba74ba64b9a9b8a6b8a3b863b8b4a8a9b7a3b7b3a7
private theorem box12077_14_gram26_checked : box12077_14_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram26_run (by decide +kernel)

private def box12077_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram25_right.bind (run row12077Orientation.signs 17 0x65a36398b173403193b893b643a6a6b863b8b3a774baa6b9b4a9a9b853a8a3b7b3a7))).map Grid.toRows)
private def box12077_14_gram27_run0 : Option (Grid 12) := box12077_14_gram27_run0Rows.map Grid.ofRows
private theorem box12077_14_gram27_run0_eq : (box12077_14_gram25_right.bind (run row12077Orientation.signs 17 0x65a36398b173403193b893b643a6a6b863b8b3a774baa6b9b4a9a9b853a8a3b7b3a7)) = box12077_14_gram27_run0 := by decide +kernel

private theorem box12077_14_gram27_run : box12077_14_gram25_right.bind (run row12077Orientation.signs 17 0x65a36398b173403193b893b643a6a6b863b8b3a774baa6b9b4a9a9b853a8a3b7b3a7) = box12077_14_gram27_run0 :=
  box12077_14_gram27_run0_eq

private def box12077_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram27_run0 0 0 8 10 (-104467474096287) false).map Grid.toRows)
private def box12077_14_gram27_left : Option (Grid 12) := box12077_14_gram27_leftRows.map Grid.ofRows
private theorem box12077_14_gram27_left_eq : splitChild? row12077Orientation.signs box12077_14_gram27_run0 0 0 8 10 (-104467474096287) false = box12077_14_gram27_left := by decide +kernel

private def box12077_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram27_run0 0 0 8 10 (-104467474096287) true).map Grid.toRows)
private def box12077_14_gram27_right : Option (Grid 12) := box12077_14_gram27_rightRows.map Grid.ofRows
private theorem box12077_14_gram27_right_eq : splitChild? row12077Orientation.signs box12077_14_gram27_run0 0 0 8 10 (-104467474096287) true = box12077_14_gram27_right := by decide +kernel

private def box12077_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram27_left.bind (run row12077Orientation.signs 32 0xb1a7a197b1a491a4a16461a22130321061a921a96198a1b7b1a7a295a285b194a194719481939183b17395b893b8b5a8b3a7b586817397ba87bab4a9a9b8a6b8a3b865a8))).map Grid.toRows)
private def box12077_14_gram28_run0 : Option (Grid 12) := box12077_14_gram28_run0Rows.map Grid.ofRows
private theorem box12077_14_gram28_run0_eq : (box12077_14_gram27_left.bind (run row12077Orientation.signs 32 0xb1a7a197b1a491a4a16461a22130321061a921a96198a1b7b1a7a295a285b194a194719481939183b17395b893b8b5a8b3a7b586817397ba87bab4a9a9b8a6b8a3b865a8)) = box12077_14_gram28_run0 := by decide +kernel

private def box12077_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram28_run0.bind (run row12077Orientation.signs 2 0xb1a7a197))).map Grid.toRows)
private def box12077_14_gram28_run32 : Option (Grid 12) := box12077_14_gram28_run32Rows.map Grid.ofRows
private theorem box12077_14_gram28_run32_eq : (box12077_14_gram28_run0.bind (run row12077Orientation.signs 2 0xb1a7a197)) = box12077_14_gram28_run32 := by decide +kernel

private theorem box12077_14_gram28_run : box12077_14_gram27_left.bind (run row12077Orientation.signs 34 0xb1a7a197b1a491a4a16461a22130321061a921a96198a1b7b1a7a295a285b194a194719481939183b17395b893b8b5a8b3a7b586817397ba87bab4a9a9b8a6b8a3b865a8) = box12077_14_gram28_run32 :=
  run_from_eq row12077Orientation.signs 32 2 0xb1a7a197b1a491a4a16461a22130321061a921a96198a1b7b1a7a295a285b194a194719481939183b17395b893b8b5a8b3a7b586817397ba87bab4a9a9b8a6b8a3b865a8 box12077_14_gram28_run0_eq (box12077_14_gram28_run32_eq)

def box12077_14_gram28 : Tree 12 := .close 34 0xb1a7a197b1a491a4a16461a22130321061a921a96198a1b7b1a7a295a285b194a194719481939183b17395b893b8b5a8b3a7b586817397ba87bab4a9a9b8a6b8a3b865a8
private theorem box12077_14_gram28_checked : box12077_14_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram28_run (by decide +kernel)

private def box12077_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram27_right.bind (run row12077Orientation.signs 32 0x91a49174748391838163431093b8a1b7b3a7b1a740a6b19471946174a364a1649172b13260324031613021304320321060a82197a087b28692864286829572958265a064706460324031326076b895b865b8a0b8b5a875a843a6b586a1949184b08497ba87ba74ba84b964b9b4a9a9b8a6b865a8a085))).map Grid.toRows)
private def box12077_14_gram29_run0 : Option (Grid 12) := box12077_14_gram29_run0Rows.map Grid.ofRows
private theorem box12077_14_gram29_run0_eq : (box12077_14_gram27_right.bind (run row12077Orientation.signs 32 0x91a49174748391838163431093b8a1b7b3a7b1a740a6b19471946174a364a1649172b13260324031613021304320321060a82197a087b28692864286829572958265a064706460324031326076b895b865b8a0b8b5a875a843a6b586a1949184b08497ba87ba74ba84b964b9b4a9a9b8a6b865a8a085)) = box12077_14_gram29_run0 := by decide +kernel

private def box12077_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram29_run0.bind (run row12077Orientation.signs 27 0x91a49174748391838163431093b8a1b7b3a7b1a740a6b19471946174a364a1649172b13260324031613021304320321060a82197a087))).map Grid.toRows)
private def box12077_14_gram29_run32 : Option (Grid 12) := box12077_14_gram29_run32Rows.map Grid.ofRows
private theorem box12077_14_gram29_run32_eq : (box12077_14_gram29_run0.bind (run row12077Orientation.signs 27 0x91a49174748391838163431093b8a1b7b3a7b1a740a6b19471946174a364a1649172b13260324031613021304320321060a82197a087)) = box12077_14_gram29_run32 := by decide +kernel

private theorem box12077_14_gram29_run : box12077_14_gram27_right.bind (run row12077Orientation.signs 59 0x91a49174748391838163431093b8a1b7b3a7b1a740a6b19471946174a364a1649172b13260324031613021304320321060a82197a087b28692864286829572958265a064706460324031326076b895b865b8a0b8b5a875a843a6b586a1949184b08497ba87ba74ba84b964b9b4a9a9b8a6b865a8a085) = box12077_14_gram29_run32 :=
  run_from_eq row12077Orientation.signs 32 27 0x91a49174748391838163431093b8a1b7b3a7b1a740a6b19471946174a364a1649172b13260324031613021304320321060a82197a087b28692864286829572958265a064706460324031326076b895b865b8a0b8b5a875a843a6b586a1949184b08497ba87ba74ba84b964b9b4a9a9b8a6b865a8a085 box12077_14_gram29_run0_eq (box12077_14_gram29_run32_eq)

def box12077_14_gram29 : Tree 12 := .close 59 0x91a49174748391838163431093b8a1b7b3a7b1a740a6b19471946174a364a1649172b13260324031613021304320321060a82197a087b28692864286829572958265a064706460324031326076b895b865b8a0b8b5a875a843a6b586a1949184b08497ba87ba74ba84b964b9b4a9a9b8a6b865a8a085
private theorem box12077_14_gram29_checked : box12077_14_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram29_run (by decide +kernel)

def box12077_14_gram27 : Tree 12 := .split 17 0x65a36398b173403193b893b643a6a6b863b8b3a774baa6b9b4a9a9b853a8a3b7b3a7 8 10 (-104467474096287) box12077_14_gram28 box12077_14_gram29
private theorem box12077_14_gram27_checked : box12077_14_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram27_run box12077_14_gram27_left_eq box12077_14_gram27_right_eq box12077_14_gram28_checked box12077_14_gram29_checked

def box12077_14_gram25 : Tree 12 := .split 9 0x97baa9b7a3b7b3a797baa9b7a3b7a9b8a3b8 10 11 (-198044980524769) box12077_14_gram26 box12077_14_gram27
private theorem box12077_14_gram25_checked : box12077_14_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram25_run box12077_14_gram25_left_eq box12077_14_gram25_right_eq box12077_14_gram26_checked box12077_14_gram27_checked

private def box12077_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram24_right.bind (run row12077Orientation.signs 2 0x97b887ba))).map Grid.toRows)
private def box12077_14_gram30_run0 : Option (Grid 12) := box12077_14_gram30_run0Rows.map Grid.ofRows
private theorem box12077_14_gram30_run0_eq : (box12077_14_gram24_right.bind (run row12077Orientation.signs 2 0x97b887ba)) = box12077_14_gram30_run0 := by decide +kernel

private theorem box12077_14_gram30_run : box12077_14_gram24_right.bind (run row12077Orientation.signs 2 0x97b887ba) = box12077_14_gram30_run0 :=
  box12077_14_gram30_run0_eq

private def box12077_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram30_run0 0 0 10 11 (-198044980524769) false).map Grid.toRows)
private def box12077_14_gram30_left : Option (Grid 12) := box12077_14_gram30_leftRows.map Grid.ofRows
private theorem box12077_14_gram30_left_eq : splitChild? row12077Orientation.signs box12077_14_gram30_run0 0 0 10 11 (-198044980524769) false = box12077_14_gram30_left := by decide +kernel

private def box12077_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram30_run0 0 0 10 11 (-198044980524769) true).map Grid.toRows)
private def box12077_14_gram30_right : Option (Grid 12) := box12077_14_gram30_rightRows.map Grid.ofRows
private theorem box12077_14_gram30_right_eq : splitChild? row12077Orientation.signs box12077_14_gram30_run0 0 0 10 11 (-198044980524769) true = box12077_14_gram30_right := by decide +kernel

private def box12077_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram30_left.bind (run row12077Orientation.signs 4 0xa3b7a6b9a9b8a9b7))).map Grid.toRows)
private def box12077_14_gram31_run0 : Option (Grid 12) := box12077_14_gram31_run0Rows.map Grid.ofRows
private theorem box12077_14_gram31_run0_eq : (box12077_14_gram30_left.bind (run row12077Orientation.signs 4 0xa3b7a6b9a9b8a9b7)) = box12077_14_gram31_run0 := by decide +kernel

private theorem box12077_14_gram31_run : box12077_14_gram30_left.bind (run row12077Orientation.signs 4 0xa3b7a6b9a9b8a9b7) = box12077_14_gram31_run0 :=
  box12077_14_gram31_run0_eq

private def box12077_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram31_run0 0 0 8 10 (-82842013571265) false).map Grid.toRows)
private def box12077_14_gram31_left : Option (Grid 12) := box12077_14_gram31_leftRows.map Grid.ofRows
private theorem box12077_14_gram31_left_eq : splitChild? row12077Orientation.signs box12077_14_gram31_run0 0 0 8 10 (-82842013571265) false = box12077_14_gram31_left := by decide +kernel

private def box12077_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram31_run0 0 0 8 10 (-82842013571265) true).map Grid.toRows)
private def box12077_14_gram31_right : Option (Grid 12) := box12077_14_gram31_rightRows.map Grid.ofRows
private theorem box12077_14_gram31_right_eq : splitChild? row12077Orientation.signs box12077_14_gram31_run0 0 0 8 10 (-82842013571265) true = box12077_14_gram31_right := by decide +kernel

private def box12077_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram31_left.bind (run row12077Orientation.signs 32 0xb1a7a197b194a1949174918381636174613093b86398b3a7608460324031326093b8a3b7b3a793a643a676b963b8a3b7b3a797ba74ba84b964b9b4a9a9b8a6b8a3b8))).map Grid.toRows)
private def box12077_14_gram32_run0 : Option (Grid 12) := box12077_14_gram32_run0Rows.map Grid.ofRows
private theorem box12077_14_gram32_run0_eq : (box12077_14_gram31_left.bind (run row12077Orientation.signs 32 0xb1a7a197b194a1949174918381636174613093b86398b3a7608460324031326093b8a3b7b3a793a643a676b963b8a3b7b3a797ba74ba84b964b9b4a9a9b8a6b8a3b8)) = box12077_14_gram32_run0 := by decide +kernel

private def box12077_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram32_run0.bind (run row12077Orientation.signs 1 0xb1a7))).map Grid.toRows)
private def box12077_14_gram32_run32 : Option (Grid 12) := box12077_14_gram32_run32Rows.map Grid.ofRows
private theorem box12077_14_gram32_run32_eq : (box12077_14_gram32_run0.bind (run row12077Orientation.signs 1 0xb1a7)) = box12077_14_gram32_run32 := by decide +kernel

private theorem box12077_14_gram32_run : box12077_14_gram31_left.bind (run row12077Orientation.signs 33 0xb1a7a197b194a1949174918381636174613093b86398b3a7608460324031326093b8a3b7b3a793a643a676b963b8a3b7b3a797ba74ba84b964b9b4a9a9b8a6b8a3b8) = box12077_14_gram32_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0xb1a7a197b194a1949174918381636174613093b86398b3a7608460324031326093b8a3b7b3a793a643a676b963b8a3b7b3a797ba74ba84b964b9b4a9a9b8a6b8a3b8 box12077_14_gram32_run0_eq (box12077_14_gram32_run32_eq)

def box12077_14_gram32 : Tree 12 := .close 33 0xb1a7a197b194a1949174918381636174613093b86398b3a7608460324031326093b8a3b7b3a793a643a676b963b8a3b7b3a797ba74ba84b964b9b4a9a9b8a6b8a3b8
private theorem box12077_14_gram32_checked : box12077_14_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram32_run (by decide +kernel)

private def box12077_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram31_right.bind (run row12077Orientation.signs 15 0x974191a7a19471949172729595b8b5a8b5a775a897ba87ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_14_gram33_run0 : Option (Grid 12) := box12077_14_gram33_run0Rows.map Grid.ofRows
private theorem box12077_14_gram33_run0_eq : (box12077_14_gram31_right.bind (run row12077Orientation.signs 15 0x974191a7a19471949172729595b8b5a8b5a775a897ba87ba74bab4a9a9b8)) = box12077_14_gram33_run0 := by decide +kernel

private theorem box12077_14_gram33_run : box12077_14_gram31_right.bind (run row12077Orientation.signs 15 0x974191a7a19471949172729595b8b5a8b5a775a897ba87ba74bab4a9a9b8) = box12077_14_gram33_run0 :=
  box12077_14_gram33_run0_eq

def box12077_14_gram33 : Tree 12 := .close 15 0x974191a7a19471949172729595b8b5a8b5a775a897ba87ba74bab4a9a9b8
private theorem box12077_14_gram33_checked : box12077_14_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram33_run (by decide +kernel)

def box12077_14_gram31 : Tree 12 := .split 4 0xa3b7a6b9a9b8a9b7 8 10 (-82842013571265) box12077_14_gram32 box12077_14_gram33
private theorem box12077_14_gram31_checked : box12077_14_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram31_run box12077_14_gram31_left_eq box12077_14_gram31_right_eq box12077_14_gram32_checked box12077_14_gram33_checked

private def box12077_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram30_right.bind (run row12077Orientation.signs 4 0x87baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_14_gram34_run0 : Option (Grid 12) := box12077_14_gram34_run0Rows.map Grid.ofRows
private theorem box12077_14_gram34_run0_eq : (box12077_14_gram30_right.bind (run row12077Orientation.signs 4 0x87baa6b9a9b8a9b7)) = box12077_14_gram34_run0 := by decide +kernel

private theorem box12077_14_gram34_run : box12077_14_gram30_right.bind (run row12077Orientation.signs 4 0x87baa6b9a9b8a9b7) = box12077_14_gram34_run0 :=
  box12077_14_gram34_run0_eq

private def box12077_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram34_run0 0 0 8 10 (-82842013571265) false).map Grid.toRows)
private def box12077_14_gram34_left : Option (Grid 12) := box12077_14_gram34_leftRows.map Grid.ofRows
private theorem box12077_14_gram34_left_eq : splitChild? row12077Orientation.signs box12077_14_gram34_run0 0 0 8 10 (-82842013571265) false = box12077_14_gram34_left := by decide +kernel

private def box12077_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram34_run0 0 0 8 10 (-82842013571265) true).map Grid.toRows)
private def box12077_14_gram34_right : Option (Grid 12) := box12077_14_gram34_rightRows.map Grid.ofRows
private theorem box12077_14_gram34_right_eq : splitChild? row12077Orientation.signs box12077_14_gram34_run0 0 0 8 10 (-82842013571265) true = box12077_14_gram34_right := by decide +kernel

private def box12077_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram34_left.bind (run row12077Orientation.signs 16 0x974191a7a19471949172729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_14_gram35_run0 : Option (Grid 12) := box12077_14_gram35_run0Rows.map Grid.ofRows
private theorem box12077_14_gram35_run0_eq : (box12077_14_gram34_left.bind (run row12077Orientation.signs 16 0x974191a7a19471949172729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8)) = box12077_14_gram35_run0 := by decide +kernel

private theorem box12077_14_gram35_run : box12077_14_gram34_left.bind (run row12077Orientation.signs 16 0x974191a7a19471949172729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8) = box12077_14_gram35_run0 :=
  box12077_14_gram35_run0_eq

def box12077_14_gram35 : Tree 12 := .close 16 0x974191a7a19471949172729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8
private theorem box12077_14_gram35_checked : box12077_14_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram35_run (by decide +kernel)

private def box12077_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram34_right.bind (run row12077Orientation.signs 19 0x61a7a196917661a4a19461949174917276a8729591a497ba87ba74ba64b9b4a9a9b8a6b875a8))).map Grid.toRows)
private def box12077_14_gram36_run0 : Option (Grid 12) := box12077_14_gram36_run0Rows.map Grid.ofRows
private theorem box12077_14_gram36_run0_eq : (box12077_14_gram34_right.bind (run row12077Orientation.signs 19 0x61a7a196917661a4a19461949174917276a8729591a497ba87ba74ba64b9b4a9a9b8a6b875a8)) = box12077_14_gram36_run0 := by decide +kernel

private theorem box12077_14_gram36_run : box12077_14_gram34_right.bind (run row12077Orientation.signs 19 0x61a7a196917661a4a19461949174917276a8729591a497ba87ba74ba64b9b4a9a9b8a6b875a8) = box12077_14_gram36_run0 :=
  box12077_14_gram36_run0_eq

def box12077_14_gram36 : Tree 12 := .close 19 0x61a7a196917661a4a19461949174917276a8729591a497ba87ba74ba64b9b4a9a9b8a6b875a8
private theorem box12077_14_gram36_checked : box12077_14_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram36_run (by decide +kernel)

def box12077_14_gram34 : Tree 12 := .split 4 0x87baa6b9a9b8a9b7 8 10 (-82842013571265) box12077_14_gram35 box12077_14_gram36
private theorem box12077_14_gram34_checked : box12077_14_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram34_run box12077_14_gram34_left_eq box12077_14_gram34_right_eq box12077_14_gram35_checked box12077_14_gram36_checked

def box12077_14_gram30 : Tree 12 := .split 2 0x97b887ba 10 11 (-198044980524769) box12077_14_gram31 box12077_14_gram34
private theorem box12077_14_gram30_checked : box12077_14_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram30_run box12077_14_gram30_left_eq box12077_14_gram30_right_eq box12077_14_gram31_checked box12077_14_gram34_checked

def box12077_14_gram24 : Tree 12 := .split 0 0x0 8 10 (-93654743833776) box12077_14_gram25 box12077_14_gram30
private theorem box12077_14_gram24_checked : box12077_14_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram24_run box12077_14_gram24_left_eq box12077_14_gram24_right_eq box12077_14_gram25_checked box12077_14_gram30_checked

private theorem box12077_14_gram37_run : box12077_14_gram23_right.bind (run row12077Orientation.signs 0 0x0) = box12077_14_gram23_right :=
  run_from_zero row12077Orientation.signs 0 box12077_14_gram23_right

private def box12077_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram23_right 0 0 8 10 (-93654743833776) false).map Grid.toRows)
private def box12077_14_gram37_left : Option (Grid 12) := box12077_14_gram37_leftRows.map Grid.ofRows
private theorem box12077_14_gram37_left_eq : splitChild? row12077Orientation.signs box12077_14_gram23_right 0 0 8 10 (-93654743833776) false = box12077_14_gram37_left := by decide +kernel

private def box12077_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram23_right 0 0 8 10 (-93654743833776) true).map Grid.toRows)
private def box12077_14_gram37_right : Option (Grid 12) := box12077_14_gram37_rightRows.map Grid.ofRows
private theorem box12077_14_gram37_right_eq : splitChild? row12077Orientation.signs box12077_14_gram23_right 0 0 8 10 (-93654743833776) true = box12077_14_gram37_right := by decide +kernel

private def box12077_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram37_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_14_gram38_run0 : Option (Grid 12) := box12077_14_gram38_run0Rows.map Grid.ofRows
private theorem box12077_14_gram38_run0_eq : (box12077_14_gram37_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_14_gram38_run0 := by decide +kernel

private theorem box12077_14_gram38_run : box12077_14_gram37_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_14_gram38_run0 :=
  box12077_14_gram38_run0_eq

private def box12077_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram38_run0 0 0 10 11 (-175476098089295) false).map Grid.toRows)
private def box12077_14_gram38_left : Option (Grid 12) := box12077_14_gram38_leftRows.map Grid.ofRows
private theorem box12077_14_gram38_left_eq : splitChild? row12077Orientation.signs box12077_14_gram38_run0 0 0 10 11 (-175476098089295) false = box12077_14_gram38_left := by decide +kernel

private def box12077_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram38_run0 0 0 10 11 (-175476098089295) true).map Grid.toRows)
private def box12077_14_gram38_right : Option (Grid 12) := box12077_14_gram38_rightRows.map Grid.ofRows
private theorem box12077_14_gram38_right_eq : splitChild? row12077Orientation.signs box12077_14_gram38_run0 0 0 10 11 (-175476098089295) true = box12077_14_gram38_right := by decide +kernel

private def box12077_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram38_left.bind (run row12077Orientation.signs 3 0x97ba87baa6b8))).map Grid.toRows)
private def box12077_14_gram39_run0 : Option (Grid 12) := box12077_14_gram39_run0Rows.map Grid.ofRows
private theorem box12077_14_gram39_run0_eq : (box12077_14_gram38_left.bind (run row12077Orientation.signs 3 0x97ba87baa6b8)) = box12077_14_gram39_run0 := by decide +kernel

private theorem box12077_14_gram39_run : box12077_14_gram38_left.bind (run row12077Orientation.signs 3 0x97ba87baa6b8) = box12077_14_gram39_run0 :=
  box12077_14_gram39_run0_eq

private def box12077_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram39_run0 0 0 8 10 (-104467474096287) false).map Grid.toRows)
private def box12077_14_gram39_left : Option (Grid 12) := box12077_14_gram39_leftRows.map Grid.ofRows
private theorem box12077_14_gram39_left_eq : splitChild? row12077Orientation.signs box12077_14_gram39_run0 0 0 8 10 (-104467474096287) false = box12077_14_gram39_left := by decide +kernel

private def box12077_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram39_run0 0 0 8 10 (-104467474096287) true).map Grid.toRows)
private def box12077_14_gram39_right : Option (Grid 12) := box12077_14_gram39_rightRows.map Grid.ofRows
private theorem box12077_14_gram39_right_eq : splitChild? row12077Orientation.signs box12077_14_gram39_run0 0 0 8 10 (-104467474096287) true = box12077_14_gram39_right := by decide +kernel

private def box12077_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram39_left.bind (run row12077Orientation.signs 32 0x6532321021a96398a1b7b1a791a7b194a19491322130321093b8219792b6b28693b5b2958295729595b865b8b5a875a865a853a8b5a7b3a7a38791848173658297ba87ba84b975a9b4a9a9b8a3b875a882a6a285))).map Grid.toRows)
private def box12077_14_gram40_run0 : Option (Grid 12) := box12077_14_gram40_run0Rows.map Grid.ofRows
private theorem box12077_14_gram40_run0_eq : (box12077_14_gram39_left.bind (run row12077Orientation.signs 32 0x6532321021a96398a1b7b1a791a7b194a19491322130321093b8219792b6b28693b5b2958295729595b865b8b5a875a865a853a8b5a7b3a7a38791848173658297ba87ba84b975a9b4a9a9b8a3b875a882a6a285)) = box12077_14_gram40_run0 := by decide +kernel

private def box12077_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram40_run0.bind (run row12077Orientation.signs 10 0x6532321021a96398a1b7b1a791a7b194a1949132))).map Grid.toRows)
private def box12077_14_gram40_run32 : Option (Grid 12) := box12077_14_gram40_run32Rows.map Grid.ofRows
private theorem box12077_14_gram40_run32_eq : (box12077_14_gram40_run0.bind (run row12077Orientation.signs 10 0x6532321021a96398a1b7b1a791a7b194a1949132)) = box12077_14_gram40_run32 := by decide +kernel

private theorem box12077_14_gram40_run : box12077_14_gram39_left.bind (run row12077Orientation.signs 42 0x6532321021a96398a1b7b1a791a7b194a19491322130321093b8219792b6b28693b5b2958295729595b865b8b5a875a865a853a8b5a7b3a7a38791848173658297ba87ba84b975a9b4a9a9b8a3b875a882a6a285) = box12077_14_gram40_run32 :=
  run_from_eq row12077Orientation.signs 32 10 0x6532321021a96398a1b7b1a791a7b194a19491322130321093b8219792b6b28693b5b2958295729595b865b8b5a875a865a853a8b5a7b3a7a38791848173658297ba87ba84b975a9b4a9a9b8a3b875a882a6a285 box12077_14_gram40_run0_eq (box12077_14_gram40_run32_eq)

def box12077_14_gram40 : Tree 12 := .close 42 0x6532321021a96398a1b7b1a791a7b194a19491322130321093b8219792b6b28693b5b2958295729595b865b8b5a875a865a853a8b5a7b3a7a38791848173658297ba87ba84b975a9b4a9a9b8a3b875a882a6a285
private theorem box12077_14_gram40_checked : box12077_14_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram40_run (by decide +kernel)

private def box12077_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram39_right.bind (run row12077Orientation.signs 32 0x643161a96198a1b791a7b194a1947194617461a26172913221303210219792b693a643a6b286b2958295729576b895b8b5a875a8b5a7a38782a6a285a1949184817397ba87ba74ba84b964b9b4a9a9b8a6b875a8))).map Grid.toRows)
private def box12077_14_gram41_run0 : Option (Grid 12) := box12077_14_gram41_run0Rows.map Grid.ofRows
private theorem box12077_14_gram41_run0_eq : (box12077_14_gram39_right.bind (run row12077Orientation.signs 32 0x643161a96198a1b791a7b194a1947194617461a26172913221303210219792b693a643a6b286b2958295729576b895b8b5a875a8b5a7a38782a6a285a1949184817397ba87ba74ba84b964b9b4a9a9b8a6b875a8)) = box12077_14_gram41_run0 := by decide +kernel

private def box12077_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram41_run0.bind (run row12077Orientation.signs 10 0x643161a96198a1b791a7b194a1947194617461a2))).map Grid.toRows)
private def box12077_14_gram41_run32 : Option (Grid 12) := box12077_14_gram41_run32Rows.map Grid.ofRows
private theorem box12077_14_gram41_run32_eq : (box12077_14_gram41_run0.bind (run row12077Orientation.signs 10 0x643161a96198a1b791a7b194a1947194617461a2)) = box12077_14_gram41_run32 := by decide +kernel

private theorem box12077_14_gram41_run : box12077_14_gram39_right.bind (run row12077Orientation.signs 42 0x643161a96198a1b791a7b194a1947194617461a26172913221303210219792b693a643a6b286b2958295729576b895b8b5a875a8b5a7a38782a6a285a1949184817397ba87ba74ba84b964b9b4a9a9b8a6b875a8) = box12077_14_gram41_run32 :=
  run_from_eq row12077Orientation.signs 32 10 0x643161a96198a1b791a7b194a1947194617461a26172913221303210219792b693a643a6b286b2958295729576b895b8b5a875a8b5a7a38782a6a285a1949184817397ba87ba74ba84b964b9b4a9a9b8a6b875a8 box12077_14_gram41_run0_eq (box12077_14_gram41_run32_eq)

def box12077_14_gram41 : Tree 12 := .close 42 0x643161a96198a1b791a7b194a1947194617461a26172913221303210219792b693a643a6b286b2958295729576b895b8b5a875a8b5a7a38782a6a285a1949184817397ba87ba74ba84b964b9b4a9a9b8a6b875a8
private theorem box12077_14_gram41_checked : box12077_14_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram41_run (by decide +kernel)

def box12077_14_gram39 : Tree 12 := .split 3 0x97ba87baa6b8 8 10 (-104467474096287) box12077_14_gram40 box12077_14_gram41
private theorem box12077_14_gram39_checked : box12077_14_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram39_run box12077_14_gram39_left_eq box12077_14_gram39_right_eq box12077_14_gram40_checked box12077_14_gram41_checked

private def box12077_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram38_right.bind (run row12077Orientation.signs 4 0xb5a775a897ba87ba))).map Grid.toRows)
private def box12077_14_gram42_run0 : Option (Grid 12) := box12077_14_gram42_run0Rows.map Grid.ofRows
private theorem box12077_14_gram42_run0_eq : (box12077_14_gram38_right.bind (run row12077Orientation.signs 4 0xb5a775a897ba87ba)) = box12077_14_gram42_run0 := by decide +kernel

private theorem box12077_14_gram42_run : box12077_14_gram38_right.bind (run row12077Orientation.signs 4 0xb5a775a897ba87ba) = box12077_14_gram42_run0 :=
  box12077_14_gram42_run0_eq

private def box12077_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram42_run0 0 0 8 10 (-104467474096287) false).map Grid.toRows)
private def box12077_14_gram42_left : Option (Grid 12) := box12077_14_gram42_leftRows.map Grid.ofRows
private theorem box12077_14_gram42_left_eq : splitChild? row12077Orientation.signs box12077_14_gram42_run0 0 0 8 10 (-104467474096287) false = box12077_14_gram42_left := by decide +kernel

private def box12077_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram42_run0 0 0 8 10 (-104467474096287) true).map Grid.toRows)
private def box12077_14_gram42_right : Option (Grid 12) := box12077_14_gram42_rightRows.map Grid.ofRows
private theorem box12077_14_gram42_right_eq : splitChild? row12077Orientation.signs box12077_14_gram42_run0 0 0 8 10 (-104467474096287) true = box12077_14_gram42_right := by decide +kernel

private def box12077_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram42_left.bind (run row12077Orientation.signs 21 0x312032a82197a38792b682b6b286a376b295a29582957295a28597ba87ba75a9a9b8a6b895b8b5a875a8))).map Grid.toRows)
private def box12077_14_gram43_run0 : Option (Grid 12) := box12077_14_gram43_run0Rows.map Grid.ofRows
private theorem box12077_14_gram43_run0_eq : (box12077_14_gram42_left.bind (run row12077Orientation.signs 21 0x312032a82197a38792b682b6b286a376b295a29582957295a28597ba87ba75a9a9b8a6b895b8b5a875a8)) = box12077_14_gram43_run0 := by decide +kernel

private theorem box12077_14_gram43_run : box12077_14_gram42_left.bind (run row12077Orientation.signs 21 0x312032a82197a38792b682b6b286a376b295a29582957295a28597ba87ba75a9a9b8a6b895b8b5a875a8) = box12077_14_gram43_run0 :=
  box12077_14_gram43_run0_eq

def box12077_14_gram43 : Tree 12 := .close 21 0x312032a82197a38792b682b6b286a376b295a29582957295a28597ba87ba75a9a9b8a6b895b8b5a875a8
private theorem box12077_14_gram43_checked : box12077_14_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram43_run (by decide +kernel)

private def box12077_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram42_right.bind (run row12077Orientation.signs 26 0xb1a7b194a194917491322130321093a832a82197a38792b682b6b286b29582957295a28597ba87ba74bab4a9a9b895b8b5a875a8))).map Grid.toRows)
private def box12077_14_gram44_run0 : Option (Grid 12) := box12077_14_gram44_run0Rows.map Grid.ofRows
private theorem box12077_14_gram44_run0_eq : (box12077_14_gram42_right.bind (run row12077Orientation.signs 26 0xb1a7b194a194917491322130321093a832a82197a38792b682b6b286b29582957295a28597ba87ba74bab4a9a9b895b8b5a875a8)) = box12077_14_gram44_run0 := by decide +kernel

private theorem box12077_14_gram44_run : box12077_14_gram42_right.bind (run row12077Orientation.signs 26 0xb1a7b194a194917491322130321093a832a82197a38792b682b6b286b29582957295a28597ba87ba74bab4a9a9b895b8b5a875a8) = box12077_14_gram44_run0 :=
  box12077_14_gram44_run0_eq

def box12077_14_gram44 : Tree 12 := .close 26 0xb1a7b194a194917491322130321093a832a82197a38792b682b6b286b29582957295a28597ba87ba74bab4a9a9b895b8b5a875a8
private theorem box12077_14_gram44_checked : box12077_14_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram44_run (by decide +kernel)

def box12077_14_gram42 : Tree 12 := .split 4 0xb5a775a897ba87ba 8 10 (-104467474096287) box12077_14_gram43 box12077_14_gram44
private theorem box12077_14_gram42_checked : box12077_14_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram42_run box12077_14_gram42_left_eq box12077_14_gram42_right_eq box12077_14_gram43_checked box12077_14_gram44_checked

def box12077_14_gram38 : Tree 12 := .split 2 0xa6b9a9b8 10 11 (-175476098089295) box12077_14_gram39 box12077_14_gram42
private theorem box12077_14_gram38_checked : box12077_14_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram38_run box12077_14_gram38_left_eq box12077_14_gram38_right_eq box12077_14_gram39_checked box12077_14_gram42_checked

private def box12077_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram37_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_14_gram45_run0 : Option (Grid 12) := box12077_14_gram45_run0Rows.map Grid.ofRows
private theorem box12077_14_gram45_run0_eq : (box12077_14_gram37_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_14_gram45_run0 := by decide +kernel

private theorem box12077_14_gram45_run : box12077_14_gram37_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_14_gram45_run0 :=
  box12077_14_gram45_run0_eq

private def box12077_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram45_run0 0 0 10 11 (-175476098089295) false).map Grid.toRows)
private def box12077_14_gram45_left : Option (Grid 12) := box12077_14_gram45_leftRows.map Grid.ofRows
private theorem box12077_14_gram45_left_eq : splitChild? row12077Orientation.signs box12077_14_gram45_run0 0 0 10 11 (-175476098089295) false = box12077_14_gram45_left := by decide +kernel

private def box12077_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram45_run0 0 0 10 11 (-175476098089295) true).map Grid.toRows)
private def box12077_14_gram45_right : Option (Grid 12) := box12077_14_gram45_rightRows.map Grid.ofRows
private theorem box12077_14_gram45_right_eq : splitChild? row12077Orientation.signs box12077_14_gram45_run0 0 0 10 11 (-175476098089295) true = box12077_14_gram45_right := by decide +kernel

private def box12077_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram45_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba))).map Grid.toRows)
private def box12077_14_gram46_run0 : Option (Grid 12) := box12077_14_gram46_run0Rows.map Grid.ofRows
private theorem box12077_14_gram46_run0_eq : (box12077_14_gram45_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba)) = box12077_14_gram46_run0 := by decide +kernel

private theorem box12077_14_gram46_run : box12077_14_gram45_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba) = box12077_14_gram46_run0 :=
  box12077_14_gram46_run0_eq

private def box12077_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram46_run0 0 0 8 10 (-82842013571265) false).map Grid.toRows)
private def box12077_14_gram46_left : Option (Grid 12) := box12077_14_gram46_leftRows.map Grid.ofRows
private theorem box12077_14_gram46_left_eq : splitChild? row12077Orientation.signs box12077_14_gram46_run0 0 0 8 10 (-82842013571265) false = box12077_14_gram46_left := by decide +kernel

private def box12077_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram46_run0 0 0 8 10 (-82842013571265) true).map Grid.toRows)
private def box12077_14_gram46_right : Option (Grid 12) := box12077_14_gram46_rightRows.map Grid.ofRows
private theorem box12077_14_gram46_right_eq : splitChild? row12077Orientation.signs box12077_14_gram46_run0 0 0 8 10 (-82842013571265) true = box12077_14_gram46_right := by decide +kernel

private def box12077_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram46_left.bind (run row12077Orientation.signs 17 0x974191a7a1947194917292b6b286b2958295729597ba74bab4a9a9b895b8b5a875a8))).map Grid.toRows)
private def box12077_14_gram47_run0 : Option (Grid 12) := box12077_14_gram47_run0Rows.map Grid.ofRows
private theorem box12077_14_gram47_run0_eq : (box12077_14_gram46_left.bind (run row12077Orientation.signs 17 0x974191a7a1947194917292b6b286b2958295729597ba74bab4a9a9b895b8b5a875a8)) = box12077_14_gram47_run0 := by decide +kernel

private theorem box12077_14_gram47_run : box12077_14_gram46_left.bind (run row12077Orientation.signs 17 0x974191a7a1947194917292b6b286b2958295729597ba74bab4a9a9b895b8b5a875a8) = box12077_14_gram47_run0 :=
  box12077_14_gram47_run0_eq

def box12077_14_gram47 : Tree 12 := .close 17 0x974191a7a1947194917292b6b286b2958295729597ba74bab4a9a9b895b8b5a875a8
private theorem box12077_14_gram47_checked : box12077_14_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram47_run (by decide +kernel)

private def box12077_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram46_right.bind (run row12077Orientation.signs 15 0x619491746174613076a863a8a38791a497ba87ba74ba64b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_14_gram48_run0 : Option (Grid 12) := box12077_14_gram48_run0Rows.map Grid.ofRows
private theorem box12077_14_gram48_run0_eq : (box12077_14_gram46_right.bind (run row12077Orientation.signs 15 0x619491746174613076a863a8a38791a497ba87ba74ba64b9b4a9a9b8a6b8)) = box12077_14_gram48_run0 := by decide +kernel

private theorem box12077_14_gram48_run : box12077_14_gram46_right.bind (run row12077Orientation.signs 15 0x619491746174613076a863a8a38791a497ba87ba74ba64b9b4a9a9b8a6b8) = box12077_14_gram48_run0 :=
  box12077_14_gram48_run0_eq

def box12077_14_gram48 : Tree 12 := .close 15 0x619491746174613076a863a8a38791a497ba87ba74ba64b9b4a9a9b8a6b8
private theorem box12077_14_gram48_checked : box12077_14_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram48_run (by decide +kernel)

def box12077_14_gram46 : Tree 12 := .split 3 0xb5a775a887ba 8 10 (-82842013571265) box12077_14_gram47 box12077_14_gram48
private theorem box12077_14_gram46_checked : box12077_14_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram46_run box12077_14_gram46_left_eq box12077_14_gram46_right_eq box12077_14_gram47_checked box12077_14_gram48_checked

private def box12077_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram45_right.bind (run row12077Orientation.signs 16 0x92b682b6b286b29582957295826565b995b8b5a8b5a775a897ba87baa9b8a6b8))).map Grid.toRows)
private def box12077_14_gram49_run0 : Option (Grid 12) := box12077_14_gram49_run0Rows.map Grid.ofRows
private theorem box12077_14_gram49_run0_eq : (box12077_14_gram45_right.bind (run row12077Orientation.signs 16 0x92b682b6b286b29582957295826565b995b8b5a8b5a775a897ba87baa9b8a6b8)) = box12077_14_gram49_run0 := by decide +kernel

private theorem box12077_14_gram49_run : box12077_14_gram45_right.bind (run row12077Orientation.signs 16 0x92b682b6b286b29582957295826565b995b8b5a8b5a775a897ba87baa9b8a6b8) = box12077_14_gram49_run0 :=
  box12077_14_gram49_run0_eq

private def box12077_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram49_run0 0 0 8 10 (-82842013571265) false).map Grid.toRows)
private def box12077_14_gram49_left : Option (Grid 12) := box12077_14_gram49_leftRows.map Grid.ofRows
private theorem box12077_14_gram49_left_eq : splitChild? row12077Orientation.signs box12077_14_gram49_run0 0 0 8 10 (-82842013571265) false = box12077_14_gram49_left := by decide +kernel

private def box12077_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram49_run0 0 0 8 10 (-82842013571265) true).map Grid.toRows)
private def box12077_14_gram49_right : Option (Grid 12) := box12077_14_gram49_rightRows.map Grid.ofRows
private theorem box12077_14_gram49_right_eq : splitChild? row12077Orientation.signs box12077_14_gram49_run0 0 0 8 10 (-82842013571265) true = box12077_14_gram49_right := by decide +kernel

private def box12077_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram49_left.bind (run row12077Orientation.signs 18 0xb1a7b194a1949174917221303210219792b6b295729597ba74bab4a9a9b895b8b5a875a8))).map Grid.toRows)
private def box12077_14_gram50_run0 : Option (Grid 12) := box12077_14_gram50_run0Rows.map Grid.ofRows
private theorem box12077_14_gram50_run0_eq : (box12077_14_gram49_left.bind (run row12077Orientation.signs 18 0xb1a7b194a1949174917221303210219792b6b295729597ba74bab4a9a9b895b8b5a875a8)) = box12077_14_gram50_run0 := by decide +kernel

private theorem box12077_14_gram50_run : box12077_14_gram49_left.bind (run row12077Orientation.signs 18 0xb1a7b194a1949174917221303210219792b6b295729597ba74bab4a9a9b895b8b5a875a8) = box12077_14_gram50_run0 :=
  box12077_14_gram50_run0_eq

def box12077_14_gram50 : Tree 12 := .close 18 0xb1a7b194a1949174917221303210219792b6b295729597ba74bab4a9a9b895b8b5a875a8
private theorem box12077_14_gram50_checked : box12077_14_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram50_run (by decide +kernel)

private def box12077_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram49_right.bind (run row12077Orientation.signs 21 0x974191baa1b7b1a7b1a6b1a491a4a19461749172613097ba74ba64b9b4a9a9b876a863a872a8a387a285))).map Grid.toRows)
private def box12077_14_gram51_run0 : Option (Grid 12) := box12077_14_gram51_run0Rows.map Grid.ofRows
private theorem box12077_14_gram51_run0_eq : (box12077_14_gram49_right.bind (run row12077Orientation.signs 21 0x974191baa1b7b1a7b1a6b1a491a4a19461749172613097ba74ba64b9b4a9a9b876a863a872a8a387a285)) = box12077_14_gram51_run0 := by decide +kernel

private theorem box12077_14_gram51_run : box12077_14_gram49_right.bind (run row12077Orientation.signs 21 0x974191baa1b7b1a7b1a6b1a491a4a19461749172613097ba74ba64b9b4a9a9b876a863a872a8a387a285) = box12077_14_gram51_run0 :=
  box12077_14_gram51_run0_eq

def box12077_14_gram51 : Tree 12 := .close 21 0x974191baa1b7b1a7b1a6b1a491a4a19461749172613097ba74ba64b9b4a9a9b876a863a872a8a387a285
private theorem box12077_14_gram51_checked : box12077_14_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram51_run (by decide +kernel)

def box12077_14_gram49 : Tree 12 := .split 16 0x92b682b6b286b29582957295826565b995b8b5a8b5a775a897ba87baa9b8a6b8 8 10 (-82842013571265) box12077_14_gram50 box12077_14_gram51
private theorem box12077_14_gram49_checked : box12077_14_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram49_run box12077_14_gram49_left_eq box12077_14_gram49_right_eq box12077_14_gram50_checked box12077_14_gram51_checked

def box12077_14_gram45 : Tree 12 := .split 2 0xa6b9a9b8 10 11 (-175476098089295) box12077_14_gram46 box12077_14_gram49
private theorem box12077_14_gram45_checked : box12077_14_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram45_run box12077_14_gram45_left_eq box12077_14_gram45_right_eq box12077_14_gram46_checked box12077_14_gram49_checked

def box12077_14_gram37 : Tree 12 := .split 0 0x0 8 10 (-93654743833776) box12077_14_gram38 box12077_14_gram45
private theorem box12077_14_gram37_checked : box12077_14_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram37_run box12077_14_gram37_left_eq box12077_14_gram37_right_eq box12077_14_gram38_checked box12077_14_gram45_checked

def box12077_14_gram23 : Tree 12 := .split 0 0x0 10 11 (-186760539307032) box12077_14_gram24 box12077_14_gram37
private theorem box12077_14_gram23_checked : box12077_14_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram23_run box12077_14_gram23_left_eq box12077_14_gram23_right_eq box12077_14_gram24_checked box12077_14_gram37_checked

private def box12077_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram22_right.bind (run row12077Orientation.signs 1 0xa085))).map Grid.toRows)
private def box12077_14_gram52_run0 : Option (Grid 12) := box12077_14_gram52_run0Rows.map Grid.ofRows
private theorem box12077_14_gram52_run0_eq : (box12077_14_gram22_right.bind (run row12077Orientation.signs 1 0xa085)) = box12077_14_gram52_run0 := by decide +kernel

private theorem box12077_14_gram52_run : box12077_14_gram22_right.bind (run row12077Orientation.signs 1 0xa085) = box12077_14_gram52_run0 :=
  box12077_14_gram52_run0_eq

private def box12077_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram52_run0 0 0 10 11 (-186760539307032) false).map Grid.toRows)
private def box12077_14_gram52_left : Option (Grid 12) := box12077_14_gram52_leftRows.map Grid.ofRows
private theorem box12077_14_gram52_left_eq : splitChild? row12077Orientation.signs box12077_14_gram52_run0 0 0 10 11 (-186760539307032) false = box12077_14_gram52_left := by decide +kernel

private def box12077_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram52_run0 0 0 10 11 (-186760539307032) true).map Grid.toRows)
private def box12077_14_gram52_right : Option (Grid 12) := box12077_14_gram52_rightRows.map Grid.ofRows
private theorem box12077_14_gram52_right_eq : splitChild? row12077Orientation.signs box12077_14_gram52_run0 0 0 10 11 (-186760539307032) true = box12077_14_gram52_right := by decide +kernel

private theorem box12077_14_gram53_run : box12077_14_gram52_left.bind (run row12077Orientation.signs 0 0x0) = box12077_14_gram52_left :=
  run_from_zero row12077Orientation.signs 0 box12077_14_gram52_left

private def box12077_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram52_left 0 0 8 10 (-50403822783732) false).map Grid.toRows)
private def box12077_14_gram53_left : Option (Grid 12) := box12077_14_gram53_leftRows.map Grid.ofRows
private theorem box12077_14_gram53_left_eq : splitChild? row12077Orientation.signs box12077_14_gram52_left 0 0 8 10 (-50403822783732) false = box12077_14_gram53_left := by decide +kernel

private def box12077_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram52_left 0 0 8 10 (-50403822783732) true).map Grid.toRows)
private def box12077_14_gram53_right : Option (Grid 12) := box12077_14_gram53_rightRows.map Grid.ofRows
private theorem box12077_14_gram53_right_eq : splitChild? row12077Orientation.signs box12077_14_gram52_left 0 0 8 10 (-50403822783732) true = box12077_14_gram53_right := by decide +kernel

private def box12077_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram53_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_14_gram54_run0 : Option (Grid 12) := box12077_14_gram54_run0Rows.map Grid.ofRows
private theorem box12077_14_gram54_run0_eq : (box12077_14_gram53_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_14_gram54_run0 := by decide +kernel

private theorem box12077_14_gram54_run : box12077_14_gram53_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_14_gram54_run0 :=
  box12077_14_gram54_run0_eq

private def box12077_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram54_run0 0 0 10 11 (-198044980524769) false).map Grid.toRows)
private def box12077_14_gram54_left : Option (Grid 12) := box12077_14_gram54_leftRows.map Grid.ofRows
private theorem box12077_14_gram54_left_eq : splitChild? row12077Orientation.signs box12077_14_gram54_run0 0 0 10 11 (-198044980524769) false = box12077_14_gram54_left := by decide +kernel

private def box12077_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram54_run0 0 0 10 11 (-198044980524769) true).map Grid.toRows)
private def box12077_14_gram54_right : Option (Grid 12) := box12077_14_gram54_rightRows.map Grid.ofRows
private theorem box12077_14_gram54_right_eq : splitChild? row12077Orientation.signs box12077_14_gram54_run0 0 0 10 11 (-198044980524769) true = box12077_14_gram54_right := by decide +kernel

private def box12077_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram54_left.bind (run row12077Orientation.signs 3 0x91a4a9b8a9b7))).map Grid.toRows)
private def box12077_14_gram55_run0 : Option (Grid 12) := box12077_14_gram55_run0Rows.map Grid.ofRows
private theorem box12077_14_gram55_run0_eq : (box12077_14_gram54_left.bind (run row12077Orientation.signs 3 0x91a4a9b8a9b7)) = box12077_14_gram55_run0 := by decide +kernel

private theorem box12077_14_gram55_run : box12077_14_gram54_left.bind (run row12077Orientation.signs 3 0x91a4a9b8a9b7) = box12077_14_gram55_run0 :=
  box12077_14_gram55_run0_eq

private def box12077_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram55_run0 0 0 8 10 (-61216553046243) false).map Grid.toRows)
private def box12077_14_gram55_left : Option (Grid 12) := box12077_14_gram55_leftRows.map Grid.ofRows
private theorem box12077_14_gram55_left_eq : splitChild? row12077Orientation.signs box12077_14_gram55_run0 0 0 8 10 (-61216553046243) false = box12077_14_gram55_left := by decide +kernel

private def box12077_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram55_run0 0 0 8 10 (-61216553046243) true).map Grid.toRows)
private def box12077_14_gram55_right : Option (Grid 12) := box12077_14_gram55_rightRows.map Grid.ofRows
private theorem box12077_14_gram55_right_eq : splitChild? row12077Orientation.signs box12077_14_gram55_run0 0 0 8 10 (-61216553046243) true = box12077_14_gram55_right := by decide +kernel

private def box12077_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram55_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_14_gram56_run0 : Option (Grid 12) := box12077_14_gram56_run0Rows.map Grid.ofRows
private theorem box12077_14_gram56_run0_eq : (box12077_14_gram55_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8)) = box12077_14_gram56_run0 := by decide +kernel

private theorem box12077_14_gram56_run : box12077_14_gram55_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8) = box12077_14_gram56_run0 :=
  box12077_14_gram56_run0_eq

def box12077_14_gram56 : Tree 12 := .close 9 0x312021977295917497ba74bab4a9a9b875a8
private theorem box12077_14_gram56_checked : box12077_14_gram56.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram56_run (by decide +kernel)

private def box12077_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram55_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_14_gram57_run0 : Option (Grid 12) := box12077_14_gram57_run0Rows.map Grid.ofRows
private theorem box12077_14_gram57_run0_eq : (box12077_14_gram55_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8)) = box12077_14_gram57_run0 := by decide +kernel

private theorem box12077_14_gram57_run : box12077_14_gram55_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8) = box12077_14_gram57_run0 :=
  box12077_14_gram57_run0_eq

def box12077_14_gram57 : Tree 12 := .close 9 0x312021977295917497ba74bab4a9a9b875a8
private theorem box12077_14_gram57_checked : box12077_14_gram57.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram57_run (by decide +kernel)

def box12077_14_gram55 : Tree 12 := .split 3 0x91a4a9b8a9b7 8 10 (-61216553046243) box12077_14_gram56 box12077_14_gram57
private theorem box12077_14_gram55_checked : box12077_14_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram55_run box12077_14_gram55_left_eq box12077_14_gram55_right_eq box12077_14_gram56_checked box12077_14_gram57_checked

private def box12077_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram54_right.bind (run row12077Orientation.signs 8 0x7295a6b875a891a497ba87baa6b9a9b8))).map Grid.toRows)
private def box12077_14_gram58_run0 : Option (Grid 12) := box12077_14_gram58_run0Rows.map Grid.ofRows
private theorem box12077_14_gram58_run0_eq : (box12077_14_gram54_right.bind (run row12077Orientation.signs 8 0x7295a6b875a891a497ba87baa6b9a9b8)) = box12077_14_gram58_run0 := by decide +kernel

private theorem box12077_14_gram58_run : box12077_14_gram54_right.bind (run row12077Orientation.signs 8 0x7295a6b875a891a497ba87baa6b9a9b8) = box12077_14_gram58_run0 :=
  box12077_14_gram58_run0_eq

private def box12077_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram58_run0 0 0 8 10 (-61216553046243) false).map Grid.toRows)
private def box12077_14_gram58_left : Option (Grid 12) := box12077_14_gram58_leftRows.map Grid.ofRows
private theorem box12077_14_gram58_left_eq : splitChild? row12077Orientation.signs box12077_14_gram58_run0 0 0 8 10 (-61216553046243) false = box12077_14_gram58_left := by decide +kernel

private def box12077_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram58_run0 0 0 8 10 (-61216553046243) true).map Grid.toRows)
private def box12077_14_gram58_right : Option (Grid 12) := box12077_14_gram58_rightRows.map Grid.ofRows
private theorem box12077_14_gram58_right_eq : splitChild? row12077Orientation.signs box12077_14_gram58_run0 0 0 8 10 (-61216553046243) true = box12077_14_gram58_right := by decide +kernel

private def box12077_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram58_left.bind (run row12077Orientation.signs 15 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8))).map Grid.toRows)
private def box12077_14_gram59_run0 : Option (Grid 12) := box12077_14_gram59_run0Rows.map Grid.ofRows
private theorem box12077_14_gram59_run0_eq : (box12077_14_gram58_left.bind (run row12077Orientation.signs 15 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8)) = box12077_14_gram59_run0 := by decide +kernel

private theorem box12077_14_gram59_run : box12077_14_gram58_left.bind (run row12077Orientation.signs 15 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8) = box12077_14_gram59_run0 :=
  box12077_14_gram59_run0_eq

def box12077_14_gram59 : Tree 12 := .close 15 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8
private theorem box12077_14_gram59_checked : box12077_14_gram59.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram59_run (by decide +kernel)

private def box12077_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram58_right.bind (run row12077Orientation.signs 16 0x61a76197a196719661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8))).map Grid.toRows)
private def box12077_14_gram60_run0 : Option (Grid 12) := box12077_14_gram60_run0Rows.map Grid.ofRows
private theorem box12077_14_gram60_run0_eq : (box12077_14_gram58_right.bind (run row12077Orientation.signs 16 0x61a76197a196719661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8)) = box12077_14_gram60_run0 := by decide +kernel

private theorem box12077_14_gram60_run : box12077_14_gram58_right.bind (run row12077Orientation.signs 16 0x61a76197a196719661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8) = box12077_14_gram60_run0 :=
  box12077_14_gram60_run0_eq

def box12077_14_gram60 : Tree 12 := .close 16 0x61a76197a196719661a4a19461949174917297ba74ba64b9b4a9a9b8a6b876a8
private theorem box12077_14_gram60_checked : box12077_14_gram60.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram60_run (by decide +kernel)

def box12077_14_gram58 : Tree 12 := .split 8 0x7295a6b875a891a497ba87baa6b9a9b8 8 10 (-61216553046243) box12077_14_gram59 box12077_14_gram60
private theorem box12077_14_gram58_checked : box12077_14_gram58.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram58_run box12077_14_gram58_left_eq box12077_14_gram58_right_eq box12077_14_gram59_checked box12077_14_gram60_checked

def box12077_14_gram54 : Tree 12 := .split 3 0xa9b797b887ba 10 11 (-198044980524769) box12077_14_gram55 box12077_14_gram58
private theorem box12077_14_gram54_checked : box12077_14_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram54_run box12077_14_gram54_left_eq box12077_14_gram54_right_eq box12077_14_gram55_checked box12077_14_gram58_checked

private def box12077_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram53_right.bind (run row12077Orientation.signs 9 0xa9b7213097b875a8b295329587bab5a853a8))).map Grid.toRows)
private def box12077_14_gram61_run0 : Option (Grid 12) := box12077_14_gram61_run0Rows.map Grid.ofRows
private theorem box12077_14_gram61_run0_eq : (box12077_14_gram53_right.bind (run row12077Orientation.signs 9 0xa9b7213097b875a8b295329587bab5a853a8)) = box12077_14_gram61_run0 := by decide +kernel

private theorem box12077_14_gram61_run : box12077_14_gram53_right.bind (run row12077Orientation.signs 9 0xa9b7213097b875a8b295329587bab5a853a8) = box12077_14_gram61_run0 :=
  box12077_14_gram61_run0_eq

private def box12077_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram61_run0 0 0 10 11 (-198044980524769) false).map Grid.toRows)
private def box12077_14_gram61_left : Option (Grid 12) := box12077_14_gram61_leftRows.map Grid.ofRows
private theorem box12077_14_gram61_left_eq : splitChild? row12077Orientation.signs box12077_14_gram61_run0 0 0 10 11 (-198044980524769) false = box12077_14_gram61_left := by decide +kernel

private def box12077_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram61_run0 0 0 10 11 (-198044980524769) true).map Grid.toRows)
private def box12077_14_gram61_right : Option (Grid 12) := box12077_14_gram61_rightRows.map Grid.ofRows
private theorem box12077_14_gram61_right_eq : splitChild? row12077Orientation.signs box12077_14_gram61_run0 0 0 10 11 (-198044980524769) true = box12077_14_gram61_right := by decide +kernel

private def box12077_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram61_left.bind (run row12077Orientation.signs 32 0x917697a4619491746174748376a1436174ba84b96198b4a781a761a791a4a194917297ba74baa6b9b4a9a9b8a9b7b4a772a5a28574ba97b876b875a8b4a782b6b28682a58173a26387ba74baa6b8b4a7))).map Grid.toRows)
private def box12077_14_gram62_run0 : Option (Grid 12) := box12077_14_gram62_run0Rows.map Grid.ofRows
private theorem box12077_14_gram62_run0_eq : (box12077_14_gram61_left.bind (run row12077Orientation.signs 32 0x917697a4619491746174748376a1436174ba84b96198b4a781a761a791a4a194917297ba74baa6b9b4a9a9b8a9b7b4a772a5a28574ba97b876b875a8b4a782b6b28682a58173a26387ba74baa6b8b4a7)) = box12077_14_gram62_run0 := by decide +kernel

private def box12077_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram62_run0.bind (run row12077Orientation.signs 8 0x917697a4619491746174748376a14361))).map Grid.toRows)
private def box12077_14_gram62_run32 : Option (Grid 12) := box12077_14_gram62_run32Rows.map Grid.ofRows
private theorem box12077_14_gram62_run32_eq : (box12077_14_gram62_run0.bind (run row12077Orientation.signs 8 0x917697a4619491746174748376a14361)) = box12077_14_gram62_run32 := by decide +kernel

private theorem box12077_14_gram62_run : box12077_14_gram61_left.bind (run row12077Orientation.signs 40 0x917697a4619491746174748376a1436174ba84b96198b4a781a761a791a4a194917297ba74baa6b9b4a9a9b8a9b7b4a772a5a28574ba97b876b875a8b4a782b6b28682a58173a26387ba74baa6b8b4a7) = box12077_14_gram62_run32 :=
  run_from_eq row12077Orientation.signs 32 8 0x917697a4619491746174748376a1436174ba84b96198b4a781a761a791a4a194917297ba74baa6b9b4a9a9b8a9b7b4a772a5a28574ba97b876b875a8b4a782b6b28682a58173a26387ba74baa6b8b4a7 box12077_14_gram62_run0_eq (box12077_14_gram62_run32_eq)

def box12077_14_gram62 : Tree 12 := .close 40 0x917697a4619491746174748376a1436174ba84b96198b4a781a761a791a4a194917297ba74baa6b9b4a9a9b8a9b7b4a772a5a28574ba97b876b875a8b4a782b6b28682a58173a26387ba74baa6b8b4a7
private theorem box12077_14_gram62_checked : box12077_14_gram62.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram62_run (by decide +kernel)

private def box12077_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram61_right.bind (run row12077Orientation.signs 19 0x61a76197a1946194917491722130321074baa6b876b82197729591a497ba87baa6b9b4a9a9b8))).map Grid.toRows)
private def box12077_14_gram63_run0 : Option (Grid 12) := box12077_14_gram63_run0Rows.map Grid.ofRows
private theorem box12077_14_gram63_run0_eq : (box12077_14_gram61_right.bind (run row12077Orientation.signs 19 0x61a76197a1946194917491722130321074baa6b876b82197729591a497ba87baa6b9b4a9a9b8)) = box12077_14_gram63_run0 := by decide +kernel

private theorem box12077_14_gram63_run : box12077_14_gram61_right.bind (run row12077Orientation.signs 19 0x61a76197a1946194917491722130321074baa6b876b82197729591a497ba87baa6b9b4a9a9b8) = box12077_14_gram63_run0 :=
  box12077_14_gram63_run0_eq

def box12077_14_gram63 : Tree 12 := .close 19 0x61a76197a1946194917491722130321074baa6b876b82197729591a497ba87baa6b9b4a9a9b8
private theorem box12077_14_gram63_checked : box12077_14_gram63.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram63_run (by decide +kernel)

def box12077_14_gram61 : Tree 12 := .split 9 0xa9b7213097b875a8b295329587bab5a853a8 10 11 (-198044980524769) box12077_14_gram62 box12077_14_gram63
private theorem box12077_14_gram61_checked : box12077_14_gram61.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram61_run box12077_14_gram61_left_eq box12077_14_gram61_right_eq box12077_14_gram62_checked box12077_14_gram63_checked

def box12077_14_gram53 : Tree 12 := .split 0 0x0 8 10 (-50403822783732) box12077_14_gram54 box12077_14_gram61
private theorem box12077_14_gram53_checked : box12077_14_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram53_run box12077_14_gram53_left_eq box12077_14_gram53_right_eq box12077_14_gram54_checked box12077_14_gram61_checked

private def box12077_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram52_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_14_gram64_run0 : Option (Grid 12) := box12077_14_gram64_run0Rows.map Grid.ofRows
private theorem box12077_14_gram64_run0_eq : (box12077_14_gram52_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_14_gram64_run0 := by decide +kernel

private theorem box12077_14_gram64_run : box12077_14_gram52_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_14_gram64_run0 :=
  box12077_14_gram64_run0_eq

private def box12077_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram64_run0 0 0 8 10 (-50403822783732) false).map Grid.toRows)
private def box12077_14_gram64_left : Option (Grid 12) := box12077_14_gram64_leftRows.map Grid.ofRows
private theorem box12077_14_gram64_left_eq : splitChild? row12077Orientation.signs box12077_14_gram64_run0 0 0 8 10 (-50403822783732) false = box12077_14_gram64_left := by decide +kernel

private def box12077_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram64_run0 0 0 8 10 (-50403822783732) true).map Grid.toRows)
private def box12077_14_gram64_right : Option (Grid 12) := box12077_14_gram64_rightRows.map Grid.ofRows
private theorem box12077_14_gram64_right_eq : splitChild? row12077Orientation.signs box12077_14_gram64_run0 0 0 8 10 (-50403822783732) true = box12077_14_gram64_right := by decide +kernel

private def box12077_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram64_left.bind (run row12077Orientation.signs 4 0x75a887baa6b9a9b8))).map Grid.toRows)
private def box12077_14_gram65_run0 : Option (Grid 12) := box12077_14_gram65_run0Rows.map Grid.ofRows
private theorem box12077_14_gram65_run0_eq : (box12077_14_gram64_left.bind (run row12077Orientation.signs 4 0x75a887baa6b9a9b8)) = box12077_14_gram65_run0 := by decide +kernel

private theorem box12077_14_gram65_run : box12077_14_gram64_left.bind (run row12077Orientation.signs 4 0x75a887baa6b9a9b8) = box12077_14_gram65_run0 :=
  box12077_14_gram65_run0_eq

private def box12077_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram65_run0 0 0 10 11 (-175476098089295) false).map Grid.toRows)
private def box12077_14_gram65_left : Option (Grid 12) := box12077_14_gram65_leftRows.map Grid.ofRows
private theorem box12077_14_gram65_left_eq : splitChild? row12077Orientation.signs box12077_14_gram65_run0 0 0 10 11 (-175476098089295) false = box12077_14_gram65_left := by decide +kernel

private def box12077_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram65_run0 0 0 10 11 (-175476098089295) true).map Grid.toRows)
private def box12077_14_gram65_right : Option (Grid 12) := box12077_14_gram65_rightRows.map Grid.ofRows
private theorem box12077_14_gram65_right_eq : splitChild? row12077Orientation.signs box12077_14_gram65_run0 0 0 10 11 (-175476098089295) true = box12077_14_gram65_right := by decide +kernel

private def box12077_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram65_left.bind (run row12077Orientation.signs 26 0xb1a7b197b1a4a194719491a7a194917272307064403143204031429743a6729576a875a863a8a38797ba87ba74bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_14_gram66_run0 : Option (Grid 12) := box12077_14_gram66_run0Rows.map Grid.ofRows
private theorem box12077_14_gram66_run0_eq : (box12077_14_gram65_left.bind (run row12077Orientation.signs 26 0xb1a7b197b1a4a194719491a7a194917272307064403143204031429743a6729576a875a863a8a38797ba87ba74bab4a9a9b8a6b8)) = box12077_14_gram66_run0 := by decide +kernel

private theorem box12077_14_gram66_run : box12077_14_gram65_left.bind (run row12077Orientation.signs 26 0xb1a7b197b1a4a194719491a7a194917272307064403143204031429743a6729576a875a863a8a38797ba87ba74bab4a9a9b8a6b8) = box12077_14_gram66_run0 :=
  box12077_14_gram66_run0_eq

def box12077_14_gram66 : Tree 12 := .close 26 0xb1a7b197b1a4a194719491a7a194917272307064403143204031429743a6729576a875a863a8a38797ba87ba74bab4a9a9b8a6b8
private theorem box12077_14_gram66_checked : box12077_14_gram66.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram66_run (by decide +kernel)

private def box12077_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram65_right.bind (run row12077Orientation.signs 32 0x9174748371838130432091a781a780a6a194a064807391726032403132607230432063a860a8a0b7b0847064403142b943a6b286a3767295826574ba84b965b876a875a863a84297a387b4a68295729591a497ba87ba74ba65b9b4a9a9b8a6b895b8b5a8b5a7))).map Grid.toRows)
private def box12077_14_gram67_run0 : Option (Grid 12) := box12077_14_gram67_run0Rows.map Grid.ofRows
private theorem box12077_14_gram67_run0_eq : (box12077_14_gram65_right.bind (run row12077Orientation.signs 32 0x9174748371838130432091a781a780a6a194a064807391726032403132607230432063a860a8a0b7b0847064403142b943a6b286a3767295826574ba84b965b876a875a863a84297a387b4a68295729591a497ba87ba74ba65b9b4a9a9b8a6b895b8b5a8b5a7)) = box12077_14_gram67_run0 := by decide +kernel

private def box12077_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram67_run0.bind (run row12077Orientation.signs 19 0x9174748371838130432091a781a780a6a194a064807391726032403132607230432063a860a8))).map Grid.toRows)
private def box12077_14_gram67_run32 : Option (Grid 12) := box12077_14_gram67_run32Rows.map Grid.ofRows
private theorem box12077_14_gram67_run32_eq : (box12077_14_gram67_run0.bind (run row12077Orientation.signs 19 0x9174748371838130432091a781a780a6a194a064807391726032403132607230432063a860a8)) = box12077_14_gram67_run32 := by decide +kernel

private theorem box12077_14_gram67_run : box12077_14_gram65_right.bind (run row12077Orientation.signs 51 0x9174748371838130432091a781a780a6a194a064807391726032403132607230432063a860a8a0b7b0847064403142b943a6b286a3767295826574ba84b965b876a875a863a84297a387b4a68295729591a497ba87ba74ba65b9b4a9a9b8a6b895b8b5a8b5a7) = box12077_14_gram67_run32 :=
  run_from_eq row12077Orientation.signs 32 19 0x9174748371838130432091a781a780a6a194a064807391726032403132607230432063a860a8a0b7b0847064403142b943a6b286a3767295826574ba84b965b876a875a863a84297a387b4a68295729591a497ba87ba74ba65b9b4a9a9b8a6b895b8b5a8b5a7 box12077_14_gram67_run0_eq (box12077_14_gram67_run32_eq)

def box12077_14_gram67 : Tree 12 := .close 51 0x9174748371838130432091a781a780a6a194a064807391726032403132607230432063a860a8a0b7b0847064403142b943a6b286a3767295826574ba84b965b876a875a863a84297a387b4a68295729591a497ba87ba74ba65b9b4a9a9b8a6b895b8b5a8b5a7
private theorem box12077_14_gram67_checked : box12077_14_gram67.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram67_run (by decide +kernel)

def box12077_14_gram65 : Tree 12 := .split 4 0x75a887baa6b9a9b8 10 11 (-175476098089295) box12077_14_gram66 box12077_14_gram67
private theorem box12077_14_gram65_checked : box12077_14_gram65.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram65_run box12077_14_gram65_left_eq box12077_14_gram65_right_eq box12077_14_gram66_checked box12077_14_gram67_checked

private def box12077_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram64_right.bind (run row12077Orientation.signs 11 0x729591a4b17397baa9b875a8b3a7a387a98687baa6b8))).map Grid.toRows)
private def box12077_14_gram68_run0 : Option (Grid 12) := box12077_14_gram68_run0Rows.map Grid.ofRows
private theorem box12077_14_gram68_run0_eq : (box12077_14_gram64_right.bind (run row12077Orientation.signs 11 0x729591a4b17397baa9b875a8b3a7a387a98687baa6b8)) = box12077_14_gram68_run0 := by decide +kernel

private theorem box12077_14_gram68_run : box12077_14_gram64_right.bind (run row12077Orientation.signs 11 0x729591a4b17397baa9b875a8b3a7a387a98687baa6b8) = box12077_14_gram68_run0 :=
  box12077_14_gram68_run0_eq

private def box12077_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram68_run0 0 0 10 11 (-175476098089295) false).map Grid.toRows)
private def box12077_14_gram68_left : Option (Grid 12) := box12077_14_gram68_leftRows.map Grid.ofRows
private theorem box12077_14_gram68_left_eq : splitChild? row12077Orientation.signs box12077_14_gram68_run0 0 0 10 11 (-175476098089295) false = box12077_14_gram68_left := by decide +kernel

private def box12077_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram68_run0 0 0 10 11 (-175476098089295) true).map Grid.toRows)
private def box12077_14_gram68_right : Option (Grid 12) := box12077_14_gram68_rightRows.map Grid.ofRows
private theorem box12077_14_gram68_right_eq : splitChild? row12077Orientation.signs box12077_14_gram68_run0 0 0 10 11 (-175476098089295) true = box12077_14_gram68_right := by decide +kernel

private def box12077_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram68_left.bind (run row12077Orientation.signs 8 0x31202197917497ba74bab4a9a9b8b4a6))).map Grid.toRows)
private def box12077_14_gram69_run0 : Option (Grid 12) := box12077_14_gram69_run0Rows.map Grid.ofRows
private theorem box12077_14_gram69_run0_eq : (box12077_14_gram68_left.bind (run row12077Orientation.signs 8 0x31202197917497ba74bab4a9a9b8b4a6)) = box12077_14_gram69_run0 := by decide +kernel

private theorem box12077_14_gram69_run : box12077_14_gram68_left.bind (run row12077Orientation.signs 8 0x31202197917497ba74bab4a9a9b8b4a6) = box12077_14_gram69_run0 :=
  box12077_14_gram69_run0_eq

def box12077_14_gram69 : Tree 12 := .close 8 0x31202197917497ba74bab4a9a9b8b4a6
private theorem box12077_14_gram69_checked : box12077_14_gram69.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram69_run (by decide +kernel)

private def box12077_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram68_right.bind (run row12077Orientation.signs 20 0x61a4619491746174613074ba76a863a8a1b7a387b4a6b1a491a4a194917297ba87bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_14_gram70_run0 : Option (Grid 12) := box12077_14_gram70_run0Rows.map Grid.ofRows
private theorem box12077_14_gram70_run0_eq : (box12077_14_gram68_right.bind (run row12077Orientation.signs 20 0x61a4619491746174613074ba76a863a8a1b7a387b4a6b1a491a4a194917297ba87bab4a9a9b8a6b8)) = box12077_14_gram70_run0 := by decide +kernel

private theorem box12077_14_gram70_run : box12077_14_gram68_right.bind (run row12077Orientation.signs 20 0x61a4619491746174613074ba76a863a8a1b7a387b4a6b1a491a4a194917297ba87bab4a9a9b8a6b8) = box12077_14_gram70_run0 :=
  box12077_14_gram70_run0_eq

def box12077_14_gram70 : Tree 12 := .close 20 0x61a4619491746174613074ba76a863a8a1b7a387b4a6b1a491a4a194917297ba87bab4a9a9b8a6b8
private theorem box12077_14_gram70_checked : box12077_14_gram70.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram70_run (by decide +kernel)

def box12077_14_gram68 : Tree 12 := .split 11 0x729591a4b17397baa9b875a8b3a7a387a98687baa6b8 10 11 (-175476098089295) box12077_14_gram69 box12077_14_gram70
private theorem box12077_14_gram68_checked : box12077_14_gram68.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram68_run box12077_14_gram68_left_eq box12077_14_gram68_right_eq box12077_14_gram69_checked box12077_14_gram70_checked

def box12077_14_gram64 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-50403822783732) box12077_14_gram65 box12077_14_gram68
private theorem box12077_14_gram64_checked : box12077_14_gram64.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram52_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram64_run box12077_14_gram64_left_eq box12077_14_gram64_right_eq box12077_14_gram65_checked box12077_14_gram68_checked

def box12077_14_gram52 : Tree 12 := .split 1 0xa085 10 11 (-186760539307032) box12077_14_gram53 box12077_14_gram64
private theorem box12077_14_gram52_checked : box12077_14_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram52_run box12077_14_gram52_left_eq box12077_14_gram52_right_eq box12077_14_gram53_checked box12077_14_gram64_checked

def box12077_14_gram22 : Tree 12 := .split 0 0x0 8 10 (-72029283308754) box12077_14_gram23 box12077_14_gram52
theorem box12077_14_gram22_checked : box12077_14_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram22_run box12077_14_gram22_left_eq box12077_14_gram22_right_eq box12077_14_gram23_checked box12077_14_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
