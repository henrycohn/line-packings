module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram162_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
private def box21995_9_gram180_run0 : Option (Grid 12) := box21995_9_gram180_run0Rows.map Grid.ofRows
private theorem box21995_9_gram180_run0_eq : (box21995_9_gram162_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_9_gram180_run0 := by decide +kernel

private theorem box21995_9_gram180_run : box21995_9_gram162_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_9_gram180_run0 :=
  box21995_9_gram180_run0_eq

private def box21995_9_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram180_run0 0 0 1 11 (126316726185708) false).map Grid.toRows)
private def box21995_9_gram180_left : Option (Grid 12) := box21995_9_gram180_leftRows.map Grid.ofRows
private theorem box21995_9_gram180_left_eq : splitChild? row21995Orientation.signs box21995_9_gram180_run0 0 0 1 11 (126316726185708) false = box21995_9_gram180_left := by decide +kernel

private def box21995_9_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram180_run0 0 0 1 11 (126316726185708) true).map Grid.toRows)
private def box21995_9_gram180_right : Option (Grid 12) := box21995_9_gram180_rightRows.map Grid.ofRows
private theorem box21995_9_gram180_right_eq : splitChild? row21995Orientation.signs box21995_9_gram180_run0 0 0 1 11 (126316726185708) true = box21995_9_gram180_right := by decide +kernel

private def box21995_9_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram180_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_9_gram181_run0 : Option (Grid 12) := box21995_9_gram181_run0Rows.map Grid.ofRows
private theorem box21995_9_gram181_run0_eq : (box21995_9_gram180_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_9_gram181_run0 := by decide +kernel

private theorem box21995_9_gram181_run : box21995_9_gram180_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_9_gram181_run0 :=
  box21995_9_gram181_run0_eq

private def box21995_9_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram181_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box21995_9_gram181_left : Option (Grid 12) := box21995_9_gram181_leftRows.map Grid.ofRows
private theorem box21995_9_gram181_left_eq : splitChild? row21995Orientation.signs box21995_9_gram181_run0 0 0 0 5 (196735764336875) false = box21995_9_gram181_left := by decide +kernel

private def box21995_9_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram181_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box21995_9_gram181_right : Option (Grid 12) := box21995_9_gram181_rightRows.map Grid.ofRows
private theorem box21995_9_gram181_right_eq : splitChild? row21995Orientation.signs box21995_9_gram181_run0 0 0 0 5 (196735764336875) true = box21995_9_gram181_right := by decide +kernel

private theorem box21995_9_gram182_run : box21995_9_gram181_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram181_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram181_left

private def box21995_9_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram181_left 0 0 1 11 (120594541778830) false).map Grid.toRows)
private def box21995_9_gram182_left : Option (Grid 12) := box21995_9_gram182_leftRows.map Grid.ofRows
private theorem box21995_9_gram182_left_eq : splitChild? row21995Orientation.signs box21995_9_gram181_left 0 0 1 11 (120594541778830) false = box21995_9_gram182_left := by decide +kernel

private def box21995_9_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram181_left 0 0 1 11 (120594541778830) true).map Grid.toRows)
private def box21995_9_gram182_right : Option (Grid 12) := box21995_9_gram182_rightRows.map Grid.ofRows
private theorem box21995_9_gram182_right_eq : splitChild? row21995Orientation.signs box21995_9_gram181_left 0 0 1 11 (120594541778830) true = box21995_9_gram182_right := by decide +kernel

private def box21995_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram182_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_9_gram183_run0 : Option (Grid 12) := box21995_9_gram183_run0Rows.map Grid.ofRows
private theorem box21995_9_gram183_run0_eq : (box21995_9_gram182_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_9_gram183_run0 := by decide +kernel

private theorem box21995_9_gram183_run : box21995_9_gram182_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_9_gram183_run0 :=
  box21995_9_gram183_run0_eq

private def box21995_9_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram183_run0 0 0 0 5 (191362525401392) false).map Grid.toRows)
private def box21995_9_gram183_left : Option (Grid 12) := box21995_9_gram183_leftRows.map Grid.ofRows
private theorem box21995_9_gram183_left_eq : splitChild? row21995Orientation.signs box21995_9_gram183_run0 0 0 0 5 (191362525401392) false = box21995_9_gram183_left := by decide +kernel

private def box21995_9_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram183_run0 0 0 0 5 (191362525401392) true).map Grid.toRows)
private def box21995_9_gram183_right : Option (Grid 12) := box21995_9_gram183_rightRows.map Grid.ofRows
private theorem box21995_9_gram183_right_eq : splitChild? row21995Orientation.signs box21995_9_gram183_run0 0 0 0 5 (191362525401392) true = box21995_9_gram183_right := by decide +kernel

private def box21995_9_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram183_left.bind (run row21995Orientation.signs 32 0xb041b460b41040baa097705440b17491a091978154719741b690b460946074baa197719460b2b73254b1b690b460946074ba97b8738560b2b732753291b0b690b4909460b72071203210738598b385b390838053a0b260b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram184_run0 : Option (Grid 12) := box21995_9_gram184_run0Rows.map Grid.ofRows
private theorem box21995_9_gram184_run0_eq : (box21995_9_gram183_left.bind (run row21995Orientation.signs 32 0xb041b460b41040baa097705440b17491a091978154719741b690b460946074baa197719460b2b73254b1b690b460946074ba97b8738560b2b732753291b0b690b4909460b72071203210738598b385b390838053a0b260b27032b351b251b051325021505310)) = box21995_9_gram184_run0 := by decide +kernel

private def box21995_9_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram184_run0.bind (run row21995Orientation.signs 19 0xb041b460b41040baa097705440b17491a091978154719741b690b460946074baa197719460b2))).map Grid.toRows)
private def box21995_9_gram184_run32 : Option (Grid 12) := box21995_9_gram184_run32Rows.map Grid.ofRows
private theorem box21995_9_gram184_run32_eq : (box21995_9_gram184_run0.bind (run row21995Orientation.signs 19 0xb041b460b41040baa097705440b17491a091978154719741b690b460946074baa197719460b2)) = box21995_9_gram184_run32 := by decide +kernel

private theorem box21995_9_gram184_run : box21995_9_gram183_left.bind (run row21995Orientation.signs 51 0xb041b460b41040baa097705440b17491a091978154719741b690b460946074baa197719460b2b73254b1b690b460946074ba97b8738560b2b732753291b0b690b4909460b72071203210738598b385b390838053a0b260b27032b351b251b051325021505310) = box21995_9_gram184_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xb041b460b41040baa097705440b17491a091978154719741b690b460946074baa197719460b2b73254b1b690b460946074ba97b8738560b2b732753291b0b690b4909460b72071203210738598b385b390838053a0b260b27032b351b251b051325021505310 box21995_9_gram184_run0_eq (box21995_9_gram184_run32_eq)

def box21995_9_gram184 : Tree 12 := .close 51 0xb041b460b41040baa097705440b17491a091978154719741b690b460946074baa197719460b2b73254b1b690b460946074ba97b8738560b2b732753291b0b690b4909460b72071203210738598b385b390838053a0b260b27032b351b251b051325021505310
private theorem box21995_9_gram184_checked : box21995_9_gram184.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram183_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram184_run (by decide +kernel)

private def box21995_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram183_right.bind (run row21995Orientation.signs 32 0x9741946074ba97b8719460b240b19471b7419741b460946074ba97b840b17491b690b460946060b2b732713291b0b690b7207120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram185_run0 : Option (Grid 12) := box21995_9_gram185_run0Rows.map Grid.ofRows
private theorem box21995_9_gram185_run0_eq : (box21995_9_gram183_right.bind (run row21995Orientation.signs 32 0x9741946074ba97b8719460b240b19471b7419741b460946074ba97b840b17491b690b460946060b2b732713291b0b690b7207120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310)) = box21995_9_gram185_run0 := by decide +kernel

private def box21995_9_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram185_run0.bind (run row21995Orientation.signs 10 0x9741946074ba97b8719460b240b19471b7419741))).map Grid.toRows)
private def box21995_9_gram185_run32 : Option (Grid 12) := box21995_9_gram185_run32Rows.map Grid.ofRows
private theorem box21995_9_gram185_run32_eq : (box21995_9_gram185_run0.bind (run row21995Orientation.signs 10 0x9741946074ba97b8719460b240b19471b7419741)) = box21995_9_gram185_run32 := by decide +kernel

private theorem box21995_9_gram185_run : box21995_9_gram183_right.bind (run row21995Orientation.signs 42 0x9741946074ba97b8719460b240b19471b7419741b460946074ba97b840b17491b690b460946060b2b732713291b0b690b7207120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310) = box21995_9_gram185_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0x9741946074ba97b8719460b240b19471b7419741b460946074ba97b840b17491b690b460946060b2b732713291b0b690b7207120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310 box21995_9_gram185_run0_eq (box21995_9_gram185_run32_eq)

def box21995_9_gram185 : Tree 12 := .close 42 0x9741946074ba97b8719460b240b19471b7419741b460946074ba97b840b17491b690b460946060b2b732713291b0b690b7207120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310
private theorem box21995_9_gram185_checked : box21995_9_gram185.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram183_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram185_run (by decide +kernel)

def box21995_9_gram183 : Tree 12 := .split 2 0xb690b051 0 5 (191362525401392) box21995_9_gram184 box21995_9_gram185
private theorem box21995_9_gram183_checked : box21995_9_gram183.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram182_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram183_run box21995_9_gram183_left_eq box21995_9_gram183_right_eq box21995_9_gram184_checked box21995_9_gram185_checked

private def box21995_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram182_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_9_gram186_run0 : Option (Grid 12) := box21995_9_gram186_run0Rows.map Grid.ofRows
private theorem box21995_9_gram186_run0_eq : (box21995_9_gram182_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_9_gram186_run0 := by decide +kernel

private theorem box21995_9_gram186_run : box21995_9_gram182_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_9_gram186_run0 :=
  box21995_9_gram186_run0_eq

private def box21995_9_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram186_run0 0 0 0 5 (191362525401392) false).map Grid.toRows)
private def box21995_9_gram186_left : Option (Grid 12) := box21995_9_gram186_leftRows.map Grid.ofRows
private theorem box21995_9_gram186_left_eq : splitChild? row21995Orientation.signs box21995_9_gram186_run0 0 0 0 5 (191362525401392) false = box21995_9_gram186_left := by decide +kernel

private def box21995_9_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram186_run0 0 0 0 5 (191362525401392) true).map Grid.toRows)
private def box21995_9_gram186_right : Option (Grid 12) := box21995_9_gram186_rightRows.map Grid.ofRows
private theorem box21995_9_gram186_right_eq : splitChild? row21995Orientation.signs box21995_9_gram186_run0 0 0 0 5 (191362525401392) true = box21995_9_gram186_right := by decide +kernel

private def box21995_9_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram186_left.bind (run row21995Orientation.signs 32 0x978198719741946074ba71944091b460946074ba97b860b2b732409191b0b690b4909460b72071203210738598b39083b253805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram187_run0 : Option (Grid 12) := box21995_9_gram187_run0Rows.map Grid.ofRows
private theorem box21995_9_gram187_run0_eq : (box21995_9_gram186_left.bind (run row21995Orientation.signs 32 0x978198719741946074ba71944091b460946074ba97b860b2b732409191b0b690b4909460b72071203210738598b39083b253805360b27032b351b251b051325021505310)) = box21995_9_gram187_run0 := by decide +kernel

private def box21995_9_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram187_run0.bind (run row21995Orientation.signs 2 0x97819871))).map Grid.toRows)
private def box21995_9_gram187_run32 : Option (Grid 12) := box21995_9_gram187_run32Rows.map Grid.ofRows
private theorem box21995_9_gram187_run32_eq : (box21995_9_gram187_run0.bind (run row21995Orientation.signs 2 0x97819871)) = box21995_9_gram187_run32 := by decide +kernel

private theorem box21995_9_gram187_run : box21995_9_gram186_left.bind (run row21995Orientation.signs 34 0x978198719741946074ba71944091b460946074ba97b860b2b732409191b0b690b4909460b72071203210738598b39083b253805360b27032b351b251b051325021505310) = box21995_9_gram187_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x978198719741946074ba71944091b460946074ba97b860b2b732409191b0b690b4909460b72071203210738598b39083b253805360b27032b351b251b051325021505310 box21995_9_gram187_run0_eq (box21995_9_gram187_run32_eq)

def box21995_9_gram187 : Tree 12 := .close 34 0x978198719741946074ba71944091b460946074ba97b860b2b732409191b0b690b4909460b72071203210738598b39083b253805360b27032b351b251b051325021505310
private theorem box21995_9_gram187_checked : box21995_9_gram187.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram186_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram187_run (by decide +kernel)

private def box21995_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram186_right.bind (run row21995Orientation.signs 32 0x9074906440b197819471b4a0b460946074ba97b8a097b7a47194749140919741b460946074ba97b860b2b732409191b0b690b4909460b72071203210a0b9738598b385b390838053a0b260b271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram188_run0 : Option (Grid 12) := box21995_9_gram188_run0Rows.map Grid.ofRows
private theorem box21995_9_gram188_run0_eq : (box21995_9_gram186_right.bind (run row21995Orientation.signs 32 0x9074906440b197819471b4a0b460946074ba97b8a097b7a47194749140919741b460946074ba97b860b2b732409191b0b690b4909460b72071203210a0b9738598b385b390838053a0b260b271327032b351b251b051325021505310)) = box21995_9_gram188_run0 := by decide +kernel

private def box21995_9_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram188_run0.bind (run row21995Orientation.signs 14 0x9074906440b197819471b4a0b460946074ba97b8a097b7a471947491))).map Grid.toRows)
private def box21995_9_gram188_run32 : Option (Grid 12) := box21995_9_gram188_run32Rows.map Grid.ofRows
private theorem box21995_9_gram188_run32_eq : (box21995_9_gram188_run0.bind (run row21995Orientation.signs 14 0x9074906440b197819471b4a0b460946074ba97b8a097b7a471947491)) = box21995_9_gram188_run32 := by decide +kernel

private theorem box21995_9_gram188_run : box21995_9_gram186_right.bind (run row21995Orientation.signs 46 0x9074906440b197819471b4a0b460946074ba97b8a097b7a47194749140919741b460946074ba97b860b2b732409191b0b690b4909460b72071203210a0b9738598b385b390838053a0b260b271327032b351b251b051325021505310) = box21995_9_gram188_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0x9074906440b197819471b4a0b460946074ba97b8a097b7a47194749140919741b460946074ba97b860b2b732409191b0b690b4909460b72071203210a0b9738598b385b390838053a0b260b271327032b351b251b051325021505310 box21995_9_gram188_run0_eq (box21995_9_gram188_run32_eq)

def box21995_9_gram188 : Tree 12 := .close 46 0x9074906440b197819471b4a0b460946074ba97b8a097b7a47194749140919741b460946074ba97b860b2b732409191b0b690b4909460b72071203210a0b9738598b385b390838053a0b260b271327032b351b251b051325021505310
private theorem box21995_9_gram188_checked : box21995_9_gram188.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram186_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram188_run (by decide +kernel)

def box21995_9_gram186 : Tree 12 := .split 2 0xb690b051 0 5 (191362525401392) box21995_9_gram187 box21995_9_gram188
private theorem box21995_9_gram186_checked : box21995_9_gram186.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram182_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram186_run box21995_9_gram186_left_eq box21995_9_gram186_right_eq box21995_9_gram187_checked box21995_9_gram188_checked

def box21995_9_gram182 : Tree 12 := .split 0 0x0 1 11 (120594541778830) box21995_9_gram183 box21995_9_gram186
private theorem box21995_9_gram182_checked : box21995_9_gram182.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram181_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram182_run box21995_9_gram182_left_eq box21995_9_gram182_right_eq box21995_9_gram183_checked box21995_9_gram186_checked

private def box21995_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram181_right.bind (run row21995Orientation.signs 4 0x9083805332505310))).map Grid.toRows)
private def box21995_9_gram189_run0 : Option (Grid 12) := box21995_9_gram189_run0Rows.map Grid.ofRows
private theorem box21995_9_gram189_run0_eq : (box21995_9_gram181_right.bind (run row21995Orientation.signs 4 0x9083805332505310)) = box21995_9_gram189_run0 := by decide +kernel

private theorem box21995_9_gram189_run : box21995_9_gram181_right.bind (run row21995Orientation.signs 4 0x9083805332505310) = box21995_9_gram189_run0 :=
  box21995_9_gram189_run0_eq

private def box21995_9_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram189_run0 0 0 1 11 (120594541778830) false).map Grid.toRows)
private def box21995_9_gram189_left : Option (Grid 12) := box21995_9_gram189_leftRows.map Grid.ofRows
private theorem box21995_9_gram189_left_eq : splitChild? row21995Orientation.signs box21995_9_gram189_run0 0 0 1 11 (120594541778830) false = box21995_9_gram189_left := by decide +kernel

private def box21995_9_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram189_run0 0 0 1 11 (120594541778830) true).map Grid.toRows)
private def box21995_9_gram189_right : Option (Grid 12) := box21995_9_gram189_rightRows.map Grid.ofRows
private theorem box21995_9_gram189_right_eq : splitChild? row21995Orientation.signs box21995_9_gram189_run0 0 0 1 11 (120594541778830) true = box21995_9_gram189_right := by decide +kernel

private def box21995_9_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram189_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_9_gram190_run0 : Option (Grid 12) := box21995_9_gram190_run0Rows.map Grid.ofRows
private theorem box21995_9_gram190_run0_eq : (box21995_9_gram189_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_9_gram190_run0 := by decide +kernel

private theorem box21995_9_gram190_run : box21995_9_gram189_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_9_gram190_run0 :=
  box21995_9_gram190_run0_eq

private def box21995_9_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram190_run0 0 0 0 5 (202109003272358) false).map Grid.toRows)
private def box21995_9_gram190_left : Option (Grid 12) := box21995_9_gram190_leftRows.map Grid.ofRows
private theorem box21995_9_gram190_left_eq : splitChild? row21995Orientation.signs box21995_9_gram190_run0 0 0 0 5 (202109003272358) false = box21995_9_gram190_left := by decide +kernel

private def box21995_9_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram190_run0 0 0 0 5 (202109003272358) true).map Grid.toRows)
private def box21995_9_gram190_right : Option (Grid 12) := box21995_9_gram190_rightRows.map Grid.ofRows
private theorem box21995_9_gram190_right_eq : splitChild? row21995Orientation.signs box21995_9_gram190_run0 0 0 0 5 (202109003272358) true = box21995_9_gram190_right := by decide +kernel

private def box21995_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram190_left.bind (run row21995Orientation.signs 32 0x974174ba97b8b7a4719474919781b741b460946074ba7194b73240b19781b460946074ba97b8738560b2b7327532713240b1b690b46060b2409191b0b690946071203210738598b385b39083805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram191_run0 : Option (Grid 12) := box21995_9_gram191_run0Rows.map Grid.ofRows
private theorem box21995_9_gram191_run0_eq : (box21995_9_gram190_left.bind (run row21995Orientation.signs 32 0x974174ba97b8b7a4719474919781b741b460946074ba7194b73240b19781b460946074ba97b8738560b2b7327532713240b1b690b46060b2409191b0b690946071203210738598b385b39083805360b27032b351b251b051325021505310)) = box21995_9_gram191_run0 := by decide +kernel

private def box21995_9_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram191_run0.bind (run row21995Orientation.signs 15 0x974174ba97b8b7a4719474919781b741b460946074ba7194b73240b19781))).map Grid.toRows)
private def box21995_9_gram191_run32 : Option (Grid 12) := box21995_9_gram191_run32Rows.map Grid.ofRows
private theorem box21995_9_gram191_run32_eq : (box21995_9_gram191_run0.bind (run row21995Orientation.signs 15 0x974174ba97b8b7a4719474919781b741b460946074ba7194b73240b19781)) = box21995_9_gram191_run32 := by decide +kernel

private theorem box21995_9_gram191_run : box21995_9_gram190_left.bind (run row21995Orientation.signs 47 0x974174ba97b8b7a4719474919781b741b460946074ba7194b73240b19781b460946074ba97b8738560b2b7327532713240b1b690b46060b2409191b0b690946071203210738598b385b39083805360b27032b351b251b051325021505310) = box21995_9_gram191_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x974174ba97b8b7a4719474919781b741b460946074ba7194b73240b19781b460946074ba97b8738560b2b7327532713240b1b690b46060b2409191b0b690946071203210738598b385b39083805360b27032b351b251b051325021505310 box21995_9_gram191_run0_eq (box21995_9_gram191_run32_eq)

def box21995_9_gram191 : Tree 12 := .close 47 0x974174ba97b8b7a4719474919781b741b460946074ba7194b73240b19781b460946074ba97b8738560b2b7327532713240b1b690b46060b2409191b0b690946071203210738598b385b39083805360b27032b351b251b051325021505310
private theorem box21995_9_gram191_checked : box21995_9_gram191.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram190_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram191_run (by decide +kernel)

private def box21995_9_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram190_right.bind (run row21995Orientation.signs 32 0xa97197419721946074ba71ba97b8a194a164b7324091a690b4609460a0b260b292b091b061b0b690b72071203210a0b9738585b39083b253805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram192_run0 : Option (Grid 12) := box21995_9_gram192_run0Rows.map Grid.ofRows
private theorem box21995_9_gram192_run0_eq : (box21995_9_gram190_right.bind (run row21995Orientation.signs 32 0xa97197419721946074ba71ba97b8a194a164b7324091a690b4609460a0b260b292b091b061b0b690b72071203210a0b9738585b39083b253805360b27032b351b251b051325021505310)) = box21995_9_gram192_run0 := by decide +kernel

private def box21995_9_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram192_run0.bind (run row21995Orientation.signs 5 0xa97197419721946074ba))).map Grid.toRows)
private def box21995_9_gram192_run32 : Option (Grid 12) := box21995_9_gram192_run32Rows.map Grid.ofRows
private theorem box21995_9_gram192_run32_eq : (box21995_9_gram192_run0.bind (run row21995Orientation.signs 5 0xa97197419721946074ba)) = box21995_9_gram192_run32 := by decide +kernel

private theorem box21995_9_gram192_run : box21995_9_gram190_right.bind (run row21995Orientation.signs 37 0xa97197419721946074ba71ba97b8a194a164b7324091a690b4609460a0b260b292b091b061b0b690b72071203210a0b9738585b39083b253805360b27032b351b251b051325021505310) = box21995_9_gram192_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xa97197419721946074ba71ba97b8a194a164b7324091a690b4609460a0b260b292b091b061b0b690b72071203210a0b9738585b39083b253805360b27032b351b251b051325021505310 box21995_9_gram192_run0_eq (box21995_9_gram192_run32_eq)

def box21995_9_gram192 : Tree 12 := .close 37 0xa97197419721946074ba71ba97b8a194a164b7324091a690b4609460a0b260b292b091b061b0b690b72071203210a0b9738585b39083b253805360b27032b351b251b051325021505310
private theorem box21995_9_gram192_checked : box21995_9_gram192.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram190_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram192_run (by decide +kernel)

def box21995_9_gram190 : Tree 12 := .split 2 0xb690b051 0 5 (202109003272358) box21995_9_gram191 box21995_9_gram192
private theorem box21995_9_gram190_checked : box21995_9_gram190.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram189_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram190_run box21995_9_gram190_left_eq box21995_9_gram190_right_eq box21995_9_gram191_checked box21995_9_gram192_checked

private def box21995_9_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram189_right.bind (run row21995Orientation.signs 6 0xb69060b2b690b253b351b051))).map Grid.toRows)
private def box21995_9_gram193_run0 : Option (Grid 12) := box21995_9_gram193_run0Rows.map Grid.ofRows
private theorem box21995_9_gram193_run0_eq : (box21995_9_gram189_right.bind (run row21995Orientation.signs 6 0xb69060b2b690b253b351b051)) = box21995_9_gram193_run0 := by decide +kernel

private theorem box21995_9_gram193_run : box21995_9_gram189_right.bind (run row21995Orientation.signs 6 0xb69060b2b690b253b351b051) = box21995_9_gram193_run0 :=
  box21995_9_gram193_run0_eq

private def box21995_9_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram193_run0 0 0 0 5 (202109003272358) false).map Grid.toRows)
private def box21995_9_gram193_left : Option (Grid 12) := box21995_9_gram193_leftRows.map Grid.ofRows
private theorem box21995_9_gram193_left_eq : splitChild? row21995Orientation.signs box21995_9_gram193_run0 0 0 0 5 (202109003272358) false = box21995_9_gram193_left := by decide +kernel

private def box21995_9_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram193_run0 0 0 0 5 (202109003272358) true).map Grid.toRows)
private def box21995_9_gram193_right : Option (Grid 12) := box21995_9_gram193_rightRows.map Grid.ofRows
private theorem box21995_9_gram193_right_eq : splitChild? row21995Orientation.signs box21995_9_gram193_run0 0 0 0 5 (202109003272358) true = box21995_9_gram193_right := by decide +kernel

private def box21995_9_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram193_left.bind (run row21995Orientation.signs 32 0x97a474919781947197419721946074ba719492834091b460946074ba97b8825360b2b732409191b0b690b4909460b72071203210738585b39083805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram194_run0 : Option (Grid 12) := box21995_9_gram194_run0Rows.map Grid.ofRows
private theorem box21995_9_gram194_run0_eq : (box21995_9_gram193_left.bind (run row21995Orientation.signs 32 0x97a474919781947197419721946074ba719492834091b460946074ba97b8825360b2b732409191b0b690b4909460b72071203210738585b39083805360b27032b351b251b051325021505310)) = box21995_9_gram194_run0 := by decide +kernel

private def box21995_9_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram194_run0.bind (run row21995Orientation.signs 6 0x97a474919781947197419721))).map Grid.toRows)
private def box21995_9_gram194_run32 : Option (Grid 12) := box21995_9_gram194_run32Rows.map Grid.ofRows
private theorem box21995_9_gram194_run32_eq : (box21995_9_gram194_run0.bind (run row21995Orientation.signs 6 0x97a474919781947197419721)) = box21995_9_gram194_run32 := by decide +kernel

private theorem box21995_9_gram194_run : box21995_9_gram193_left.bind (run row21995Orientation.signs 38 0x97a474919781947197419721946074ba719492834091b460946074ba97b8825360b2b732409191b0b690b4909460b72071203210738585b39083805360b27032b351b251b051325021505310) = box21995_9_gram194_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x97a474919781947197419721946074ba719492834091b460946074ba97b8825360b2b732409191b0b690b4909460b72071203210738585b39083805360b27032b351b251b051325021505310 box21995_9_gram194_run0_eq (box21995_9_gram194_run32_eq)

def box21995_9_gram194 : Tree 12 := .close 38 0x97a474919781947197419721946074ba719492834091b460946074ba97b8825360b2b732409191b0b690b4909460b72071203210738585b39083805360b27032b351b251b051325021505310
private theorem box21995_9_gram194_checked : box21995_9_gram194.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram193_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram194_run (by decide +kernel)

private def box21995_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram193_right.bind (run row21995Orientation.signs 32 0x97a4749194719741946074ba71baa1b997b8a16461b260b2b7327132409191b0b690a690b4909460b7203210a0b9738598b385b39083b2538053a0b260b27032b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram195_run0 : Option (Grid 12) := box21995_9_gram195_run0Rows.map Grid.ofRows
private theorem box21995_9_gram195_run0_eq : (box21995_9_gram193_right.bind (run row21995Orientation.signs 32 0x97a4749194719741946074ba71baa1b997b8a16461b260b2b7327132409191b0b690a690b4909460b7203210a0b9738598b385b39083b2538053a0b260b27032b351b251b05121505310)) = box21995_9_gram195_run0 := by decide +kernel

private def box21995_9_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram195_run0.bind (run row21995Orientation.signs 5 0x97a47491947197419460))).map Grid.toRows)
private def box21995_9_gram195_run32 : Option (Grid 12) := box21995_9_gram195_run32Rows.map Grid.ofRows
private theorem box21995_9_gram195_run32_eq : (box21995_9_gram195_run0.bind (run row21995Orientation.signs 5 0x97a47491947197419460)) = box21995_9_gram195_run32 := by decide +kernel

private theorem box21995_9_gram195_run : box21995_9_gram193_right.bind (run row21995Orientation.signs 37 0x97a4749194719741946074ba71baa1b997b8a16461b260b2b7327132409191b0b690a690b4909460b7203210a0b9738598b385b39083b2538053a0b260b27032b351b251b05121505310) = box21995_9_gram195_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x97a4749194719741946074ba71baa1b997b8a16461b260b2b7327132409191b0b690a690b4909460b7203210a0b9738598b385b39083b2538053a0b260b27032b351b251b05121505310 box21995_9_gram195_run0_eq (box21995_9_gram195_run32_eq)

def box21995_9_gram195 : Tree 12 := .close 37 0x97a4749194719741946074ba71baa1b997b8a16461b260b2b7327132409191b0b690a690b4909460b7203210a0b9738598b385b39083b2538053a0b260b27032b351b251b05121505310
private theorem box21995_9_gram195_checked : box21995_9_gram195.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram193_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram195_run (by decide +kernel)

def box21995_9_gram193 : Tree 12 := .split 6 0xb69060b2b690b253b351b051 0 5 (202109003272358) box21995_9_gram194 box21995_9_gram195
private theorem box21995_9_gram193_checked : box21995_9_gram193.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram189_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram193_run box21995_9_gram193_left_eq box21995_9_gram193_right_eq box21995_9_gram194_checked box21995_9_gram195_checked

def box21995_9_gram189 : Tree 12 := .split 4 0x9083805332505310 1 11 (120594541778830) box21995_9_gram190 box21995_9_gram193
private theorem box21995_9_gram189_checked : box21995_9_gram189.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram181_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram189_run box21995_9_gram189_left_eq box21995_9_gram189_right_eq box21995_9_gram190_checked box21995_9_gram193_checked

def box21995_9_gram181 : Tree 12 := .split 2 0x98b3b351 0 5 (196735764336875) box21995_9_gram182 box21995_9_gram189
private theorem box21995_9_gram181_checked : box21995_9_gram181.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram180_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram181_run box21995_9_gram181_left_eq box21995_9_gram181_right_eq box21995_9_gram182_checked box21995_9_gram189_checked

private def box21995_9_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram180_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_9_gram196_run0 : Option (Grid 12) := box21995_9_gram196_run0Rows.map Grid.ofRows
private theorem box21995_9_gram196_run0_eq : (box21995_9_gram180_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_9_gram196_run0 := by decide +kernel

private theorem box21995_9_gram196_run : box21995_9_gram180_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_9_gram196_run0 :=
  box21995_9_gram196_run0_eq

private def box21995_9_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram196_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box21995_9_gram196_left : Option (Grid 12) := box21995_9_gram196_leftRows.map Grid.ofRows
private theorem box21995_9_gram196_left_eq : splitChild? row21995Orientation.signs box21995_9_gram196_run0 0 0 0 5 (196735764336875) false = box21995_9_gram196_left := by decide +kernel

private def box21995_9_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram196_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box21995_9_gram196_right : Option (Grid 12) := box21995_9_gram196_rightRows.map Grid.ofRows
private theorem box21995_9_gram196_right_eq : splitChild? row21995Orientation.signs box21995_9_gram196_run0 0 0 0 5 (196735764336875) true = box21995_9_gram196_right := by decide +kernel

private def box21995_9_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram196_left.bind (run row21995Orientation.signs 7 0x7120321073857032325021505310))).map Grid.toRows)
private def box21995_9_gram197_run0 : Option (Grid 12) := box21995_9_gram197_run0Rows.map Grid.ofRows
private theorem box21995_9_gram197_run0_eq : (box21995_9_gram196_left.bind (run row21995Orientation.signs 7 0x7120321073857032325021505310)) = box21995_9_gram197_run0 := by decide +kernel

private theorem box21995_9_gram197_run : box21995_9_gram196_left.bind (run row21995Orientation.signs 7 0x7120321073857032325021505310) = box21995_9_gram197_run0 :=
  box21995_9_gram197_run0_eq

private def box21995_9_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram197_run0 0 0 1 11 (132038910592585) false).map Grid.toRows)
private def box21995_9_gram197_left : Option (Grid 12) := box21995_9_gram197_leftRows.map Grid.ofRows
private theorem box21995_9_gram197_left_eq : splitChild? row21995Orientation.signs box21995_9_gram197_run0 0 0 1 11 (132038910592585) false = box21995_9_gram197_left := by decide +kernel

private def box21995_9_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram197_run0 0 0 1 11 (132038910592585) true).map Grid.toRows)
private def box21995_9_gram197_right : Option (Grid 12) := box21995_9_gram197_rightRows.map Grid.ofRows
private theorem box21995_9_gram197_right_eq : splitChild? row21995Orientation.signs box21995_9_gram197_run0 0 0 1 11 (132038910592585) true = box21995_9_gram197_right := by decide +kernel

private def box21995_9_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram197_left.bind (run row21995Orientation.signs 11 0x60b2b69060b2b69060b2b690b720b253b351b251b051))).map Grid.toRows)
private def box21995_9_gram198_run0 : Option (Grid 12) := box21995_9_gram198_run0Rows.map Grid.ofRows
private theorem box21995_9_gram198_run0_eq : (box21995_9_gram197_left.bind (run row21995Orientation.signs 11 0x60b2b69060b2b69060b2b690b720b253b351b251b051)) = box21995_9_gram198_run0 := by decide +kernel

private theorem box21995_9_gram198_run : box21995_9_gram197_left.bind (run row21995Orientation.signs 11 0x60b2b69060b2b69060b2b690b720b253b351b251b051) = box21995_9_gram198_run0 :=
  box21995_9_gram198_run0_eq

private def box21995_9_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram198_run0 0 0 0 5 (191362525401392) false).map Grid.toRows)
private def box21995_9_gram198_left : Option (Grid 12) := box21995_9_gram198_leftRows.map Grid.ofRows
private theorem box21995_9_gram198_left_eq : splitChild? row21995Orientation.signs box21995_9_gram198_run0 0 0 0 5 (191362525401392) false = box21995_9_gram198_left := by decide +kernel

private def box21995_9_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram198_run0 0 0 0 5 (191362525401392) true).map Grid.toRows)
private def box21995_9_gram198_right : Option (Grid 12) := box21995_9_gram198_rightRows.map Grid.ofRows
private theorem box21995_9_gram198_right_eq : splitChild? row21995Orientation.signs box21995_9_gram198_run0 0 0 0 5 (191362525401392) true = box21995_9_gram198_right := by decide +kernel

private def box21995_9_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram198_left.bind (run row21995Orientation.signs 32 0xa194a1749174a164716461b2764242b1769174919781a690b460946074baa197a097719460b2b732409191b061b0b690b49094607120321074baa0b997b8738598b39083b25380537053a0b260b2b732b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_9_gram199_run0 : Option (Grid 12) := box21995_9_gram199_run0Rows.map Grid.ofRows
private theorem box21995_9_gram199_run0_eq : (box21995_9_gram198_left.bind (run row21995Orientation.signs 32 0xa194a1749174a164716461b2764242b1769174919781a690b460946074baa197a097719460b2b732409191b061b0b690b49094607120321074baa0b997b8738598b39083b25380537053a0b260b2b732b351b251b051b460325021505310)) = box21995_9_gram199_run0 := by decide +kernel

private def box21995_9_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram199_run0.bind (run row21995Orientation.signs 15 0xa194a1749174a164716461b2764242b1769174919781a690b460946074ba))).map Grid.toRows)
private def box21995_9_gram199_run32 : Option (Grid 12) := box21995_9_gram199_run32Rows.map Grid.ofRows
private theorem box21995_9_gram199_run32_eq : (box21995_9_gram199_run0.bind (run row21995Orientation.signs 15 0xa194a1749174a164716461b2764242b1769174919781a690b460946074ba)) = box21995_9_gram199_run32 := by decide +kernel

private theorem box21995_9_gram199_run : box21995_9_gram198_left.bind (run row21995Orientation.signs 47 0xa194a1749174a164716461b2764242b1769174919781a690b460946074baa197a097719460b2b732409191b061b0b690b49094607120321074baa0b997b8738598b39083b25380537053a0b260b2b732b351b251b051b460325021505310) = box21995_9_gram199_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xa194a1749174a164716461b2764242b1769174919781a690b460946074baa197a097719460b2b732409191b061b0b690b49094607120321074baa0b997b8738598b39083b25380537053a0b260b2b732b351b251b051b460325021505310 box21995_9_gram199_run0_eq (box21995_9_gram199_run32_eq)

def box21995_9_gram199 : Tree 12 := .close 47 0xa194a1749174a164716461b2764242b1769174919781a690b460946074baa197a097719460b2b732409191b061b0b690b49094607120321074baa0b997b8738598b39083b25380537053a0b260b2b732b351b251b051b460325021505310
private theorem box21995_9_gram199_checked : box21995_9_gram199.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram198_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram199_run (by decide +kernel)

private def box21995_9_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram198_right.bind (run row21995Orientation.signs 32 0x97a4749194719741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b39083b2538053705360b2b732b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_9_gram200_run0 : Option (Grid 12) := box21995_9_gram200_run0Rows.map Grid.ofRows
private theorem box21995_9_gram200_run0_eq : (box21995_9_gram198_right.bind (run row21995Orientation.signs 32 0x97a4749194719741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b39083b2538053705360b2b732b351b251b051b460325021505310)) = box21995_9_gram200_run0 := by decide +kernel

private def box21995_9_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram200_run0.bind (run row21995Orientation.signs 3 0x97a474919471))).map Grid.toRows)
private def box21995_9_gram200_run32 : Option (Grid 12) := box21995_9_gram200_run32Rows.map Grid.ofRows
private theorem box21995_9_gram200_run32_eq : (box21995_9_gram200_run0.bind (run row21995Orientation.signs 3 0x97a474919471)) = box21995_9_gram200_run32 := by decide +kernel

private theorem box21995_9_gram200_run : box21995_9_gram198_right.bind (run row21995Orientation.signs 35 0x97a4749194719741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b39083b2538053705360b2b732b351b251b051b460325021505310) = box21995_9_gram200_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x97a4749194719741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b39083b2538053705360b2b732b351b251b051b460325021505310 box21995_9_gram200_run0_eq (box21995_9_gram200_run32_eq)

def box21995_9_gram200 : Tree 12 := .close 35 0x97a4749194719741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b39083b2538053705360b2b732b351b251b051b460325021505310
private theorem box21995_9_gram200_checked : box21995_9_gram200.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram198_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram200_run (by decide +kernel)

def box21995_9_gram198 : Tree 12 := .split 11 0x60b2b69060b2b69060b2b690b720b253b351b251b051 0 5 (191362525401392) box21995_9_gram199 box21995_9_gram200
private theorem box21995_9_gram198_checked : box21995_9_gram198.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram197_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram198_run box21995_9_gram198_left_eq box21995_9_gram198_right_eq box21995_9_gram199_checked box21995_9_gram200_checked

private def box21995_9_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram197_right.bind (run row21995Orientation.signs 32 0x74ba7194b690b460946074ba60b27491b690b46060b2b69060b2b732a0b1a091b690a1b997b898b3b253a0b260b2b732a2b191b0b6909460b720b310a1b9b253b351b051))).map Grid.toRows)
private def box21995_9_gram201_run0 : Option (Grid 12) := box21995_9_gram201_run0Rows.map Grid.ofRows
private theorem box21995_9_gram201_run0_eq : (box21995_9_gram197_right.bind (run row21995Orientation.signs 32 0x74ba7194b690b460946074ba60b27491b690b46060b2b69060b2b732a0b1a091b690a1b997b898b3b253a0b260b2b732a2b191b0b6909460b720b310a1b9b253b351b051)) = box21995_9_gram201_run0 := by decide +kernel

private def box21995_9_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram201_run0.bind (run row21995Orientation.signs 2 0x74ba7194))).map Grid.toRows)
private def box21995_9_gram201_run32 : Option (Grid 12) := box21995_9_gram201_run32Rows.map Grid.ofRows
private theorem box21995_9_gram201_run32_eq : (box21995_9_gram201_run0.bind (run row21995Orientation.signs 2 0x74ba7194)) = box21995_9_gram201_run32 := by decide +kernel

private theorem box21995_9_gram201_run : box21995_9_gram197_right.bind (run row21995Orientation.signs 34 0x74ba7194b690b460946074ba60b27491b690b46060b2b69060b2b732a0b1a091b690a1b997b898b3b253a0b260b2b732a2b191b0b6909460b720b310a1b9b253b351b051) = box21995_9_gram201_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x74ba7194b690b460946074ba60b27491b690b46060b2b69060b2b732a0b1a091b690a1b997b898b3b253a0b260b2b732a2b191b0b6909460b720b310a1b9b253b351b051 box21995_9_gram201_run0_eq (box21995_9_gram201_run32_eq)

private def box21995_9_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram201_run32 0 0 0 5 (191362525401392) false).map Grid.toRows)
private def box21995_9_gram201_left : Option (Grid 12) := box21995_9_gram201_leftRows.map Grid.ofRows
private theorem box21995_9_gram201_left_eq : splitChild? row21995Orientation.signs box21995_9_gram201_run32 0 0 0 5 (191362525401392) false = box21995_9_gram201_left := by decide +kernel

private def box21995_9_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram201_run32 0 0 0 5 (191362525401392) true).map Grid.toRows)
private def box21995_9_gram201_right : Option (Grid 12) := box21995_9_gram201_rightRows.map Grid.ofRows
private theorem box21995_9_gram201_right_eq : splitChild? row21995Orientation.signs box21995_9_gram201_run32 0 0 0 5 (191362525401392) true = box21995_9_gram201_right := by decide +kernel

private def box21995_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram201_left.bind (run row21995Orientation.signs 29 0xa197a1947194a16494719741a6b091b061b0b6909460712074ba97b8a097719498b390838053705360b2b7329781b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram202_run0 : Option (Grid 12) := box21995_9_gram202_run0Rows.map Grid.ofRows
private theorem box21995_9_gram202_run0_eq : (box21995_9_gram201_left.bind (run row21995Orientation.signs 29 0xa197a1947194a16494719741a6b091b061b0b6909460712074ba97b8a097719498b390838053705360b2b7329781b351b251b051325021505310)) = box21995_9_gram202_run0 := by decide +kernel

private theorem box21995_9_gram202_run : box21995_9_gram201_left.bind (run row21995Orientation.signs 29 0xa197a1947194a16494719741a6b091b061b0b6909460712074ba97b8a097719498b390838053705360b2b7329781b351b251b051325021505310) = box21995_9_gram202_run0 :=
  box21995_9_gram202_run0_eq

def box21995_9_gram202 : Tree 12 := .close 29 0xa197a1947194a16494719741a6b091b061b0b6909460712074ba97b8a097719498b390838053705360b2b7329781b351b251b051325021505310
private theorem box21995_9_gram202_checked : box21995_9_gram202.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram201_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram202_run (by decide +kernel)

private def box21995_9_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram201_right.bind (run row21995Orientation.signs 32 0xa19797a471a4a194a164749197819471974191b061b0b690a6909460712074ba97b8719498b39083805360b2b73270919781b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_9_gram203_run0 : Option (Grid 12) := box21995_9_gram203_run0Rows.map Grid.ofRows
private theorem box21995_9_gram203_run0_eq : (box21995_9_gram201_right.bind (run row21995Orientation.signs 32 0xa19797a471a4a194a164749197819471974191b061b0b690a6909460712074ba97b8719498b39083805360b2b73270919781b351b251b051b460325021505310)) = box21995_9_gram203_run0 := by decide +kernel

private theorem box21995_9_gram203_run : box21995_9_gram201_right.bind (run row21995Orientation.signs 32 0xa19797a471a4a194a164749197819471974191b061b0b690a6909460712074ba97b8719498b39083805360b2b73270919781b351b251b051b460325021505310) = box21995_9_gram203_run0 :=
  box21995_9_gram203_run0_eq

def box21995_9_gram203 : Tree 12 := .close 32 0xa19797a471a4a194a164749197819471974191b061b0b690a6909460712074ba97b8719498b39083805360b2b73270919781b351b251b051b460325021505310
private theorem box21995_9_gram203_checked : box21995_9_gram203.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram201_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram203_run (by decide +kernel)

def box21995_9_gram201 : Tree 12 := .split 34 0x74ba7194b690b460946074ba60b27491b690b46060b2b69060b2b732a0b1a091b690a1b997b898b3b253a0b260b2b732a2b191b0b6909460b720b310a1b9b253b351b051 0 5 (191362525401392) box21995_9_gram202 box21995_9_gram203
private theorem box21995_9_gram201_checked : box21995_9_gram201.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram197_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram201_run box21995_9_gram201_left_eq box21995_9_gram201_right_eq box21995_9_gram202_checked box21995_9_gram203_checked

def box21995_9_gram197 : Tree 12 := .split 7 0x7120321073857032325021505310 1 11 (132038910592585) box21995_9_gram198 box21995_9_gram201
private theorem box21995_9_gram197_checked : box21995_9_gram197.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram196_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram197_run box21995_9_gram197_left_eq box21995_9_gram197_right_eq box21995_9_gram198_checked box21995_9_gram201_checked

private def box21995_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram196_right.bind (run row21995Orientation.signs 22 0x71203210215360b27032b6903210b253215360b2b690321073859083b25321538053b351b051325021505310))).map Grid.toRows)
private def box21995_9_gram204_run0 : Option (Grid 12) := box21995_9_gram204_run0Rows.map Grid.ofRows
private theorem box21995_9_gram204_run0_eq : (box21995_9_gram196_right.bind (run row21995Orientation.signs 22 0x71203210215360b27032b6903210b253215360b2b690321073859083b25321538053b351b051325021505310)) = box21995_9_gram204_run0 := by decide +kernel

private theorem box21995_9_gram204_run : box21995_9_gram196_right.bind (run row21995Orientation.signs 22 0x71203210215360b27032b6903210b253215360b2b690321073859083b25321538053b351b051325021505310) = box21995_9_gram204_run0 :=
  box21995_9_gram204_run0_eq

private def box21995_9_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram204_run0 0 0 1 11 (132038910592585) false).map Grid.toRows)
private def box21995_9_gram204_left : Option (Grid 12) := box21995_9_gram204_leftRows.map Grid.ofRows
private theorem box21995_9_gram204_left_eq : splitChild? row21995Orientation.signs box21995_9_gram204_run0 0 0 1 11 (132038910592585) false = box21995_9_gram204_left := by decide +kernel

private def box21995_9_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram204_run0 0 0 1 11 (132038910592585) true).map Grid.toRows)
private def box21995_9_gram204_right : Option (Grid 12) := box21995_9_gram204_rightRows.map Grid.ofRows
private theorem box21995_9_gram204_right_eq : splitChild? row21995Orientation.signs box21995_9_gram204_run0 0 0 1 11 (132038910592585) true = box21995_9_gram204_right := by decide +kernel

private def box21995_9_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram204_left.bind (run row21995Orientation.signs 32 0x719470919781946074ba719440919781b460946071944091978174ba71949781b460946074ba719460b240919781b690b460946074ba719460b274914091b690b460946074ba60b24091b690b460946060b24091b6909460a1b997b860b2409191b0b6909460b720a0b998b3b753b25360b2b351b251b051))).map Grid.toRows)
private def box21995_9_gram205_run0 : Option (Grid 12) := box21995_9_gram205_run0Rows.map Grid.ofRows
private theorem box21995_9_gram205_run0_eq : (box21995_9_gram204_left.bind (run row21995Orientation.signs 32 0x719470919781946074ba719440919781b460946071944091978174ba71949781b460946074ba719460b240919781b690b460946074ba719460b274914091b690b460946074ba60b24091b690b460946060b24091b6909460a1b997b860b2409191b0b6909460b720a0b998b3b753b25360b2b351b251b051)) = box21995_9_gram205_run0 := by decide +kernel

private def box21995_9_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram205_run0.bind (run row21995Orientation.signs 28 0x719470919781946074ba719440919781b460946071944091978174ba71949781b460946074ba719460b240919781b690b460946074ba7194))).map Grid.toRows)
private def box21995_9_gram205_run32 : Option (Grid 12) := box21995_9_gram205_run32Rows.map Grid.ofRows
private theorem box21995_9_gram205_run32_eq : (box21995_9_gram205_run0.bind (run row21995Orientation.signs 28 0x719470919781946074ba719440919781b460946071944091978174ba71949781b460946074ba719460b240919781b690b460946074ba7194)) = box21995_9_gram205_run32 := by decide +kernel

private theorem box21995_9_gram205_run : box21995_9_gram204_left.bind (run row21995Orientation.signs 60 0x719470919781946074ba719440919781b460946071944091978174ba71949781b460946074ba719460b240919781b690b460946074ba719460b274914091b690b460946074ba60b24091b690b460946060b24091b6909460a1b997b860b2409191b0b6909460b720a0b998b3b753b25360b2b351b251b051) = box21995_9_gram205_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x719470919781946074ba719440919781b460946071944091978174ba71949781b460946074ba719460b240919781b690b460946074ba719460b274914091b690b460946074ba60b24091b690b460946060b24091b6909460a1b997b860b2409191b0b6909460b720a0b998b3b753b25360b2b351b251b051 box21995_9_gram205_run0_eq (box21995_9_gram205_run32_eq)

private def box21995_9_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram205_run32 0 0 0 5 (202109003272358) false).map Grid.toRows)
private def box21995_9_gram205_left : Option (Grid 12) := box21995_9_gram205_leftRows.map Grid.ofRows
private theorem box21995_9_gram205_left_eq : splitChild? row21995Orientation.signs box21995_9_gram205_run32 0 0 0 5 (202109003272358) false = box21995_9_gram205_left := by decide +kernel

private def box21995_9_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram205_run32 0 0 0 5 (202109003272358) true).map Grid.toRows)
private def box21995_9_gram205_right : Option (Grid 12) := box21995_9_gram205_rightRows.map Grid.ofRows
private theorem box21995_9_gram205_right_eq : splitChild? row21995Orientation.signs box21995_9_gram205_run32 0 0 0 5 (202109003272358) true = box21995_9_gram205_right := by decide +kernel

private def box21995_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram205_left.bind (run row21995Orientation.signs 24 0x91a7a1947194a164974191b061b0b690a6909460712074baa0979083805360b2b732b351b251b0517021325021505310))).map Grid.toRows)
private def box21995_9_gram206_run0 : Option (Grid 12) := box21995_9_gram206_run0Rows.map Grid.ofRows
private theorem box21995_9_gram206_run0_eq : (box21995_9_gram205_left.bind (run row21995Orientation.signs 24 0x91a7a1947194a164974191b061b0b690a6909460712074baa0979083805360b2b732b351b251b0517021325021505310)) = box21995_9_gram206_run0 := by decide +kernel

private theorem box21995_9_gram206_run : box21995_9_gram205_left.bind (run row21995Orientation.signs 24 0x91a7a1947194a164974191b061b0b690a6909460712074baa0979083805360b2b732b351b251b0517021325021505310) = box21995_9_gram206_run0 :=
  box21995_9_gram206_run0_eq

def box21995_9_gram206 : Tree 12 := .close 24 0x91a7a1947194a164974191b061b0b690a6909460712074baa0979083805360b2b732b351b251b0517021325021505310
private theorem box21995_9_gram206_checked : box21995_9_gram206.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram205_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram206_run (by decide +kernel)

private def box21995_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram205_right.bind (run row21995Orientation.signs 21 0xa09797a4a0947491a0914091974191b09460712074baa0979083b753805360b2b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram207_run0 : Option (Grid 12) := box21995_9_gram207_run0Rows.map Grid.ofRows
private theorem box21995_9_gram207_run0_eq : (box21995_9_gram205_right.bind (run row21995Orientation.signs 21 0xa09797a4a0947491a0914091974191b09460712074baa0979083b753805360b2b351b251b05121505310)) = box21995_9_gram207_run0 := by decide +kernel

private theorem box21995_9_gram207_run : box21995_9_gram205_right.bind (run row21995Orientation.signs 21 0xa09797a4a0947491a0914091974191b09460712074baa0979083b753805360b2b351b251b05121505310) = box21995_9_gram207_run0 :=
  box21995_9_gram207_run0_eq

def box21995_9_gram207 : Tree 12 := .close 21 0xa09797a4a0947491a0914091974191b09460712074baa0979083b753805360b2b351b251b05121505310
private theorem box21995_9_gram207_checked : box21995_9_gram207.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram205_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram207_run (by decide +kernel)

def box21995_9_gram205 : Tree 12 := .split 60 0x719470919781946074ba719440919781b460946071944091978174ba71949781b460946074ba719460b240919781b690b460946074ba719460b274914091b690b460946074ba60b24091b690b460946060b24091b6909460a1b997b860b2409191b0b6909460b720a0b998b3b753b25360b2b351b251b051 0 5 (202109003272358) box21995_9_gram206 box21995_9_gram207
private theorem box21995_9_gram205_checked : box21995_9_gram205.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram204_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram205_run box21995_9_gram205_left_eq box21995_9_gram205_right_eq box21995_9_gram206_checked box21995_9_gram207_checked

private def box21995_9_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram204_right.bind (run row21995Orientation.signs 32 0x941040a994a790a7a09797a4a0947491a091409197819741946074baa0977194709460b240919781b690b460946074ba719460b24091b690b460946074baa1b997b860b2b732409191b0b690b4609460b72098b3b25360b2b351b051b690))).map Grid.toRows)
private def box21995_9_gram208_run0 : Option (Grid 12) := box21995_9_gram208_run0Rows.map Grid.ofRows
private theorem box21995_9_gram208_run0_eq : (box21995_9_gram204_right.bind (run row21995Orientation.signs 32 0x941040a994a790a7a09797a4a0947491a091409197819741946074baa0977194709460b240919781b690b460946074ba719460b24091b690b460946074baa1b997b860b2b732409191b0b690b4609460b72098b3b25360b2b351b051b690)) = box21995_9_gram208_run0 := by decide +kernel

private def box21995_9_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram208_run0.bind (run row21995Orientation.signs 15 0x941040a994a790a7a09797a4a0947491a091409197819741946074baa097))).map Grid.toRows)
private def box21995_9_gram208_run32 : Option (Grid 12) := box21995_9_gram208_run32Rows.map Grid.ofRows
private theorem box21995_9_gram208_run32_eq : (box21995_9_gram208_run0.bind (run row21995Orientation.signs 15 0x941040a994a790a7a09797a4a0947491a091409197819741946074baa097)) = box21995_9_gram208_run32 := by decide +kernel

private theorem box21995_9_gram208_run : box21995_9_gram204_right.bind (run row21995Orientation.signs 47 0x941040a994a790a7a09797a4a0947491a091409197819741946074baa0977194709460b240919781b690b460946074ba719460b24091b690b460946074baa1b997b860b2b732409191b0b690b4609460b72098b3b25360b2b351b051b690) = box21995_9_gram208_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x941040a994a790a7a09797a4a0947491a091409197819741946074baa0977194709460b240919781b690b460946074ba719460b24091b690b460946074baa1b997b860b2b732409191b0b690b4609460b72098b3b25360b2b351b051b690 box21995_9_gram208_run0_eq (box21995_9_gram208_run32_eq)

def box21995_9_gram208 : Tree 12 := .close 47 0x941040a994a790a7a09797a4a0947491a091409197819741946074baa0977194709460b240919781b690b460946074ba719460b24091b690b460946074baa1b997b860b2b732409191b0b690b4609460b72098b3b25360b2b351b051b690
private theorem box21995_9_gram208_checked : box21995_9_gram208.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram204_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram208_run (by decide +kernel)

def box21995_9_gram204 : Tree 12 := .split 22 0x71203210215360b27032b6903210b253215360b2b690321073859083b25321538053b351b051325021505310 1 11 (132038910592585) box21995_9_gram205 box21995_9_gram208
private theorem box21995_9_gram204_checked : box21995_9_gram204.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram196_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram204_run box21995_9_gram204_left_eq box21995_9_gram204_right_eq box21995_9_gram205_checked box21995_9_gram208_checked

def box21995_9_gram196 : Tree 12 := .split 1 0x98b1 0 5 (196735764336875) box21995_9_gram197 box21995_9_gram204
private theorem box21995_9_gram196_checked : box21995_9_gram196.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram180_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram196_run box21995_9_gram196_left_eq box21995_9_gram196_right_eq box21995_9_gram197_checked box21995_9_gram204_checked

def box21995_9_gram180 : Tree 12 := .split 1 0x5310 1 11 (126316726185708) box21995_9_gram181 box21995_9_gram196
theorem box21995_9_gram180_checked : box21995_9_gram180.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram162_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram180_run box21995_9_gram180_left_eq box21995_9_gram180_right_eq box21995_9_gram181_checked box21995_9_gram196_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
