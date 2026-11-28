module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

/-! # Gram checks for row 14881 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_15_gram101_run : box14881_15_gram87_right.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram87_right :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram87_right

private def box14881_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram87_right 0 0 3 11 (-76555525134537) false).map Grid.toRows)
private def box14881_15_gram101_left : Option (Grid 12) := box14881_15_gram101_leftRows.map Grid.ofRows
private theorem box14881_15_gram101_left_eq : splitChild? row14881Orientation.signs box14881_15_gram87_right 0 0 3 11 (-76555525134537) false = box14881_15_gram101_left := by decide +kernel

private def box14881_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram87_right 0 0 3 11 (-76555525134537) true).map Grid.toRows)
private def box14881_15_gram101_right : Option (Grid 12) := box14881_15_gram101_rightRows.map Grid.ofRows
private theorem box14881_15_gram101_right_eq : splitChild? row14881Orientation.signs box14881_15_gram87_right 0 0 3 11 (-76555525134537) true = box14881_15_gram101_right := by decide +kernel

private def box14881_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram101_left.bind (run row14881Orientation.signs 32 0x42a6a2969276a295927596a4a5647264426364536543653264a996b794a6b67596756375b6536453653242b132b0213064a996b7b67596756375b253653232b072956375b253659292b032b0b25342b032b096b794b76397b295b67595b375b374b354b397837453658274b192b053b8a59886b7b697b295928587b395b375b354b392b3b98343b1b031))).map Grid.toRows)
private def box14881_15_gram102_run0 : Option (Grid 12) := box14881_15_gram102_run0Rows.map Grid.ofRows
private theorem box14881_15_gram102_run0_eq : (box14881_15_gram101_left.bind (run row14881Orientation.signs 32 0x42a6a2969276a295927596a4a5647264426364536543653264a996b794a6b67596756375b6536453653242b132b0213064a996b7b67596756375b253653232b072956375b253659292b032b0b25342b032b096b794b76397b295b67595b375b374b354b397837453658274b192b053b8a59886b7b697b295928587b395b375b354b392b3b98343b1b031)) = box14881_15_gram102_run0 := by decide +kernel

private def box14881_15_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram102_run0.bind (run row14881Orientation.signs 32 0x42a6a2969276a295927596a4a5647264426364536543653264a996b794a6b67596756375b6536453653242b132b0213064a996b7b67596756375b253653232b072956375b253659292b0))).map Grid.toRows)
private def box14881_15_gram102_run32 : Option (Grid 12) := box14881_15_gram102_run32Rows.map Grid.ofRows
private theorem box14881_15_gram102_run32_eq : (box14881_15_gram102_run0.bind (run row14881Orientation.signs 32 0x42a6a2969276a295927596a4a5647264426364536543653264a996b794a6b67596756375b6536453653242b132b0213064a996b7b67596756375b253653232b072956375b253659292b0)) = box14881_15_gram102_run32 := by decide +kernel

private def box14881_15_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram102_run32.bind (run row14881Orientation.signs 5 0x42a6a2969276a2959275))).map Grid.toRows)
private def box14881_15_gram102_run64 : Option (Grid 12) := box14881_15_gram102_run64Rows.map Grid.ofRows
private theorem box14881_15_gram102_run64_eq : (box14881_15_gram102_run32.bind (run row14881Orientation.signs 5 0x42a6a2969276a2959275)) = box14881_15_gram102_run64 := by decide +kernel

private theorem box14881_15_gram102_run : box14881_15_gram101_left.bind (run row14881Orientation.signs 69 0x42a6a2969276a295927596a4a5647264426364536543653264a996b794a6b67596756375b6536453653242b132b0213064a996b7b67596756375b253653232b072956375b253659292b032b0b25342b032b096b794b76397b295b67595b375b374b354b397837453658274b192b053b8a59886b7b697b295928587b395b375b354b392b3b98343b1b031) = box14881_15_gram102_run64 :=
  run_from_eq row14881Orientation.signs 32 37 0x42a6a2969276a295927596a4a5647264426364536543653264a996b794a6b67596756375b6536453653242b132b0213064a996b7b67596756375b253653232b072956375b253659292b032b0b25342b032b096b794b76397b295b67595b375b374b354b397837453658274b192b053b8a59886b7b697b295928587b395b375b354b392b3b98343b1b031 box14881_15_gram102_run0_eq (run_from_eq row14881Orientation.signs 32 5 0x42a6a2969276a295927596a4a5647264426364536543653264a996b794a6b67596756375b6536453653242b132b0213064a996b7b67596756375b253653232b072956375b253659292b0 box14881_15_gram102_run32_eq (box14881_15_gram102_run64_eq))

def box14881_15_gram102 : Tree 12 := .close 69 0x42a6a2969276a295927596a4a5647264426364536543653264a996b794a6b67596756375b6536453653242b132b0213064a996b7b67596756375b253653232b072956375b253659292b032b0b25342b032b096b794b76397b295b67595b375b374b354b397837453658274b192b053b8a59886b7b697b295928587b395b375b354b392b3b98343b1b031
private theorem box14881_15_gram102_checked : box14881_15_gram102.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram101_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram102_run (by decide +kernel)

private def box14881_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram101_right.bind (run row14881Orientation.signs 32 0x63b7b6756375b253653263b7b6756375653232b063b7b6756375b253653232b063b7b6756375b253653263b7b6756375653232b063b7b675637565326375653263b7b6756375b253659292b032b0b25342b032b096b794b7b295b675745392b0b29595b354b39783657392b075b853b853b76397b295928597b387b395b392b3b983b97343b1b031))).map Grid.toRows)
private def box14881_15_gram103_run0 : Option (Grid 12) := box14881_15_gram103_run0Rows.map Grid.ofRows
private theorem box14881_15_gram103_run0_eq : (box14881_15_gram101_right.bind (run row14881Orientation.signs 32 0x63b7b6756375b253653263b7b6756375653232b063b7b6756375b253653232b063b7b6756375b253653263b7b6756375653232b063b7b675637565326375653263b7b6756375b253659292b032b0b25342b032b096b794b7b295b675745392b0b29595b354b39783657392b075b853b853b76397b295928597b387b395b392b3b983b97343b1b031)) = box14881_15_gram103_run0 := by decide +kernel

private def box14881_15_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram103_run0.bind (run row14881Orientation.signs 32 0x63b7b6756375b253653263b7b6756375653232b063b7b6756375b253653232b063b7b6756375b253653263b7b6756375653232b063b7b675637565326375653263b7b6756375b253))).map Grid.toRows)
private def box14881_15_gram103_run32 : Option (Grid 12) := box14881_15_gram103_run32Rows.map Grid.ofRows
private theorem box14881_15_gram103_run32_eq : (box14881_15_gram103_run0.bind (run row14881Orientation.signs 32 0x63b7b6756375b253653263b7b6756375653232b063b7b6756375b253653232b063b7b6756375b253653263b7b6756375653232b063b7b675637565326375653263b7b6756375b253)) = box14881_15_gram103_run32 := by decide +kernel

private def box14881_15_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram103_run32.bind (run row14881Orientation.signs 4 0x63b7b6756375b253))).map Grid.toRows)
private def box14881_15_gram103_run64 : Option (Grid 12) := box14881_15_gram103_run64Rows.map Grid.ofRows
private theorem box14881_15_gram103_run64_eq : (box14881_15_gram103_run32.bind (run row14881Orientation.signs 4 0x63b7b6756375b253)) = box14881_15_gram103_run64 := by decide +kernel

private theorem box14881_15_gram103_run : box14881_15_gram101_right.bind (run row14881Orientation.signs 68 0x63b7b6756375b253653263b7b6756375653232b063b7b6756375b253653232b063b7b6756375b253653263b7b6756375653232b063b7b675637565326375653263b7b6756375b253659292b032b0b25342b032b096b794b7b295b675745392b0b29595b354b39783657392b075b853b853b76397b295928597b387b395b392b3b983b97343b1b031) = box14881_15_gram103_run64 :=
  run_from_eq row14881Orientation.signs 32 36 0x63b7b6756375b253653263b7b6756375653232b063b7b6756375b253653232b063b7b6756375b253653263b7b6756375653232b063b7b675637565326375653263b7b6756375b253659292b032b0b25342b032b096b794b7b295b675745392b0b29595b354b39783657392b075b853b853b76397b295928597b387b395b392b3b983b97343b1b031 box14881_15_gram103_run0_eq (run_from_eq row14881Orientation.signs 32 4 0x63b7b6756375b253653263b7b6756375653232b063b7b6756375b253653232b063b7b6756375b253653263b7b6756375653232b063b7b675637565326375653263b7b6756375b253 box14881_15_gram103_run32_eq (box14881_15_gram103_run64_eq))

private def box14881_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram103_run64 0 0 1 11 (119712824462383) false).map Grid.toRows)
private def box14881_15_gram103_left : Option (Grid 12) := box14881_15_gram103_leftRows.map Grid.ofRows
private theorem box14881_15_gram103_left_eq : splitChild? row14881Orientation.signs box14881_15_gram103_run64 0 0 1 11 (119712824462383) false = box14881_15_gram103_left := by decide +kernel

private def box14881_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram103_run64 0 0 1 11 (119712824462383) true).map Grid.toRows)
private def box14881_15_gram103_right : Option (Grid 12) := box14881_15_gram103_rightRows.map Grid.ofRows
private theorem box14881_15_gram103_right_eq : splitChild? row14881Orientation.signs box14881_15_gram103_run64 0 0 1 11 (119712824462383) true = box14881_15_gram103_right := by decide +kernel

private def box14881_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram103_left.bind (run row14881Orientation.signs 32 0xb53232b1b2412130321042b994a642762176729561b46453653232b06180213064a996b763b794a6b6756375b6536453b2536532608192b032b064a996b786b763b794a6b675637561b4b65374536453b253653232b064a996b763b7b675637594b354b3b653b253653274b143b1b03132b0))).map Grid.toRows)
private def box14881_15_gram104_run0 : Option (Grid 12) := box14881_15_gram104_run0Rows.map Grid.ofRows
private theorem box14881_15_gram104_run0_eq : (box14881_15_gram103_left.bind (run row14881Orientation.signs 32 0xb53232b1b2412130321042b994a642762176729561b46453653232b06180213064a996b763b794a6b6756375b6536453b2536532608192b032b064a996b786b763b794a6b675637561b4b65374536453b253653232b064a996b763b7b675637594b354b3b653b253653274b143b1b03132b0)) = box14881_15_gram104_run0 := by decide +kernel

private def box14881_15_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram104_run0.bind (run row14881Orientation.signs 25 0xb53232b1b2412130321042b994a642762176729561b46453653232b06180213064a996b763b794a6b6756375b6536453b253))).map Grid.toRows)
private def box14881_15_gram104_run32 : Option (Grid 12) := box14881_15_gram104_run32Rows.map Grid.ofRows
private theorem box14881_15_gram104_run32_eq : (box14881_15_gram104_run0.bind (run row14881Orientation.signs 25 0xb53232b1b2412130321042b994a642762176729561b46453653232b06180213064a996b763b794a6b6756375b6536453b253)) = box14881_15_gram104_run32 := by decide +kernel

private theorem box14881_15_gram104_run : box14881_15_gram103_left.bind (run row14881Orientation.signs 57 0xb53232b1b2412130321042b994a642762176729561b46453653232b06180213064a996b763b794a6b6756375b6536453b2536532608192b032b064a996b786b763b794a6b675637561b4b65374536453b253653232b064a996b763b7b675637594b354b3b653b253653274b143b1b03132b0) = box14881_15_gram104_run32 :=
  run_from_eq row14881Orientation.signs 32 25 0xb53232b1b2412130321042b994a642762176729561b46453653232b06180213064a996b763b794a6b6756375b6536453b2536532608192b032b064a996b786b763b794a6b675637561b4b65374536453b253653232b064a996b763b7b675637594b354b3b653b253653274b143b1b03132b0 box14881_15_gram104_run0_eq (box14881_15_gram104_run32_eq)

def box14881_15_gram104 : Tree 12 := .close 57 0xb53232b1b2412130321042b994a642762176729561b46453653232b06180213064a996b763b794a6b6756375b6536453b2536532608192b032b064a996b786b763b794a6b675637561b4b65374536453b253653232b064a996b763b7b675637594b354b3b653b253653274b143b1b03132b0
private theorem box14881_15_gram104_checked : box14881_15_gram104.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram104_run (by decide +kernel)

private def box14881_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram103_right.bind (run row14881Orientation.signs 28 0x70437462436242b1213064a996b794b794a642767295b675967574b3b65374536453b253653274b132b064a996b794b354b3b65343b1b031))).map Grid.toRows)
private def box14881_15_gram105_run0 : Option (Grid 12) := box14881_15_gram105_run0Rows.map Grid.ofRows
private theorem box14881_15_gram105_run0_eq : (box14881_15_gram103_right.bind (run row14881Orientation.signs 28 0x70437462436242b1213064a996b794b794a642767295b675967574b3b65374536453b253653274b132b064a996b794b354b3b65343b1b031)) = box14881_15_gram105_run0 := by decide +kernel

private theorem box14881_15_gram105_run : box14881_15_gram103_right.bind (run row14881Orientation.signs 28 0x70437462436242b1213064a996b794b794a642767295b675967574b3b65374536453b253653274b132b064a996b794b354b3b65343b1b031) = box14881_15_gram105_run0 :=
  box14881_15_gram105_run0_eq

def box14881_15_gram105 : Tree 12 := .close 28 0x70437462436242b1213064a996b794b794a642767295b675967574b3b65374536453b253653274b132b064a996b794b354b3b65343b1b031
private theorem box14881_15_gram105_checked : box14881_15_gram105.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram105_run (by decide +kernel)

def box14881_15_gram103 : Tree 12 := .split 68 0x63b7b6756375b253653263b7b6756375653232b063b7b6756375b253653232b063b7b6756375b253653263b7b6756375653232b063b7b675637565326375653263b7b6756375b253659292b032b0b25342b032b096b794b7b295b675745392b0b29595b354b39783657392b075b853b853b76397b295928597b387b395b392b3b983b97343b1b031 1 11 (119712824462383) box14881_15_gram104 box14881_15_gram105
private theorem box14881_15_gram103_checked : box14881_15_gram103.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram101_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram103_run box14881_15_gram103_left_eq box14881_15_gram103_right_eq box14881_15_gram104_checked box14881_15_gram105_checked

def box14881_15_gram101 : Tree 12 := .split 0 0x0 3 11 (-76555525134537) box14881_15_gram102 box14881_15_gram103
theorem box14881_15_gram101_checked : box14881_15_gram101.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram101_run box14881_15_gram101_left_eq box14881_15_gram101_right_eq box14881_15_gram102_checked box14881_15_gram103_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
