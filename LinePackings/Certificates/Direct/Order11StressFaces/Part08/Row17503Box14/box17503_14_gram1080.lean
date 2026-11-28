module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1079_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_14_gram1080_run0 : Option (Grid 11) := box17503_14_gram1080_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1080_run0_eq : (box17503_14_gram1079_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_14_gram1080_run0 := by decide +kernel

private theorem box17503_14_gram1080_run : box17503_14_gram1079_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_14_gram1080_run0 :=
  box17503_14_gram1080_run0_eq

private def box17503_14_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1080_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1080_left : Option (Grid 11) := box17503_14_gram1080_leftRows.map Grid.ofRows
private theorem box17503_14_gram1080_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1080_run0 0 0 1 10 (139024183135517) false = box17503_14_gram1080_left := by decide +kernel

private def box17503_14_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1080_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1080_right : Option (Grid 11) := box17503_14_gram1080_rightRows.map Grid.ofRows
private theorem box17503_14_gram1080_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1080_run0 0 0 1 10 (139024183135517) true = box17503_14_gram1080_right := by decide +kernel

private def box17503_14_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1080_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram1081_run0 : Option (Grid 11) := box17503_14_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1081_run0_eq : (box17503_14_gram1080_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram1081_run0 := by decide +kernel

private theorem box17503_14_gram1081_run : box17503_14_gram1080_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram1081_run0 :=
  box17503_14_gram1081_run0_eq

private def box17503_14_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1081_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1081_left : Option (Grid 11) := box17503_14_gram1081_leftRows.map Grid.ofRows
private theorem box17503_14_gram1081_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1081_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1081_left := by decide +kernel

private def box17503_14_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1081_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1081_right : Option (Grid 11) := box17503_14_gram1081_rightRows.map Grid.ofRows
private theorem box17503_14_gram1081_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1081_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1081_right := by decide +kernel

private def box17503_14_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1081_left.bind (run row17503Orientation.signs 3 0xa251904151a8))).map Grid.toRows)
private def box17503_14_gram1082_run0 : Option (Grid 11) := box17503_14_gram1082_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1082_run0_eq : (box17503_14_gram1081_left.bind (run row17503Orientation.signs 3 0xa251904151a8)) = box17503_14_gram1082_run0 := by decide +kernel

private theorem box17503_14_gram1082_run : box17503_14_gram1081_left.bind (run row17503Orientation.signs 3 0xa251904151a8) = box17503_14_gram1082_run0 :=
  box17503_14_gram1082_run0_eq

private def box17503_14_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1082_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1082_left : Option (Grid 11) := box17503_14_gram1082_leftRows.map Grid.ofRows
private theorem box17503_14_gram1082_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1082_run0 0 0 1 8 (116816701597386) false = box17503_14_gram1082_left := by decide +kernel

private def box17503_14_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1082_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1082_right : Option (Grid 11) := box17503_14_gram1082_rightRows.map Grid.ofRows
private theorem box17503_14_gram1082_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1082_run0 0 0 1 8 (116816701597386) true = box17503_14_gram1082_right := by decide +kernel

private def box17503_14_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1082_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28591849084954354a193814381408184a082a053a850a8a08140818031))).map Grid.toRows)
private def box17503_14_gram1083_run0 : Option (Grid 11) := box17503_14_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1083_run0_eq : (box17503_14_gram1082_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28591849084954354a193814381408184a082a053a850a8a08140818031)) = box17503_14_gram1083_run0 := by decide +kernel

private def box17503_14_gram1083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1083_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28591849084954354a193814381))).map Grid.toRows)
private def box17503_14_gram1083_run8 : Option (Grid 11) := box17503_14_gram1083_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1083_run8_eq : (box17503_14_gram1083_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28591849084954354a193814381)) = box17503_14_gram1083_run8 := by decide +kernel

private def box17503_14_gram1083_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1083_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_14_gram1083_run16 : Option (Grid 11) := box17503_14_gram1083_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1083_run16_eq : (box17503_14_gram1083_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_14_gram1083_run16 := by decide +kernel

private theorem box17503_14_gram1083_run : box17503_14_gram1082_left.bind (run row17503Orientation.signs 21 0x809490a2905292a121a0a980a28591849084954354a193814381408184a082a053a850a8a08140818031) = box17503_14_gram1083_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a0a980a28591849084954354a193814381408184a082a053a850a8a08140818031 box17503_14_gram1083_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a0a980a28591849084954354a193814381 box17503_14_gram1083_run8_eq (box17503_14_gram1083_run16_eq))

def box17503_14_gram1083 : Tree 11 := .close 21 0x809490a2905292a121a0a980a28591849084954354a193814381408184a082a053a850a8a08140818031
private theorem box17503_14_gram1083_checked : box17503_14_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1082_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1083_run (by decide +kernel)

private def box17503_14_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1082_right.bind (run row17503Orientation.signs 8 0x809490a2a285905292a182a021a0a980a285954354a1938143819081408182a053a891a850a884a190a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram1084_run0 : Option (Grid 11) := box17503_14_gram1084_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1084_run0_eq : (box17503_14_gram1082_right.bind (run row17503Orientation.signs 8 0x809490a2a285905292a182a021a0a980a285954354a1938143819081408182a053a891a850a884a190a1a981a0818031)) = box17503_14_gram1084_run0 := by decide +kernel

private def box17503_14_gram1084_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1084_run0.bind (run row17503Orientation.signs 8 0x809490a2a285905292a182a021a0a980a285954354a1938143819081408182a0))).map Grid.toRows)
private def box17503_14_gram1084_run8 : Option (Grid 11) := box17503_14_gram1084_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1084_run8_eq : (box17503_14_gram1084_run0.bind (run row17503Orientation.signs 8 0x809490a2a285905292a182a021a0a980a285954354a1938143819081408182a0)) = box17503_14_gram1084_run8 := by decide +kernel

private def box17503_14_gram1084_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1084_run8.bind (run row17503Orientation.signs 8 0x809490a2a285905292a182a021a0a980))).map Grid.toRows)
private def box17503_14_gram1084_run16 : Option (Grid 11) := box17503_14_gram1084_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1084_run16_eq : (box17503_14_gram1084_run8.bind (run row17503Orientation.signs 8 0x809490a2a285905292a182a021a0a980)) = box17503_14_gram1084_run16 := by decide +kernel

private theorem box17503_14_gram1084_run : box17503_14_gram1082_right.bind (run row17503Orientation.signs 24 0x809490a2a285905292a182a021a0a980a285954354a1938143819081408182a053a891a850a884a190a1a981a0818031) = box17503_14_gram1084_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2a285905292a182a021a0a980a285954354a1938143819081408182a053a891a850a884a190a1a981a0818031 box17503_14_gram1084_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2a285905292a182a021a0a980a285954354a1938143819081408182a0 box17503_14_gram1084_run8_eq (box17503_14_gram1084_run16_eq))

def box17503_14_gram1084 : Tree 11 := .close 24 0x809490a2a285905292a182a021a0a980a285954354a1938143819081408182a053a891a850a884a190a1a981a0818031
private theorem box17503_14_gram1084_checked : box17503_14_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1082_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1084_run (by decide +kernel)

def box17503_14_gram1082 : Tree 11 := .split 3 0xa251904151a8 1 8 (116816701597386) box17503_14_gram1083 box17503_14_gram1084
private theorem box17503_14_gram1082_checked : box17503_14_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1081_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1082_run box17503_14_gram1082_left_eq box17503_14_gram1082_right_eq box17503_14_gram1083_checked box17503_14_gram1084_checked

private def box17503_14_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1081_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a94191a2a94191a2a980905292a121a0a9809580a2859184908482a0a285904184a082a0a2859184408184a082a04081a25151a850a884a1a081))).map Grid.toRows)
private def box17503_14_gram1085_run0 : Option (Grid 11) := box17503_14_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1085_run0_eq : (box17503_14_gram1081_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a94191a2a94191a2a980905292a121a0a9809580a2859184908482a0a285904184a082a0a2859184408184a082a04081a25151a850a884a1a081)) = box17503_14_gram1085_run0 := by decide +kernel

private def box17503_14_gram1085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1085_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a94191a2a94191a2a980905292a121a0a9809580a2859184908482a0a285904184a082a0a28591844081))).map Grid.toRows)
private def box17503_14_gram1085_run8 : Option (Grid 11) := box17503_14_gram1085_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1085_run8_eq : (box17503_14_gram1085_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a94191a2a94191a2a980905292a121a0a9809580a2859184908482a0a285904184a082a0a28591844081)) = box17503_14_gram1085_run8 := by decide +kernel

private def box17503_14_gram1085_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1085_run8.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a94191a2a94191a2a980905292a121a0a9809580a28591849084))).map Grid.toRows)
private def box17503_14_gram1085_run16 : Option (Grid 11) := box17503_14_gram1085_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1085_run16_eq : (box17503_14_gram1085_run8.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a94191a2a94191a2a980905292a121a0a9809580a28591849084)) = box17503_14_gram1085_run16 := by decide +kernel

private def box17503_14_gram1085_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1085_run16.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a94191a2a94191a2a980))).map Grid.toRows)
private def box17503_14_gram1085_run24 : Option (Grid 11) := box17503_14_gram1085_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1085_run24_eq : (box17503_14_gram1085_run16.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a94191a2a94191a2a980)) = box17503_14_gram1085_run24 := by decide +kernel

private def box17503_14_gram1085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1085_run24.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_14_gram1085_run32 : Option (Grid 11) := box17503_14_gram1085_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1085_run32_eq : (box17503_14_gram1085_run24.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_14_gram1085_run32 := by decide +kernel

private theorem box17503_14_gram1085_run : box17503_14_gram1081_right.bind (run row17503Orientation.signs 34 0x8410409890a2905292a1a94191a2a94191a2a980905292a121a0a9809580a2859184908482a0a285904184a082a0a2859184408184a082a04081a25151a850a884a1a081) = box17503_14_gram1085_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8410409890a2905292a1a94191a2a94191a2a980905292a121a0a9809580a2859184908482a0a285904184a082a0a2859184408184a082a04081a25151a850a884a1a081 box17503_14_gram1085_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8410409890a2905292a1a94191a2a94191a2a980905292a121a0a9809580a2859184908482a0a285904184a082a0a28591844081 box17503_14_gram1085_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8410409890a2905292a1a94191a2a94191a2a980905292a121a0a9809580a28591849084 box17503_14_gram1085_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8410409890a2905292a1a94191a2a94191a2a980 box17503_14_gram1085_run24_eq (box17503_14_gram1085_run32_eq))))

def box17503_14_gram1085 : Tree 11 := .close 34 0x8410409890a2905292a1a94191a2a94191a2a980905292a121a0a9809580a2859184908482a0a285904184a082a0a2859184408184a082a04081a25151a850a884a1a081
private theorem box17503_14_gram1085_checked : box17503_14_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1081_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1085_run (by decide +kernel)

def box17503_14_gram1081 : Tree 11 := .split 1 0xa041 8 10 (-114367572421611) box17503_14_gram1082 box17503_14_gram1085
private theorem box17503_14_gram1081_checked : box17503_14_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1080_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1081_run box17503_14_gram1081_left_eq box17503_14_gram1081_right_eq box17503_14_gram1082_checked box17503_14_gram1085_checked

private def box17503_14_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1080_right.bind (run row17503Orientation.signs 4 0xa041904191a451a4))).map Grid.toRows)
private def box17503_14_gram1086_run0 : Option (Grid 11) := box17503_14_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1086_run0_eq : (box17503_14_gram1080_right.bind (run row17503Orientation.signs 4 0xa041904191a451a4)) = box17503_14_gram1086_run0 := by decide +kernel

private theorem box17503_14_gram1086_run : box17503_14_gram1080_right.bind (run row17503Orientation.signs 4 0xa041904191a451a4) = box17503_14_gram1086_run0 :=
  box17503_14_gram1086_run0_eq

private def box17503_14_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1086_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1086_left : Option (Grid 11) := box17503_14_gram1086_leftRows.map Grid.ofRows
private theorem box17503_14_gram1086_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1086_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1086_left := by decide +kernel

private def box17503_14_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1086_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1086_right : Option (Grid 11) := box17503_14_gram1086_rightRows.map Grid.ofRows
private theorem box17503_14_gram1086_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1086_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1086_right := by decide +kernel

private def box17503_14_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1086_left.bind (run row17503Orientation.signs 3 0x91a882a5a285))).map Grid.toRows)
private def box17503_14_gram1087_run0 : Option (Grid 11) := box17503_14_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1087_run0_eq : (box17503_14_gram1086_left.bind (run row17503Orientation.signs 3 0x91a882a5a285)) = box17503_14_gram1087_run0 := by decide +kernel

private theorem box17503_14_gram1087_run : box17503_14_gram1086_left.bind (run row17503Orientation.signs 3 0x91a882a5a285) = box17503_14_gram1087_run0 :=
  box17503_14_gram1087_run0_eq

private def box17503_14_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1087_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1087_left : Option (Grid 11) := box17503_14_gram1087_leftRows.map Grid.ofRows
private theorem box17503_14_gram1087_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1087_run0 0 0 1 8 (116816701597386) false = box17503_14_gram1087_left := by decide +kernel

private def box17503_14_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1087_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1087_right : Option (Grid 11) := box17503_14_gram1087_rightRows.map Grid.ofRows
private theorem box17503_14_gram1087_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1087_run0 0 0 1 8 (116816701597386) true = box17503_14_gram1087_right := by decide +kernel

private def box17503_14_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1087_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a285905292a182a021a0a28582a0a980958050a8a08190818031))).map Grid.toRows)
private def box17503_14_gram1088_run0 : Option (Grid 11) := box17503_14_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1088_run0_eq : (box17503_14_gram1087_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a285905292a182a021a0a28582a0a980958050a8a08190818031)) = box17503_14_gram1088_run0 := by decide +kernel

private def box17503_14_gram1088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1088_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a285905292a182a021a0))).map Grid.toRows)
private def box17503_14_gram1088_run8 : Option (Grid 11) := box17503_14_gram1088_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1088_run8_eq : (box17503_14_gram1088_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a285905292a182a021a0)) = box17503_14_gram1088_run8 := by decide +kernel

private def box17503_14_gram1088_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1088_run8.bind (run row17503Orientation.signs 2 0x90a2a092))).map Grid.toRows)
private def box17503_14_gram1088_run16 : Option (Grid 11) := box17503_14_gram1088_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1088_run16_eq : (box17503_14_gram1088_run8.bind (run row17503Orientation.signs 2 0x90a2a092)) = box17503_14_gram1088_run16 := by decide +kernel

private theorem box17503_14_gram1088_run : box17503_14_gram1087_left.bind (run row17503Orientation.signs 18 0x90a2a092905292a1a920a285905292a182a021a0a28582a0a980958050a8a08190818031) = box17503_14_gram1088_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90a2a092905292a1a920a285905292a182a021a0a28582a0a980958050a8a08190818031 box17503_14_gram1088_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a092905292a1a920a285905292a182a021a0 box17503_14_gram1088_run8_eq (box17503_14_gram1088_run16_eq))

def box17503_14_gram1088 : Tree 11 := .close 18 0x90a2a092905292a1a920a285905292a182a021a0a28582a0a980958050a8a08190818031
private theorem box17503_14_gram1088_checked : box17503_14_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1087_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1088_run (by decide +kernel)

private def box17503_14_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1087_right.bind (run row17503Orientation.signs 8 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a94164809180218086926592905292a121a0a28582a06380a2856052408182a0a980958091a850a8718387a184a1a08190818031))).map Grid.toRows)
private def box17503_14_gram1089_run0 : Option (Grid 11) := box17503_14_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1089_run0_eq : (box17503_14_gram1087_right.bind (run row17503Orientation.signs 8 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a94164809180218086926592905292a121a0a28582a06380a2856052408182a0a980958091a850a8718387a184a1a08190818031)) = box17503_14_gram1089_run0 := by decide +kernel

private def box17503_14_gram1089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1089_run0.bind (run row17503Orientation.signs 8 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a94164809180218086926592905292a121a0a28582a06380a2856052408182a0a9809580))).map Grid.toRows)
private def box17503_14_gram1089_run8 : Option (Grid 11) := box17503_14_gram1089_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1089_run8_eq : (box17503_14_gram1089_run0.bind (run row17503Orientation.signs 8 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a94164809180218086926592905292a121a0a28582a06380a2856052408182a0a9809580)) = box17503_14_gram1089_run8 := by decide +kernel

private def box17503_14_gram1089_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1089_run8.bind (run row17503Orientation.signs 8 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a94164809180218086926592905292a121a0a285))).map Grid.toRows)
private def box17503_14_gram1089_run16 : Option (Grid 11) := box17503_14_gram1089_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1089_run16_eq : (box17503_14_gram1089_run8.bind (run row17503Orientation.signs 8 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a94164809180218086926592905292a121a0a285)) = box17503_14_gram1089_run16 := by decide +kernel

private def box17503_14_gram1089_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1089_run16.bind (run row17503Orientation.signs 8 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a9416480))).map Grid.toRows)
private def box17503_14_gram1089_run24 : Option (Grid 11) := box17503_14_gram1089_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1089_run24_eq : (box17503_14_gram1089_run16.bind (run row17503Orientation.signs 8 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a9416480)) = box17503_14_gram1089_run24 := by decide +kernel

private def box17503_14_gram1089_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1089_run24.bind (run row17503Orientation.signs 8 0xa271726121a0a290a980a94061306194))).map Grid.toRows)
private def box17503_14_gram1089_run32 : Option (Grid 11) := box17503_14_gram1089_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1089_run32_eq : (box17503_14_gram1089_run24.bind (run row17503Orientation.signs 8 0xa271726121a0a290a980a94061306194)) = box17503_14_gram1089_run32 := by decide +kernel

private theorem box17503_14_gram1089_run : box17503_14_gram1087_right.bind (run row17503Orientation.signs 40 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a94164809180218086926592905292a121a0a28582a06380a2856052408182a0a980958091a850a8718387a184a1a08190818031) = box17503_14_gram1089_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a94164809180218086926592905292a121a0a28582a06380a2856052408182a0a980958091a850a8718387a184a1a08190818031 box17503_14_gram1089_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a94164809180218086926592905292a121a0a28582a06380a2856052408182a0a9809580 box17503_14_gram1089_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a94164809180218086926592905292a121a0a285 box17503_14_gram1089_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a9416480 box17503_14_gram1089_run24_eq (box17503_14_gram1089_run32_eq))))

def box17503_14_gram1089 : Tree 11 := .close 40 0xa271726121a0a290a980a94061306194609490a2a0929052605292a1a94164809180218086926592905292a121a0a28582a06380a2856052408182a0a980958091a850a8718387a184a1a08190818031
private theorem box17503_14_gram1089_checked : box17503_14_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1087_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1089_run (by decide +kernel)

def box17503_14_gram1087 : Tree 11 := .split 3 0x91a882a5a285 1 8 (116816701597386) box17503_14_gram1088 box17503_14_gram1089
private theorem box17503_14_gram1087_checked : box17503_14_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1086_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1087_run box17503_14_gram1087_left_eq box17503_14_gram1087_right_eq box17503_14_gram1088_checked box17503_14_gram1089_checked

private def box17503_14_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1086_right.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_14_gram1090_run0 : Option (Grid 11) := box17503_14_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1090_run0_eq : (box17503_14_gram1086_right.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_14_gram1090_run0 := by decide +kernel

private theorem box17503_14_gram1090_run : box17503_14_gram1086_right.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_14_gram1090_run0 :=
  box17503_14_gram1090_run0_eq

private def box17503_14_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1090_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1090_left : Option (Grid 11) := box17503_14_gram1090_leftRows.map Grid.ofRows
private theorem box17503_14_gram1090_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1090_run0 0 0 1 8 (116816701597386) false = box17503_14_gram1090_left := by decide +kernel

private def box17503_14_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1090_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1090_right : Option (Grid 11) := box17503_14_gram1090_rightRows.map Grid.ofRows
private theorem box17503_14_gram1090_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1090_run0 0 0 1 8 (116816701597386) true = box17503_14_gram1090_right := by decide +kernel

private def box17503_14_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1090_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a980a28591849084954354a193814381408184a082a053a851a850a8a08140818031))).map Grid.toRows)
private def box17503_14_gram1091_run0 : Option (Grid 11) := box17503_14_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1091_run0_eq : (box17503_14_gram1090_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a980a28591849084954354a193814381408184a082a053a851a850a8a08140818031)) = box17503_14_gram1091_run0 := by decide +kernel

private def box17503_14_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1091_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a980a28591849084954354a1938143814081))).map Grid.toRows)
private def box17503_14_gram1091_run8 : Option (Grid 11) := box17503_14_gram1091_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1091_run8_eq : (box17503_14_gram1091_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a980a28591849084954354a1938143814081)) = box17503_14_gram1091_run8 := by decide +kernel

private def box17503_14_gram1091_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1091_run8.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a980))).map Grid.toRows)
private def box17503_14_gram1091_run16 : Option (Grid 11) := box17503_14_gram1091_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1091_run16_eq : (box17503_14_gram1091_run8.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1908182a021a0a980)) = box17503_14_gram1091_run16 := by decide +kernel

private def box17503_14_gram1091_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1091_run16.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_14_gram1091_run24 : Option (Grid 11) := box17503_14_gram1091_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1091_run24_eq : (box17503_14_gram1091_run16.bind (run row17503Orientation.signs 1 0xa940)) = box17503_14_gram1091_run24 := by decide +kernel

private theorem box17503_14_gram1091_run : box17503_14_gram1090_left.bind (run row17503Orientation.signs 25 0xa940a920a285905292a1908182a021a0a980a28591849084954354a193814381408184a082a053a851a850a8a08140818031) = box17503_14_gram1091_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa940a920a285905292a1908182a021a0a980a28591849084954354a193814381408184a082a053a851a850a8a08140818031 box17503_14_gram1091_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa940a920a285905292a1908182a021a0a980a28591849084954354a1938143814081 box17503_14_gram1091_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a920a285905292a1908182a021a0a980 box17503_14_gram1091_run16_eq (box17503_14_gram1091_run24_eq)))

def box17503_14_gram1091 : Tree 11 := .close 25 0xa940a920a285905292a1908182a021a0a980a28591849084954354a193814381408184a082a053a851a850a8a08140818031
private theorem box17503_14_gram1091_checked : box17503_14_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1090_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1091_run (by decide +kernel)

private def box17503_14_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1090_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a193814381408182a0a98053a891a850a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1092_run0 : Option (Grid 11) := box17503_14_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1092_run0_eq : (box17503_14_gram1090_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a193814381408182a0a98053a891a850a884a1a381a081)) = box17503_14_gram1092_run0 := by decide +kernel

private def box17503_14_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1092_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a1938143814081))).map Grid.toRows)
private def box17503_14_gram1092_run8 : Option (Grid 11) := box17503_14_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1092_run8_eq : (box17503_14_gram1092_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a1938143814081)) = box17503_14_gram1092_run8 := by decide +kernel

private def box17503_14_gram1092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1092_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a121a0a285))).map Grid.toRows)
private def box17503_14_gram1092_run16 : Option (Grid 11) := box17503_14_gram1092_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1092_run16_eq : (box17503_14_gram1092_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a121a0a285)) = box17503_14_gram1092_run16 := by decide +kernel

private theorem box17503_14_gram1092_run : box17503_14_gram1090_right.bind (run row17503Orientation.signs 22 0x809490a2905292a121a0a28582a0a285a943954354a193814381408182a0a98053a891a850a884a1a381a081) = box17503_14_gram1092_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a121a0a28582a0a285a943954354a193814381408182a0a98053a891a850a884a1a381a081 box17503_14_gram1092_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a121a0a28582a0a285a943954354a1938143814081 box17503_14_gram1092_run8_eq (box17503_14_gram1092_run16_eq))

def box17503_14_gram1092 : Tree 11 := .close 22 0x809490a2905292a121a0a28582a0a285a943954354a193814381408182a0a98053a891a850a884a1a381a081
private theorem box17503_14_gram1092_checked : box17503_14_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1090_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1092_run (by decide +kernel)

def box17503_14_gram1090 : Tree 11 := .split 3 0xa25191a851a8 1 8 (116816701597386) box17503_14_gram1091 box17503_14_gram1092
private theorem box17503_14_gram1090_checked : box17503_14_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1086_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1090_run box17503_14_gram1090_left_eq box17503_14_gram1090_right_eq box17503_14_gram1091_checked box17503_14_gram1092_checked

def box17503_14_gram1086 : Tree 11 := .split 4 0xa041904191a451a4 8 10 (-114367572421611) box17503_14_gram1087 box17503_14_gram1090
private theorem box17503_14_gram1086_checked : box17503_14_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1080_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1086_run box17503_14_gram1086_left_eq box17503_14_gram1086_right_eq box17503_14_gram1087_checked box17503_14_gram1090_checked

def box17503_14_gram1080 : Tree 11 := .split 3 0x408184a18031 1 10 (139024183135517) box17503_14_gram1081 box17503_14_gram1086
theorem box17503_14_gram1080_checked : box17503_14_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1079_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1080_run box17503_14_gram1080_left_eq box17503_14_gram1080_right_eq box17503_14_gram1081_checked box17503_14_gram1086_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
