module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

/-! # Gram checks for row 30493 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram0_right.bind (run row30493Orientation.signs 3 0x537298322130))).map Grid.toRows)
private def box30493_0_gram104_run0 : Option (Grid 12) := box30493_0_gram104_run0Rows.map Grid.ofRows
private theorem box30493_0_gram104_run0_eq : (box30493_0_gram0_right.bind (run row30493Orientation.signs 3 0x537298322130)) = box30493_0_gram104_run0 := by decide +kernel

private theorem box30493_0_gram104_run : box30493_0_gram0_right.bind (run row30493Orientation.signs 3 0x537298322130) = box30493_0_gram104_run0 :=
  box30493_0_gram104_run0_eq

private def box30493_0_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram104_run0 0 0 3 5 (-82219221017799) false).map Grid.toRows)
private def box30493_0_gram104_left : Option (Grid 12) := box30493_0_gram104_leftRows.map Grid.ofRows
private theorem box30493_0_gram104_left_eq : splitChild? row30493Orientation.signs box30493_0_gram104_run0 0 0 3 5 (-82219221017799) false = box30493_0_gram104_left := by decide +kernel

private def box30493_0_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram104_run0 0 0 3 5 (-82219221017799) true).map Grid.toRows)
private def box30493_0_gram104_right : Option (Grid 12) := box30493_0_gram104_rightRows.map Grid.ofRows
private theorem box30493_0_gram104_right_eq : splitChild? row30493Orientation.signs box30493_0_gram104_run0 0 0 3 5 (-82219221017799) true = box30493_0_gram104_right := by decide +kernel

private def box30493_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram104_left.bind (run row30493Orientation.signs 12 0xb36043104210b075b0727032503140313120326521539532))).map Grid.toRows)
private def box30493_0_gram105_run0 : Option (Grid 12) := box30493_0_gram105_run0Rows.map Grid.ofRows
private theorem box30493_0_gram105_run0_eq : (box30493_0_gram104_left.bind (run row30493Orientation.signs 12 0xb36043104210b075b0727032503140313120326521539532)) = box30493_0_gram105_run0 := by decide +kernel

private theorem box30493_0_gram105_run : box30493_0_gram104_left.bind (run row30493Orientation.signs 12 0xb36043104210b075b0727032503140313120326521539532) = box30493_0_gram105_run0 :=
  box30493_0_gram105_run0_eq

private def box30493_0_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram105_run0 0 0 3 5 (-111751120774374) false).map Grid.toRows)
private def box30493_0_gram105_left : Option (Grid 12) := box30493_0_gram105_leftRows.map Grid.ofRows
private theorem box30493_0_gram105_left_eq : splitChild? row30493Orientation.signs box30493_0_gram105_run0 0 0 3 5 (-111751120774374) false = box30493_0_gram105_left := by decide +kernel

private def box30493_0_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram105_run0 0 0 3 5 (-111751120774374) true).map Grid.toRows)
private def box30493_0_gram105_right : Option (Grid 12) := box30493_0_gram105_rightRows.map Grid.ofRows
private theorem box30493_0_gram105_right_eq : splitChild? row30493Orientation.signs box30493_0_gram105_run0 0 0 3 5 (-111751120774374) true = box30493_0_gram105_right := by decide +kernel

private def box30493_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram105_left.bind (run row30493Orientation.signs 1 0x3251))).map Grid.toRows)
private def box30493_0_gram106_run0 : Option (Grid 12) := box30493_0_gram106_run0Rows.map Grid.ofRows
private theorem box30493_0_gram106_run0_eq : (box30493_0_gram105_left.bind (run row30493Orientation.signs 1 0x3251)) = box30493_0_gram106_run0 := by decide +kernel

private theorem box30493_0_gram106_run : box30493_0_gram105_left.bind (run row30493Orientation.signs 1 0x3251) = box30493_0_gram106_run0 :=
  box30493_0_gram106_run0_eq

def box30493_0_gram106 : Tree 12 := .close 1 0x3251
private theorem box30493_0_gram106_checked : box30493_0_gram106.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram105_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram106_run (by decide +kernel)

private def box30493_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram105_right.bind (run row30493Orientation.signs 6 0x763171208792985371536352))).map Grid.toRows)
private def box30493_0_gram107_run0 : Option (Grid 12) := box30493_0_gram107_run0Rows.map Grid.ofRows
private theorem box30493_0_gram107_run0_eq : (box30493_0_gram105_right.bind (run row30493Orientation.signs 6 0x763171208792985371536352)) = box30493_0_gram107_run0 := by decide +kernel

private theorem box30493_0_gram107_run : box30493_0_gram105_right.bind (run row30493Orientation.signs 6 0x763171208792985371536352) = box30493_0_gram107_run0 :=
  box30493_0_gram107_run0_eq

private def box30493_0_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram107_run0 0 0 2 3 (123762818663766) false).map Grid.toRows)
private def box30493_0_gram107_left : Option (Grid 12) := box30493_0_gram107_leftRows.map Grid.ofRows
private theorem box30493_0_gram107_left_eq : splitChild? row30493Orientation.signs box30493_0_gram107_run0 0 0 2 3 (123762818663766) false = box30493_0_gram107_left := by decide +kernel

private def box30493_0_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram107_run0 0 0 2 3 (123762818663766) true).map Grid.toRows)
private def box30493_0_gram107_right : Option (Grid 12) := box30493_0_gram107_rightRows.map Grid.ofRows
private theorem box30493_0_gram107_right_eq : splitChild? row30493Orientation.signs box30493_0_gram107_run0 0 0 2 3 (123762818663766) true = box30493_0_gram107_right := by decide +kernel

private def box30493_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram107_left.bind (run row30493Orientation.signs 32 0x53a8a5b7b596b976b975a7839783a58398538753756276b1a3b19571b371b361763171b5b1a4a1848160865084bab4758073745087208073b85354315496b375b1758753607275627631742171206410749260726352703250324231))).map Grid.toRows)
private def box30493_0_gram108_run0 : Option (Grid 12) := box30493_0_gram108_run0Rows.map Grid.ofRows
private theorem box30493_0_gram108_run0_eq : (box30493_0_gram107_left.bind (run row30493Orientation.signs 32 0x53a8a5b7b596b976b975a7839783a58398538753756276b1a3b19571b371b361763171b5b1a4a1848160865084bab4758073745087208073b85354315496b375b1758753607275627631742171206410749260726352703250324231)) = box30493_0_gram108_run0 := by decide +kernel

private def box30493_0_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram108_run0.bind (run row30493Orientation.signs 14 0x53a8a5b7b596b976b975a7839783a58398538753756276b1a3b19571))).map Grid.toRows)
private def box30493_0_gram108_run32 : Option (Grid 12) := box30493_0_gram108_run32Rows.map Grid.ofRows
private theorem box30493_0_gram108_run32_eq : (box30493_0_gram108_run0.bind (run row30493Orientation.signs 14 0x53a8a5b7b596b976b975a7839783a58398538753756276b1a3b19571)) = box30493_0_gram108_run32 := by decide +kernel

private theorem box30493_0_gram108_run : box30493_0_gram107_left.bind (run row30493Orientation.signs 46 0x53a8a5b7b596b976b975a7839783a58398538753756276b1a3b19571b371b361763171b5b1a4a1848160865084bab4758073745087208073b85354315496b375b1758753607275627631742171206410749260726352703250324231) = box30493_0_gram108_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x53a8a5b7b596b976b975a7839783a58398538753756276b1a3b19571b371b361763171b5b1a4a1848160865084bab4758073745087208073b85354315496b375b1758753607275627631742171206410749260726352703250324231 box30493_0_gram108_run0_eq (box30493_0_gram108_run32_eq)

def box30493_0_gram108 : Tree 12 := .close 46 0x53a8a5b7b596b976b975a7839783a58398538753756276b1a3b19571b371b361763171b5b1a4a1848160865084bab4758073745087208073b85354315496b375b1758753607275627631742171206410749260726352703250324231
private theorem box30493_0_gram108_checked : box30493_0_gram108.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram107_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram108_run (by decide +kernel)

private def box30493_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram107_right.bind (run row30493Orientation.signs 1 0x6532))).map Grid.toRows)
private def box30493_0_gram109_run0 : Option (Grid 12) := box30493_0_gram109_run0Rows.map Grid.ofRows
private theorem box30493_0_gram109_run0_eq : (box30493_0_gram107_right.bind (run row30493Orientation.signs 1 0x6532)) = box30493_0_gram109_run0 := by decide +kernel

private theorem box30493_0_gram109_run : box30493_0_gram107_right.bind (run row30493Orientation.signs 1 0x6532) = box30493_0_gram109_run0 :=
  box30493_0_gram109_run0_eq

def box30493_0_gram109 : Tree 12 := .close 1 0x6532
private theorem box30493_0_gram109_checked : box30493_0_gram109.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram107_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram109_run (by decide +kernel)

def box30493_0_gram107 : Tree 12 := .split 6 0x763171208792985371536352 2 3 (123762818663766) box30493_0_gram108 box30493_0_gram109
private theorem box30493_0_gram107_checked : box30493_0_gram107.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram105_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram107_run box30493_0_gram107_left_eq box30493_0_gram107_right_eq box30493_0_gram108_checked box30493_0_gram109_checked

def box30493_0_gram105 : Tree 12 := .split 12 0xb36043104210b075b0727032503140313120326521539532 3 5 (-111751120774374) box30493_0_gram106 box30493_0_gram107
private theorem box30493_0_gram105_checked : box30493_0_gram105.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram104_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram105_run box30493_0_gram105_left_eq box30493_0_gram105_right_eq box30493_0_gram106_checked box30493_0_gram107_checked

private def box30493_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram104_right.bind (run row30493Orientation.signs 2 0xb3753265))).map Grid.toRows)
private def box30493_0_gram110_run0 : Option (Grid 12) := box30493_0_gram110_run0Rows.map Grid.ofRows
private theorem box30493_0_gram110_run0_eq : (box30493_0_gram104_right.bind (run row30493Orientation.signs 2 0xb3753265)) = box30493_0_gram110_run0 := by decide +kernel

private theorem box30493_0_gram110_run : box30493_0_gram104_right.bind (run row30493Orientation.signs 2 0xb3753265) = box30493_0_gram110_run0 :=
  box30493_0_gram110_run0_eq

private def box30493_0_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram110_run0 0 0 2 3 (147816079766594) false).map Grid.toRows)
private def box30493_0_gram110_left : Option (Grid 12) := box30493_0_gram110_leftRows.map Grid.ofRows
private theorem box30493_0_gram110_left_eq : splitChild? row30493Orientation.signs box30493_0_gram110_run0 0 0 2 3 (147816079766594) false = box30493_0_gram110_left := by decide +kernel

private def box30493_0_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram110_run0 0 0 2 3 (147816079766594) true).map Grid.toRows)
private def box30493_0_gram110_right : Option (Grid 12) := box30493_0_gram110_rightRows.map Grid.ofRows
private theorem box30493_0_gram110_right_eq : splitChild? row30493Orientation.signs box30493_0_gram110_run0 0 0 2 3 (147816079766594) true = box30493_0_gram110_right := by decide +kernel

private def box30493_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram110_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_0_gram111_run0 : Option (Grid 12) := box30493_0_gram111_run0Rows.map Grid.ofRows
private theorem box30493_0_gram111_run0_eq : (box30493_0_gram110_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_0_gram111_run0 := by decide +kernel

private theorem box30493_0_gram111_run : box30493_0_gram110_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_0_gram111_run0 :=
  box30493_0_gram111_run0_eq

private def box30493_0_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram111_run0 0 0 3 5 (-47914549545855) false).map Grid.toRows)
private def box30493_0_gram111_left : Option (Grid 12) := box30493_0_gram111_leftRows.map Grid.ofRows
private theorem box30493_0_gram111_left_eq : splitChild? row30493Orientation.signs box30493_0_gram111_run0 0 0 3 5 (-47914549545855) false = box30493_0_gram111_left := by decide +kernel

private def box30493_0_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram111_run0 0 0 3 5 (-47914549545855) true).map Grid.toRows)
private def box30493_0_gram111_right : Option (Grid 12) := box30493_0_gram111_rightRows.map Grid.ofRows
private theorem box30493_0_gram111_right_eq : splitChild? row30493Orientation.signs box30493_0_gram111_run0 0 0 3 5 (-47914549545855) true = box30493_0_gram111_right := by decide +kernel

private def box30493_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram111_left.bind (run row30493Orientation.signs 6 0xb85340313120b37571532153))).map Grid.toRows)
private def box30493_0_gram112_run0 : Option (Grid 12) := box30493_0_gram112_run0Rows.map Grid.ofRows
private theorem box30493_0_gram112_run0_eq : (box30493_0_gram111_left.bind (run row30493Orientation.signs 6 0xb85340313120b37571532153)) = box30493_0_gram112_run0 := by decide +kernel

private theorem box30493_0_gram112_run : box30493_0_gram111_left.bind (run row30493Orientation.signs 6 0xb85340313120b37571532153) = box30493_0_gram112_run0 :=
  box30493_0_gram112_run0_eq

private def box30493_0_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram112_run0 0 0 2 3 (128349839163136) false).map Grid.toRows)
private def box30493_0_gram112_left : Option (Grid 12) := box30493_0_gram112_leftRows.map Grid.ofRows
private theorem box30493_0_gram112_left_eq : splitChild? row30493Orientation.signs box30493_0_gram112_run0 0 0 2 3 (128349839163136) false = box30493_0_gram112_left := by decide +kernel

private def box30493_0_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram112_run0 0 0 2 3 (128349839163136) true).map Grid.toRows)
private def box30493_0_gram112_right : Option (Grid 12) := box30493_0_gram112_rightRows.map Grid.ofRows
private theorem box30493_0_gram112_right_eq : splitChild? row30493Orientation.signs box30493_0_gram112_run0 0 0 2 3 (128349839163136) true = box30493_0_gram112_right := by decide +kernel

private def box30493_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram112_left.bind (run row30493Orientation.signs 2 0xb0737032))).map Grid.toRows)
private def box30493_0_gram113_run0 : Option (Grid 12) := box30493_0_gram113_run0Rows.map Grid.ofRows
private theorem box30493_0_gram113_run0_eq : (box30493_0_gram112_left.bind (run row30493Orientation.signs 2 0xb0737032)) = box30493_0_gram113_run0 := by decide +kernel

private theorem box30493_0_gram113_run : box30493_0_gram112_left.bind (run row30493Orientation.signs 2 0xb0737032) = box30493_0_gram113_run0 :=
  box30493_0_gram113_run0_eq

private def box30493_0_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram113_run0 0 0 3 5 (-65066885281827) false).map Grid.toRows)
private def box30493_0_gram113_left : Option (Grid 12) := box30493_0_gram113_leftRows.map Grid.ofRows
private theorem box30493_0_gram113_left_eq : splitChild? row30493Orientation.signs box30493_0_gram113_run0 0 0 3 5 (-65066885281827) false = box30493_0_gram113_left := by decide +kernel

private def box30493_0_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram113_run0 0 0 3 5 (-65066885281827) true).map Grid.toRows)
private def box30493_0_gram113_right : Option (Grid 12) := box30493_0_gram113_rightRows.map Grid.ofRows
private theorem box30493_0_gram113_right_eq : splitChild? row30493Orientation.signs box30493_0_gram113_run0 0 0 3 5 (-65066885281827) true = box30493_0_gram113_right := by decide +kernel

private def box30493_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram113_left.bind (run row30493Orientation.signs 10 0x403181603120b853865376537153215363529532))).map Grid.toRows)
private def box30493_0_gram114_run0 : Option (Grid 12) := box30493_0_gram114_run0Rows.map Grid.ofRows
private theorem box30493_0_gram114_run0_eq : (box30493_0_gram113_left.bind (run row30493Orientation.signs 10 0x403181603120b853865376537153215363529532)) = box30493_0_gram114_run0 := by decide +kernel

private theorem box30493_0_gram114_run : box30493_0_gram113_left.bind (run row30493Orientation.signs 10 0x403181603120b853865376537153215363529532) = box30493_0_gram114_run0 :=
  box30493_0_gram114_run0_eq

private def box30493_0_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram114_run0 0 0 2 3 (118616718861407) false).map Grid.toRows)
private def box30493_0_gram114_left : Option (Grid 12) := box30493_0_gram114_leftRows.map Grid.ofRows
private theorem box30493_0_gram114_left_eq : splitChild? row30493Orientation.signs box30493_0_gram114_run0 0 0 2 3 (118616718861407) false = box30493_0_gram114_left := by decide +kernel

private def box30493_0_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram114_run0 0 0 2 3 (118616718861407) true).map Grid.toRows)
private def box30493_0_gram114_right : Option (Grid 12) := box30493_0_gram114_rightRows.map Grid.ofRows
private theorem box30493_0_gram114_right_eq : splitChild? row30493Orientation.signs box30493_0_gram114_run0 0 0 2 3 (118616718861407) true = box30493_0_gram114_right := by decide +kernel

private def box30493_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram114_left.bind (run row30493Orientation.signs 32 0xb175b1a47153756276b17631b41071b5b1a4b43171204310b496b1a4a1b3b1536153403131206410b496a185b075a5b3b95381532153605250329571712031206410a3b8b37550736153215360726352753291327032))).map Grid.toRows)
private def box30493_0_gram115_run0 : Option (Grid 12) := box30493_0_gram115_run0Rows.map Grid.ofRows
private theorem box30493_0_gram115_run0_eq : (box30493_0_gram114_left.bind (run row30493Orientation.signs 32 0xb175b1a47153756276b17631b41071b5b1a4b43171204310b496b1a4a1b3b1536153403131206410b496a185b075a5b3b95381532153605250329571712031206410a3b8b37550736153215360726352753291327032)) = box30493_0_gram115_run0 := by decide +kernel

private def box30493_0_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram115_run0.bind (run row30493Orientation.signs 11 0xb175b1a47153756276b17631b41071b5b1a4b4317120))).map Grid.toRows)
private def box30493_0_gram115_run32 : Option (Grid 12) := box30493_0_gram115_run32Rows.map Grid.ofRows
private theorem box30493_0_gram115_run32_eq : (box30493_0_gram115_run0.bind (run row30493Orientation.signs 11 0xb175b1a47153756276b17631b41071b5b1a4b4317120)) = box30493_0_gram115_run32 := by decide +kernel

private theorem box30493_0_gram115_run : box30493_0_gram114_left.bind (run row30493Orientation.signs 43 0xb175b1a47153756276b17631b41071b5b1a4b43171204310b496b1a4a1b3b1536153403131206410b496a185b075a5b3b95381532153605250329571712031206410a3b8b37550736153215360726352753291327032) = box30493_0_gram115_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0xb175b1a47153756276b17631b41071b5b1a4b43171204310b496b1a4a1b3b1536153403131206410b496a185b075a5b3b95381532153605250329571712031206410a3b8b37550736153215360726352753291327032 box30493_0_gram115_run0_eq (box30493_0_gram115_run32_eq)

def box30493_0_gram115 : Tree 12 := .close 43 0xb175b1a47153756276b17631b41071b5b1a4b43171204310b496b1a4a1b3b1536153403131206410b496a185b075a5b3b95381532153605250329571712031206410a3b8b37550736153215360726352753291327032
private theorem box30493_0_gram115_checked : box30493_0_gram115.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram114_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram115_run (by decide +kernel)

private def box30493_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram114_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b410b1a4a154a5b3b43154314310a3b8b4965496b375b075b953b1536153756276319531712031206410615321536352953270325032403121303120))).map Grid.toRows)
private def box30493_0_gram116_run0 : Option (Grid 12) := box30493_0_gram116_run0Rows.map Grid.ofRows
private theorem box30493_0_gram116_run0_eq : (box30493_0_gram114_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b410b1a4a154a5b3b43154314310a3b8b4965496b375b075b953b1536153756276319531712031206410615321536352953270325032403121303120)) = box30493_0_gram116_run0 := by decide +kernel

private def box30493_0_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram116_run0.bind (run row30493Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box30493_0_gram116_run32 : Option (Grid 12) := box30493_0_gram116_run32Rows.map Grid.ofRows
private theorem box30493_0_gram116_run32_eq : (box30493_0_gram116_run0.bind (run row30493Orientation.signs 1 0xb1a4)) = box30493_0_gram116_run32 := by decide +kernel

private theorem box30493_0_gram116_run : box30493_0_gram114_right.bind (run row30493Orientation.signs 33 0xb1a4a1b3b163b410b1a4a154a5b3b43154314310a3b8b4965496b375b075b953b1536153756276319531712031206410615321536352953270325032403121303120) = box30493_0_gram116_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xb1a4a1b3b163b410b1a4a154a5b3b43154314310a3b8b4965496b375b075b953b1536153756276319531712031206410615321536352953270325032403121303120 box30493_0_gram116_run0_eq (box30493_0_gram116_run32_eq)

def box30493_0_gram116 : Tree 12 := .close 33 0xb1a4a1b3b163b410b1a4a154a5b3b43154314310a3b8b4965496b375b075b953b1536153756276319531712031206410615321536352953270325032403121303120
private theorem box30493_0_gram116_checked : box30493_0_gram116.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram114_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram116_run (by decide +kernel)

def box30493_0_gram114 : Tree 12 := .split 10 0x403181603120b853865376537153215363529532 2 3 (118616718861407) box30493_0_gram115 box30493_0_gram116
private theorem box30493_0_gram114_checked : box30493_0_gram114.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram113_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram114_run box30493_0_gram114_left_eq box30493_0_gram114_right_eq box30493_0_gram115_checked box30493_0_gram116_checked

private def box30493_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram113_right.bind (run row30493Orientation.signs 5 0x87b3b3755073b8537532))).map Grid.toRows)
private def box30493_0_gram117_run0 : Option (Grid 12) := box30493_0_gram117_run0Rows.map Grid.ofRows
private theorem box30493_0_gram117_run0_eq : (box30493_0_gram113_right.bind (run row30493Orientation.signs 5 0x87b3b3755073b8537532)) = box30493_0_gram117_run0 := by decide +kernel

private theorem box30493_0_gram117_run : box30493_0_gram113_right.bind (run row30493Orientation.signs 5 0x87b3b3755073b8537532) = box30493_0_gram117_run0 :=
  box30493_0_gram117_run0_eq

private def box30493_0_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram117_run0 0 0 2 3 (118616718861407) false).map Grid.toRows)
private def box30493_0_gram117_left : Option (Grid 12) := box30493_0_gram117_leftRows.map Grid.ofRows
private theorem box30493_0_gram117_left_eq : splitChild? row30493Orientation.signs box30493_0_gram117_run0 0 0 2 3 (118616718861407) false = box30493_0_gram117_left := by decide +kernel

private def box30493_0_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram117_run0 0 0 2 3 (118616718861407) true).map Grid.toRows)
private def box30493_0_gram117_right : Option (Grid 12) := box30493_0_gram117_rightRows.map Grid.ofRows
private theorem box30493_0_gram117_right_eq : splitChild? row30493Orientation.signs box30493_0_gram117_run0 0 0 2 3 (118616718861407) true = box30493_0_gram117_right := by decide +kernel

private def box30493_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram117_left.bind (run row30493Orientation.signs 26 0xb1a4a1b3b48084bab496a185a5b38073b953b853b153405181606410a3b8b375b075956387538653615363526052753270325032))).map Grid.toRows)
private def box30493_0_gram118_run0 : Option (Grid 12) := box30493_0_gram118_run0Rows.map Grid.ofRows
private theorem box30493_0_gram118_run0_eq : (box30493_0_gram117_left.bind (run row30493Orientation.signs 26 0xb1a4a1b3b48084bab496a185a5b38073b953b853b153405181606410a3b8b375b075956387538653615363526052753270325032)) = box30493_0_gram118_run0 := by decide +kernel

private theorem box30493_0_gram118_run : box30493_0_gram117_left.bind (run row30493Orientation.signs 26 0xb1a4a1b3b48084bab496a185a5b38073b953b853b153405181606410a3b8b375b075956387538653615363526052753270325032) = box30493_0_gram118_run0 :=
  box30493_0_gram118_run0_eq

def box30493_0_gram118 : Tree 12 := .close 26 0xb1a4a1b3b48084bab496a185a5b38073b953b853b153405181606410a3b8b375b075956387538653615363526052753270325032
private theorem box30493_0_gram118_checked : box30493_0_gram118.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram117_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram118_run (by decide +kernel)

private def box30493_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram117_right.bind (run row30493Orientation.signs 27 0xb1a4a1b3b4314310b496a185a5b3b953b15340519531812031206410a3b8b37580738753615321536352605295327532503240313120))).map Grid.toRows)
private def box30493_0_gram119_run0 : Option (Grid 12) := box30493_0_gram119_run0Rows.map Grid.ofRows
private theorem box30493_0_gram119_run0_eq : (box30493_0_gram117_right.bind (run row30493Orientation.signs 27 0xb1a4a1b3b4314310b496a185a5b3b953b15340519531812031206410a3b8b37580738753615321536352605295327532503240313120)) = box30493_0_gram119_run0 := by decide +kernel

private theorem box30493_0_gram119_run : box30493_0_gram117_right.bind (run row30493Orientation.signs 27 0xb1a4a1b3b4314310b496a185a5b3b953b15340519531812031206410a3b8b37580738753615321536352605295327532503240313120) = box30493_0_gram119_run0 :=
  box30493_0_gram119_run0_eq

def box30493_0_gram119 : Tree 12 := .close 27 0xb1a4a1b3b4314310b496a185a5b3b953b15340519531812031206410a3b8b37580738753615321536352605295327532503240313120
private theorem box30493_0_gram119_checked : box30493_0_gram119.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram117_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram119_run (by decide +kernel)

def box30493_0_gram117 : Tree 12 := .split 5 0x87b3b3755073b8537532 2 3 (118616718861407) box30493_0_gram118 box30493_0_gram119
private theorem box30493_0_gram117_checked : box30493_0_gram117.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram113_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram117_run box30493_0_gram117_left_eq box30493_0_gram117_right_eq box30493_0_gram118_checked box30493_0_gram119_checked

def box30493_0_gram113 : Tree 12 := .split 2 0xb0737032 3 5 (-65066885281827) box30493_0_gram114 box30493_0_gram117
private theorem box30493_0_gram113_checked : box30493_0_gram113.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram112_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram113_run box30493_0_gram113_left_eq box30493_0_gram113_right_eq box30493_0_gram114_checked box30493_0_gram117_checked

private def box30493_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram112_right.bind (run row30493Orientation.signs 32 0xb073b371b361b06171b6b1a4a184b41084bab1a4b410b1a4a1848492b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075b1a4a184b4538492605250617631543143104210b1538153615354924031712031204210b07350738163b0638653425321536352983295327032403121303120))).map Grid.toRows)
private def box30493_0_gram120_run0 : Option (Grid 12) := box30493_0_gram120_run0Rows.map Grid.ofRows
private theorem box30493_0_gram120_run0_eq : (box30493_0_gram112_right.bind (run row30493Orientation.signs 32 0xb073b371b361b06171b6b1a4a184b41084bab1a4b410b1a4a1848492b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075b1a4a184b4538492605250617631543143104210b1538153615354924031712031204210b07350738163b0638653425321536352983295327032403121303120)) = box30493_0_gram120_run0 := by decide +kernel

private def box30493_0_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram120_run0.bind (run row30493Orientation.signs 29 0xb073b371b361b06171b6b1a4a184b41084bab1a4b410b1a4a1848492b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075))).map Grid.toRows)
private def box30493_0_gram120_run32 : Option (Grid 12) := box30493_0_gram120_run32Rows.map Grid.ofRows
private theorem box30493_0_gram120_run32_eq : (box30493_0_gram120_run0.bind (run row30493Orientation.signs 29 0xb073b371b361b06171b6b1a4a184b41084bab1a4b410b1a4a1848492b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075)) = box30493_0_gram120_run32 := by decide +kernel

private theorem box30493_0_gram120_run : box30493_0_gram112_right.bind (run row30493Orientation.signs 61 0xb073b371b361b06171b6b1a4a184b41084bab1a4b410b1a4a1848492b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075b1a4a184b4538492605250617631543143104210b1538153615354924031712031204210b07350738163b0638653425321536352983295327032403121303120) = box30493_0_gram120_run32 :=
  run_from_eq row30493Orientation.signs 32 29 0xb073b371b361b06171b6b1a4a184b41084bab1a4b410b1a4a1848492b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075b1a4a184b4538492605250617631543143104210b1538153615354924031712031204210b07350738163b0638653425321536352983295327032403121303120 box30493_0_gram120_run0_eq (box30493_0_gram120_run32_eq)

def box30493_0_gram120 : Tree 12 := .close 61 0xb073b371b361b06171b6b1a4a184b41084bab1a4b410b1a4a1848492b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075b1a4a184b4538492605250617631543143104210b1538153615354924031712031204210b07350738163b0638653425321536352983295327032403121303120
private theorem box30493_0_gram120_checked : box30493_0_gram120.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram112_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram120_run (by decide +kernel)

def box30493_0_gram112 : Tree 12 := .split 6 0xb85340313120b37571532153 2 3 (128349839163136) box30493_0_gram113 box30493_0_gram120
private theorem box30493_0_gram112_checked : box30493_0_gram112.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram111_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram112_run box30493_0_gram112_left_eq box30493_0_gram112_right_eq box30493_0_gram113_checked box30493_0_gram120_checked

private def box30493_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram111_right.bind (run row30493Orientation.signs 2 0xb3755073))).map Grid.toRows)
private def box30493_0_gram121_run0 : Option (Grid 12) := box30493_0_gram121_run0Rows.map Grid.ofRows
private theorem box30493_0_gram121_run0_eq : (box30493_0_gram111_right.bind (run row30493Orientation.signs 2 0xb3755073)) = box30493_0_gram121_run0 := by decide +kernel

private theorem box30493_0_gram121_run : box30493_0_gram111_right.bind (run row30493Orientation.signs 2 0xb3755073) = box30493_0_gram121_run0 :=
  box30493_0_gram121_run0_eq

private def box30493_0_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram121_run0 0 0 2 3 (128349839163136) false).map Grid.toRows)
private def box30493_0_gram121_left : Option (Grid 12) := box30493_0_gram121_leftRows.map Grid.ofRows
private theorem box30493_0_gram121_left_eq : splitChild? row30493Orientation.signs box30493_0_gram121_run0 0 0 2 3 (128349839163136) false = box30493_0_gram121_left := by decide +kernel

private def box30493_0_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram121_run0 0 0 2 3 (128349839163136) true).map Grid.toRows)
private def box30493_0_gram121_right : Option (Grid 12) := box30493_0_gram121_rightRows.map Grid.ofRows
private theorem box30493_0_gram121_right_eq : splitChild? row30493Orientation.signs box30493_0_gram121_run0 0 0 2 3 (128349839163136) true = box30493_0_gram121_right := by decide +kernel

private def box30493_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram121_left.bind (run row30493Orientation.signs 10 0x4031712031202160605240515073753270325032))).map Grid.toRows)
private def box30493_0_gram122_run0 : Option (Grid 12) := box30493_0_gram122_run0Rows.map Grid.ofRows
private theorem box30493_0_gram122_run0_eq : (box30493_0_gram121_left.bind (run row30493Orientation.signs 10 0x4031712031202160605240515073753270325032)) = box30493_0_gram122_run0 := by decide +kernel

private theorem box30493_0_gram122_run : box30493_0_gram121_left.bind (run row30493Orientation.signs 10 0x4031712031202160605240515073753270325032) = box30493_0_gram122_run0 :=
  box30493_0_gram122_run0_eq

private def box30493_0_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram122_run0 0 0 3 5 (-30762213809883) false).map Grid.toRows)
private def box30493_0_gram122_left : Option (Grid 12) := box30493_0_gram122_leftRows.map Grid.ofRows
private theorem box30493_0_gram122_left_eq : splitChild? row30493Orientation.signs box30493_0_gram122_run0 0 0 3 5 (-30762213809883) false = box30493_0_gram122_left := by decide +kernel

private def box30493_0_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram122_run0 0 0 3 5 (-30762213809883) true).map Grid.toRows)
private def box30493_0_gram122_right : Option (Grid 12) := box30493_0_gram122_rightRows.map Grid.ofRows
private theorem box30493_0_gram122_right_eq : splitChild? row30493Orientation.signs box30493_0_gram122_run0 0 0 3 5 (-30762213809883) true = box30493_0_gram122_right := by decide +kernel

private def box30493_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram122_left.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1a4b480b496a1b3b1537153849264104210a18561532153403181603120a5b380738753b07287322160a3b892b687b3b273b953b853b2536052b3758265507395638653425363527532))).map Grid.toRows)
private def box30493_0_gram123_run0 : Option (Grid 12) := box30493_0_gram123_run0Rows.map Grid.ofRows
private theorem box30493_0_gram123_run0_eq : (box30493_0_gram122_left.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1a4b480b496a1b3b1537153849264104210a18561532153403181603120a5b380738753b07287322160a3b892b687b3b273b953b853b2536052b3758265507395638653425363527532)) = box30493_0_gram123_run0 := by decide +kernel

private def box30493_0_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram123_run0.bind (run row30493Orientation.signs 9 0x321021b771b531b5b1a4b480b496a1b3b153))).map Grid.toRows)
private def box30493_0_gram123_run32 : Option (Grid 12) := box30493_0_gram123_run32Rows.map Grid.ofRows
private theorem box30493_0_gram123_run32_eq : (box30493_0_gram123_run0.bind (run row30493Orientation.signs 9 0x321021b771b531b5b1a4b480b496a1b3b153)) = box30493_0_gram123_run32 := by decide +kernel

private theorem box30493_0_gram123_run : box30493_0_gram122_left.bind (run row30493Orientation.signs 41 0x321021b771b531b5b1a4b480b496a1b3b1537153849264104210a18561532153403181603120a5b380738753b07287322160a3b892b687b3b273b953b853b2536052b3758265507395638653425363527532) = box30493_0_gram123_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x321021b771b531b5b1a4b480b496a1b3b1537153849264104210a18561532153403181603120a5b380738753b07287322160a3b892b687b3b273b953b853b2536052b3758265507395638653425363527532 box30493_0_gram123_run0_eq (box30493_0_gram123_run32_eq)

def box30493_0_gram123 : Tree 12 := .close 41 0x321021b771b531b5b1a4b480b496a1b3b1537153849264104210a18561532153403181603120a5b380738753b07287322160a3b892b687b3b273b953b853b2536052b3758265507395638653425363527532
private theorem box30493_0_gram123_checked : box30493_0_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram122_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram123_run (by decide +kernel)

private def box30493_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram122_right.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4b1537153b4803120a176a1b5a685a7b3a5b380b3b073b853b153715361538492b0724051216031204210a3b876b5b375b853985386537653b253425321536352605275325032))).map Grid.toRows)
private def box30493_0_gram124_run0 : Option (Grid 12) := box30493_0_gram124_run0Rows.map Grid.ofRows
private theorem box30493_0_gram124_run0_eq : (box30493_0_gram122_right.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4b1537153b4803120a176a1b5a685a7b3a5b380b3b073b853b153715361538492b0724051216031204210a3b876b5b375b853985386537653b253425321536352605275325032)) = box30493_0_gram124_run0 := by decide +kernel

private def box30493_0_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram124_run0.bind (run row30493Orientation.signs 7 0x41baa1b771b5b1a4b1537153b480))).map Grid.toRows)
private def box30493_0_gram124_run32 : Option (Grid 12) := box30493_0_gram124_run32Rows.map Grid.ofRows
private theorem box30493_0_gram124_run32_eq : (box30493_0_gram124_run0.bind (run row30493Orientation.signs 7 0x41baa1b771b5b1a4b1537153b480)) = box30493_0_gram124_run32 := by decide +kernel

private theorem box30493_0_gram124_run : box30493_0_gram122_right.bind (run row30493Orientation.signs 39 0x41baa1b771b5b1a4b1537153b4803120a176a1b5a685a7b3a5b380b3b073b853b153715361538492b0724051216031204210a3b876b5b375b853985386537653b253425321536352605275325032) = box30493_0_gram124_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x41baa1b771b5b1a4b1537153b4803120a176a1b5a685a7b3a5b380b3b073b853b153715361538492b0724051216031204210a3b876b5b375b853985386537653b253425321536352605275325032 box30493_0_gram124_run0_eq (box30493_0_gram124_run32_eq)

def box30493_0_gram124 : Tree 12 := .close 39 0x41baa1b771b5b1a4b1537153b4803120a176a1b5a685a7b3a5b380b3b073b853b153715361538492b0724051216031204210a3b876b5b375b853985386537653b253425321536352605275325032
private theorem box30493_0_gram124_checked : box30493_0_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram122_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram124_run (by decide +kernel)

def box30493_0_gram122 : Tree 12 := .split 10 0x4031712031202160605240515073753270325032 3 5 (-30762213809883) box30493_0_gram123 box30493_0_gram124
private theorem box30493_0_gram122_checked : box30493_0_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram121_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram122_run box30493_0_gram122_left_eq box30493_0_gram122_right_eq box30493_0_gram123_checked box30493_0_gram124_checked

private def box30493_0_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram121_right.bind (run row30493Orientation.signs 7 0x4051503240313120507321537032))).map Grid.toRows)
private def box30493_0_gram125_run0 : Option (Grid 12) := box30493_0_gram125_run0Rows.map Grid.ofRows
private theorem box30493_0_gram125_run0_eq : (box30493_0_gram121_right.bind (run row30493Orientation.signs 7 0x4051503240313120507321537032)) = box30493_0_gram125_run0 := by decide +kernel

private theorem box30493_0_gram125_run : box30493_0_gram121_right.bind (run row30493Orientation.signs 7 0x4051503240313120507321537032) = box30493_0_gram125_run0 :=
  box30493_0_gram125_run0_eq

private def box30493_0_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram125_run0 0 0 3 5 (-30762213809883) false).map Grid.toRows)
private def box30493_0_gram125_left : Option (Grid 12) := box30493_0_gram125_leftRows.map Grid.ofRows
private theorem box30493_0_gram125_left_eq : splitChild? row30493Orientation.signs box30493_0_gram125_run0 0 0 3 5 (-30762213809883) false = box30493_0_gram125_left := by decide +kernel

private def box30493_0_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram125_run0 0 0 3 5 (-30762213809883) true).map Grid.toRows)
private def box30493_0_gram125_right : Option (Grid 12) := box30493_0_gram125_rightRows.map Grid.ofRows
private theorem box30493_0_gram125_right_eq : splitChild? row30493Orientation.signs box30493_0_gram125_run0 0 0 3 5 (-30762213809883) true = box30493_0_gram125_right := by decide +kernel

private def box30493_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram125_left.bind (run row30493Orientation.signs 32 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a3b1a341543143b5b1a4a154b4535431a5b34382a3b143b1546164104210a3b8b853b153615321534031312021536352))).map Grid.toRows)
private def box30493_0_gram126_run0 : Option (Grid 12) := box30493_0_gram126_run0Rows.map Grid.ofRows
private theorem box30493_0_gram126_run0_eq : (box30493_0_gram125_left.bind (run row30493Orientation.signs 32 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a3b1a341543143b5b1a4a154b4535431a5b34382a3b143b1546164104210a3b8b853b153615321534031312021536352)) = box30493_0_gram126_run0 := by decide +kernel

private def box30493_0_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram126_run0.bind (run row30493Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box30493_0_gram126_run32 : Option (Grid 12) := box30493_0_gram126_run32Rows.map Grid.ofRows
private theorem box30493_0_gram126_run32_eq : (box30493_0_gram126_run0.bind (run row30493Orientation.signs 1 0xb1a4)) = box30493_0_gram126_run32 := by decide +kernel

private theorem box30493_0_gram126_run : box30493_0_gram125_left.bind (run row30493Orientation.signs 33 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a3b1a341543143b5b1a4a154b4535431a5b34382a3b143b1546164104210a3b8b853b153615321534031312021536352) = box30493_0_gram126_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a3b1a341543143b5b1a4a154b4535431a5b34382a3b143b1546164104210a3b8b853b153615321534031312021536352 box30493_0_gram126_run0_eq (box30493_0_gram126_run32_eq)

def box30493_0_gram126 : Tree 12 := .close 33 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a3b1a341543143b5b1a4a154b4535431a5b34382a3b143b1546164104210a3b8b853b153615321534031312021536352
private theorem box30493_0_gram126_checked : box30493_0_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram125_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram126_run (by decide +kernel)

private def box30493_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram125_right.bind (run row30493Orientation.signs 23 0xb1a4a154b453b1535431312054104310a5b343b1b461405121606410a3b8b375b853b15361536352605275325032))).map Grid.toRows)
private def box30493_0_gram127_run0 : Option (Grid 12) := box30493_0_gram127_run0Rows.map Grid.ofRows
private theorem box30493_0_gram127_run0_eq : (box30493_0_gram125_right.bind (run row30493Orientation.signs 23 0xb1a4a154b453b1535431312054104310a5b343b1b461405121606410a3b8b375b853b15361536352605275325032)) = box30493_0_gram127_run0 := by decide +kernel

private theorem box30493_0_gram127_run : box30493_0_gram125_right.bind (run row30493Orientation.signs 23 0xb1a4a154b453b1535431312054104310a5b343b1b461405121606410a3b8b375b853b15361536352605275325032) = box30493_0_gram127_run0 :=
  box30493_0_gram127_run0_eq

def box30493_0_gram127 : Tree 12 := .close 23 0xb1a4a154b453b1535431312054104310a5b343b1b461405121606410a3b8b375b853b15361536352605275325032
private theorem box30493_0_gram127_checked : box30493_0_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram125_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram127_run (by decide +kernel)

def box30493_0_gram125 : Tree 12 := .split 7 0x4051503240313120507321537032 3 5 (-30762213809883) box30493_0_gram126 box30493_0_gram127
private theorem box30493_0_gram125_checked : box30493_0_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram121_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram125_run box30493_0_gram125_left_eq box30493_0_gram125_right_eq box30493_0_gram126_checked box30493_0_gram127_checked

def box30493_0_gram121 : Tree 12 := .split 2 0xb3755073 2 3 (128349839163136) box30493_0_gram122 box30493_0_gram125
private theorem box30493_0_gram121_checked : box30493_0_gram121.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram111_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram121_run box30493_0_gram121_left_eq box30493_0_gram121_right_eq box30493_0_gram122_checked box30493_0_gram125_checked

def box30493_0_gram111 : Tree 12 := .split 1 0x7032 3 5 (-47914549545855) box30493_0_gram112 box30493_0_gram121
private theorem box30493_0_gram111_checked : box30493_0_gram111.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram110_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram111_run box30493_0_gram111_left_eq box30493_0_gram111_right_eq box30493_0_gram112_checked box30493_0_gram121_checked

private def box30493_0_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram110_right.bind (run row30493Orientation.signs 32 0x216561b3635253b1b1a4a1b3a341b43143b5b1a4a18481b384924382b4315431421043b5b1a4a18481b34253b4315431403143b5b1a4b4535431a1848193849254924382b86042109175b075b153403171303120b073507342532153983286329532703221303120))).map Grid.toRows)
private def box30493_0_gram128_run0 : Option (Grid 12) := box30493_0_gram128_run0Rows.map Grid.ofRows
private theorem box30493_0_gram128_run0_eq : (box30493_0_gram110_right.bind (run row30493Orientation.signs 32 0x216561b3635253b1b1a4a1b3a341b43143b5b1a4a18481b384924382b4315431421043b5b1a4a18481b34253b4315431403143b5b1a4b4535431a1848193849254924382b86042109175b075b153403171303120b073507342532153983286329532703221303120)) = box30493_0_gram128_run0 := by decide +kernel

private def box30493_0_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram128_run0.bind (run row30493Orientation.signs 20 0x216561b3635253b1b1a4a1b3a341b43143b5b1a4a18481b384924382b4315431421043b5b1a4a184))).map Grid.toRows)
private def box30493_0_gram128_run32 : Option (Grid 12) := box30493_0_gram128_run32Rows.map Grid.ofRows
private theorem box30493_0_gram128_run32_eq : (box30493_0_gram128_run0.bind (run row30493Orientation.signs 20 0x216561b3635253b1b1a4a1b3a341b43143b5b1a4a18481b384924382b4315431421043b5b1a4a184)) = box30493_0_gram128_run32 := by decide +kernel

private theorem box30493_0_gram128_run : box30493_0_gram110_right.bind (run row30493Orientation.signs 52 0x216561b3635253b1b1a4a1b3a341b43143b5b1a4a18481b384924382b4315431421043b5b1a4a18481b34253b4315431403143b5b1a4b4535431a1848193849254924382b86042109175b075b153403171303120b073507342532153983286329532703221303120) = box30493_0_gram128_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0x216561b3635253b1b1a4a1b3a341b43143b5b1a4a18481b384924382b4315431421043b5b1a4a18481b34253b4315431403143b5b1a4b4535431a1848193849254924382b86042109175b075b153403171303120b073507342532153983286329532703221303120 box30493_0_gram128_run0_eq (box30493_0_gram128_run32_eq)

def box30493_0_gram128 : Tree 12 := .close 52 0x216561b3635253b1b1a4a1b3a341b43143b5b1a4a18481b384924382b4315431421043b5b1a4a18481b34253b4315431403143b5b1a4b4535431a1848193849254924382b86042109175b075b153403171303120b073507342532153983286329532703221303120
private theorem box30493_0_gram128_checked : box30493_0_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram110_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram128_run (by decide +kernel)

def box30493_0_gram110 : Tree 12 := .split 2 0xb3753265 2 3 (147816079766594) box30493_0_gram111 box30493_0_gram128
private theorem box30493_0_gram110_checked : box30493_0_gram110.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram104_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram110_run box30493_0_gram110_left_eq box30493_0_gram110_right_eq box30493_0_gram111_checked box30493_0_gram128_checked

def box30493_0_gram104 : Tree 12 := .split 3 0x537298322130 3 5 (-82219221017799) box30493_0_gram105 box30493_0_gram110
theorem box30493_0_gram104_checked : box30493_0_gram104.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram104_run box30493_0_gram104_left_eq box30493_0_gram104_right_eq box30493_0_gram105_checked box30493_0_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
