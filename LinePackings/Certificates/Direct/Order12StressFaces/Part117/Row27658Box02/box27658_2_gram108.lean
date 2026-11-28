module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

/-! # Gram checks for row 27658 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram86_right.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27658_2_gram108_run0 : Option (Grid 12) := box27658_2_gram108_run0Rows.map Grid.ofRows
private theorem box27658_2_gram108_run0_eq : (box27658_2_gram86_right.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_2_gram108_run0 := by decide +kernel

private theorem box27658_2_gram108_run : box27658_2_gram86_right.bind (run row27658Orientation.signs 2 0x85415471) = box27658_2_gram108_run0 :=
  box27658_2_gram108_run0_eq

private def box27658_2_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram108_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27658_2_gram108_left : Option (Grid 12) := box27658_2_gram108_leftRows.map Grid.ofRows
private theorem box27658_2_gram108_left_eq : splitChild? row27658Orientation.signs box27658_2_gram108_run0 0 0 0 7 (157610525625455) false = box27658_2_gram108_left := by decide +kernel

private def box27658_2_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram108_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27658_2_gram108_right : Option (Grid 12) := box27658_2_gram108_rightRows.map Grid.ofRows
private theorem box27658_2_gram108_right_eq : splitChild? row27658Orientation.signs box27658_2_gram108_run0 0 0 0 7 (157610525625455) true = box27658_2_gram108_right := by decide +kernel

private theorem box27658_2_gram109_run : box27658_2_gram108_left.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram108_left :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram108_left

private def box27658_2_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram108_left 0 0 1 7 (-47939364796026) false).map Grid.toRows)
private def box27658_2_gram109_left : Option (Grid 12) := box27658_2_gram109_leftRows.map Grid.ofRows
private theorem box27658_2_gram109_left_eq : splitChild? row27658Orientation.signs box27658_2_gram108_left 0 0 1 7 (-47939364796026) false = box27658_2_gram109_left := by decide +kernel

private def box27658_2_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram108_left 0 0 1 7 (-47939364796026) true).map Grid.toRows)
private def box27658_2_gram109_right : Option (Grid 12) := box27658_2_gram109_rightRows.map Grid.ofRows
private theorem box27658_2_gram109_right_eq : splitChild? row27658Orientation.signs box27658_2_gram108_left 0 0 1 7 (-47939364796026) true = box27658_2_gram109_right := by decide +kernel

private theorem box27658_2_gram110_run : box27658_2_gram109_left.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram109_left :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram109_left

private def box27658_2_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram109_left 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27658_2_gram110_left : Option (Grid 12) := box27658_2_gram110_leftRows.map Grid.ofRows
private theorem box27658_2_gram110_left_eq : splitChild? row27658Orientation.signs box27658_2_gram109_left 0 0 0 7 (133967693008527) false = box27658_2_gram110_left := by decide +kernel

private def box27658_2_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram109_left 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27658_2_gram110_right : Option (Grid 12) := box27658_2_gram110_rightRows.map Grid.ofRows
private theorem box27658_2_gram110_right_eq : splitChild? row27658Orientation.signs box27658_2_gram109_left 0 0 0 7 (133967693008527) true = box27658_2_gram110_right := by decide +kernel

private theorem box27658_2_gram111_run : box27658_2_gram110_left.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram110_left :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram110_left

private def box27658_2_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram110_left 0 0 1 7 (-62645857819450) false).map Grid.toRows)
private def box27658_2_gram111_left : Option (Grid 12) := box27658_2_gram111_leftRows.map Grid.ofRows
private theorem box27658_2_gram111_left_eq : splitChild? row27658Orientation.signs box27658_2_gram110_left 0 0 1 7 (-62645857819450) false = box27658_2_gram111_left := by decide +kernel

private def box27658_2_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram110_left 0 0 1 7 (-62645857819450) true).map Grid.toRows)
private def box27658_2_gram111_right : Option (Grid 12) := box27658_2_gram111_rightRows.map Grid.ofRows
private theorem box27658_2_gram111_right_eq : splitChild? row27658Orientation.signs box27658_2_gram110_left 0 0 1 7 (-62645857819450) true = box27658_2_gram111_right := by decide +kernel

private def box27658_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram111_left.bind (run row27658Orientation.signs 3 0x954080715071))).map Grid.toRows)
private def box27658_2_gram112_run0 : Option (Grid 12) := box27658_2_gram112_run0Rows.map Grid.ofRows
private theorem box27658_2_gram112_run0_eq : (box27658_2_gram111_left.bind (run row27658Orientation.signs 3 0x954080715071)) = box27658_2_gram112_run0 := by decide +kernel

private theorem box27658_2_gram112_run : box27658_2_gram111_left.bind (run row27658Orientation.signs 3 0x954080715071) = box27658_2_gram112_run0 :=
  box27658_2_gram112_run0_eq

private def box27658_2_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram112_run0 0 0 0 7 (122146276700063) false).map Grid.toRows)
private def box27658_2_gram112_left : Option (Grid 12) := box27658_2_gram112_leftRows.map Grid.ofRows
private theorem box27658_2_gram112_left_eq : splitChild? row27658Orientation.signs box27658_2_gram112_run0 0 0 0 7 (122146276700063) false = box27658_2_gram112_left := by decide +kernel

private def box27658_2_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram112_run0 0 0 0 7 (122146276700063) true).map Grid.toRows)
private def box27658_2_gram112_right : Option (Grid 12) := box27658_2_gram112_rightRows.map Grid.ofRows
private theorem box27658_2_gram112_right_eq : splitChild? row27658Orientation.signs box27658_2_gram112_run0 0 0 0 7 (122146276700063) true = box27658_2_gram112_right := by decide +kernel

private def box27658_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram112_left.bind (run row27658Orientation.signs 8 0x42512130b08380739753765332707310))).map Grid.toRows)
private def box27658_2_gram113_run0 : Option (Grid 12) := box27658_2_gram113_run0Rows.map Grid.ofRows
private theorem box27658_2_gram113_run0_eq : (box27658_2_gram112_left.bind (run row27658Orientation.signs 8 0x42512130b08380739753765332707310)) = box27658_2_gram113_run0 := by decide +kernel

private theorem box27658_2_gram113_run : box27658_2_gram112_left.bind (run row27658Orientation.signs 8 0x42512130b08380739753765332707310) = box27658_2_gram113_run0 :=
  box27658_2_gram113_run0_eq

private def box27658_2_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram113_run0 0 0 1 7 (-69999104331162) false).map Grid.toRows)
private def box27658_2_gram113_left : Option (Grid 12) := box27658_2_gram113_leftRows.map Grid.ofRows
private theorem box27658_2_gram113_left_eq : splitChild? row27658Orientation.signs box27658_2_gram113_run0 0 0 1 7 (-69999104331162) false = box27658_2_gram113_left := by decide +kernel

private def box27658_2_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram113_run0 0 0 1 7 (-69999104331162) true).map Grid.toRows)
private def box27658_2_gram113_right : Option (Grid 12) := box27658_2_gram113_rightRows.map Grid.ofRows
private theorem box27658_2_gram113_right_eq : splitChild? row27658Orientation.signs box27658_2_gram113_run0 0 0 1 7 (-69999104331162) true = box27658_2_gram113_right := by decide +kernel

private def box27658_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram113_left.bind (run row27658Orientation.signs 32 0x954065ba6197b384b67390534350b7409740b5409540b384b0845074b28140715321b290b1704350b08480739253407276325471827152714271807150715321327021707310))).map Grid.toRows)
private def box27658_2_gram114_run0 : Option (Grid 12) := box27658_2_gram114_run0Rows.map Grid.ofRows
private theorem box27658_2_gram114_run0_eq : (box27658_2_gram113_left.bind (run row27658Orientation.signs 32 0x954065ba6197b384b67390534350b7409740b5409540b384b0845074b28140715321b290b1704350b08480739253407276325471827152714271807150715321327021707310)) = box27658_2_gram114_run0 := by decide +kernel

private def box27658_2_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram114_run0.bind (run row27658Orientation.signs 3 0x954065ba6197))).map Grid.toRows)
private def box27658_2_gram114_run32 : Option (Grid 12) := box27658_2_gram114_run32Rows.map Grid.ofRows
private theorem box27658_2_gram114_run32_eq : (box27658_2_gram114_run0.bind (run row27658Orientation.signs 3 0x954065ba6197)) = box27658_2_gram114_run32 := by decide +kernel

private theorem box27658_2_gram114_run : box27658_2_gram113_left.bind (run row27658Orientation.signs 35 0x954065ba6197b384b67390534350b7409740b5409540b384b0845074b28140715321b290b1704350b08480739253407276325471827152714271807150715321327021707310) = box27658_2_gram114_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x954065ba6197b384b67390534350b7409740b5409540b384b0845074b28140715321b290b1704350b08480739253407276325471827152714271807150715321327021707310 box27658_2_gram114_run0_eq (box27658_2_gram114_run32_eq)

private def box27658_2_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram114_run32 0 0 0 7 (116235568545831) false).map Grid.toRows)
private def box27658_2_gram114_left : Option (Grid 12) := box27658_2_gram114_leftRows.map Grid.ofRows
private theorem box27658_2_gram114_left_eq : splitChild? row27658Orientation.signs box27658_2_gram114_run32 0 0 0 7 (116235568545831) false = box27658_2_gram114_left := by decide +kernel

private def box27658_2_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram114_run32 0 0 0 7 (116235568545831) true).map Grid.toRows)
private def box27658_2_gram114_right : Option (Grid 12) := box27658_2_gram114_rightRows.map Grid.ofRows
private theorem box27658_2_gram114_right_eq : splitChild? row27658Orientation.signs box27658_2_gram114_run32 0 0 0 7 (116235568545831) true = box27658_2_gram114_right := by decide +kernel

private def box27658_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram114_left.bind (run row27658Orientation.signs 26 0xb182b162b1526152b2818271b17065bab296b6a5b084b673807392537632653281326132827152714071532132702170b7407310))).map Grid.toRows)
private def box27658_2_gram115_run0 : Option (Grid 12) := box27658_2_gram115_run0Rows.map Grid.ofRows
private theorem box27658_2_gram115_run0_eq : (box27658_2_gram114_left.bind (run row27658Orientation.signs 26 0xb182b162b1526152b2818271b17065bab296b6a5b084b673807392537632653281326132827152714071532132702170b7407310)) = box27658_2_gram115_run0 := by decide +kernel

private theorem box27658_2_gram115_run : box27658_2_gram114_left.bind (run row27658Orientation.signs 26 0xb182b162b1526152b2818271b17065bab296b6a5b084b673807392537632653281326132827152714071532132702170b7407310) = box27658_2_gram115_run0 :=
  box27658_2_gram115_run0_eq

def box27658_2_gram115 : Tree 12 := .close 26 0xb182b162b1526152b2818271b17065bab296b6a5b084b673807392537632653281326132827152714071532132702170b7407310
private theorem box27658_2_gram115_checked : box27658_2_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram114_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram115_run (by decide +kernel)

private def box27658_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram114_right.bind (run row27658Orientation.signs 32 0xa165a1b2b182b1526152653281328271a2615341615065bab296b6a5a165b284b184b673607392536072763265328132613243718271527142715071532142703270b1702170b7407310))).map Grid.toRows)
private def box27658_2_gram116_run0 : Option (Grid 12) := box27658_2_gram116_run0Rows.map Grid.ofRows
private theorem box27658_2_gram116_run0_eq : (box27658_2_gram114_right.bind (run row27658Orientation.signs 32 0xa165a1b2b182b1526152653281328271a2615341615065bab296b6a5a165b284b184b673607392536072763265328132613243718271527142715071532142703270b1702170b7407310)) = box27658_2_gram116_run0 := by decide +kernel

private def box27658_2_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram116_run0.bind (run row27658Orientation.signs 5 0xa165a1b2b182b1526152))).map Grid.toRows)
private def box27658_2_gram116_run32 : Option (Grid 12) := box27658_2_gram116_run32Rows.map Grid.ofRows
private theorem box27658_2_gram116_run32_eq : (box27658_2_gram116_run0.bind (run row27658Orientation.signs 5 0xa165a1b2b182b1526152)) = box27658_2_gram116_run32 := by decide +kernel

private theorem box27658_2_gram116_run : box27658_2_gram114_right.bind (run row27658Orientation.signs 37 0xa165a1b2b182b1526152653281328271a2615341615065bab296b6a5a165b284b184b673607392536072763265328132613243718271527142715071532142703270b1702170b7407310) = box27658_2_gram116_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xa165a1b2b182b1526152653281328271a2615341615065bab296b6a5a165b284b184b673607392536072763265328132613243718271527142715071532142703270b1702170b7407310 box27658_2_gram116_run0_eq (box27658_2_gram116_run32_eq)

def box27658_2_gram116 : Tree 12 := .close 37 0xa165a1b2b182b1526152653281328271a2615341615065bab296b6a5a165b284b184b673607392536072763265328132613243718271527142715071532142703270b1702170b7407310
private theorem box27658_2_gram116_checked : box27658_2_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram114_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram116_run (by decide +kernel)

def box27658_2_gram114 : Tree 12 := .split 35 0x954065ba6197b384b67390534350b7409740b5409540b384b0845074b28140715321b290b1704350b08480739253407276325471827152714271807150715321327021707310 0 7 (116235568545831) box27658_2_gram115 box27658_2_gram116
private theorem box27658_2_gram114_checked : box27658_2_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram113_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram114_run box27658_2_gram114_left_eq box27658_2_gram114_right_eq box27658_2_gram115_checked box27658_2_gram116_checked

private def box27658_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram113_right.bind (run row27658Orientation.signs 32 0x52b8b587b5a6b796b296653285718271b62165ba6197b296b284b1849174b673925381326132b28182715321b290b170b7409740b54095406120b397b0848073607376328132547182715271427150714071327021707310))).map Grid.toRows)
private def box27658_2_gram117_run0 : Option (Grid 12) := box27658_2_gram117_run0Rows.map Grid.ofRows
private theorem box27658_2_gram117_run0_eq : (box27658_2_gram113_right.bind (run row27658Orientation.signs 32 0x52b8b587b5a6b796b296653285718271b62165ba6197b296b284b1849174b673925381326132b28182715321b290b170b7409740b54095406120b397b0848073607376328132547182715271427150714071327021707310)) = box27658_2_gram117_run0 := by decide +kernel

private def box27658_2_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram117_run0.bind (run row27658Orientation.signs 12 0x52b8b587b5a6b796b296653285718271b62165ba6197b296))).map Grid.toRows)
private def box27658_2_gram117_run32 : Option (Grid 12) := box27658_2_gram117_run32Rows.map Grid.ofRows
private theorem box27658_2_gram117_run32_eq : (box27658_2_gram117_run0.bind (run row27658Orientation.signs 12 0x52b8b587b5a6b796b296653285718271b62165ba6197b296)) = box27658_2_gram117_run32 := by decide +kernel

private theorem box27658_2_gram117_run : box27658_2_gram113_right.bind (run row27658Orientation.signs 44 0x52b8b587b5a6b796b296653285718271b62165ba6197b296b284b1849174b673925381326132b28182715321b290b170b7409740b54095406120b397b0848073607376328132547182715271427150714071327021707310) = box27658_2_gram117_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0x52b8b587b5a6b796b296653285718271b62165ba6197b296b284b1849174b673925381326132b28182715321b290b170b7409740b54095406120b397b0848073607376328132547182715271427150714071327021707310 box27658_2_gram117_run0_eq (box27658_2_gram117_run32_eq)

def box27658_2_gram117 : Tree 12 := .close 44 0x52b8b587b5a6b796b296653285718271b62165ba6197b296b284b1849174b673925381326132b28182715321b290b170b7409740b54095406120b397b0848073607376328132547182715271427150714071327021707310
private theorem box27658_2_gram117_checked : box27658_2_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram113_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram117_run (by decide +kernel)

def box27658_2_gram113 : Tree 12 := .split 8 0x42512130b08380739753765332707310 1 7 (-69999104331162) box27658_2_gram114 box27658_2_gram117
private theorem box27658_2_gram113_checked : box27658_2_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram112_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram113_run box27658_2_gram113_left_eq box27658_2_gram113_right_eq box27658_2_gram114_checked box27658_2_gram117_checked

private def box27658_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram112_right.bind (run row27658Orientation.signs 5 0xb3846072435080715071))).map Grid.toRows)
private def box27658_2_gram118_run0 : Option (Grid 12) := box27658_2_gram118_run0Rows.map Grid.ofRows
private theorem box27658_2_gram118_run0_eq : (box27658_2_gram112_right.bind (run row27658Orientation.signs 5 0xb3846072435080715071)) = box27658_2_gram118_run0 := by decide +kernel

private theorem box27658_2_gram118_run : box27658_2_gram112_right.bind (run row27658Orientation.signs 5 0xb3846072435080715071) = box27658_2_gram118_run0 :=
  box27658_2_gram118_run0_eq

private def box27658_2_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram118_run0 0 0 1 7 (-69999104331162) false).map Grid.toRows)
private def box27658_2_gram118_left : Option (Grid 12) := box27658_2_gram118_leftRows.map Grid.ofRows
private theorem box27658_2_gram118_left_eq : splitChild? row27658Orientation.signs box27658_2_gram118_run0 0 0 1 7 (-69999104331162) false = box27658_2_gram118_left := by decide +kernel

private def box27658_2_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram118_run0 0 0 1 7 (-69999104331162) true).map Grid.toRows)
private def box27658_2_gram118_right : Option (Grid 12) := box27658_2_gram118_rightRows.map Grid.ofRows
private theorem box27658_2_gram118_right_eq : splitChild? row27658Orientation.signs box27658_2_gram118_run0 0 0 1 7 (-69999104331162) true = box27658_2_gram118_right := by decide +kernel

private def box27658_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram118_left.bind (run row27658Orientation.signs 20 0x954090534250954090535341403195409140b0836173975376328571547143718071507132707310))).map Grid.toRows)
private def box27658_2_gram119_run0 : Option (Grid 12) := box27658_2_gram119_run0Rows.map Grid.ofRows
private theorem box27658_2_gram119_run0_eq : (box27658_2_gram118_left.bind (run row27658Orientation.signs 20 0x954090534250954090535341403195409140b0836173975376328571547143718071507132707310)) = box27658_2_gram119_run0 := by decide +kernel

private theorem box27658_2_gram119_run : box27658_2_gram118_left.bind (run row27658Orientation.signs 20 0x954090534250954090535341403195409140b0836173975376328571547143718071507132707310) = box27658_2_gram119_run0 :=
  box27658_2_gram119_run0_eq

private def box27658_2_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram119_run0 0 0 0 7 (128056984854295) false).map Grid.toRows)
private def box27658_2_gram119_left : Option (Grid 12) := box27658_2_gram119_leftRows.map Grid.ofRows
private theorem box27658_2_gram119_left_eq : splitChild? row27658Orientation.signs box27658_2_gram119_run0 0 0 0 7 (128056984854295) false = box27658_2_gram119_left := by decide +kernel

private def box27658_2_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram119_run0 0 0 0 7 (128056984854295) true).map Grid.toRows)
private def box27658_2_gram119_right : Option (Grid 12) := box27658_2_gram119_rightRows.map Grid.ofRows
private theorem box27658_2_gram119_right_eq : splitChild? row27658Orientation.signs box27658_2_gram119_run0 0 0 0 7 (128056984854295) true = box27658_2_gram119_right := by decide +kernel

private def box27658_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram119_left.bind (run row27658Orientation.signs 32 0x604164b861b881b6b176b6a586756175b684b593b6836471954065ba86b9b5a6b376b6a5905361329871b671867198409740954065ba619791742174b6739053b7814270b7409740b5409540b184b084b19390536532407153414031b38491748073867276324371327097407310))).map Grid.toRows)
private def box27658_2_gram120_run0 : Option (Grid 12) := box27658_2_gram120_run0Rows.map Grid.ofRows
private theorem box27658_2_gram120_run0_eq : (box27658_2_gram119_left.bind (run row27658Orientation.signs 32 0x604164b861b881b6b176b6a586756175b684b593b6836471954065ba86b9b5a6b376b6a5905361329871b671867198409740954065ba619791742174b6739053b7814270b7409740b5409540b184b084b19390536532407153414031b38491748073867276324371327097407310)) = box27658_2_gram120_run0 := by decide +kernel

private def box27658_2_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram120_run0.bind (run row27658Orientation.signs 23 0x604164b861b881b6b176b6a586756175b684b593b6836471954065ba86b9b5a6b376b6a5905361329871b6718671))).map Grid.toRows)
private def box27658_2_gram120_run32 : Option (Grid 12) := box27658_2_gram120_run32Rows.map Grid.ofRows
private theorem box27658_2_gram120_run32_eq : (box27658_2_gram120_run0.bind (run row27658Orientation.signs 23 0x604164b861b881b6b176b6a586756175b684b593b6836471954065ba86b9b5a6b376b6a5905361329871b6718671)) = box27658_2_gram120_run32 := by decide +kernel

private theorem box27658_2_gram120_run : box27658_2_gram119_left.bind (run row27658Orientation.signs 55 0x604164b861b881b6b176b6a586756175b684b593b6836471954065ba86b9b5a6b376b6a5905361329871b671867198409740954065ba619791742174b6739053b7814270b7409740b5409540b184b084b19390536532407153414031b38491748073867276324371327097407310) = box27658_2_gram120_run32 :=
  run_from_eq row27658Orientation.signs 32 23 0x604164b861b881b6b176b6a586756175b684b593b6836471954065ba86b9b5a6b376b6a5905361329871b671867198409740954065ba619791742174b6739053b7814270b7409740b5409540b184b084b19390536532407153414031b38491748073867276324371327097407310 box27658_2_gram120_run0_eq (box27658_2_gram120_run32_eq)

def box27658_2_gram120 : Tree 12 := .close 55 0x604164b861b881b6b176b6a586756175b684b593b6836471954065ba86b9b5a6b376b6a5905361329871b671867198409740954065ba619791742174b6739053b7814270b7409740b5409540b184b084b19390536532407153414031b38491748073867276324371327097407310
private theorem box27658_2_gram120_checked : box27658_2_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram119_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram120_run (by decide +kernel)

private def box27658_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram119_right.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b781b671867165ba86b961b9b587b187b763b6a591749840974065bab590b740b6409540b184b084b193905365326471534140319540b38491746173905386726072763261324371807150713270217097407310))).map Grid.toRows)
private def box27658_2_gram121_run0 : Option (Grid 12) := box27658_2_gram121_run0Rows.map Grid.ofRows
private theorem box27658_2_gram121_run0_eq : (box27658_2_gram119_right.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b781b671867165ba86b961b9b587b187b763b6a591749840974065bab590b740b6409540b184b084b193905365326471534140319540b38491746173905386726072763261324371807150713270217097407310)) = box27658_2_gram121_run0 := by decide +kernel

private def box27658_2_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram121_run0.bind (run row27658Orientation.signs 14 0xb186b176b6a56175b781b671867165ba86b961b9b587b187b763b6a5))).map Grid.toRows)
private def box27658_2_gram121_run32 : Option (Grid 12) := box27658_2_gram121_run32Rows.map Grid.ofRows
private theorem box27658_2_gram121_run32_eq : (box27658_2_gram121_run0.bind (run row27658Orientation.signs 14 0xb186b176b6a56175b781b671867165ba86b961b9b587b187b763b6a5)) = box27658_2_gram121_run32 := by decide +kernel

private theorem box27658_2_gram121_run : box27658_2_gram119_right.bind (run row27658Orientation.signs 46 0xb186b176b6a56175b781b671867165ba86b961b9b587b187b763b6a591749840974065bab590b740b6409540b184b084b193905365326471534140319540b38491746173905386726072763261324371807150713270217097407310) = box27658_2_gram121_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0xb186b176b6a56175b781b671867165ba86b961b9b587b187b763b6a591749840974065bab590b740b6409540b184b084b193905365326471534140319540b38491746173905386726072763261324371807150713270217097407310 box27658_2_gram121_run0_eq (box27658_2_gram121_run32_eq)

def box27658_2_gram121 : Tree 12 := .close 46 0xb186b176b6a56175b781b671867165ba86b961b9b587b187b763b6a591749840974065bab590b740b6409540b184b084b193905365326471534140319540b38491746173905386726072763261324371807150713270217097407310
private theorem box27658_2_gram121_checked : box27658_2_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram119_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram121_run (by decide +kernel)

def box27658_2_gram119 : Tree 12 := .split 20 0x954090534250954090535341403195409140b0836173975376328571547143718071507132707310 0 7 (128056984854295) box27658_2_gram120 box27658_2_gram121
private theorem box27658_2_gram119_checked : box27658_2_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram118_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram119_run box27658_2_gram119_left_eq box27658_2_gram119_right_eq box27658_2_gram120_checked box27658_2_gram121_checked

private def box27658_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram118_right.bind (run row27658Orientation.signs 5 0x40315471437150717310))).map Grid.toRows)
private def box27658_2_gram122_run0 : Option (Grid 12) := box27658_2_gram122_run0Rows.map Grid.ofRows
private theorem box27658_2_gram122_run0_eq : (box27658_2_gram118_right.bind (run row27658Orientation.signs 5 0x40315471437150717310)) = box27658_2_gram122_run0 := by decide +kernel

private theorem box27658_2_gram122_run : box27658_2_gram118_right.bind (run row27658Orientation.signs 5 0x40315471437150717310) = box27658_2_gram122_run0 :=
  box27658_2_gram122_run0_eq

private def box27658_2_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram122_run0 0 0 0 7 (128056984854295) false).map Grid.toRows)
private def box27658_2_gram122_left : Option (Grid 12) := box27658_2_gram122_leftRows.map Grid.ofRows
private theorem box27658_2_gram122_left_eq : splitChild? row27658Orientation.signs box27658_2_gram122_run0 0 0 0 7 (128056984854295) false = box27658_2_gram122_left := by decide +kernel

private def box27658_2_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram122_run0 0 0 0 7 (128056984854295) true).map Grid.toRows)
private def box27658_2_gram122_right : Option (Grid 12) := box27658_2_gram122_rightRows.map Grid.ofRows
private theorem box27658_2_gram122_right_eq : splitChild? row27658Orientation.signs box27658_2_gram122_run0 0 0 0 7 (128056984854295) true = box27658_2_gram122_right := by decide +kernel

private def box27658_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram122_left.bind (run row27658Orientation.signs 27 0x21b8b296b176b6a5b673925365326132527153418270b1702170b740b5409540b084b083657361732173807376324371407132707310))).map Grid.toRows)
private def box27658_2_gram123_run0 : Option (Grid 12) := box27658_2_gram123_run0Rows.map Grid.ofRows
private theorem box27658_2_gram123_run0_eq : (box27658_2_gram122_left.bind (run row27658Orientation.signs 27 0x21b8b296b176b6a5b673925365326132527153418270b1702170b740b5409540b084b083657361732173807376324371407132707310)) = box27658_2_gram123_run0 := by decide +kernel

private theorem box27658_2_gram123_run : box27658_2_gram122_left.bind (run row27658Orientation.signs 27 0x21b8b296b176b6a5b673925365326132527153418270b1702170b740b5409540b084b083657361732173807376324371407132707310) = box27658_2_gram123_run0 :=
  box27658_2_gram123_run0_eq

def box27658_2_gram123 : Tree 12 := .close 27 0x21b8b296b176b6a5b673925365326132527153418270b1702170b740b5409540b084b083657361732173807376324371407132707310
private theorem box27658_2_gram123_checked : box27658_2_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram122_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram123_run (by decide +kernel)

private def box27658_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram122_right.bind (run row27658Orientation.signs 21 0x2175526365bab640b540b0844071534140316470b0832173807360736072763243718071507132707310))).map Grid.toRows)
private def box27658_2_gram124_run0 : Option (Grid 12) := box27658_2_gram124_run0Rows.map Grid.ofRows
private theorem box27658_2_gram124_run0_eq : (box27658_2_gram122_right.bind (run row27658Orientation.signs 21 0x2175526365bab640b540b0844071534140316470b0832173807360736072763243718071507132707310)) = box27658_2_gram124_run0 := by decide +kernel

private theorem box27658_2_gram124_run : box27658_2_gram122_right.bind (run row27658Orientation.signs 21 0x2175526365bab640b540b0844071534140316470b0832173807360736072763243718071507132707310) = box27658_2_gram124_run0 :=
  box27658_2_gram124_run0_eq

def box27658_2_gram124 : Tree 12 := .close 21 0x2175526365bab640b540b0844071534140316470b0832173807360736072763243718071507132707310
private theorem box27658_2_gram124_checked : box27658_2_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram122_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram124_run (by decide +kernel)

def box27658_2_gram122 : Tree 12 := .split 5 0x40315471437150717310 0 7 (128056984854295) box27658_2_gram123 box27658_2_gram124
private theorem box27658_2_gram122_checked : box27658_2_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram118_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram122_run box27658_2_gram122_left_eq box27658_2_gram122_right_eq box27658_2_gram123_checked box27658_2_gram124_checked

def box27658_2_gram118 : Tree 12 := .split 5 0xb3846072435080715071 1 7 (-69999104331162) box27658_2_gram119 box27658_2_gram122
private theorem box27658_2_gram118_checked : box27658_2_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram112_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram118_run box27658_2_gram118_left_eq box27658_2_gram118_right_eq box27658_2_gram119_checked box27658_2_gram122_checked

def box27658_2_gram112 : Tree 12 := .split 3 0x954080715071 0 7 (122146276700063) box27658_2_gram113 box27658_2_gram118
private theorem box27658_2_gram112_checked : box27658_2_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram111_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram112_run box27658_2_gram112_left_eq box27658_2_gram112_right_eq box27658_2_gram113_checked box27658_2_gram118_checked

private def box27658_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram111_right.bind (run row27658Orientation.signs 32 0xb0847154b1938073b3849174217491545471407142704350974095407310507471549053547150714071534143509540507471549053547143715071407153414350954071549053547143715071407153414350954050747154b083807397534253905354718071507140715341403132704350954073107154547143715071b397715454717310))).map Grid.toRows)
private def box27658_2_gram125_run0 : Option (Grid 12) := box27658_2_gram125_run0Rows.map Grid.ofRows
private theorem box27658_2_gram125_run0_eq : (box27658_2_gram111_right.bind (run row27658Orientation.signs 32 0xb0847154b1938073b3849174217491545471407142704350974095407310507471549053547150714071534143509540507471549053547143715071407153414350954071549053547143715071407153414350954050747154b083807397534253905354718071507140715341403132704350954073107154547143715071b397715454717310)) = box27658_2_gram125_run0 := by decide +kernel

private def box27658_2_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram125_run0.bind (run row27658Orientation.signs 32 0xb0847154b1938073b3849174217491545471407142704350974095407310507471549053547150714071534143509540507471549053547143715071407153414350954071549053))).map Grid.toRows)
private def box27658_2_gram125_run32 : Option (Grid 12) := box27658_2_gram125_run32Rows.map Grid.ofRows
private theorem box27658_2_gram125_run32_eq : (box27658_2_gram125_run0.bind (run row27658Orientation.signs 32 0xb0847154b1938073b3849174217491545471407142704350974095407310507471549053547150714071534143509540507471549053547143715071407153414350954071549053)) = box27658_2_gram125_run32 := by decide +kernel

private def box27658_2_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram125_run32.bind (run row27658Orientation.signs 4 0xb0847154b1938073))).map Grid.toRows)
private def box27658_2_gram125_run64 : Option (Grid 12) := box27658_2_gram125_run64Rows.map Grid.ofRows
private theorem box27658_2_gram125_run64_eq : (box27658_2_gram125_run32.bind (run row27658Orientation.signs 4 0xb0847154b1938073)) = box27658_2_gram125_run64 := by decide +kernel

private theorem box27658_2_gram125_run : box27658_2_gram111_right.bind (run row27658Orientation.signs 68 0xb0847154b1938073b3849174217491545471407142704350974095407310507471549053547150714071534143509540507471549053547143715071407153414350954071549053547143715071407153414350954050747154b083807397534253905354718071507140715341403132704350954073107154547143715071b397715454717310) = box27658_2_gram125_run64 :=
  run_from_eq row27658Orientation.signs 32 36 0xb0847154b1938073b3849174217491545471407142704350974095407310507471549053547150714071534143509540507471549053547143715071407153414350954071549053547143715071407153414350954050747154b083807397534253905354718071507140715341403132704350954073107154547143715071b397715454717310 box27658_2_gram125_run0_eq (run_from_eq row27658Orientation.signs 32 4 0xb0847154b1938073b3849174217491545471407142704350974095407310507471549053547150714071534143509540507471549053547143715071407153414350954071549053 box27658_2_gram125_run32_eq (box27658_2_gram125_run64_eq))

private def box27658_2_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram125_run64 0 0 0 7 (122146276700063) false).map Grid.toRows)
private def box27658_2_gram125_left : Option (Grid 12) := box27658_2_gram125_leftRows.map Grid.ofRows
private theorem box27658_2_gram125_left_eq : splitChild? row27658Orientation.signs box27658_2_gram125_run64 0 0 0 7 (122146276700063) false = box27658_2_gram125_left := by decide +kernel

private def box27658_2_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram125_run64 0 0 0 7 (122146276700063) true).map Grid.toRows)
private def box27658_2_gram125_right : Option (Grid 12) := box27658_2_gram125_rightRows.map Grid.ofRows
private theorem box27658_2_gram125_right_eq : splitChild? row27658Orientation.signs box27658_2_gram125_run64 0 0 0 7 (122146276700063) true = box27658_2_gram125_right := by decide +kernel

private def box27658_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram125_left.bind (run row27658Orientation.signs 18 0xb482b281847182714271b2969253b64381324371827152715321b2909270327021707310))).map Grid.toRows)
private def box27658_2_gram126_run0 : Option (Grid 12) := box27658_2_gram126_run0Rows.map Grid.ofRows
private theorem box27658_2_gram126_run0_eq : (box27658_2_gram125_left.bind (run row27658Orientation.signs 18 0xb482b281847182714271b2969253b64381324371827152715321b2909270327021707310)) = box27658_2_gram126_run0 := by decide +kernel

private theorem box27658_2_gram126_run : box27658_2_gram125_left.bind (run row27658Orientation.signs 18 0xb482b281847182714271b2969253b64381324371827152715321b2909270327021707310) = box27658_2_gram126_run0 :=
  box27658_2_gram126_run0_eq

def box27658_2_gram126 : Tree 12 := .close 18 0xb482b281847182714271b2969253b64381324371827152715321b2909270327021707310
private theorem box27658_2_gram126_checked : box27658_2_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram125_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram126_run (by decide +kernel)

private def box27658_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram125_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b1849253653281326132827152712170b1502150b740b5409540531065ba6197b084b67380737632b7818071507140713270b7409740b5407310))).map Grid.toRows)
private def box27658_2_gram127_run0 : Option (Grid 12) := box27658_2_gram127_run0Rows.map Grid.ofRows
private theorem box27658_2_gram127_run0_eq : (box27658_2_gram125_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b1849253653281326132827152712170b1502150b740b5409540531065ba6197b084b67380737632b7818071507140713270b7409740b5407310)) = box27658_2_gram127_run0 := by decide +kernel

private def box27658_2_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram127_run0.bind (run row27658Orientation.signs 1 0x21b8))).map Grid.toRows)
private def box27658_2_gram127_run32 : Option (Grid 12) := box27658_2_gram127_run32Rows.map Grid.ofRows
private theorem box27658_2_gram127_run32_eq : (box27658_2_gram127_run0.bind (run row27658Orientation.signs 1 0x21b8)) = box27658_2_gram127_run32 := by decide +kernel

private theorem box27658_2_gram127_run : box27658_2_gram125_right.bind (run row27658Orientation.signs 33 0x21b8b296b176b6a5b1849253653281326132827152712170b1502150b740b5409540531065ba6197b084b67380737632b7818071507140713270b7409740b5407310) = box27658_2_gram127_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x21b8b296b176b6a5b1849253653281326132827152712170b1502150b740b5409540531065ba6197b084b67380737632b7818071507140713270b7409740b5407310 box27658_2_gram127_run0_eq (box27658_2_gram127_run32_eq)

def box27658_2_gram127 : Tree 12 := .close 33 0x21b8b296b176b6a5b1849253653281326132827152712170b1502150b740b5409540531065ba6197b084b67380737632b7818071507140713270b7409740b5407310
private theorem box27658_2_gram127_checked : box27658_2_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram125_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram127_run (by decide +kernel)

def box27658_2_gram125 : Tree 12 := .split 68 0xb0847154b1938073b3849174217491545471407142704350974095407310507471549053547150714071534143509540507471549053547143715071407153414350954071549053547143715071407153414350954050747154b083807397534253905354718071507140715341403132704350954073107154547143715071b397715454717310 0 7 (122146276700063) box27658_2_gram126 box27658_2_gram127
private theorem box27658_2_gram125_checked : box27658_2_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram111_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram125_run box27658_2_gram125_left_eq box27658_2_gram125_right_eq box27658_2_gram126_checked box27658_2_gram127_checked

def box27658_2_gram111 : Tree 12 := .split 0 0x0 1 7 (-62645857819450) box27658_2_gram112 box27658_2_gram125
private theorem box27658_2_gram111_checked : box27658_2_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram110_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram111_run box27658_2_gram111_left_eq box27658_2_gram111_right_eq box27658_2_gram112_checked box27658_2_gram125_checked

private def box27658_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram110_right.bind (run row27658Orientation.signs 3 0xb38443505071))).map Grid.toRows)
private def box27658_2_gram128_run0 : Option (Grid 12) := box27658_2_gram128_run0Rows.map Grid.ofRows
private theorem box27658_2_gram128_run0_eq : (box27658_2_gram110_right.bind (run row27658Orientation.signs 3 0xb38443505071)) = box27658_2_gram128_run0 := by decide +kernel

private theorem box27658_2_gram128_run : box27658_2_gram110_right.bind (run row27658Orientation.signs 3 0xb38443505071) = box27658_2_gram128_run0 :=
  box27658_2_gram128_run0_eq

private def box27658_2_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram128_run0 0 0 1 7 (-62645857819450) false).map Grid.toRows)
private def box27658_2_gram128_left : Option (Grid 12) := box27658_2_gram128_leftRows.map Grid.ofRows
private theorem box27658_2_gram128_left_eq : splitChild? row27658Orientation.signs box27658_2_gram128_run0 0 0 1 7 (-62645857819450) false = box27658_2_gram128_left := by decide +kernel

private def box27658_2_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram128_run0 0 0 1 7 (-62645857819450) true).map Grid.toRows)
private def box27658_2_gram128_right : Option (Grid 12) := box27658_2_gram128_rightRows.map Grid.ofRows
private theorem box27658_2_gram128_right_eq : splitChild? row27658Orientation.signs box27658_2_gram128_run0 0 0 1 7 (-62645857819450) true = box27658_2_gram128_right := by decide +kernel

private def box27658_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram128_left.bind (run row27658Orientation.signs 13 0x954086727632403182704350b083547143718071507132707310))).map Grid.toRows)
private def box27658_2_gram129_run0 : Option (Grid 12) := box27658_2_gram129_run0Rows.map Grid.ofRows
private theorem box27658_2_gram129_run0_eq : (box27658_2_gram128_left.bind (run row27658Orientation.signs 13 0x954086727632403182704350b083547143718071507132707310)) = box27658_2_gram129_run0 := by decide +kernel

private theorem box27658_2_gram129_run : box27658_2_gram128_left.bind (run row27658Orientation.signs 13 0x954086727632403182704350b083547143718071507132707310) = box27658_2_gram129_run0 :=
  box27658_2_gram129_run0_eq

private def box27658_2_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram129_run0 0 0 0 7 (145789109316991) false).map Grid.toRows)
private def box27658_2_gram129_left : Option (Grid 12) := box27658_2_gram129_leftRows.map Grid.ofRows
private theorem box27658_2_gram129_left_eq : splitChild? row27658Orientation.signs box27658_2_gram129_run0 0 0 0 7 (145789109316991) false = box27658_2_gram129_left := by decide +kernel

private def box27658_2_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram129_run0 0 0 0 7 (145789109316991) true).map Grid.toRows)
private def box27658_2_gram129_right : Option (Grid 12) := box27658_2_gram129_rightRows.map Grid.ofRows
private theorem box27658_2_gram129_right_eq : splitChild? row27658Orientation.signs box27658_2_gram129_run0 0 0 0 7 (145789109316991) true = box27658_2_gram129_right := by decide +kernel

private def box27658_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram129_left.bind (run row27658Orientation.signs 3 0x617382707310))).map Grid.toRows)
private def box27658_2_gram130_run0 : Option (Grid 12) := box27658_2_gram130_run0Rows.map Grid.ofRows
private theorem box27658_2_gram130_run0_eq : (box27658_2_gram129_left.bind (run row27658Orientation.signs 3 0x617382707310)) = box27658_2_gram130_run0 := by decide +kernel

private theorem box27658_2_gram130_run : box27658_2_gram129_left.bind (run row27658Orientation.signs 3 0x617382707310) = box27658_2_gram130_run0 :=
  box27658_2_gram130_run0_eq

private def box27658_2_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram130_run0 0 0 1 7 (-69999104331162) false).map Grid.toRows)
private def box27658_2_gram130_left : Option (Grid 12) := box27658_2_gram130_leftRows.map Grid.ofRows
private theorem box27658_2_gram130_left_eq : splitChild? row27658Orientation.signs box27658_2_gram130_run0 0 0 1 7 (-69999104331162) false = box27658_2_gram130_left := by decide +kernel

private def box27658_2_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram130_run0 0 0 1 7 (-69999104331162) true).map Grid.toRows)
private def box27658_2_gram130_right : Option (Grid 12) := box27658_2_gram130_rightRows.map Grid.ofRows
private theorem box27658_2_gram130_right_eq : splitChild? row27658Orientation.signs box27658_2_gram130_run0 0 0 1 7 (-69999104331162) true = box27658_2_gram130_right := by decide +kernel

private def box27658_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram130_left.bind (run row27658Orientation.signs 27 0x96539562536263523250954065bab695527392539053653253414031b59032509540b084527390535471537143718071507132707310))).map Grid.toRows)
private def box27658_2_gram131_run0 : Option (Grid 12) := box27658_2_gram131_run0Rows.map Grid.ofRows
private theorem box27658_2_gram131_run0_eq : (box27658_2_gram130_left.bind (run row27658Orientation.signs 27 0x96539562536263523250954065bab695527392539053653253414031b59032509540b084527390535471537143718071507132707310)) = box27658_2_gram131_run0 := by decide +kernel

private theorem box27658_2_gram131_run : box27658_2_gram130_left.bind (run row27658Orientation.signs 27 0x96539562536263523250954065bab695527392539053653253414031b59032509540b084527390535471537143718071507132707310) = box27658_2_gram131_run0 :=
  box27658_2_gram131_run0_eq

def box27658_2_gram131 : Tree 12 := .close 27 0x96539562536263523250954065bab695527392539053653253414031b59032509540b084527390535471537143718071507132707310
private theorem box27658_2_gram131_checked : box27658_2_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram130_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram131_run (by decide +kernel)

private def box27658_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram130_right.bind (run row27658Orientation.signs 32 0x52bab287b5a6b2a6a296b6a5b683b763b590a95065ba86b9b376b6a5b0a5b593b673b763a062a05265baa296b376b6a5b673b76392536053b590a9509840954065bab376b6a5b673b763a062a052b590b376b6a5a26590536053b590954065bab6739053b7818671b5909540b1846174b1939053763265323250b74095409140b084917490535341403197409540b384905354714371827150712170))).map Grid.toRows)
private def box27658_2_gram132_run0 : Option (Grid 12) := box27658_2_gram132_run0Rows.map Grid.ofRows
private theorem box27658_2_gram132_run0_eq : (box27658_2_gram130_right.bind (run row27658Orientation.signs 32 0x52bab287b5a6b2a6a296b6a5b683b763b590a95065ba86b9b376b6a5b0a5b593b673b763a062a05265baa296b376b6a5b673b76392536053b590a9509840954065bab376b6a5b673b763a062a052b590b376b6a5a26590536053b590954065bab6739053b7818671b5909540b1846174b1939053763265323250b74095409140b084917490535341403197409540b384905354714371827150712170)) = box27658_2_gram132_run0 := by decide +kernel

private def box27658_2_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram132_run0.bind (run row27658Orientation.signs 32 0x52bab287b5a6b2a6a296b6a5b683b763b590a95065ba86b9b376b6a5b0a5b593b673b763a062a05265baa296b376b6a5b673b76392536053b590a9509840954065bab376b6a5b673b763a062a052b590b376b6a5a26590536053b590))).map Grid.toRows)
private def box27658_2_gram132_run32 : Option (Grid 12) := box27658_2_gram132_run32Rows.map Grid.ofRows
private theorem box27658_2_gram132_run32_eq : (box27658_2_gram132_run0.bind (run row27658Orientation.signs 32 0x52bab287b5a6b2a6a296b6a5b683b763b590a95065ba86b9b376b6a5b0a5b593b673b763a062a05265baa296b376b6a5b673b76392536053b590a9509840954065bab376b6a5b673b763a062a052b590b376b6a5a26590536053b590)) = box27658_2_gram132_run32 := by decide +kernel

private def box27658_2_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram132_run32.bind (run row27658Orientation.signs 14 0x52bab287b5a6b2a6a296b6a5b683b763b590a95065ba86b9b376b6a5))).map Grid.toRows)
private def box27658_2_gram132_run64 : Option (Grid 12) := box27658_2_gram132_run64Rows.map Grid.ofRows
private theorem box27658_2_gram132_run64_eq : (box27658_2_gram132_run32.bind (run row27658Orientation.signs 14 0x52bab287b5a6b2a6a296b6a5b683b763b590a95065ba86b9b376b6a5)) = box27658_2_gram132_run64 := by decide +kernel

private theorem box27658_2_gram132_run : box27658_2_gram130_right.bind (run row27658Orientation.signs 78 0x52bab287b5a6b2a6a296b6a5b683b763b590a95065ba86b9b376b6a5b0a5b593b673b763a062a05265baa296b376b6a5b673b76392536053b590a9509840954065bab376b6a5b673b763a062a052b590b376b6a5a26590536053b590954065bab6739053b7818671b5909540b1846174b1939053763265323250b74095409140b084917490535341403197409540b384905354714371827150712170) = box27658_2_gram132_run64 :=
  run_from_eq row27658Orientation.signs 32 46 0x52bab287b5a6b2a6a296b6a5b683b763b590a95065ba86b9b376b6a5b0a5b593b673b763a062a05265baa296b376b6a5b673b76392536053b590a9509840954065bab376b6a5b673b763a062a052b590b376b6a5a26590536053b590954065bab6739053b7818671b5909540b1846174b1939053763265323250b74095409140b084917490535341403197409540b384905354714371827150712170 box27658_2_gram132_run0_eq (run_from_eq row27658Orientation.signs 32 14 0x52bab287b5a6b2a6a296b6a5b683b763b590a95065ba86b9b376b6a5b0a5b593b673b763a062a05265baa296b376b6a5b673b76392536053b590a9509840954065bab376b6a5b673b763a062a052b590b376b6a5a26590536053b590 box27658_2_gram132_run32_eq (box27658_2_gram132_run64_eq))

def box27658_2_gram132 : Tree 12 := .close 78 0x52bab287b5a6b2a6a296b6a5b683b763b590a95065ba86b9b376b6a5b0a5b593b673b763a062a05265baa296b376b6a5b673b76392536053b590a9509840954065bab376b6a5b673b763a062a052b590b376b6a5a26590536053b590954065bab6739053b7818671b5909540b1846174b1939053763265323250b74095409140b084917490535341403197409540b384905354714371827150712170
private theorem box27658_2_gram132_checked : box27658_2_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram130_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram132_run (by decide +kernel)

def box27658_2_gram130 : Tree 12 := .split 3 0x617382707310 1 7 (-69999104331162) box27658_2_gram131 box27658_2_gram132
private theorem box27658_2_gram130_checked : box27658_2_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram129_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram130_run box27658_2_gram130_left_eq box27658_2_gram130_right_eq box27658_2_gram131_checked box27658_2_gram132_checked

private def box27658_2_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram129_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_2_gram133_run0 : Option (Grid 12) := box27658_2_gram133_run0Rows.map Grid.ofRows
private theorem box27658_2_gram133_run0_eq : (box27658_2_gram129_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_2_gram133_run0 := by decide +kernel

private theorem box27658_2_gram133_run : box27658_2_gram129_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_2_gram133_run0 :=
  box27658_2_gram133_run0_eq

def box27658_2_gram133 : Tree 12 := .close 1 0x7210
private theorem box27658_2_gram133_checked : box27658_2_gram133.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram129_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram133_run (by decide +kernel)

def box27658_2_gram129 : Tree 12 := .split 13 0x954086727632403182704350b083547143718071507132707310 0 7 (145789109316991) box27658_2_gram130 box27658_2_gram133
private theorem box27658_2_gram129_checked : box27658_2_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram128_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram129_run box27658_2_gram129_left_eq box27658_2_gram129_right_eq box27658_2_gram130_checked box27658_2_gram133_checked

private def box27658_2_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram128_right.bind (run row27658Orientation.signs 32 0xb182b15282b1b281b2718271b7212130b5a6b296b6a5b695329592656532b781b590b29092503250b740954065bab695b184b084b193905365328071507153414031b5904350325095409140b384b084915471549053547143718071507153414031435095407154905354714371507153414031435095407154b0839053547143718071507153414031435095407154547143715071))).map Grid.toRows)
private def box27658_2_gram134_run0 : Option (Grid 12) := box27658_2_gram134_run0Rows.map Grid.ofRows
private theorem box27658_2_gram134_run0_eq : (box27658_2_gram128_right.bind (run row27658Orientation.signs 32 0xb182b15282b1b281b2718271b7212130b5a6b296b6a5b695329592656532b781b590b29092503250b740954065bab695b184b084b193905365328071507153414031b5904350325095409140b384b084915471549053547143718071507153414031435095407154905354714371507153414031435095407154b0839053547143718071507153414031435095407154547143715071)) = box27658_2_gram134_run0 := by decide +kernel

private def box27658_2_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram134_run0.bind (run row27658Orientation.signs 32 0xb182b15282b1b281b2718271b7212130b5a6b296b6a5b695329592656532b781b590b29092503250b740954065bab695b184b084b193905365328071507153414031b5904350325095409140b384b084915471549053))).map Grid.toRows)
private def box27658_2_gram134_run32 : Option (Grid 12) := box27658_2_gram134_run32Rows.map Grid.ofRows
private theorem box27658_2_gram134_run32_eq : (box27658_2_gram134_run0.bind (run row27658Orientation.signs 32 0xb182b15282b1b281b2718271b7212130b5a6b296b6a5b695329592656532b781b590b29092503250b740954065bab695b184b084b193905365328071507153414031b5904350325095409140b384b084915471549053)) = box27658_2_gram134_run32 := by decide +kernel

private def box27658_2_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram134_run32.bind (run row27658Orientation.signs 11 0xb182b15282b1b281b2718271b7212130b5a6b296b6a5))).map Grid.toRows)
private def box27658_2_gram134_run64 : Option (Grid 12) := box27658_2_gram134_run64Rows.map Grid.ofRows
private theorem box27658_2_gram134_run64_eq : (box27658_2_gram134_run32.bind (run row27658Orientation.signs 11 0xb182b15282b1b281b2718271b7212130b5a6b296b6a5)) = box27658_2_gram134_run64 := by decide +kernel

private theorem box27658_2_gram134_run : box27658_2_gram128_right.bind (run row27658Orientation.signs 75 0xb182b15282b1b281b2718271b7212130b5a6b296b6a5b695329592656532b781b590b29092503250b740954065bab695b184b084b193905365328071507153414031b5904350325095409140b384b084915471549053547143718071507153414031435095407154905354714371507153414031435095407154b0839053547143718071507153414031435095407154547143715071) = box27658_2_gram134_run64 :=
  run_from_eq row27658Orientation.signs 32 43 0xb182b15282b1b281b2718271b7212130b5a6b296b6a5b695329592656532b781b590b29092503250b740954065bab695b184b084b193905365328071507153414031b5904350325095409140b384b084915471549053547143718071507153414031435095407154905354714371507153414031435095407154b0839053547143718071507153414031435095407154547143715071 box27658_2_gram134_run0_eq (run_from_eq row27658Orientation.signs 32 11 0xb182b15282b1b281b2718271b7212130b5a6b296b6a5b695329592656532b781b590b29092503250b740954065bab695b184b084b193905365328071507153414031b5904350325095409140b384b084915471549053 box27658_2_gram134_run32_eq (box27658_2_gram134_run64_eq))

def box27658_2_gram134 : Tree 12 := .close 75 0xb182b15282b1b281b2718271b7212130b5a6b296b6a5b695329592656532b781b590b29092503250b740954065bab695b184b084b193905365328071507153414031b5904350325095409140b384b084915471549053547143718071507153414031435095407154905354714371507153414031435095407154b0839053547143718071507153414031435095407154547143715071
private theorem box27658_2_gram134_checked : box27658_2_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram128_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram134_run (by decide +kernel)

def box27658_2_gram128 : Tree 12 := .split 3 0xb38443505071 1 7 (-62645857819450) box27658_2_gram129 box27658_2_gram134
private theorem box27658_2_gram128_checked : box27658_2_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram110_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram128_run box27658_2_gram128_left_eq box27658_2_gram128_right_eq box27658_2_gram129_checked box27658_2_gram134_checked

def box27658_2_gram110 : Tree 12 := .split 0 0x0 0 7 (133967693008527) box27658_2_gram111 box27658_2_gram128
private theorem box27658_2_gram110_checked : box27658_2_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram109_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram110_run box27658_2_gram110_left_eq box27658_2_gram110_right_eq box27658_2_gram111_checked box27658_2_gram128_checked

private def box27658_2_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram109_right.bind (run row27658Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27658_2_gram135_run0 : Option (Grid 12) := box27658_2_gram135_run0Rows.map Grid.ofRows
private theorem box27658_2_gram135_run0_eq : (box27658_2_gram109_right.bind (run row27658Orientation.signs 1 0x7541)) = box27658_2_gram135_run0 := by decide +kernel

private theorem box27658_2_gram135_run : box27658_2_gram109_right.bind (run row27658Orientation.signs 1 0x7541) = box27658_2_gram135_run0 :=
  box27658_2_gram135_run0_eq

def box27658_2_gram135 : Tree 12 := .close 1 0x7541
private theorem box27658_2_gram135_checked : box27658_2_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram109_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram135_run (by decide +kernel)

def box27658_2_gram109 : Tree 12 := .split 0 0x0 1 7 (-47939364796026) box27658_2_gram110 box27658_2_gram135
private theorem box27658_2_gram109_checked : box27658_2_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram108_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram109_run box27658_2_gram109_left_eq box27658_2_gram109_right_eq box27658_2_gram110_checked box27658_2_gram135_checked

private def box27658_2_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram108_right.bind (run row27658Orientation.signs 3 0x721071545470))).map Grid.toRows)
private def box27658_2_gram136_run0 : Option (Grid 12) := box27658_2_gram136_run0Rows.map Grid.ofRows
private theorem box27658_2_gram136_run0_eq : (box27658_2_gram108_right.bind (run row27658Orientation.signs 3 0x721071545470)) = box27658_2_gram136_run0 := by decide +kernel

private theorem box27658_2_gram136_run : box27658_2_gram108_right.bind (run row27658Orientation.signs 3 0x721071545470) = box27658_2_gram136_run0 :=
  box27658_2_gram136_run0_eq

def box27658_2_gram136 : Tree 12 := .close 3 0x721071545470
private theorem box27658_2_gram136_checked : box27658_2_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram108_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram136_run (by decide +kernel)

def box27658_2_gram108 : Tree 12 := .split 2 0x85415471 0 7 (157610525625455) box27658_2_gram109 box27658_2_gram136
theorem box27658_2_gram108_checked : box27658_2_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram86_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram108_run box27658_2_gram108_left_eq box27658_2_gram108_right_eq box27658_2_gram109_checked box27658_2_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
