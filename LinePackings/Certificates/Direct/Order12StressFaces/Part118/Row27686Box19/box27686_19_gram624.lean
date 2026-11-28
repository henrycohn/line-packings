module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram624_run : box27686_19_gram586_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram586_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram586_right

private def box27686_19_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram586_right 0 0 3 7 (64748768660007) false).map Grid.toRows)
private def box27686_19_gram624_left : Option (Grid 12) := box27686_19_gram624_leftRows.map Grid.ofRows
private theorem box27686_19_gram624_left_eq : splitChild? row27686Orientation.signs box27686_19_gram586_right 0 0 3 7 (64748768660007) false = box27686_19_gram624_left := by decide +kernel

private def box27686_19_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram586_right 0 0 3 7 (64748768660007) true).map Grid.toRows)
private def box27686_19_gram624_right : Option (Grid 12) := box27686_19_gram624_rightRows.map Grid.ofRows
private theorem box27686_19_gram624_right_eq : splitChild? row27686Orientation.signs box27686_19_gram586_right 0 0 3 7 (64748768660007) true = box27686_19_gram624_right := by decide +kernel

private theorem box27686_19_gram625_run : box27686_19_gram624_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram624_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram624_left

private def box27686_19_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram624_left 0 0 1 10 (161577011761072) false).map Grid.toRows)
private def box27686_19_gram625_left : Option (Grid 12) := box27686_19_gram625_leftRows.map Grid.ofRows
private theorem box27686_19_gram625_left_eq : splitChild? row27686Orientation.signs box27686_19_gram624_left 0 0 1 10 (161577011761072) false = box27686_19_gram625_left := by decide +kernel

private def box27686_19_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram624_left 0 0 1 10 (161577011761072) true).map Grid.toRows)
private def box27686_19_gram625_right : Option (Grid 12) := box27686_19_gram625_rightRows.map Grid.ofRows
private theorem box27686_19_gram625_right_eq : splitChild? row27686Orientation.signs box27686_19_gram624_left 0 0 1 10 (161577011761072) true = box27686_19_gram625_right := by decide +kernel

private theorem box27686_19_gram626_run : box27686_19_gram625_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram625_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram625_left

private def box27686_19_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram625_left 0 0 1 7 (-151829810145469) false).map Grid.toRows)
private def box27686_19_gram626_left : Option (Grid 12) := box27686_19_gram626_leftRows.map Grid.ofRows
private theorem box27686_19_gram626_left_eq : splitChild? row27686Orientation.signs box27686_19_gram625_left 0 0 1 7 (-151829810145469) false = box27686_19_gram626_left := by decide +kernel

private def box27686_19_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram625_left 0 0 1 7 (-151829810145469) true).map Grid.toRows)
private def box27686_19_gram626_right : Option (Grid 12) := box27686_19_gram626_rightRows.map Grid.ofRows
private theorem box27686_19_gram626_right_eq : splitChild? row27686Orientation.signs box27686_19_gram625_left 0 0 1 7 (-151829810145469) true = box27686_19_gram626_right := by decide +kernel

private def box27686_19_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram626_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_19_gram627_run0 : Option (Grid 12) := box27686_19_gram627_run0Rows.map Grid.ofRows
private theorem box27686_19_gram627_run0_eq : (box27686_19_gram626_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_19_gram627_run0 := by decide +kernel

private theorem box27686_19_gram627_run : box27686_19_gram626_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_19_gram627_run0 :=
  box27686_19_gram627_run0_eq

def box27686_19_gram627 : Tree 12 := .close 3 0x321021733271
private theorem box27686_19_gram627_checked : box27686_19_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram627_run (by decide +kernel)

private def box27686_19_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram626_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_19_gram628_run0 : Option (Grid 12) := box27686_19_gram628_run0Rows.map Grid.ofRows
private theorem box27686_19_gram628_run0_eq : (box27686_19_gram626_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_19_gram628_run0 := by decide +kernel

private theorem box27686_19_gram628_run : box27686_19_gram626_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_19_gram628_run0 :=
  box27686_19_gram628_run0_eq

private def box27686_19_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram628_run0 0 0 3 7 (40959856402035) false).map Grid.toRows)
private def box27686_19_gram628_left : Option (Grid 12) := box27686_19_gram628_leftRows.map Grid.ofRows
private theorem box27686_19_gram628_left_eq : splitChild? row27686Orientation.signs box27686_19_gram628_run0 0 0 3 7 (40959856402035) false = box27686_19_gram628_left := by decide +kernel

private def box27686_19_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram628_run0 0 0 3 7 (40959856402035) true).map Grid.toRows)
private def box27686_19_gram628_right : Option (Grid 12) := box27686_19_gram628_rightRows.map Grid.ofRows
private theorem box27686_19_gram628_right_eq : splitChild? row27686Orientation.signs box27686_19_gram628_run0 0 0 3 7 (40959856402035) true = box27686_19_gram628_right := by decide +kernel

private def box27686_19_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram628_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_19_gram629_run0 : Option (Grid 12) := box27686_19_gram629_run0Rows.map Grid.ofRows
private theorem box27686_19_gram629_run0_eq : (box27686_19_gram628_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_19_gram629_run0 := by decide +kernel

private theorem box27686_19_gram629_run : box27686_19_gram628_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_19_gram629_run0 :=
  box27686_19_gram629_run0_eq

private def box27686_19_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram629_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram629_left : Option (Grid 12) := box27686_19_gram629_leftRows.map Grid.ofRows
private theorem box27686_19_gram629_left_eq : splitChild? row27686Orientation.signs box27686_19_gram629_run0 0 0 1 10 (138624396537688) false = box27686_19_gram629_left := by decide +kernel

private def box27686_19_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram629_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram629_right : Option (Grid 12) := box27686_19_gram629_rightRows.map Grid.ofRows
private theorem box27686_19_gram629_right_eq : splitChild? row27686Orientation.signs box27686_19_gram629_run0 0 0 1 10 (138624396537688) true = box27686_19_gram629_right := by decide +kernel

private def box27686_19_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram629_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_19_gram630_run0 : Option (Grid 12) := box27686_19_gram630_run0Rows.map Grid.ofRows
private theorem box27686_19_gram630_run0_eq : (box27686_19_gram629_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_19_gram630_run0 := by decide +kernel

private theorem box27686_19_gram630_run : box27686_19_gram629_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_19_gram630_run0 :=
  box27686_19_gram630_run0_eq

private def box27686_19_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram630_run0 0 0 1 7 (-133750795729887) false).map Grid.toRows)
private def box27686_19_gram630_left : Option (Grid 12) := box27686_19_gram630_leftRows.map Grid.ofRows
private theorem box27686_19_gram630_left_eq : splitChild? row27686Orientation.signs box27686_19_gram630_run0 0 0 1 7 (-133750795729887) false = box27686_19_gram630_left := by decide +kernel

private def box27686_19_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram630_run0 0 0 1 7 (-133750795729887) true).map Grid.toRows)
private def box27686_19_gram630_right : Option (Grid 12) := box27686_19_gram630_rightRows.map Grid.ofRows
private theorem box27686_19_gram630_right_eq : splitChild? row27686Orientation.signs box27686_19_gram630_run0 0 0 1 7 (-133750795729887) true = box27686_19_gram630_right := by decide +kernel

private def box27686_19_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram630_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a4715471437175317031))).map Grid.toRows)
private def box27686_19_gram631_run0 : Option (Grid 12) := box27686_19_gram631_run0Rows.map Grid.ofRows
private theorem box27686_19_gram631_run0_eq : (box27686_19_gram630_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a4715471437175317031)) = box27686_19_gram631_run0 := by decide +kernel

private theorem box27686_19_gram631_run : box27686_19_gram630_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a4715471437175317031) = box27686_19_gram631_run0 :=
  box27686_19_gram631_run0_eq

def box27686_19_gram631 : Tree 12 := .close 29 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a4715471437175317031
private theorem box27686_19_gram631_checked : box27686_19_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram630_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram631_run (by decide +kernel)

private def box27686_19_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram630_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371))).map Grid.toRows)
private def box27686_19_gram632_run0 : Option (Grid 12) := box27686_19_gram632_run0Rows.map Grid.ofRows
private theorem box27686_19_gram632_run0_eq : (box27686_19_gram630_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371)) = box27686_19_gram632_run0 := by decide +kernel

private theorem box27686_19_gram632_run : box27686_19_gram630_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371) = box27686_19_gram632_run0 :=
  box27686_19_gram632_run0_eq

private def box27686_19_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram632_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram632_left : Option (Grid 12) := box27686_19_gram632_leftRows.map Grid.ofRows
private theorem box27686_19_gram632_left_eq : splitChild? row27686Orientation.signs box27686_19_gram632_run0 0 0 3 7 (29065400273049) false = box27686_19_gram632_left := by decide +kernel

private def box27686_19_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram632_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram632_right : Option (Grid 12) := box27686_19_gram632_rightRows.map Grid.ofRows
private theorem box27686_19_gram632_right_eq : splitChild? row27686Orientation.signs box27686_19_gram632_run0 0 0 3 7 (29065400273049) true = box27686_19_gram632_right := by decide +kernel

private def box27686_19_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram632_left.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a940984084a787938493a983a07390738073a34140319870974087a3807343717031))).map Grid.toRows)
private def box27686_19_gram633_run0 : Option (Grid 12) := box27686_19_gram633_run0Rows.map Grid.ofRows
private theorem box27686_19_gram633_run0_eq : (box27686_19_gram632_left.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a940984084a787938493a983a07390738073a34140319870974087a3807343717031)) = box27686_19_gram633_run0 := by decide +kernel

private theorem box27686_19_gram633_run : box27686_19_gram632_left.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a940984084a787938493a983a07390738073a34140319870974087a3807343717031) = box27686_19_gram633_run0 :=
  box27686_19_gram633_run0_eq

def box27686_19_gram633 : Tree 12 := .close 23 0xa094a983a073a34198a0a490a940984084a787938493a983a07390738073a34140319870974087a3807343717031
private theorem box27686_19_gram633_checked : box27686_19_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram632_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram633_run (by decide +kernel)

private def box27686_19_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram632_right.bind (run row27686Orientation.signs 15 0xa094a983a34198a0a490a983a0739073a3419870a9409740807343717031))).map Grid.toRows)
private def box27686_19_gram634_run0 : Option (Grid 12) := box27686_19_gram634_run0Rows.map Grid.ofRows
private theorem box27686_19_gram634_run0_eq : (box27686_19_gram632_right.bind (run row27686Orientation.signs 15 0xa094a983a34198a0a490a983a0739073a3419870a9409740807343717031)) = box27686_19_gram634_run0 := by decide +kernel

private theorem box27686_19_gram634_run : box27686_19_gram632_right.bind (run row27686Orientation.signs 15 0xa094a983a34198a0a490a983a0739073a3419870a9409740807343717031) = box27686_19_gram634_run0 :=
  box27686_19_gram634_run0_eq

def box27686_19_gram634 : Tree 12 := .close 15 0xa094a983a34198a0a490a983a0739073a3419870a9409740807343717031
private theorem box27686_19_gram634_checked : box27686_19_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram632_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram634_run (by decide +kernel)

def box27686_19_gram632 : Tree 12 := .split 5 0x87a3a3414031a4714371 3 7 (29065400273049) box27686_19_gram633 box27686_19_gram634
private theorem box27686_19_gram632_checked : box27686_19_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram630_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram632_run box27686_19_gram632_left_eq box27686_19_gram632_right_eq box27686_19_gram633_checked box27686_19_gram634_checked

def box27686_19_gram630 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133750795729887) box27686_19_gram631 box27686_19_gram632
private theorem box27686_19_gram630_checked : box27686_19_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram629_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram630_run box27686_19_gram630_left_eq box27686_19_gram630_right_eq box27686_19_gram631_checked box27686_19_gram632_checked

private def box27686_19_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram629_right.bind (run row27686Orientation.signs 4 0x4351a051507354a1))).map Grid.toRows)
private def box27686_19_gram635_run0 : Option (Grid 12) := box27686_19_gram635_run0Rows.map Grid.ofRows
private theorem box27686_19_gram635_run0_eq : (box27686_19_gram629_right.bind (run row27686Orientation.signs 4 0x4351a051507354a1)) = box27686_19_gram635_run0 := by decide +kernel

private theorem box27686_19_gram635_run : box27686_19_gram629_right.bind (run row27686Orientation.signs 4 0x4351a051507354a1) = box27686_19_gram635_run0 :=
  box27686_19_gram635_run0_eq

private def box27686_19_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram635_run0 0 0 1 7 (-133750795729887) false).map Grid.toRows)
private def box27686_19_gram635_left : Option (Grid 12) := box27686_19_gram635_leftRows.map Grid.ofRows
private theorem box27686_19_gram635_left_eq : splitChild? row27686Orientation.signs box27686_19_gram635_run0 0 0 1 7 (-133750795729887) false = box27686_19_gram635_left := by decide +kernel

private def box27686_19_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram635_run0 0 0 1 7 (-133750795729887) true).map Grid.toRows)
private def box27686_19_gram635_right : Option (Grid 12) := box27686_19_gram635_rightRows.map Grid.ofRows
private theorem box27686_19_gram635_right_eq : splitChild? row27686Orientation.signs box27686_19_gram635_run0 0 0 1 7 (-133750795729887) true = box27686_19_gram635_right := by decide +kernel

private def box27686_19_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram635_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_19_gram636_run0 : Option (Grid 12) := box27686_19_gram636_run0Rows.map Grid.ofRows
private theorem box27686_19_gram636_run0_eq : (box27686_19_gram635_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_19_gram636_run0 := by decide +kernel

private theorem box27686_19_gram636_run : box27686_19_gram635_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_19_gram636_run0 :=
  box27686_19_gram636_run0_eq

def box27686_19_gram636 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_19_gram636_checked : box27686_19_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram635_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram636_run (by decide +kernel)

private def box27686_19_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram635_right.bind (run row27686Orientation.signs 21 0x84a787938493974098a3907370515031a940974087a380a3a9835371a341a041403175a1a47143717031))).map Grid.toRows)
private def box27686_19_gram637_run0 : Option (Grid 12) := box27686_19_gram637_run0Rows.map Grid.ofRows
private theorem box27686_19_gram637_run0_eq : (box27686_19_gram635_right.bind (run row27686Orientation.signs 21 0x84a787938493974098a3907370515031a940974087a380a3a9835371a341a041403175a1a47143717031)) = box27686_19_gram637_run0 := by decide +kernel

private theorem box27686_19_gram637_run : box27686_19_gram635_right.bind (run row27686Orientation.signs 21 0x84a787938493974098a3907370515031a940974087a380a3a9835371a341a041403175a1a47143717031) = box27686_19_gram637_run0 :=
  box27686_19_gram637_run0_eq

private def box27686_19_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram637_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram637_left : Option (Grid 12) := box27686_19_gram637_leftRows.map Grid.ofRows
private theorem box27686_19_gram637_left_eq : splitChild? row27686Orientation.signs box27686_19_gram637_run0 0 0 3 7 (29065400273049) false = box27686_19_gram637_left := by decide +kernel

private def box27686_19_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram637_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram637_right : Option (Grid 12) := box27686_19_gram637_rightRows.map Grid.ofRows
private theorem box27686_19_gram637_right_eq : splitChild? row27686Orientation.signs box27686_19_gram637_run0 0 0 3 7 (29065400273049) true = box27686_19_gram637_right := by decide +kernel

private def box27686_19_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram637_left.bind (run row27686Orientation.signs 16 0x98739073879397404031984084a787a380a387938493a0739073437170319840))).map Grid.toRows)
private def box27686_19_gram638_run0 : Option (Grid 12) := box27686_19_gram638_run0Rows.map Grid.ofRows
private theorem box27686_19_gram638_run0_eq : (box27686_19_gram637_left.bind (run row27686Orientation.signs 16 0x98739073879397404031984084a787a380a387938493a0739073437170319840)) = box27686_19_gram638_run0 := by decide +kernel

private theorem box27686_19_gram638_run : box27686_19_gram637_left.bind (run row27686Orientation.signs 16 0x98739073879397404031984084a787a380a387938493a0739073437170319840) = box27686_19_gram638_run0 :=
  box27686_19_gram638_run0_eq

private def box27686_19_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram638_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram638_left : Option (Grid 12) := box27686_19_gram638_leftRows.map Grid.ofRows
private theorem box27686_19_gram638_left_eq : splitChild? row27686Orientation.signs box27686_19_gram638_run0 0 0 1 10 (150100704149380) false = box27686_19_gram638_left := by decide +kernel

private def box27686_19_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram638_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram638_right : Option (Grid 12) := box27686_19_gram638_rightRows.map Grid.ofRows
private theorem box27686_19_gram638_right_eq : splitChild? row27686Orientation.signs box27686_19_gram638_run0 0 0 1 10 (150100704149380) true = box27686_19_gram638_right := by decide +kernel

private def box27686_19_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram638_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a490a940a983a471a051a341))).map Grid.toRows)
private def box27686_19_gram639_run0 : Option (Grid 12) := box27686_19_gram639_run0Rows.map Grid.ofRows
private theorem box27686_19_gram639_run0_eq : (box27686_19_gram638_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a490a940a983a471a051a341)) = box27686_19_gram639_run0 := by decide +kernel

private theorem box27686_19_gram639_run : box27686_19_gram638_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a490a940a983a471a051a341) = box27686_19_gram639_run0 :=
  box27686_19_gram639_run0_eq

def box27686_19_gram639 : Tree 12 := .close 10 0xa09490a3a983a341a490a940a983a471a051a341
private theorem box27686_19_gram639_checked : box27686_19_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram638_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram639_run (by decide +kernel)

private def box27686_19_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram638_right.bind (run row27686Orientation.signs 2 0xa051a341))).map Grid.toRows)
private def box27686_19_gram640_run0 : Option (Grid 12) := box27686_19_gram640_run0Rows.map Grid.ofRows
private theorem box27686_19_gram640_run0_eq : (box27686_19_gram638_right.bind (run row27686Orientation.signs 2 0xa051a341)) = box27686_19_gram640_run0 := by decide +kernel

private theorem box27686_19_gram640_run : box27686_19_gram638_right.bind (run row27686Orientation.signs 2 0xa051a341) = box27686_19_gram640_run0 :=
  box27686_19_gram640_run0_eq

private def box27686_19_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram640_run0 0 0 1 7 (-124711288522096) false).map Grid.toRows)
private def box27686_19_gram640_left : Option (Grid 12) := box27686_19_gram640_leftRows.map Grid.ofRows
private theorem box27686_19_gram640_left_eq : splitChild? row27686Orientation.signs box27686_19_gram640_run0 0 0 1 7 (-124711288522096) false = box27686_19_gram640_left := by decide +kernel

private def box27686_19_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram640_run0 0 0 1 7 (-124711288522096) true).map Grid.toRows)
private def box27686_19_gram640_right : Option (Grid 12) := box27686_19_gram640_rightRows.map Grid.ofRows
private theorem box27686_19_gram640_right_eq : splitChild? row27686Orientation.signs box27686_19_gram640_run0 0 0 1 7 (-124711288522096) true = box27686_19_gram640_right := by decide +kernel

private def box27686_19_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram640_left.bind (run row27686Orientation.signs 5 0x73a8a37575a387937531))).map Grid.toRows)
private def box27686_19_gram641_run0 : Option (Grid 12) := box27686_19_gram641_run0Rows.map Grid.ofRows
private theorem box27686_19_gram641_run0_eq : (box27686_19_gram640_left.bind (run row27686Orientation.signs 5 0x73a8a37575a387937531)) = box27686_19_gram641_run0 := by decide +kernel

private theorem box27686_19_gram641_run : box27686_19_gram640_left.bind (run row27686Orientation.signs 5 0x73a8a37575a387937531) = box27686_19_gram641_run0 :=
  box27686_19_gram641_run0_eq

def box27686_19_gram641 : Tree 12 := .close 5 0x73a8a37575a387937531
private theorem box27686_19_gram641_checked : box27686_19_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram640_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram641_run (by decide +kernel)

private def box27686_19_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram640_right.bind (run row27686Orientation.signs 28 0x52b6b2a3ba83b573a2735273a34132a0a490b3a9b7a8b39875a390a38793a983a273a0735371a34132a0a9409740a27375a1a47143717031))).map Grid.toRows)
private def box27686_19_gram642_run0 : Option (Grid 12) := box27686_19_gram642_run0Rows.map Grid.ofRows
private theorem box27686_19_gram642_run0_eq : (box27686_19_gram640_right.bind (run row27686Orientation.signs 28 0x52b6b2a3ba83b573a2735273a34132a0a490b3a9b7a8b39875a390a38793a983a273a0735371a34132a0a9409740a27375a1a47143717031)) = box27686_19_gram642_run0 := by decide +kernel

private theorem box27686_19_gram642_run : box27686_19_gram640_right.bind (run row27686Orientation.signs 28 0x52b6b2a3ba83b573a2735273a34132a0a490b3a9b7a8b39875a390a38793a983a273a0735371a34132a0a9409740a27375a1a47143717031) = box27686_19_gram642_run0 :=
  box27686_19_gram642_run0_eq

def box27686_19_gram642 : Tree 12 := .close 28 0x52b6b2a3ba83b573a2735273a34132a0a490b3a9b7a8b39875a390a38793a983a273a0735371a34132a0a9409740a27375a1a47143717031
private theorem box27686_19_gram642_checked : box27686_19_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram640_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram642_run (by decide +kernel)

def box27686_19_gram640 : Tree 12 := .split 2 0xa051a341 1 7 (-124711288522096) box27686_19_gram641 box27686_19_gram642
private theorem box27686_19_gram640_checked : box27686_19_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram638_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram640_run box27686_19_gram640_left_eq box27686_19_gram640_right_eq box27686_19_gram641_checked box27686_19_gram642_checked

def box27686_19_gram638 : Tree 12 := .split 16 0x98739073879397404031984084a787a380a387938493a0739073437170319840 1 10 (150100704149380) box27686_19_gram639 box27686_19_gram640
private theorem box27686_19_gram638_checked : box27686_19_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram637_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram638_run box27686_19_gram638_left_eq box27686_19_gram638_right_eq box27686_19_gram639_checked box27686_19_gram640_checked

private def box27686_19_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram637_right.bind (run row27686Orientation.signs 32 0x907497a3a983a34170314031a49073a8a375437575a38793a98398735371a34198a09840974084a7a37587a375a387938493a073907380735471537143717051753170319840))).map Grid.toRows)
private def box27686_19_gram643_run0 : Option (Grid 12) := box27686_19_gram643_run0Rows.map Grid.ofRows
private theorem box27686_19_gram643_run0_eq : (box27686_19_gram637_right.bind (run row27686Orientation.signs 32 0x907497a3a983a34170314031a49073a8a375437575a38793a98398735371a34198a09840974084a7a37587a375a387938493a073907380735471537143717051753170319840)) = box27686_19_gram643_run0 := by decide +kernel

private def box27686_19_gram643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram643_run0.bind (run row27686Orientation.signs 3 0x907497a3a983))).map Grid.toRows)
private def box27686_19_gram643_run32 : Option (Grid 12) := box27686_19_gram643_run32Rows.map Grid.ofRows
private theorem box27686_19_gram643_run32_eq : (box27686_19_gram643_run0.bind (run row27686Orientation.signs 3 0x907497a3a983)) = box27686_19_gram643_run32 := by decide +kernel

private theorem box27686_19_gram643_run : box27686_19_gram637_right.bind (run row27686Orientation.signs 35 0x907497a3a983a34170314031a49073a8a375437575a38793a98398735371a34198a09840974084a7a37587a375a387938493a073907380735471537143717051753170319840) = box27686_19_gram643_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x907497a3a983a34170314031a49073a8a375437575a38793a98398735371a34198a09840974084a7a37587a375a387938493a073907380735471537143717051753170319840 box27686_19_gram643_run0_eq (box27686_19_gram643_run32_eq)

def box27686_19_gram643 : Tree 12 := .close 35 0x907497a3a983a34170314031a49073a8a375437575a38793a98398735371a34198a09840974084a7a37587a375a387938493a073907380735471537143717051753170319840
private theorem box27686_19_gram643_checked : box27686_19_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram637_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram643_run (by decide +kernel)

def box27686_19_gram637 : Tree 12 := .split 21 0x84a787938493974098a3907370515031a940974087a380a3a9835371a341a041403175a1a47143717031 3 7 (29065400273049) box27686_19_gram638 box27686_19_gram643
private theorem box27686_19_gram637_checked : box27686_19_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram635_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram637_run box27686_19_gram637_left_eq box27686_19_gram637_right_eq box27686_19_gram638_checked box27686_19_gram643_checked

def box27686_19_gram635 : Tree 12 := .split 4 0x4351a051507354a1 1 7 (-133750795729887) box27686_19_gram636 box27686_19_gram637
private theorem box27686_19_gram635_checked : box27686_19_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram635_run box27686_19_gram635_left_eq box27686_19_gram635_right_eq box27686_19_gram636_checked box27686_19_gram637_checked

def box27686_19_gram629 : Tree 12 := .split 1 0x7031 1 10 (138624396537688) box27686_19_gram630 box27686_19_gram635
private theorem box27686_19_gram629_checked : box27686_19_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram628_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram629_run box27686_19_gram629_left_eq box27686_19_gram629_right_eq box27686_19_gram630_checked box27686_19_gram635_checked

private def box27686_19_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram628_right.bind (run row27686Orientation.signs 3 0x507375317031))).map Grid.toRows)
private def box27686_19_gram644_run0 : Option (Grid 12) := box27686_19_gram644_run0Rows.map Grid.ofRows
private theorem box27686_19_gram644_run0_eq : (box27686_19_gram628_right.bind (run row27686Orientation.signs 3 0x507375317031)) = box27686_19_gram644_run0 := by decide +kernel

private theorem box27686_19_gram644_run : box27686_19_gram628_right.bind (run row27686Orientation.signs 3 0x507375317031) = box27686_19_gram644_run0 :=
  box27686_19_gram644_run0_eq

private def box27686_19_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram644_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram644_left : Option (Grid 12) := box27686_19_gram644_leftRows.map Grid.ofRows
private theorem box27686_19_gram644_left_eq : splitChild? row27686Orientation.signs box27686_19_gram644_run0 0 0 1 10 (138624396537688) false = box27686_19_gram644_left := by decide +kernel

private def box27686_19_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram644_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram644_right : Option (Grid 12) := box27686_19_gram644_rightRows.map Grid.ofRows
private theorem box27686_19_gram644_right_eq : splitChild? row27686Orientation.signs box27686_19_gram644_run0 0 0 1 10 (138624396537688) true = box27686_19_gram644_right := by decide +kernel

private def box27686_19_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram644_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051))).map Grid.toRows)
private def box27686_19_gram645_run0 : Option (Grid 12) := box27686_19_gram645_run0Rows.map Grid.ofRows
private theorem box27686_19_gram645_run0_eq : (box27686_19_gram644_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051)) = box27686_19_gram645_run0 := by decide +kernel

private theorem box27686_19_gram645_run : box27686_19_gram644_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051) = box27686_19_gram645_run0 :=
  box27686_19_gram645_run0_eq

private def box27686_19_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram645_run0 0 0 1 7 (-133750795729887) false).map Grid.toRows)
private def box27686_19_gram645_left : Option (Grid 12) := box27686_19_gram645_leftRows.map Grid.ofRows
private theorem box27686_19_gram645_left_eq : splitChild? row27686Orientation.signs box27686_19_gram645_run0 0 0 1 7 (-133750795729887) false = box27686_19_gram645_left := by decide +kernel

private def box27686_19_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram645_run0 0 0 1 7 (-133750795729887) true).map Grid.toRows)
private def box27686_19_gram645_right : Option (Grid 12) := box27686_19_gram645_rightRows.map Grid.ofRows
private theorem box27686_19_gram645_right_eq : splitChild? row27686Orientation.signs box27686_19_gram645_run0 0 0 1 7 (-133750795729887) true = box27686_19_gram645_right := by decide +kernel

private def box27686_19_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram645_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_19_gram646_run0 : Option (Grid 12) := box27686_19_gram646_run0Rows.map Grid.ofRows
private theorem box27686_19_gram646_run0_eq : (box27686_19_gram645_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_19_gram646_run0 := by decide +kernel

private theorem box27686_19_gram646_run : box27686_19_gram645_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_19_gram646_run0 :=
  box27686_19_gram646_run0_eq

def box27686_19_gram646 : Tree 12 := .close 2 0xa7517531
private theorem box27686_19_gram646_checked : box27686_19_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram645_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram646_run (by decide +kernel)

private def box27686_19_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram645_right.bind (run row27686Orientation.signs 21 0xa094a983403198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a4714371))).map Grid.toRows)
private def box27686_19_gram647_run0 : Option (Grid 12) := box27686_19_gram647_run0Rows.map Grid.ofRows
private theorem box27686_19_gram647_run0_eq : (box27686_19_gram645_right.bind (run row27686Orientation.signs 21 0xa094a983403198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a4714371)) = box27686_19_gram647_run0 := by decide +kernel

private theorem box27686_19_gram647_run : box27686_19_gram645_right.bind (run row27686Orientation.signs 21 0xa094a983403198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a4714371) = box27686_19_gram647_run0 :=
  box27686_19_gram647_run0_eq

def box27686_19_gram647 : Tree 12 := .close 21 0xa094a983403198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a4714371
private theorem box27686_19_gram647_checked : box27686_19_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram645_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram647_run (by decide +kernel)

def box27686_19_gram645 : Tree 12 := .split 4 0x435175a154a1a051 1 7 (-133750795729887) box27686_19_gram646 box27686_19_gram647
private theorem box27686_19_gram645_checked : box27686_19_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram644_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram645_run box27686_19_gram645_left_eq box27686_19_gram645_right_eq box27686_19_gram646_checked box27686_19_gram647_checked

private def box27686_19_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram644_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_19_gram648_run0 : Option (Grid 12) := box27686_19_gram648_run0Rows.map Grid.ofRows
private theorem box27686_19_gram648_run0_eq : (box27686_19_gram644_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_19_gram648_run0 := by decide +kernel

private theorem box27686_19_gram648_run : box27686_19_gram644_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_19_gram648_run0 :=
  box27686_19_gram648_run0_eq

def box27686_19_gram648 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_19_gram648_checked : box27686_19_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram644_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram648_run (by decide +kernel)

def box27686_19_gram644 : Tree 12 := .split 3 0x507375317031 1 10 (138624396537688) box27686_19_gram645 box27686_19_gram648
private theorem box27686_19_gram644_checked : box27686_19_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram628_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram644_run box27686_19_gram644_left_eq box27686_19_gram644_right_eq box27686_19_gram645_checked box27686_19_gram648_checked

def box27686_19_gram628 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (40959856402035) box27686_19_gram629 box27686_19_gram644
private theorem box27686_19_gram628_checked : box27686_19_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram626_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram628_run box27686_19_gram628_left_eq box27686_19_gram628_right_eq box27686_19_gram629_checked box27686_19_gram644_checked

def box27686_19_gram626 : Tree 12 := .split 0 0x0 1 7 (-151829810145469) box27686_19_gram627 box27686_19_gram628
private theorem box27686_19_gram626_checked : box27686_19_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram625_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram626_run box27686_19_gram626_left_eq box27686_19_gram626_right_eq box27686_19_gram627_checked box27686_19_gram628_checked

private def box27686_19_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram625_right.bind (run row27686Orientation.signs 5 0x974175a39173a351a931))).map Grid.toRows)
private def box27686_19_gram649_run0 : Option (Grid 12) := box27686_19_gram649_run0Rows.map Grid.ofRows
private theorem box27686_19_gram649_run0_eq : (box27686_19_gram625_right.bind (run row27686Orientation.signs 5 0x974175a39173a351a931)) = box27686_19_gram649_run0 := by decide +kernel

private theorem box27686_19_gram649_run : box27686_19_gram625_right.bind (run row27686Orientation.signs 5 0x974175a39173a351a931) = box27686_19_gram649_run0 :=
  box27686_19_gram649_run0_eq

private def box27686_19_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram649_run0 0 0 1 7 (-141168065588546) false).map Grid.toRows)
private def box27686_19_gram649_left : Option (Grid 12) := box27686_19_gram649_leftRows.map Grid.ofRows
private theorem box27686_19_gram649_left_eq : splitChild? row27686Orientation.signs box27686_19_gram649_run0 0 0 1 7 (-141168065588546) false = box27686_19_gram649_left := by decide +kernel

private def box27686_19_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram649_run0 0 0 1 7 (-141168065588546) true).map Grid.toRows)
private def box27686_19_gram649_right : Option (Grid 12) := box27686_19_gram649_rightRows.map Grid.ofRows
private theorem box27686_19_gram649_right_eq : splitChild? row27686Orientation.signs box27686_19_gram649_run0 0 0 1 7 (-141168065588546) true = box27686_19_gram649_right := by decide +kernel

private def box27686_19_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram649_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_19_gram650_run0 : Option (Grid 12) := box27686_19_gram650_run0Rows.map Grid.ofRows
private theorem box27686_19_gram650_run0_eq : (box27686_19_gram649_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_19_gram650_run0 := by decide +kernel

private theorem box27686_19_gram650_run : box27686_19_gram649_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_19_gram650_run0 :=
  box27686_19_gram650_run0_eq

def box27686_19_gram650 : Tree 12 := .close 1 0x7531
private theorem box27686_19_gram650_checked : box27686_19_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram649_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram650_run (by decide +kernel)

private def box27686_19_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram649_right.bind (run row27686Orientation.signs 32 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273715354715371a3517351a0517031403132a097404375a175705487a375a38793a2739073715354715371a3517351a0517031403197404375a175705475a3715354715371a351735175a371535371a3517351703175a371535371a351735175a35371a351984084a7a47587a375a384935371a35173514031984084a7a475437598a387a375a380a3849354715371a3517351a051503140314375a17598a375a354715371a3517351a940a47575a3a073a47154715371a35175a3507353717031))).map Grid.toRows)
private def box27686_19_gram651_run0 : Option (Grid 12) := box27686_19_gram651_run0Rows.map Grid.ofRows
private theorem box27686_19_gram651_run0_eq : (box27686_19_gram649_right.bind (run row27686Orientation.signs 32 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273715354715371a3517351a0517031403132a097404375a175705487a375a38793a2739073715354715371a3517351a0517031403197404375a175705475a3715354715371a351735175a371535371a3517351703175a371535371a351735175a35371a351984084a7a47587a375a384935371a35173514031984084a7a475437598a387a375a380a3849354715371a3517351a051503140314375a17598a375a354715371a3517351a940a47575a3a073a47154715371a35175a3507353717031)) = box27686_19_gram651_run0 := by decide +kernel

private def box27686_19_gram651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram651_run0.bind (run row27686Orientation.signs 32 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273715354715371a3517351a0517031403132a097404375a175705487a375a38793a2739073715354715371a3517351a0517031403197404375a175705475a3715354715371a351735175a371535371a3517351703175a371535371a351735175a35371a351984084a7a47587a375a384935371a35173514031984084a7a4754375))).map Grid.toRows)
private def box27686_19_gram651_run32 : Option (Grid 12) := box27686_19_gram651_run32Rows.map Grid.ofRows
private theorem box27686_19_gram651_run32_eq : (box27686_19_gram651_run0.bind (run row27686Orientation.signs 32 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273715354715371a3517351a0517031403132a097404375a175705487a375a38793a2739073715354715371a3517351a0517031403197404375a175705475a3715354715371a351735175a371535371a3517351703175a371535371a351735175a35371a351984084a7a47587a375a384935371a35173514031984084a7a4754375)) = box27686_19_gram651_run32 := by decide +kernel

private def box27686_19_gram651_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram651_run32.bind (run row27686Orientation.signs 32 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273715354715371a3517351a0517031403132a097404375a175705487a375a38793a2739073715354715371a3517351a0517031403197404375a175705475a37153))).map Grid.toRows)
private def box27686_19_gram651_run64 : Option (Grid 12) := box27686_19_gram651_run64Rows.map Grid.ofRows
private theorem box27686_19_gram651_run64_eq : (box27686_19_gram651_run32.bind (run row27686Orientation.signs 32 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273715354715371a3517351a0517031403132a097404375a175705487a375a38793a2739073715354715371a3517351a0517031403197404375a175705475a37153)) = box27686_19_gram651_run64 := by decide +kernel

private def box27686_19_gram651_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram651_run64.bind (run row27686Orientation.signs 32 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273))).map Grid.toRows)
private def box27686_19_gram651_run96 : Option (Grid 12) := box27686_19_gram651_run96Rows.map Grid.ofRows
private theorem box27686_19_gram651_run96_eq : (box27686_19_gram651_run64.bind (run row27686Orientation.signs 32 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273)) = box27686_19_gram651_run96 := by decide +kernel

private theorem box27686_19_gram651_run : box27686_19_gram649_right.bind (run row27686Orientation.signs 128 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273715354715371a3517351a0517031403132a097404375a175705487a375a38793a2739073715354715371a3517351a0517031403197404375a175705475a3715354715371a351735175a371535371a3517351703175a371535371a351735175a35371a351984084a7a47587a375a384935371a35173514031984084a7a475437598a387a375a380a3849354715371a3517351a051503140314375a17598a375a354715371a3517351a940a47575a3a073a47154715371a35175a3507353717031) = box27686_19_gram651_run96 :=
  run_from_eq row27686Orientation.signs 32 96 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273715354715371a3517351a0517031403132a097404375a175705487a375a38793a2739073715354715371a3517351a0517031403197404375a175705475a3715354715371a351735175a371535371a3517351703175a371535371a351735175a35371a351984084a7a47587a375a384935371a35173514031984084a7a475437598a387a375a380a3849354715371a3517351a051503140314375a17598a375a354715371a3517351a940a47575a3a073a47154715371a35175a3507353717031 box27686_19_gram651_run0_eq (run_from_eq row27686Orientation.signs 32 64 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273715354715371a3517351a0517031403132a097404375a175705487a375a38793a2739073715354715371a3517351a0517031403197404375a175705475a3715354715371a351735175a371535371a3517351703175a371535371a351735175a35371a351984084a7a47587a375a384935371a35173514031984084a7a4754375 box27686_19_gram651_run32_eq (run_from_eq row27686Orientation.signs 32 32 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273715354715371a3517351a0517031403132a097404375a175705487a375a38793a2739073715354715371a3517351a0517031403197404375a175705475a37153 box27686_19_gram651_run64_eq (box27686_19_gram651_run96_eq)))

private def box27686_19_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram651_run96 0 0 1 10 (174776967742511) false).map Grid.toRows)
private def box27686_19_gram651_left : Option (Grid 12) := box27686_19_gram651_leftRows.map Grid.ofRows
private theorem box27686_19_gram651_left_eq : splitChild? row27686Orientation.signs box27686_19_gram651_run96 0 0 1 10 (174776967742511) false = box27686_19_gram651_left := by decide +kernel

private def box27686_19_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram651_run96 0 0 1 10 (174776967742511) true).map Grid.toRows)
private def box27686_19_gram651_right : Option (Grid 12) := box27686_19_gram651_rightRows.map Grid.ofRows
private theorem box27686_19_gram651_right_eq : splitChild? row27686Orientation.signs box27686_19_gram651_run96 0 0 1 10 (174776967742511) true = box27686_19_gram651_right := by decide +kernel

private def box27686_19_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram651_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b3a2ba32b732b7815371a351735132a0b7a8b398b19891a5b375b26587a375a38793b19381939873b5739573a27352739173a073ba325371a351735132a0a940974095b8b398b375b26587a375a370a3b7839873b573a2735273a073907371535371a3517351a0517031403132a09740))).map Grid.toRows)
private def box27686_19_gram652_run0 : Option (Grid 12) := box27686_19_gram652_run0Rows.map Grid.ofRows
private theorem box27686_19_gram652_run0_eq : (box27686_19_gram651_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b3a2ba32b732b7815371a351735132a0b7a8b398b19891a5b375b26587a375a38793b19381939873b5739573a27352739173a073ba325371a351735132a0a940974095b8b398b375b26587a375a370a3b7839873b573a2735273a073907371535371a3517351a0517031403132a09740)) = box27686_19_gram652_run0 := by decide +kernel

private def box27686_19_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram652_run0.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b3a2ba32b732b7815371a351735132a0b7a8b398b19891a5b375b26587a375a38793b19381939873b5739573a2735273))).map Grid.toRows)
private def box27686_19_gram652_run32 : Option (Grid 12) := box27686_19_gram652_run32Rows.map Grid.ofRows
private theorem box27686_19_gram652_run32_eq : (box27686_19_gram652_run0.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b3a2ba32b732b7815371a351735132a0b7a8b398b19891a5b375b26587a375a38793b19381939873b5739573a2735273)) = box27686_19_gram652_run32 := by decide +kernel

private theorem box27686_19_gram652_run : box27686_19_gram651_left.bind (run row27686Orientation.signs 61 0x52b6b2a3b573a2735273b3a2ba32b732b7815371a351735132a0b7a8b398b19891a5b375b26587a375a38793b19381939873b5739573a27352739173a073ba325371a351735132a0a940974095b8b398b375b26587a375a370a3b7839873b573a2735273a073907371535371a3517351a0517031403132a09740) = box27686_19_gram652_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x52b6b2a3b573a2735273b3a2ba32b732b7815371a351735132a0b7a8b398b19891a5b375b26587a375a38793b19381939873b5739573a27352739173a073ba325371a351735132a0a940974095b8b398b375b26587a375a370a3b7839873b573a2735273a073907371535371a3517351a0517031403132a09740 box27686_19_gram652_run0_eq (box27686_19_gram652_run32_eq)

def box27686_19_gram652 : Tree 12 := .close 61 0x52b6b2a3b573a2735273b3a2ba32b732b7815371a351735132a0b7a8b398b19891a5b375b26587a375a38793b19381939873b5739573a27352739173a073ba325371a351735132a0a940974095b8b398b375b26587a375a370a3b7839873b573a2735273a073907371535371a3517351a0517031403132a09740
private theorem box27686_19_gram652_checked : box27686_19_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram651_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram652_run (by decide +kernel)

private def box27686_19_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram651_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram653_run0 : Option (Grid 12) := box27686_19_gram653_run0Rows.map Grid.ofRows
private theorem box27686_19_gram653_run0_eq : (box27686_19_gram651_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram653_run0 := by decide +kernel

private theorem box27686_19_gram653_run : box27686_19_gram651_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram653_run0 :=
  box27686_19_gram653_run0_eq

def box27686_19_gram653 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram653_checked : box27686_19_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram651_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram653_run (by decide +kernel)

def box27686_19_gram651 : Tree 12 := .split 128 0xb7a8b3984375705487a375a38793ba83b7839873a2739073715354715371a3517351a05170315031403132a09740b3984375a175705487a375a387939873a273715354715371a3517351a0517031403132a097404375a175705487a375a38793a2739073715354715371a3517351a0517031403197404375a175705475a3715354715371a351735175a371535371a3517351703175a371535371a351735175a35371a351984084a7a47587a375a384935371a35173514031984084a7a475437598a387a375a380a3849354715371a3517351a051503140314375a17598a375a354715371a3517351a940a47575a3a073a47154715371a35175a3507353717031 1 10 (174776967742511) box27686_19_gram652 box27686_19_gram653
private theorem box27686_19_gram651_checked : box27686_19_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram649_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram651_run box27686_19_gram651_left_eq box27686_19_gram651_right_eq box27686_19_gram652_checked box27686_19_gram653_checked

def box27686_19_gram649 : Tree 12 := .split 5 0x974175a39173a351a931 1 7 (-141168065588546) box27686_19_gram650 box27686_19_gram651
private theorem box27686_19_gram649_checked : box27686_19_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram625_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram649_run box27686_19_gram649_left_eq box27686_19_gram649_right_eq box27686_19_gram650_checked box27686_19_gram651_checked

def box27686_19_gram625 : Tree 12 := .split 0 0x0 1 10 (161577011761072) box27686_19_gram626 box27686_19_gram649
private theorem box27686_19_gram625_checked : box27686_19_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram624_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram625_run box27686_19_gram625_left_eq box27686_19_gram625_right_eq box27686_19_gram626_checked box27686_19_gram649_checked

private def box27686_19_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram624_right.bind (run row27686Orientation.signs 6 0x71a5a1757532713232717531))).map Grid.toRows)
private def box27686_19_gram654_run0 : Option (Grid 12) := box27686_19_gram654_run0Rows.map Grid.ofRows
private theorem box27686_19_gram654_run0_eq : (box27686_19_gram624_right.bind (run row27686Orientation.signs 6 0x71a5a1757532713232717531)) = box27686_19_gram654_run0 := by decide +kernel

private theorem box27686_19_gram654_run : box27686_19_gram624_right.bind (run row27686Orientation.signs 6 0x71a5a1757532713232717531) = box27686_19_gram654_run0 :=
  box27686_19_gram654_run0_eq

def box27686_19_gram654 : Tree 12 := .close 6 0x71a5a1757532713232717531
private theorem box27686_19_gram654_checked : box27686_19_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram624_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram654_run (by decide +kernel)

def box27686_19_gram624 : Tree 12 := .split 0 0x0 3 7 (64748768660007) box27686_19_gram625 box27686_19_gram654
theorem box27686_19_gram624_checked : box27686_19_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram586_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram624_run box27686_19_gram624_left_eq box27686_19_gram624_right_eq box27686_19_gram625_checked box27686_19_gram654_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
