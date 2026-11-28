module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram496_run : box27686_13_gram450_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram450_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram450_right

private def box27686_13_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram450_right 0 0 3 7 (62615499902883) false).map Grid.toRows)
private def box27686_13_gram496_left : Option (Grid 12) := box27686_13_gram496_leftRows.map Grid.ofRows
private theorem box27686_13_gram496_left_eq : splitChild? row27686Orientation.signs box27686_13_gram450_right 0 0 3 7 (62615499902883) false = box27686_13_gram496_left := by decide +kernel

private def box27686_13_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram450_right 0 0 3 7 (62615499902883) true).map Grid.toRows)
private def box27686_13_gram496_right : Option (Grid 12) := box27686_13_gram496_rightRows.map Grid.ofRows
private theorem box27686_13_gram496_right_eq : splitChild? row27686Orientation.signs box27686_13_gram450_right 0 0 3 7 (62615499902883) true = box27686_13_gram496_right := by decide +kernel

private def box27686_13_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram496_left.bind (run row27686Orientation.signs 3 0x713091737031))).map Grid.toRows)
private def box27686_13_gram497_run0 : Option (Grid 12) := box27686_13_gram497_run0Rows.map Grid.ofRows
private theorem box27686_13_gram497_run0_eq : (box27686_13_gram496_left.bind (run row27686Orientation.signs 3 0x713091737031)) = box27686_13_gram497_run0 := by decide +kernel

private theorem box27686_13_gram497_run : box27686_13_gram496_left.bind (run row27686Orientation.signs 3 0x713091737031) = box27686_13_gram497_run0 :=
  box27686_13_gram497_run0_eq

private def box27686_13_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram497_run0 0 0 1 10 (159931728949547) false).map Grid.toRows)
private def box27686_13_gram497_left : Option (Grid 12) := box27686_13_gram497_leftRows.map Grid.ofRows
private theorem box27686_13_gram497_left_eq : splitChild? row27686Orientation.signs box27686_13_gram497_run0 0 0 1 10 (159931728949547) false = box27686_13_gram497_left := by decide +kernel

private def box27686_13_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram497_run0 0 0 1 10 (159931728949547) true).map Grid.toRows)
private def box27686_13_gram497_right : Option (Grid 12) := box27686_13_gram497_rightRows.map Grid.ofRows
private theorem box27686_13_gram497_right_eq : splitChild? row27686Orientation.signs box27686_13_gram497_run0 0 0 1 10 (159931728949547) true = box27686_13_gram497_right := by decide +kernel

private theorem box27686_13_gram498_run : box27686_13_gram497_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram497_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram497_left

private def box27686_13_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram497_left 0 0 1 7 (-154210004708666) false).map Grid.toRows)
private def box27686_13_gram498_left : Option (Grid 12) := box27686_13_gram498_leftRows.map Grid.ofRows
private theorem box27686_13_gram498_left_eq : splitChild? row27686Orientation.signs box27686_13_gram497_left 0 0 1 7 (-154210004708666) false = box27686_13_gram498_left := by decide +kernel

private def box27686_13_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram497_left 0 0 1 7 (-154210004708666) true).map Grid.toRows)
private def box27686_13_gram498_right : Option (Grid 12) := box27686_13_gram498_rightRows.map Grid.ofRows
private theorem box27686_13_gram498_right_eq : splitChild? row27686Orientation.signs box27686_13_gram497_left 0 0 1 7 (-154210004708666) true = box27686_13_gram498_right := by decide +kernel

private def box27686_13_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram498_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531))).map Grid.toRows)
private def box27686_13_gram499_run0 : Option (Grid 12) := box27686_13_gram499_run0Rows.map Grid.ofRows
private theorem box27686_13_gram499_run0_eq : (box27686_13_gram498_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531)) = box27686_13_gram499_run0 := by decide +kernel

private theorem box27686_13_gram499_run : box27686_13_gram498_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531) = box27686_13_gram499_run0 :=
  box27686_13_gram499_run0_eq

def box27686_13_gram499 : Tree 12 := .close 6 0x321021a771a575a132717531
private theorem box27686_13_gram499_checked : box27686_13_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram498_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram499_run (by decide +kernel)

private def box27686_13_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram498_right.bind (run row27686Orientation.signs 4 0xa97475a1a4719741))).map Grid.toRows)
private def box27686_13_gram500_run0 : Option (Grid 12) := box27686_13_gram500_run0Rows.map Grid.ofRows
private theorem box27686_13_gram500_run0_eq : (box27686_13_gram498_right.bind (run row27686Orientation.signs 4 0xa97475a1a4719741)) = box27686_13_gram500_run0 := by decide +kernel

private theorem box27686_13_gram500_run : box27686_13_gram498_right.bind (run row27686Orientation.signs 4 0xa97475a1a4719741) = box27686_13_gram500_run0 :=
  box27686_13_gram500_run0_eq

private def box27686_13_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram500_run0 0 0 3 7 (38655760805523) false).map Grid.toRows)
private def box27686_13_gram500_left : Option (Grid 12) := box27686_13_gram500_leftRows.map Grid.ofRows
private theorem box27686_13_gram500_left_eq : splitChild? row27686Orientation.signs box27686_13_gram500_run0 0 0 3 7 (38655760805523) false = box27686_13_gram500_left := by decide +kernel

private def box27686_13_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram500_run0 0 0 3 7 (38655760805523) true).map Grid.toRows)
private def box27686_13_gram500_right : Option (Grid 12) := box27686_13_gram500_rightRows.map Grid.ofRows
private theorem box27686_13_gram500_right_eq : splitChild? row27686Orientation.signs box27686_13_gram500_run0 0 0 3 7 (38655760805523) true = box27686_13_gram500_right := by decide +kernel

private def box27686_13_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram500_left.bind (run row27686Orientation.signs 2 0x95417031))).map Grid.toRows)
private def box27686_13_gram501_run0 : Option (Grid 12) := box27686_13_gram501_run0Rows.map Grid.ofRows
private theorem box27686_13_gram501_run0_eq : (box27686_13_gram500_left.bind (run row27686Orientation.signs 2 0x95417031)) = box27686_13_gram501_run0 := by decide +kernel

private theorem box27686_13_gram501_run : box27686_13_gram500_left.bind (run row27686Orientation.signs 2 0x95417031) = box27686_13_gram501_run0 :=
  box27686_13_gram501_run0_eq

private def box27686_13_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram501_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram501_left : Option (Grid 12) := box27686_13_gram501_leftRows.map Grid.ofRows
private theorem box27686_13_gram501_left_eq : splitChild? row27686Orientation.signs box27686_13_gram501_run0 0 0 1 10 (136710626180799) false = box27686_13_gram501_left := by decide +kernel

private def box27686_13_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram501_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram501_right : Option (Grid 12) := box27686_13_gram501_rightRows.map Grid.ofRows
private theorem box27686_13_gram501_right_eq : splitChild? row27686Orientation.signs box27686_13_gram501_run0 0 0 1 10 (136710626180799) true = box27686_13_gram501_right := by decide +kernel

private def box27686_13_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram501_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_13_gram502_run0 : Option (Grid 12) := box27686_13_gram502_run0Rows.map Grid.ofRows
private theorem box27686_13_gram502_run0_eq : (box27686_13_gram501_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_13_gram502_run0 := by decide +kernel

private theorem box27686_13_gram502_run : box27686_13_gram501_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_13_gram502_run0 :=
  box27686_13_gram502_run0_eq

private def box27686_13_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram502_run0 0 0 1 7 (-133849764060360) false).map Grid.toRows)
private def box27686_13_gram502_left : Option (Grid 12) := box27686_13_gram502_leftRows.map Grid.ofRows
private theorem box27686_13_gram502_left_eq : splitChild? row27686Orientation.signs box27686_13_gram502_run0 0 0 1 7 (-133849764060360) false = box27686_13_gram502_left := by decide +kernel

private def box27686_13_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram502_run0 0 0 1 7 (-133849764060360) true).map Grid.toRows)
private def box27686_13_gram502_right : Option (Grid 12) := box27686_13_gram502_rightRows.map Grid.ofRows
private theorem box27686_13_gram502_right_eq : splitChild? row27686Orientation.signs box27686_13_gram502_run0 0 0 1 7 (-133849764060360) true = box27686_13_gram502_right := by decide +kernel

private def box27686_13_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram502_left.bind (run row27686Orientation.signs 32 0xa983a34198a0a4909870a940974080a98793a98390738073435140319870a940974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031))).map Grid.toRows)
private def box27686_13_gram503_run0 : Option (Grid 12) := box27686_13_gram503_run0Rows.map Grid.ofRows
private theorem box27686_13_gram503_run0_eq : (box27686_13_gram502_left.bind (run row27686Orientation.signs 32 0xa983a34198a0a4909870a940974080a98793a98390738073435140319870a940974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031)) = box27686_13_gram503_run0 := by decide +kernel

private def box27686_13_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram503_run0.bind (run row27686Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27686_13_gram503_run32 : Option (Grid 12) := box27686_13_gram503_run32Rows.map Grid.ofRows
private theorem box27686_13_gram503_run32_eq : (box27686_13_gram503_run0.bind (run row27686Orientation.signs 1 0xa983)) = box27686_13_gram503_run32 := by decide +kernel

private theorem box27686_13_gram503_run : box27686_13_gram502_left.bind (run row27686Orientation.signs 33 0xa983a34198a0a4909870a940974080a98793a98390738073435140319870a940974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031) = box27686_13_gram503_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa983a34198a0a4909870a940974080a98793a98390738073435140319870a940974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031 box27686_13_gram503_run0_eq (box27686_13_gram503_run32_eq)

def box27686_13_gram503 : Tree 12 := .close 33 0xa983a34198a0a4909870a940974080a98793a98390738073435140319870a940974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031
private theorem box27686_13_gram503_checked : box27686_13_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram502_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram503_run (by decide +kernel)

private def box27686_13_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram502_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_13_gram504_run0 : Option (Grid 12) := box27686_13_gram504_run0Rows.map Grid.ofRows
private theorem box27686_13_gram504_run0_eq : (box27686_13_gram502_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031)) = box27686_13_gram504_run0 := by decide +kernel

private theorem box27686_13_gram504_run : box27686_13_gram502_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031) = box27686_13_gram504_run0 :=
  box27686_13_gram504_run0_eq

private def box27686_13_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram504_run0 0 0 3 7 (26675891256843) false).map Grid.toRows)
private def box27686_13_gram504_left : Option (Grid 12) := box27686_13_gram504_leftRows.map Grid.ofRows
private theorem box27686_13_gram504_left_eq : splitChild? row27686Orientation.signs box27686_13_gram504_run0 0 0 3 7 (26675891256843) false = box27686_13_gram504_left := by decide +kernel

private def box27686_13_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram504_run0 0 0 3 7 (26675891256843) true).map Grid.toRows)
private def box27686_13_gram504_right : Option (Grid 12) := box27686_13_gram504_rightRows.map Grid.ofRows
private theorem box27686_13_gram504_right_eq : splitChild? row27686Orientation.signs box27686_13_gram504_run0 0 0 3 7 (26675891256843) true = box27686_13_gram504_right := by decide +kernel

private def box27686_13_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram504_left.bind (run row27686Orientation.signs 27 0xa09790a4a094a9839873a34198a0a490a9409840974084a787a387938493a983a073907380739871a3414031974087a3917343717031))).map Grid.toRows)
private def box27686_13_gram505_run0 : Option (Grid 12) := box27686_13_gram505_run0Rows.map Grid.ofRows
private theorem box27686_13_gram505_run0_eq : (box27686_13_gram504_left.bind (run row27686Orientation.signs 27 0xa09790a4a094a9839873a34198a0a490a9409840974084a787a387938493a983a073907380739871a3414031974087a3917343717031)) = box27686_13_gram505_run0 := by decide +kernel

private theorem box27686_13_gram505_run : box27686_13_gram504_left.bind (run row27686Orientation.signs 27 0xa09790a4a094a9839873a34198a0a490a9409840974084a787a387938493a983a073907380739871a3414031974087a3917343717031) = box27686_13_gram505_run0 :=
  box27686_13_gram505_run0_eq

def box27686_13_gram505 : Tree 12 := .close 27 0xa09790a4a094a9839873a34198a0a490a9409840974084a787a387938493a983a073907380739871a3414031974087a3917343717031
private theorem box27686_13_gram505_checked : box27686_13_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram504_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram505_run (by decide +kernel)

private def box27686_13_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram504_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a490a940984084a787a38493a983a0739073a3414031879098709740807343717031))).map Grid.toRows)
private def box27686_13_gram506_run0 : Option (Grid 12) := box27686_13_gram506_run0Rows.map Grid.ofRows
private theorem box27686_13_gram506_run0_eq : (box27686_13_gram504_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a490a940984084a787a38493a983a0739073a3414031879098709740807343717031)) = box27686_13_gram506_run0 := by decide +kernel

private theorem box27686_13_gram506_run : box27686_13_gram504_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a490a940984084a787a38493a983a0739073a3414031879098709740807343717031) = box27686_13_gram506_run0 :=
  box27686_13_gram506_run0_eq

def box27686_13_gram506 : Tree 12 := .close 20 0xa983a34198a0a490a940984084a787a38493a983a0739073a3414031879098709740807343717031
private theorem box27686_13_gram506_checked : box27686_13_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram504_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram506_run (by decide +kernel)

def box27686_13_gram504 : Tree 12 := .split 7 0x974087a3a3414031a47143717031 3 7 (26675891256843) box27686_13_gram505 box27686_13_gram506
private theorem box27686_13_gram504_checked : box27686_13_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram502_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram504_run box27686_13_gram504_left_eq box27686_13_gram504_right_eq box27686_13_gram505_checked box27686_13_gram506_checked

def box27686_13_gram502 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133849764060360) box27686_13_gram503 box27686_13_gram504
private theorem box27686_13_gram502_checked : box27686_13_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram501_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram502_run box27686_13_gram502_left_eq box27686_13_gram502_right_eq box27686_13_gram503_checked box27686_13_gram504_checked

private def box27686_13_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram501_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1))).map Grid.toRows)
private def box27686_13_gram507_run0 : Option (Grid 12) := box27686_13_gram507_run0Rows.map Grid.ofRows
private theorem box27686_13_gram507_run0_eq : (box27686_13_gram501_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1)) = box27686_13_gram507_run0 := by decide +kernel

private theorem box27686_13_gram507_run : box27686_13_gram501_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1) = box27686_13_gram507_run0 :=
  box27686_13_gram507_run0_eq

private def box27686_13_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram507_run0 0 0 1 7 (-133849764060360) false).map Grid.toRows)
private def box27686_13_gram507_left : Option (Grid 12) := box27686_13_gram507_leftRows.map Grid.ofRows
private theorem box27686_13_gram507_left_eq : splitChild? row27686Orientation.signs box27686_13_gram507_run0 0 0 1 7 (-133849764060360) false = box27686_13_gram507_left := by decide +kernel

private def box27686_13_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram507_run0 0 0 1 7 (-133849764060360) true).map Grid.toRows)
private def box27686_13_gram507_right : Option (Grid 12) := box27686_13_gram507_rightRows.map Grid.ofRows
private theorem box27686_13_gram507_right_eq : splitChild? row27686Orientation.signs box27686_13_gram507_run0 0 0 1 7 (-133849764060360) true = box27686_13_gram507_right := by decide +kernel

private def box27686_13_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram507_left.bind (run row27686Orientation.signs 24 0x917497a3a98391739853954395715471537143717351a3417531a940974071a5a3759174917375a15371437175317031))).map Grid.toRows)
private def box27686_13_gram508_run0 : Option (Grid 12) := box27686_13_gram508_run0Rows.map Grid.ofRows
private theorem box27686_13_gram508_run0_eq : (box27686_13_gram507_left.bind (run row27686Orientation.signs 24 0x917497a3a98391739853954395715471537143717351a3417531a940974071a5a3759174917375a15371437175317031)) = box27686_13_gram508_run0 := by decide +kernel

private theorem box27686_13_gram508_run : box27686_13_gram507_left.bind (run row27686Orientation.signs 24 0x917497a3a98391739853954395715471537143717351a3417531a940974071a5a3759174917375a15371437175317031) = box27686_13_gram508_run0 :=
  box27686_13_gram508_run0_eq

def box27686_13_gram508 : Tree 12 := .close 24 0x917497a3a98391739853954395715471537143717351a3417531a940974071a5a3759174917375a15371437175317031
private theorem box27686_13_gram508_checked : box27686_13_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram507_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram508_run (by decide +kernel)

private def box27686_13_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram507_right.bind (run row27686Orientation.signs 6 0x87a3a341403175a1a4714371))).map Grid.toRows)
private def box27686_13_gram509_run0 : Option (Grid 12) := box27686_13_gram509_run0Rows.map Grid.ofRows
private theorem box27686_13_gram509_run0_eq : (box27686_13_gram507_right.bind (run row27686Orientation.signs 6 0x87a3a341403175a1a4714371)) = box27686_13_gram509_run0 := by decide +kernel

private theorem box27686_13_gram509_run : box27686_13_gram507_right.bind (run row27686Orientation.signs 6 0x87a3a341403175a1a4714371) = box27686_13_gram509_run0 :=
  box27686_13_gram509_run0_eq

private def box27686_13_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram509_run0 0 0 3 7 (26675891256843) false).map Grid.toRows)
private def box27686_13_gram509_left : Option (Grid 12) := box27686_13_gram509_leftRows.map Grid.ofRows
private theorem box27686_13_gram509_left_eq : splitChild? row27686Orientation.signs box27686_13_gram509_run0 0 0 3 7 (26675891256843) false = box27686_13_gram509_left := by decide +kernel

private def box27686_13_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram509_run0 0 0 3 7 (26675891256843) true).map Grid.toRows)
private def box27686_13_gram509_right : Option (Grid 12) := box27686_13_gram509_rightRows.map Grid.ofRows
private theorem box27686_13_gram509_right_eq : splitChild? row27686Orientation.signs box27686_13_gram509_run0 0 0 3 7 (26675891256843) true = box27686_13_gram509_right := by decide +kernel

private def box27686_13_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram509_left.bind (run row27686Orientation.signs 12 0x984084a7879384939810917390738073974087a343717031))).map Grid.toRows)
private def box27686_13_gram510_run0 : Option (Grid 12) := box27686_13_gram510_run0Rows.map Grid.ofRows
private theorem box27686_13_gram510_run0_eq : (box27686_13_gram509_left.bind (run row27686Orientation.signs 12 0x984084a7879384939810917390738073974087a343717031)) = box27686_13_gram510_run0 := by decide +kernel

private theorem box27686_13_gram510_run : box27686_13_gram509_left.bind (run row27686Orientation.signs 12 0x984084a7879384939810917390738073974087a343717031) = box27686_13_gram510_run0 :=
  box27686_13_gram510_run0_eq

private def box27686_13_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram510_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram510_left : Option (Grid 12) := box27686_13_gram510_leftRows.map Grid.ofRows
private theorem box27686_13_gram510_left_eq : splitChild? row27686Orientation.signs box27686_13_gram510_run0 0 0 1 10 (148321177565173) false = box27686_13_gram510_left := by decide +kernel

private def box27686_13_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram510_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram510_right : Option (Grid 12) := box27686_13_gram510_rightRows.map Grid.ofRows
private theorem box27686_13_gram510_right_eq : splitChild? row27686Orientation.signs box27686_13_gram510_run0 0 0 1 10 (148321177565173) true = box27686_13_gram510_right := by decide +kernel

private def box27686_13_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram510_left.bind (run row27686Orientation.signs 10 0xa094a983a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_13_gram511_run0 : Option (Grid 12) := box27686_13_gram511_run0Rows.map Grid.ofRows
private theorem box27686_13_gram511_run0_eq : (box27686_13_gram510_left.bind (run row27686Orientation.signs 10 0xa094a983a341a490a940a983a073a471a051a341)) = box27686_13_gram511_run0 := by decide +kernel

private theorem box27686_13_gram511_run : box27686_13_gram510_left.bind (run row27686Orientation.signs 10 0xa094a983a341a490a940a983a073a471a051a341) = box27686_13_gram511_run0 :=
  box27686_13_gram511_run0_eq

def box27686_13_gram511 : Tree 12 := .close 10 0xa094a983a341a490a940a983a073a471a051a341
private theorem box27686_13_gram511_checked : box27686_13_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram510_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram511_run (by decide +kernel)

private def box27686_13_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram510_right.bind (run row27686Orientation.signs 8 0x879398739740879387a375a1a051a341))).map Grid.toRows)
private def box27686_13_gram512_run0 : Option (Grid 12) := box27686_13_gram512_run0Rows.map Grid.ofRows
private theorem box27686_13_gram512_run0_eq : (box27686_13_gram510_right.bind (run row27686Orientation.signs 8 0x879398739740879387a375a1a051a341)) = box27686_13_gram512_run0 := by decide +kernel

private theorem box27686_13_gram512_run : box27686_13_gram510_right.bind (run row27686Orientation.signs 8 0x879398739740879387a375a1a051a341) = box27686_13_gram512_run0 :=
  box27686_13_gram512_run0_eq

private def box27686_13_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram512_run0 0 0 1 7 (-123669643736207) false).map Grid.toRows)
private def box27686_13_gram512_left : Option (Grid 12) := box27686_13_gram512_leftRows.map Grid.ofRows
private theorem box27686_13_gram512_left_eq : splitChild? row27686Orientation.signs box27686_13_gram512_run0 0 0 1 7 (-123669643736207) false = box27686_13_gram512_left := by decide +kernel

private def box27686_13_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram512_run0 0 0 1 7 (-123669643736207) true).map Grid.toRows)
private def box27686_13_gram512_right : Option (Grid 12) := box27686_13_gram512_rightRows.map Grid.ofRows
private theorem box27686_13_gram512_right_eq : splitChild? row27686Orientation.signs box27686_13_gram512_run0 0 0 1 7 (-123669643736207) true = box27686_13_gram512_right := by decide +kernel

private def box27686_13_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram512_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_13_gram513_run0 : Option (Grid 12) := box27686_13_gram513_run0Rows.map Grid.ofRows
private theorem box27686_13_gram513_run0_eq : (box27686_13_gram512_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_13_gram513_run0 := by decide +kernel

private theorem box27686_13_gram513_run : box27686_13_gram512_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_13_gram513_run0 :=
  box27686_13_gram513_run0_eq

def box27686_13_gram513 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_13_gram513_checked : box27686_13_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram512_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram513_run (by decide +kernel)

private def box27686_13_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram512_right.bind (run row27686Orientation.signs 13 0xa983a341a490a94090a3a983a073a3414031a940a47143717031))).map Grid.toRows)
private def box27686_13_gram514_run0 : Option (Grid 12) := box27686_13_gram514_run0Rows.map Grid.ofRows
private theorem box27686_13_gram514_run0_eq : (box27686_13_gram512_right.bind (run row27686Orientation.signs 13 0xa983a341a490a94090a3a983a073a3414031a940a47143717031)) = box27686_13_gram514_run0 := by decide +kernel

private theorem box27686_13_gram514_run : box27686_13_gram512_right.bind (run row27686Orientation.signs 13 0xa983a341a490a94090a3a983a073a3414031a940a47143717031) = box27686_13_gram514_run0 :=
  box27686_13_gram514_run0_eq

def box27686_13_gram514 : Tree 12 := .close 13 0xa983a341a490a94090a3a983a073a3414031a940a47143717031
private theorem box27686_13_gram514_checked : box27686_13_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram512_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram514_run (by decide +kernel)

def box27686_13_gram512 : Tree 12 := .split 8 0x879398739740879387a375a1a051a341 1 7 (-123669643736207) box27686_13_gram513 box27686_13_gram514
private theorem box27686_13_gram512_checked : box27686_13_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram510_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram512_run box27686_13_gram512_left_eq box27686_13_gram512_right_eq box27686_13_gram513_checked box27686_13_gram514_checked

def box27686_13_gram510 : Tree 12 := .split 12 0x984084a7879384939810917390738073974087a343717031 1 10 (148321177565173) box27686_13_gram511 box27686_13_gram512
private theorem box27686_13_gram510_checked : box27686_13_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram509_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram510_run box27686_13_gram510_left_eq box27686_13_gram510_right_eq box27686_13_gram511_checked box27686_13_gram512_checked

private def box27686_13_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram509_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a8ba83a983b783a273a34132a0a490a940b3a9b398a37587a375a38793a9839873a273a07390735371a341a4903270a9409740a37587a375a3a983a07390735371705198a09840974084a7a37575a387938493a983a341503140319870a9409740a37587a3a073807353714371327175317031))).map Grid.toRows)
private def box27686_13_gram515_run0 : Option (Grid 12) := box27686_13_gram515_run0Rows.map Grid.ofRows
private theorem box27686_13_gram515_run0_eq : (box27686_13_gram509_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a8ba83a983b783a273a34132a0a490a940b3a9b398a37587a375a38793a9839873a273a07390735371a341a4903270a9409740a37587a375a3a983a07390735371705198a09840974084a7a37575a387938493a983a341503140319870a9409740a37587a3a073807353714371327175317031)) = box27686_13_gram515_run0 := by decide +kernel

private def box27686_13_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram515_run0.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a8ba83a983b783a273a34132a0a490a940b3a9b398a37587a375a38793a9839873a273a07390735371a341a4903270a9409740))).map Grid.toRows)
private def box27686_13_gram515_run32 : Option (Grid 12) := box27686_13_gram515_run32Rows.map Grid.ofRows
private theorem box27686_13_gram515_run32_eq : (box27686_13_gram515_run0.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a8ba83a983b783a273a34132a0a490a940b3a9b398a37587a375a38793a9839873a273a07390735371a341a4903270a9409740)) = box27686_13_gram515_run32 := by decide +kernel

private def box27686_13_gram515_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram515_run32.bind (run row27686Orientation.signs 6 0x52b6b265b2a3ba73b573a273))).map Grid.toRows)
private def box27686_13_gram515_run64 : Option (Grid 12) := box27686_13_gram515_run64Rows.map Grid.ofRows
private theorem box27686_13_gram515_run64_eq : (box27686_13_gram515_run32.bind (run row27686Orientation.signs 6 0x52b6b265b2a3ba73b573a273)) = box27686_13_gram515_run64 := by decide +kernel

private theorem box27686_13_gram515_run : box27686_13_gram509_right.bind (run row27686Orientation.signs 70 0x52b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a8ba83a983b783a273a34132a0a490a940b3a9b398a37587a375a38793a9839873a273a07390735371a341a4903270a9409740a37587a375a3a983a07390735371705198a09840974084a7a37575a387938493a983a341503140319870a9409740a37587a3a073807353714371327175317031) = box27686_13_gram515_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x52b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a8ba83a983b783a273a34132a0a490a940b3a9b398a37587a375a38793a9839873a273a07390735371a341a4903270a9409740a37587a375a3a983a07390735371705198a09840974084a7a37575a387938493a983a341503140319870a9409740a37587a3a073807353714371327175317031 box27686_13_gram515_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x52b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a8ba83a983b783a273a34132a0a490a940b3a9b398a37587a375a38793a9839873a273a07390735371a341a4903270a9409740 box27686_13_gram515_run32_eq (box27686_13_gram515_run64_eq))

def box27686_13_gram515 : Tree 12 := .close 70 0x52b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a8ba83a983b783a273a34132a0a490a940b3a9b398a37587a375a38793a9839873a273a07390735371a341a4903270a9409740a37587a375a3a983a07390735371705198a09840974084a7a37575a387938493a983a341503140319870a9409740a37587a3a073807353714371327175317031
private theorem box27686_13_gram515_checked : box27686_13_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram509_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram515_run (by decide +kernel)

def box27686_13_gram509 : Tree 12 := .split 6 0x87a3a341403175a1a4714371 3 7 (26675891256843) box27686_13_gram510 box27686_13_gram515
private theorem box27686_13_gram509_checked : box27686_13_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram507_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram509_run box27686_13_gram509_left_eq box27686_13_gram509_right_eq box27686_13_gram510_checked box27686_13_gram515_checked

def box27686_13_gram507 : Tree 12 := .split 5 0xa0514375507375a154a1 1 7 (-133849764060360) box27686_13_gram508 box27686_13_gram509
private theorem box27686_13_gram507_checked : box27686_13_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram501_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram507_run box27686_13_gram507_left_eq box27686_13_gram507_right_eq box27686_13_gram508_checked box27686_13_gram509_checked

def box27686_13_gram501 : Tree 12 := .split 2 0x95417031 1 10 (136710626180799) box27686_13_gram502 box27686_13_gram507
private theorem box27686_13_gram501_checked : box27686_13_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram500_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram501_run box27686_13_gram501_left_eq box27686_13_gram501_right_eq box27686_13_gram502_checked box27686_13_gram507_checked

private def box27686_13_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram500_right.bind (run row27686Orientation.signs 4 0x5073437175317031))).map Grid.toRows)
private def box27686_13_gram516_run0 : Option (Grid 12) := box27686_13_gram516_run0Rows.map Grid.ofRows
private theorem box27686_13_gram516_run0_eq : (box27686_13_gram500_right.bind (run row27686Orientation.signs 4 0x5073437175317031)) = box27686_13_gram516_run0 := by decide +kernel

private theorem box27686_13_gram516_run : box27686_13_gram500_right.bind (run row27686Orientation.signs 4 0x5073437175317031) = box27686_13_gram516_run0 :=
  box27686_13_gram516_run0_eq

private def box27686_13_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram516_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram516_left : Option (Grid 12) := box27686_13_gram516_leftRows.map Grid.ofRows
private theorem box27686_13_gram516_left_eq : splitChild? row27686Orientation.signs box27686_13_gram516_run0 0 0 1 10 (136710626180799) false = box27686_13_gram516_left := by decide +kernel

private def box27686_13_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram516_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram516_right : Option (Grid 12) := box27686_13_gram516_rightRows.map Grid.ofRows
private theorem box27686_13_gram516_right_eq : splitChild? row27686Orientation.signs box27686_13_gram516_run0 0 0 1 10 (136710626180799) true = box27686_13_gram516_right := by decide +kernel

private def box27686_13_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram516_left.bind (run row27686Orientation.signs 3 0x435154a1a051))).map Grid.toRows)
private def box27686_13_gram517_run0 : Option (Grid 12) := box27686_13_gram517_run0Rows.map Grid.ofRows
private theorem box27686_13_gram517_run0_eq : (box27686_13_gram516_left.bind (run row27686Orientation.signs 3 0x435154a1a051)) = box27686_13_gram517_run0 := by decide +kernel

private theorem box27686_13_gram517_run : box27686_13_gram516_left.bind (run row27686Orientation.signs 3 0x435154a1a051) = box27686_13_gram517_run0 :=
  box27686_13_gram517_run0_eq

private def box27686_13_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram517_run0 0 0 1 7 (-133849764060360) false).map Grid.toRows)
private def box27686_13_gram517_left : Option (Grid 12) := box27686_13_gram517_leftRows.map Grid.ofRows
private theorem box27686_13_gram517_left_eq : splitChild? row27686Orientation.signs box27686_13_gram517_run0 0 0 1 7 (-133849764060360) false = box27686_13_gram517_left := by decide +kernel

private def box27686_13_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram517_run0 0 0 1 7 (-133849764060360) true).map Grid.toRows)
private def box27686_13_gram517_right : Option (Grid 12) := box27686_13_gram517_rightRows.map Grid.ofRows
private theorem box27686_13_gram517_right_eq : splitChild? row27686Orientation.signs box27686_13_gram517_run0 0 0 1 7 (-133849764060360) true = box27686_13_gram517_right := by decide +kernel

private def box27686_13_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram517_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_13_gram518_run0 : Option (Grid 12) := box27686_13_gram518_run0Rows.map Grid.ofRows
private theorem box27686_13_gram518_run0_eq : (box27686_13_gram517_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_13_gram518_run0 := by decide +kernel

private theorem box27686_13_gram518_run : box27686_13_gram517_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_13_gram518_run0 :=
  box27686_13_gram518_run0_eq

def box27686_13_gram518 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_13_gram518_checked : box27686_13_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram517_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram518_run (by decide +kernel)

private def box27686_13_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram517_right.bind (run row27686Orientation.signs 28 0xa094a983a34198a0a490a983a07380734351a34140319870a940974087a380a3a073547143517051a3414031a37575a154a1a47143717031))).map Grid.toRows)
private def box27686_13_gram519_run0 : Option (Grid 12) := box27686_13_gram519_run0Rows.map Grid.ofRows
private theorem box27686_13_gram519_run0_eq : (box27686_13_gram517_right.bind (run row27686Orientation.signs 28 0xa094a983a34198a0a490a983a07380734351a34140319870a940974087a380a3a073547143517051a3414031a37575a154a1a47143717031)) = box27686_13_gram519_run0 := by decide +kernel

private theorem box27686_13_gram519_run : box27686_13_gram517_right.bind (run row27686Orientation.signs 28 0xa094a983a34198a0a490a983a07380734351a34140319870a940974087a380a3a073547143517051a3414031a37575a154a1a47143717031) = box27686_13_gram519_run0 :=
  box27686_13_gram519_run0_eq

def box27686_13_gram519 : Tree 12 := .close 28 0xa094a983a34198a0a490a983a07380734351a34140319870a940974087a380a3a073547143517051a3414031a37575a154a1a47143717031
private theorem box27686_13_gram519_checked : box27686_13_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram517_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram519_run (by decide +kernel)

def box27686_13_gram517 : Tree 12 := .split 3 0x435154a1a051 1 7 (-133849764060360) box27686_13_gram518 box27686_13_gram519
private theorem box27686_13_gram517_checked : box27686_13_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram516_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram517_run box27686_13_gram517_left_eq box27686_13_gram517_right_eq box27686_13_gram518_checked box27686_13_gram519_checked

private def box27686_13_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram516_right.bind (run row27686Orientation.signs 9 0xa17575a3a341753171a5a375437575a154a1))).map Grid.toRows)
private def box27686_13_gram520_run0 : Option (Grid 12) := box27686_13_gram520_run0Rows.map Grid.ofRows
private theorem box27686_13_gram520_run0_eq : (box27686_13_gram516_right.bind (run row27686Orientation.signs 9 0xa17575a3a341753171a5a375437575a154a1)) = box27686_13_gram520_run0 := by decide +kernel

private theorem box27686_13_gram520_run : box27686_13_gram516_right.bind (run row27686Orientation.signs 9 0xa17575a3a341753171a5a375437575a154a1) = box27686_13_gram520_run0 :=
  box27686_13_gram520_run0_eq

def box27686_13_gram520 : Tree 12 := .close 9 0xa17575a3a341753171a5a375437575a154a1
private theorem box27686_13_gram520_checked : box27686_13_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram516_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram520_run (by decide +kernel)

def box27686_13_gram516 : Tree 12 := .split 4 0x5073437175317031 1 10 (136710626180799) box27686_13_gram517 box27686_13_gram520
private theorem box27686_13_gram516_checked : box27686_13_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram500_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram516_run box27686_13_gram516_left_eq box27686_13_gram516_right_eq box27686_13_gram517_checked box27686_13_gram520_checked

def box27686_13_gram500 : Tree 12 := .split 4 0xa97475a1a4719741 3 7 (38655760805523) box27686_13_gram501 box27686_13_gram516
private theorem box27686_13_gram500_checked : box27686_13_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram498_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram500_run box27686_13_gram500_left_eq box27686_13_gram500_right_eq box27686_13_gram501_checked box27686_13_gram516_checked

def box27686_13_gram498 : Tree 12 := .split 0 0x0 1 7 (-154210004708666) box27686_13_gram499 box27686_13_gram500
private theorem box27686_13_gram498_checked : box27686_13_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram497_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram498_run box27686_13_gram498_left_eq box27686_13_gram498_right_eq box27686_13_gram499_checked box27686_13_gram500_checked

private def box27686_13_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram497_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351))).map Grid.toRows)
private def box27686_13_gram521_run0 : Option (Grid 12) := box27686_13_gram521_run0Rows.map Grid.ofRows
private theorem box27686_13_gram521_run0_eq : (box27686_13_gram497_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351)) = box27686_13_gram521_run0 := by decide +kernel

private theorem box27686_13_gram521_run : box27686_13_gram497_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351) = box27686_13_gram521_run0 :=
  box27686_13_gram521_run0_eq

private def box27686_13_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram521_run0 0 0 1 7 (-141113550191051) false).map Grid.toRows)
private def box27686_13_gram521_left : Option (Grid 12) := box27686_13_gram521_leftRows.map Grid.ofRows
private theorem box27686_13_gram521_left_eq : splitChild? row27686Orientation.signs box27686_13_gram521_run0 0 0 1 7 (-141113550191051) false = box27686_13_gram521_left := by decide +kernel

private def box27686_13_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram521_run0 0 0 1 7 (-141113550191051) true).map Grid.toRows)
private def box27686_13_gram521_right : Option (Grid 12) := box27686_13_gram521_rightRows.map Grid.ofRows
private theorem box27686_13_gram521_right_eq : splitChild? row27686Orientation.signs box27686_13_gram521_run0 0 0 1 7 (-141113550191051) true = box27686_13_gram521_right := by decide +kernel

private def box27686_13_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram521_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_13_gram522_run0 : Option (Grid 12) := box27686_13_gram522_run0Rows.map Grid.ofRows
private theorem box27686_13_gram522_run0_eq : (box27686_13_gram521_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_13_gram522_run0 := by decide +kernel

private theorem box27686_13_gram522_run : box27686_13_gram521_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_13_gram522_run0 :=
  box27686_13_gram522_run0_eq

def box27686_13_gram522 : Tree 12 := .close 1 0x7531
private theorem box27686_13_gram522_checked : box27686_13_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram521_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram522_run (by decide +kernel)

private def box27686_13_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram521_right.bind (run row27686Orientation.signs 15 0x2173957385737351974087a375a3a3517351705150315073537197417031))).map Grid.toRows)
private def box27686_13_gram523_run0 : Option (Grid 12) := box27686_13_gram523_run0Rows.map Grid.ofRows
private theorem box27686_13_gram523_run0_eq : (box27686_13_gram521_right.bind (run row27686Orientation.signs 15 0x2173957385737351974087a375a3a3517351705150315073537197417031)) = box27686_13_gram523_run0 := by decide +kernel

private theorem box27686_13_gram523_run : box27686_13_gram521_right.bind (run row27686Orientation.signs 15 0x2173957385737351974087a375a3a3517351705150315073537197417031) = box27686_13_gram523_run0 :=
  box27686_13_gram523_run0_eq

private def box27686_13_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram523_run0 0 0 1 10 (183022877997849) false).map Grid.toRows)
private def box27686_13_gram523_left : Option (Grid 12) := box27686_13_gram523_leftRows.map Grid.ofRows
private theorem box27686_13_gram523_left_eq : splitChild? row27686Orientation.signs box27686_13_gram523_run0 0 0 1 10 (183022877997849) false = box27686_13_gram523_left := by decide +kernel

private def box27686_13_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram523_run0 0 0 1 10 (183022877997849) true).map Grid.toRows)
private def box27686_13_gram523_right : Option (Grid 12) := box27686_13_gram523_rightRows.map Grid.ofRows
private theorem box27686_13_gram523_right_eq : splitChild? row27686Orientation.signs box27686_13_gram523_run0 0 0 1 10 (183022877997849) true = box27686_13_gram523_right := by decide +kernel

private def box27686_13_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram523_left.bind (run row27686Orientation.signs 17 0x43755371735175a3a3515471537175a3a351537175a3a35192755273985353713210))).map Grid.toRows)
private def box27686_13_gram524_run0 : Option (Grid 12) := box27686_13_gram524_run0Rows.map Grid.ofRows
private theorem box27686_13_gram524_run0_eq : (box27686_13_gram523_left.bind (run row27686Orientation.signs 17 0x43755371735175a3a3515471537175a3a351537175a3a35192755273985353713210)) = box27686_13_gram524_run0 := by decide +kernel

private theorem box27686_13_gram524_run : box27686_13_gram523_left.bind (run row27686Orientation.signs 17 0x43755371735175a3a3515471537175a3a351537175a3a35192755273985353713210) = box27686_13_gram524_run0 :=
  box27686_13_gram524_run0_eq

private def box27686_13_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram524_run0 0 0 1 7 (-127301536801552) false).map Grid.toRows)
private def box27686_13_gram524_left : Option (Grid 12) := box27686_13_gram524_leftRows.map Grid.ofRows
private theorem box27686_13_gram524_left_eq : splitChild? row27686Orientation.signs box27686_13_gram524_run0 0 0 1 7 (-127301536801552) false = box27686_13_gram524_left := by decide +kernel

private def box27686_13_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram524_run0 0 0 1 7 (-127301536801552) true).map Grid.toRows)
private def box27686_13_gram524_right : Option (Grid 12) := box27686_13_gram524_rightRows.map Grid.ofRows
private theorem box27686_13_gram524_right_eq : splitChild? row27686Orientation.signs box27686_13_gram524_run0 0 0 1 7 (-127301536801552) true = box27686_13_gram524_right := by decide +kernel

private def box27686_13_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram524_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_13_gram525_run0 : Option (Grid 12) := box27686_13_gram525_run0Rows.map Grid.ofRows
private theorem box27686_13_gram525_run0_eq : (box27686_13_gram524_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_13_gram525_run0 := by decide +kernel

private theorem box27686_13_gram525_run : box27686_13_gram524_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_13_gram525_run0 :=
  box27686_13_gram525_run0_eq

def box27686_13_gram525 : Tree 12 := .close 2 0xa1757531
private theorem box27686_13_gram525_checked : box27686_13_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram524_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram525_run (by decide +kernel)

private def box27686_13_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram524_right.bind (run row27686Orientation.signs 32 0xb7a8b39887a375a38793ba83a983b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a39873a273907354715371a351735170517031503132a0974075a38793a2735371a3517351a051705170315031403132a0437587a375a3a273907354715371a351735132a0974075a3a2735371a3517351a051705132a075a39073537175a3a35173515031a273537175a3a3517351537132a0984075a38493a2735371a351403132a09840974084a787a375a380a38493a273a47153714371a351a0517051703150314031))).map Grid.toRows)
private def box27686_13_gram526_run0 : Option (Grid 12) := box27686_13_gram526_run0Rows.map Grid.ofRows
private theorem box27686_13_gram526_run0_eq : (box27686_13_gram524_right.bind (run row27686Orientation.signs 32 0xb7a8b39887a375a38793ba83a983b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a39873a273907354715371a351735170517031503132a0974075a38793a2735371a3517351a051705170315031403132a0437587a375a3a273907354715371a351735132a0974075a3a2735371a3517351a051705132a075a39073537175a3a35173515031a273537175a3a3517351537132a0984075a38493a2735371a351403132a09840974084a787a375a380a38493a273a47153714371a351a0517051703150314031)) = box27686_13_gram526_run0 := by decide +kernel

private def box27686_13_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram526_run0.bind (run row27686Orientation.signs 32 0xb7a8b39887a375a38793ba83a983b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a39873a273907354715371a351735170517031503132a0974075a38793a2735371a3517351a051705170315031403132a0437587a375a3a273907354715371a351735132a0974075a3a2735371a3517351a051705132a075a39073537175a3a35173515031))).map Grid.toRows)
private def box27686_13_gram526_run32 : Option (Grid 12) := box27686_13_gram526_run32Rows.map Grid.ofRows
private theorem box27686_13_gram526_run32_eq : (box27686_13_gram526_run0.bind (run row27686Orientation.signs 32 0xb7a8b39887a375a38793ba83a983b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a39873a273907354715371a351735170517031503132a0974075a38793a2735371a3517351a051705170315031403132a0437587a375a3a273907354715371a351735132a0974075a3a2735371a3517351a051705132a075a39073537175a3a35173515031)) = box27686_13_gram526_run32 := by decide +kernel

private def box27686_13_gram526_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram526_run32.bind (run row27686Orientation.signs 32 0xb7a8b39887a375a38793ba83a983b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a39873a273907354715371a351735170517031503132a0974075a38793a2735371a3517351))).map Grid.toRows)
private def box27686_13_gram526_run64 : Option (Grid 12) := box27686_13_gram526_run64Rows.map Grid.ofRows
private theorem box27686_13_gram526_run64_eq : (box27686_13_gram526_run32.bind (run row27686Orientation.signs 32 0xb7a8b39887a375a38793ba83a983b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a39873a273907354715371a351735170517031503132a0974075a38793a2735371a3517351)) = box27686_13_gram526_run64 := by decide +kernel

private def box27686_13_gram526_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram526_run64.bind (run row27686Orientation.signs 11 0xb7a8b39887a375a38793ba83a983b7839873a2739073))).map Grid.toRows)
private def box27686_13_gram526_run96 : Option (Grid 12) := box27686_13_gram526_run96Rows.map Grid.ofRows
private theorem box27686_13_gram526_run96_eq : (box27686_13_gram526_run64.bind (run row27686Orientation.signs 11 0xb7a8b39887a375a38793ba83a983b7839873a2739073)) = box27686_13_gram526_run96 := by decide +kernel

private theorem box27686_13_gram526_run : box27686_13_gram524_right.bind (run row27686Orientation.signs 107 0xb7a8b39887a375a38793ba83a983b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a39873a273907354715371a351735170517031503132a0974075a38793a2735371a3517351a051705170315031403132a0437587a375a3a273907354715371a351735132a0974075a3a2735371a3517351a051705132a075a39073537175a3a35173515031a273537175a3a3517351537132a0984075a38493a2735371a351403132a09840974084a787a375a380a38493a273a47153714371a351a0517051703150314031) = box27686_13_gram526_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0xb7a8b39887a375a38793ba83a983b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a39873a273907354715371a351735170517031503132a0974075a38793a2735371a3517351a051705170315031403132a0437587a375a3a273907354715371a351735132a0974075a3a2735371a3517351a051705132a075a39073537175a3a35173515031a273537175a3a3517351537132a0984075a38493a2735371a351403132a09840974084a787a375a380a38493a273a47153714371a351a0517051703150314031 box27686_13_gram526_run0_eq (run_from_eq row27686Orientation.signs 32 43 0xb7a8b39887a375a38793ba83a983b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a39873a273907354715371a351735170517031503132a0974075a38793a2735371a3517351a051705170315031403132a0437587a375a3a273907354715371a351735132a0974075a3a2735371a3517351a051705132a075a39073537175a3a35173515031 box27686_13_gram526_run32_eq (run_from_eq row27686Orientation.signs 32 11 0xb7a8b39887a375a38793ba83a983b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a39873a273907354715371a351735170517031503132a0974075a38793a2735371a3517351 box27686_13_gram526_run64_eq (box27686_13_gram526_run96_eq)))

private def box27686_13_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram526_run96 0 0 1 10 (171477303473698) false).map Grid.toRows)
private def box27686_13_gram526_left : Option (Grid 12) := box27686_13_gram526_leftRows.map Grid.ofRows
private theorem box27686_13_gram526_left_eq : splitChild? row27686Orientation.signs box27686_13_gram526_run96 0 0 1 10 (171477303473698) false = box27686_13_gram526_left := by decide +kernel

private def box27686_13_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram526_run96 0 0 1 10 (171477303473698) true).map Grid.toRows)
private def box27686_13_gram526_right : Option (Grid 12) := box27686_13_gram526_rightRows.map Grid.ofRows
private theorem box27686_13_gram526_right_eq : splitChild? row27686Orientation.signs box27686_13_gram526_run96 0 0 1 10 (171477303473698) true = box27686_13_gram526_right := by decide +kernel

private def box27686_13_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram526_left.bind (run row27686Orientation.signs 32 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371a3517351a051703150314031a62132a0a94097409140b7a8b39891a561a5a675b3754375b26587a375a392a370a3ba839873b5739573a273527321739073b7925371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390735371a3517351a05170315031403132a0a9409740b7a8b398437587a375a370a38793ba83b7839873a2739073a47154715371a3517351a05170517031503132a09740))).map Grid.toRows)
private def box27686_13_gram527_run0 : Option (Grid 12) := box27686_13_gram527_run0Rows.map Grid.ofRows
private theorem box27686_13_gram527_run0_eq : (box27686_13_gram526_left.bind (run row27686Orientation.signs 32 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371a3517351a051703150314031a62132a0a94097409140b7a8b39891a561a5a675b3754375b26587a375a392a370a3ba839873b5739573a273527321739073b7925371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390735371a3517351a05170315031403132a0a9409740b7a8b398437587a375a370a38793ba83b7839873a2739073a47154715371a3517351a05170517031503132a09740)) = box27686_13_gram527_run0 := by decide +kernel

private def box27686_13_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram527_run0.bind (run row27686Orientation.signs 32 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371a3517351a051703150314031a62132a0a94097409140b7a8b39891a561a5a675b3754375b26587a375a392a370a3ba839873b5739573a273527321739073b7925371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390735371))).map Grid.toRows)
private def box27686_13_gram527_run32 : Option (Grid 12) := box27686_13_gram527_run32Rows.map Grid.ofRows
private theorem box27686_13_gram527_run32_eq : (box27686_13_gram527_run0.bind (run row27686Orientation.signs 32 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371a3517351a051703150314031a62132a0a94097409140b7a8b39891a561a5a675b3754375b26587a375a392a370a3ba839873b5739573a273527321739073b7925371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390735371)) = box27686_13_gram527_run32 := by decide +kernel

private def box27686_13_gram527_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram527_run32.bind (run row27686Orientation.signs 32 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371a3517351a051703150314031a62132a0a94097409140b7a8b39891a561a5a675b3754375b26587a375a392a370a3ba839873b5739573a273527321739073b792))).map Grid.toRows)
private def box27686_13_gram527_run64 : Option (Grid 12) := box27686_13_gram527_run64Rows.map Grid.ofRows
private theorem box27686_13_gram527_run64_eq : (box27686_13_gram527_run32.bind (run row27686Orientation.signs 32 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371a3517351a051703150314031a62132a0a94097409140b7a8b39891a561a5a675b3754375b26587a375a392a370a3ba839873b5739573a273527321739073b792)) = box27686_13_gram527_run64 := by decide +kernel

private def box27686_13_gram527_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram527_run64.bind (run row27686Orientation.signs 32 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371))).map Grid.toRows)
private def box27686_13_gram527_run96 : Option (Grid 12) := box27686_13_gram527_run96Rows.map Grid.ofRows
private theorem box27686_13_gram527_run96_eq : (box27686_13_gram527_run64.bind (run row27686Orientation.signs 32 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371)) = box27686_13_gram527_run96 := by decide +kernel

private def box27686_13_gram527_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram527_run96.bind (run row27686Orientation.signs 22 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371))).map Grid.toRows)
private def box27686_13_gram527_run128 : Option (Grid 12) := box27686_13_gram527_run128Rows.map Grid.ofRows
private theorem box27686_13_gram527_run128_eq : (box27686_13_gram527_run96.bind (run row27686Orientation.signs 22 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371)) = box27686_13_gram527_run128 := by decide +kernel

private theorem box27686_13_gram527_run : box27686_13_gram526_left.bind (run row27686Orientation.signs 150 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371a3517351a051703150314031a62132a0a94097409140b7a8b39891a561a5a675b3754375b26587a375a392a370a3ba839873b5739573a273527321739073b7925371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390735371a3517351a05170315031403132a0a9409740b7a8b398437587a375a370a38793ba83b7839873a2739073a47154715371a3517351a05170517031503132a09740) = box27686_13_gram527_run128 :=
  run_from_eq row27686Orientation.signs 32 118 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371a3517351a051703150314031a62132a0a94097409140b7a8b39891a561a5a675b3754375b26587a375a392a370a3ba839873b5739573a273527321739073b7925371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390735371a3517351a05170315031403132a0a9409740b7a8b398437587a375a370a38793ba83b7839873a2739073a47154715371a3517351a05170517031503132a09740 box27686_13_gram527_run0_eq (run_from_eq row27686Orientation.signs 32 86 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371a3517351a051703150314031a62132a0a94097409140b7a8b39891a561a5a675b3754375b26587a375a392a370a3ba839873b5739573a273527321739073b7925371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390735371 box27686_13_gram527_run32_eq (run_from_eq row27686Orientation.signs 32 54 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371a3517351a051703150314031a62132a0a94097409140b7a8b39891a561a5a675b3754375b26587a375a392a370a3ba839873b5739573a273527321739073b792 box27686_13_gram527_run64_eq (run_from_eq row27686Orientation.signs 32 22 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371 box27686_13_gram527_run96_eq (box27686_13_gram527_run128_eq))))

def box27686_13_gram527 : Tree 12 := .close 150 0xa59885b7b58798b695b685b686b596a587a3b7938793a983b7839873b57395738573b3a2ba32b73285715371b261a3517351a621862132a0a9409740b7a8b398b19891a561a5a675b375b16587a375a370a38793b19381939873b5739573a273827321739073b792ba325371a3517351a051703150314031a62132a0a94097409140b7a8b39891a561a5a675b3754375b26587a375a392a370a3ba839873b5739573a273527321739073b7925371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390735371a3517351a05170315031403132a0a9409740b7a8b398437587a375a370a38793ba83b7839873a2739073a47154715371a3517351a05170517031503132a09740
private theorem box27686_13_gram527_checked : box27686_13_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram526_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram527_run (by decide +kernel)

private def box27686_13_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram526_right.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b281a35132a0b3a9b1a8b198b39791a5b265b193a9739873b5739573a2738273527391732173b7925371735192a032a0a9409740b7a8b375b26587a375a352a381a390a370a3ba83a983b783b573a2735273a3517351a05132a0a940))).map Grid.toRows)
private def box27686_13_gram528_run0 : Option (Grid 12) := box27686_13_gram528_run0Rows.map Grid.ofRows
private theorem box27686_13_gram528_run0_eq : (box27686_13_gram526_right.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b281a35132a0b3a9b1a8b198b39791a5b265b193a9739873b5739573a2738273527391732173b7925371735192a032a0a9409740b7a8b375b26587a375a352a381a390a370a3ba83a983b783b573a2735273a3517351a05132a0a940)) = box27686_13_gram528_run0 := by decide +kernel

private def box27686_13_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram528_run0.bind (run row27686Orientation.signs 18 0xb253b3a2b562ba32b281a35132a0b3a9b1a8b198b39791a5b265b193a9739873b5739573))).map Grid.toRows)
private def box27686_13_gram528_run32 : Option (Grid 12) := box27686_13_gram528_run32Rows.map Grid.ofRows
private theorem box27686_13_gram528_run32_eq : (box27686_13_gram528_run0.bind (run row27686Orientation.signs 18 0xb253b3a2b562ba32b281a35132a0b3a9b1a8b198b39791a5b265b193a9739873b5739573)) = box27686_13_gram528_run32 := by decide +kernel

private theorem box27686_13_gram528_run : box27686_13_gram526_right.bind (run row27686Orientation.signs 50 0xb253b3a2b562ba32b281a35132a0b3a9b1a8b198b39791a5b265b193a9739873b5739573a2738273527391732173b7925371735192a032a0a9409740b7a8b375b26587a375a352a381a390a370a3ba83a983b783b573a2735273a3517351a05132a0a940) = box27686_13_gram528_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb253b3a2b562ba32b281a35132a0b3a9b1a8b198b39791a5b265b193a9739873b5739573a2738273527391732173b7925371735192a032a0a9409740b7a8b375b26587a375a352a381a390a370a3ba83a983b783b573a2735273a3517351a05132a0a940 box27686_13_gram528_run0_eq (box27686_13_gram528_run32_eq)

def box27686_13_gram528 : Tree 12 := .close 50 0xb253b3a2b562ba32b281a35132a0b3a9b1a8b198b39791a5b265b193a9739873b5739573a2738273527391732173b7925371735192a032a0a9409740b7a8b375b26587a375a352a381a390a370a3ba83a983b783b573a2735273a3517351a05132a0a940
private theorem box27686_13_gram528_checked : box27686_13_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram526_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram528_run (by decide +kernel)

def box27686_13_gram526 : Tree 12 := .split 107 0xb7a8b39887a375a38793ba83a983b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a39873a273907354715371a351735170517031503132a0974075a38793a2735371a3517351a051705170315031403132a0437587a375a3a273907354715371a351735132a0974075a3a2735371a3517351a051705132a075a39073537175a3a35173515031a273537175a3a3517351537132a0984075a38493a2735371a351403132a09840974084a787a375a380a38493a273a47153714371a351a0517051703150314031 1 10 (171477303473698) box27686_13_gram527 box27686_13_gram528
private theorem box27686_13_gram526_checked : box27686_13_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram524_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram526_run box27686_13_gram526_left_eq box27686_13_gram526_right_eq box27686_13_gram527_checked box27686_13_gram528_checked

def box27686_13_gram524 : Tree 12 := .split 17 0x43755371735175a3a3515471537175a3a351537175a3a35192755273985353713210 1 7 (-127301536801552) box27686_13_gram525 box27686_13_gram526
private theorem box27686_13_gram524_checked : box27686_13_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram523_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram524_run box27686_13_gram524_left_eq box27686_13_gram524_right_eq box27686_13_gram525_checked box27686_13_gram526_checked

private def box27686_13_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram523_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_13_gram529_run0 : Option (Grid 12) := box27686_13_gram529_run0Rows.map Grid.ofRows
private theorem box27686_13_gram529_run0_eq : (box27686_13_gram523_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_13_gram529_run0 := by decide +kernel

private theorem box27686_13_gram529_run : box27686_13_gram523_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_13_gram529_run0 :=
  box27686_13_gram529_run0_eq

def box27686_13_gram529 : Tree 12 := .close 1 0xa031
private theorem box27686_13_gram529_checked : box27686_13_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram523_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram529_run (by decide +kernel)

def box27686_13_gram523 : Tree 12 := .split 15 0x2173957385737351974087a375a3a3517351705150315073537197417031 1 10 (183022877997849) box27686_13_gram524 box27686_13_gram529
private theorem box27686_13_gram523_checked : box27686_13_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram521_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram523_run box27686_13_gram523_left_eq box27686_13_gram523_right_eq box27686_13_gram524_checked box27686_13_gram529_checked

def box27686_13_gram521 : Tree 12 := .split 5 0x954175a354a1a451a351 1 7 (-141113550191051) box27686_13_gram522 box27686_13_gram523
private theorem box27686_13_gram521_checked : box27686_13_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram497_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram521_run box27686_13_gram521_left_eq box27686_13_gram521_right_eq box27686_13_gram522_checked box27686_13_gram523_checked

def box27686_13_gram497 : Tree 12 := .split 3 0x713091737031 1 10 (159931728949547) box27686_13_gram498 box27686_13_gram521
private theorem box27686_13_gram497_checked : box27686_13_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram496_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram497_run box27686_13_gram497_left_eq box27686_13_gram497_right_eq box27686_13_gram498_checked box27686_13_gram521_checked

private def box27686_13_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram496_right.bind (run row27686Orientation.signs 8 0x732171302130321071a5217332717531))).map Grid.toRows)
private def box27686_13_gram530_run0 : Option (Grid 12) := box27686_13_gram530_run0Rows.map Grid.ofRows
private theorem box27686_13_gram530_run0_eq : (box27686_13_gram496_right.bind (run row27686Orientation.signs 8 0x732171302130321071a5217332717531)) = box27686_13_gram530_run0 := by decide +kernel

private theorem box27686_13_gram530_run : box27686_13_gram496_right.bind (run row27686Orientation.signs 8 0x732171302130321071a5217332717531) = box27686_13_gram530_run0 :=
  box27686_13_gram530_run0_eq

def box27686_13_gram530 : Tree 12 := .close 8 0x732171302130321071a5217332717531
private theorem box27686_13_gram530_checked : box27686_13_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram496_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram530_run (by decide +kernel)

def box27686_13_gram496 : Tree 12 := .split 0 0x0 3 7 (62615499902883) box27686_13_gram497 box27686_13_gram530
theorem box27686_13_gram496_checked : box27686_13_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram450_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram496_run box27686_13_gram496_left_eq box27686_13_gram496_right_eq box27686_13_gram497_checked box27686_13_gram530_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
