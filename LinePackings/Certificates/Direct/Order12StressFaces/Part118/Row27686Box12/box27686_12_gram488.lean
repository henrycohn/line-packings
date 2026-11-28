module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram488_run : box27686_12_gram444_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram444_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram444_right

private def box27686_12_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram444_right 0 0 3 7 (62262754689195) false).map Grid.toRows)
private def box27686_12_gram488_left : Option (Grid 12) := box27686_12_gram488_leftRows.map Grid.ofRows
private theorem box27686_12_gram488_left_eq : splitChild? row27686Orientation.signs box27686_12_gram444_right 0 0 3 7 (62262754689195) false = box27686_12_gram488_left := by decide +kernel

private def box27686_12_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram444_right 0 0 3 7 (62262754689195) true).map Grid.toRows)
private def box27686_12_gram488_right : Option (Grid 12) := box27686_12_gram488_rightRows.map Grid.ofRows
private theorem box27686_12_gram488_right_eq : splitChild? row27686Orientation.signs box27686_12_gram444_right 0 0 3 7 (62262754689195) true = box27686_12_gram488_right := by decide +kernel

private def box27686_12_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram488_left.bind (run row27686Orientation.signs 3 0x713091737031))).map Grid.toRows)
private def box27686_12_gram489_run0 : Option (Grid 12) := box27686_12_gram489_run0Rows.map Grid.ofRows
private theorem box27686_12_gram489_run0_eq : (box27686_12_gram488_left.bind (run row27686Orientation.signs 3 0x713091737031)) = box27686_12_gram489_run0 := by decide +kernel

private theorem box27686_12_gram489_run : box27686_12_gram488_left.bind (run row27686Orientation.signs 3 0x713091737031) = box27686_12_gram489_run0 :=
  box27686_12_gram489_run0_eq

private def box27686_12_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram489_run0 0 0 1 10 (159657939421676) false).map Grid.toRows)
private def box27686_12_gram489_left : Option (Grid 12) := box27686_12_gram489_leftRows.map Grid.ofRows
private theorem box27686_12_gram489_left_eq : splitChild? row27686Orientation.signs box27686_12_gram489_run0 0 0 1 10 (159657939421676) false = box27686_12_gram489_left := by decide +kernel

private def box27686_12_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram489_run0 0 0 1 10 (159657939421676) true).map Grid.toRows)
private def box27686_12_gram489_right : Option (Grid 12) := box27686_12_gram489_rightRows.map Grid.ofRows
private theorem box27686_12_gram489_right_eq : splitChild? row27686Orientation.signs box27686_12_gram489_run0 0 0 1 10 (159657939421676) true = box27686_12_gram489_right := by decide +kernel

private theorem box27686_12_gram490_run : box27686_12_gram489_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram489_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram489_left

private def box27686_12_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram489_left 0 0 1 7 (-154593534130305) false).map Grid.toRows)
private def box27686_12_gram490_left : Option (Grid 12) := box27686_12_gram490_leftRows.map Grid.ofRows
private theorem box27686_12_gram490_left_eq : splitChild? row27686Orientation.signs box27686_12_gram489_left 0 0 1 7 (-154593534130305) false = box27686_12_gram490_left := by decide +kernel

private def box27686_12_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram489_left 0 0 1 7 (-154593534130305) true).map Grid.toRows)
private def box27686_12_gram490_right : Option (Grid 12) := box27686_12_gram490_rightRows.map Grid.ofRows
private theorem box27686_12_gram490_right_eq : splitChild? row27686Orientation.signs box27686_12_gram489_left 0 0 1 7 (-154593534130305) true = box27686_12_gram490_right := by decide +kernel

private def box27686_12_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram490_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531))).map Grid.toRows)
private def box27686_12_gram491_run0 : Option (Grid 12) := box27686_12_gram491_run0Rows.map Grid.ofRows
private theorem box27686_12_gram491_run0_eq : (box27686_12_gram490_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531)) = box27686_12_gram491_run0 := by decide +kernel

private theorem box27686_12_gram491_run : box27686_12_gram490_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531) = box27686_12_gram491_run0 :=
  box27686_12_gram491_run0_eq

def box27686_12_gram491 : Tree 12 := .close 6 0x321021a771a575a132717531
private theorem box27686_12_gram491_checked : box27686_12_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram490_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram491_run (by decide +kernel)

private def box27686_12_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram490_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_12_gram492_run0 : Option (Grid 12) := box27686_12_gram492_run0Rows.map Grid.ofRows
private theorem box27686_12_gram492_run0_eq : (box27686_12_gram490_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_12_gram492_run0 := by decide +kernel

private theorem box27686_12_gram492_run : box27686_12_gram490_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_12_gram492_run0 :=
  box27686_12_gram492_run0_eq

private def box27686_12_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram492_run0 0 0 3 7 (38275011048465) false).map Grid.toRows)
private def box27686_12_gram492_left : Option (Grid 12) := box27686_12_gram492_leftRows.map Grid.ofRows
private theorem box27686_12_gram492_left_eq : splitChild? row27686Orientation.signs box27686_12_gram492_run0 0 0 3 7 (38275011048465) false = box27686_12_gram492_left := by decide +kernel

private def box27686_12_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram492_run0 0 0 3 7 (38275011048465) true).map Grid.toRows)
private def box27686_12_gram492_right : Option (Grid 12) := box27686_12_gram492_rightRows.map Grid.ofRows
private theorem box27686_12_gram492_right_eq : splitChild? row27686Orientation.signs box27686_12_gram492_run0 0 0 3 7 (38275011048465) true = box27686_12_gram492_right := by decide +kernel

private def box27686_12_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram492_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_12_gram493_run0 : Option (Grid 12) := box27686_12_gram493_run0Rows.map Grid.ofRows
private theorem box27686_12_gram493_run0_eq : (box27686_12_gram492_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_12_gram493_run0 := by decide +kernel

private theorem box27686_12_gram493_run : box27686_12_gram492_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_12_gram493_run0 :=
  box27686_12_gram493_run0_eq

private def box27686_12_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram493_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram493_left : Option (Grid 12) := box27686_12_gram493_leftRows.map Grid.ofRows
private theorem box27686_12_gram493_left_eq : splitChild? row27686Orientation.signs box27686_12_gram493_run0 0 0 1 10 (136392300865726) false = box27686_12_gram493_left := by decide +kernel

private def box27686_12_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram493_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram493_right : Option (Grid 12) := box27686_12_gram493_rightRows.map Grid.ofRows
private theorem box27686_12_gram493_right_eq : splitChild? row27686Orientation.signs box27686_12_gram493_run0 0 0 1 10 (136392300865726) true = box27686_12_gram493_right := by decide +kernel

private def box27686_12_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram493_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_12_gram494_run0 : Option (Grid 12) := box27686_12_gram494_run0Rows.map Grid.ofRows
private theorem box27686_12_gram494_run0_eq : (box27686_12_gram493_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_12_gram494_run0 := by decide +kernel

private theorem box27686_12_gram494_run : box27686_12_gram493_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_12_gram494_run0 :=
  box27686_12_gram494_run0_eq

private def box27686_12_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram494_run0 0 0 1 7 (-133860098220041) false).map Grid.toRows)
private def box27686_12_gram494_left : Option (Grid 12) := box27686_12_gram494_leftRows.map Grid.ofRows
private theorem box27686_12_gram494_left_eq : splitChild? row27686Orientation.signs box27686_12_gram494_run0 0 0 1 7 (-133860098220041) false = box27686_12_gram494_left := by decide +kernel

private def box27686_12_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram494_run0 0 0 1 7 (-133860098220041) true).map Grid.toRows)
private def box27686_12_gram494_right : Option (Grid 12) := box27686_12_gram494_rightRows.map Grid.ofRows
private theorem box27686_12_gram494_right_eq : splitChild? row27686Orientation.signs box27686_12_gram494_run0 0 0 1 7 (-133860098220041) true = box27686_12_gram494_right := by decide +kernel

private def box27686_12_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram494_left.bind (run row27686Orientation.signs 27 0xa094a9839073a341a4909870974080a98793a9839073807343519870a940974087a380a3a073a3414031a370a4715471437175317031))).map Grid.toRows)
private def box27686_12_gram495_run0 : Option (Grid 12) := box27686_12_gram495_run0Rows.map Grid.ofRows
private theorem box27686_12_gram495_run0_eq : (box27686_12_gram494_left.bind (run row27686Orientation.signs 27 0xa094a9839073a341a4909870974080a98793a9839073807343519870a940974087a380a3a073a3414031a370a4715471437175317031)) = box27686_12_gram495_run0 := by decide +kernel

private theorem box27686_12_gram495_run : box27686_12_gram494_left.bind (run row27686Orientation.signs 27 0xa094a9839073a341a4909870974080a98793a9839073807343519870a940974087a380a3a073a3414031a370a4715471437175317031) = box27686_12_gram495_run0 :=
  box27686_12_gram495_run0_eq

def box27686_12_gram495 : Tree 12 := .close 27 0xa094a9839073a341a4909870974080a98793a9839073807343519870a940974087a380a3a073a3414031a370a4715471437175317031
private theorem box27686_12_gram495_checked : box27686_12_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram494_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram495_run (by decide +kernel)

private def box27686_12_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram494_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371))).map Grid.toRows)
private def box27686_12_gram496_run0 : Option (Grid 12) := box27686_12_gram496_run0Rows.map Grid.ofRows
private theorem box27686_12_gram496_run0_eq : (box27686_12_gram494_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371)) = box27686_12_gram496_run0 := by decide +kernel

private theorem box27686_12_gram496_run : box27686_12_gram494_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371) = box27686_12_gram496_run0 :=
  box27686_12_gram496_run0_eq

private def box27686_12_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram496_run0 0 0 3 7 (26281139228100) false).map Grid.toRows)
private def box27686_12_gram496_left : Option (Grid 12) := box27686_12_gram496_leftRows.map Grid.ofRows
private theorem box27686_12_gram496_left_eq : splitChild? row27686Orientation.signs box27686_12_gram496_run0 0 0 3 7 (26281139228100) false = box27686_12_gram496_left := by decide +kernel

private def box27686_12_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram496_run0 0 0 3 7 (26281139228100) true).map Grid.toRows)
private def box27686_12_gram496_right : Option (Grid 12) := box27686_12_gram496_rightRows.map Grid.ofRows
private theorem box27686_12_gram496_right_eq : splitChild? row27686Orientation.signs box27686_12_gram496_run0 0 0 3 7 (26281139228100) true = box27686_12_gram496_right := by decide +kernel

private def box27686_12_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram496_left.bind (run row27686Orientation.signs 29 0xa094a9839873a073a341a490984084a787a387938493a983a341a490a9409810a9839173a073907380739871a3414031974087a3914343717031))).map Grid.toRows)
private def box27686_12_gram497_run0 : Option (Grid 12) := box27686_12_gram497_run0Rows.map Grid.ofRows
private theorem box27686_12_gram497_run0_eq : (box27686_12_gram496_left.bind (run row27686Orientation.signs 29 0xa094a9839873a073a341a490984084a787a387938493a983a341a490a9409810a9839173a073907380739871a3414031974087a3914343717031)) = box27686_12_gram497_run0 := by decide +kernel

private theorem box27686_12_gram497_run : box27686_12_gram496_left.bind (run row27686Orientation.signs 29 0xa094a9839873a073a341a490984084a787a387938493a983a341a490a9409810a9839173a073907380739871a3414031974087a3914343717031) = box27686_12_gram497_run0 :=
  box27686_12_gram497_run0_eq

def box27686_12_gram497 : Tree 12 := .close 29 0xa094a9839873a073a341a490984084a787a387938493a983a341a490a9409810a9839173a073907380739871a3414031974087a3914343717031
private theorem box27686_12_gram497_checked : box27686_12_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram496_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram497_run (by decide +kernel)

private def box27686_12_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram496_right.bind (run row27686Orientation.signs 18 0xa983a34198a0a4909870a940a983a07390738073a34140319870974087a3807343717031))).map Grid.toRows)
private def box27686_12_gram498_run0 : Option (Grid 12) := box27686_12_gram498_run0Rows.map Grid.ofRows
private theorem box27686_12_gram498_run0_eq : (box27686_12_gram496_right.bind (run row27686Orientation.signs 18 0xa983a34198a0a4909870a940a983a07390738073a34140319870974087a3807343717031)) = box27686_12_gram498_run0 := by decide +kernel

private theorem box27686_12_gram498_run : box27686_12_gram496_right.bind (run row27686Orientation.signs 18 0xa983a34198a0a4909870a940a983a07390738073a34140319870974087a3807343717031) = box27686_12_gram498_run0 :=
  box27686_12_gram498_run0_eq

def box27686_12_gram498 : Tree 12 := .close 18 0xa983a34198a0a4909870a940a983a07390738073a34140319870974087a3807343717031
private theorem box27686_12_gram498_checked : box27686_12_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram496_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram498_run (by decide +kernel)

def box27686_12_gram496 : Tree 12 := .split 5 0x87a3a3414031a4714371 3 7 (26281139228100) box27686_12_gram497 box27686_12_gram498
private theorem box27686_12_gram496_checked : box27686_12_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram494_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram496_run box27686_12_gram496_left_eq box27686_12_gram496_right_eq box27686_12_gram497_checked box27686_12_gram498_checked

def box27686_12_gram494 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133860098220041) box27686_12_gram495 box27686_12_gram496
private theorem box27686_12_gram494_checked : box27686_12_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram493_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram494_run box27686_12_gram494_left_eq box27686_12_gram494_right_eq box27686_12_gram495_checked box27686_12_gram496_checked

private def box27686_12_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram493_right.bind (run row27686Orientation.signs 8 0x87a3a051a3414375507375a154a1a451))).map Grid.toRows)
private def box27686_12_gram499_run0 : Option (Grid 12) := box27686_12_gram499_run0Rows.map Grid.ofRows
private theorem box27686_12_gram499_run0_eq : (box27686_12_gram493_right.bind (run row27686Orientation.signs 8 0x87a3a051a3414375507375a154a1a451)) = box27686_12_gram499_run0 := by decide +kernel

private theorem box27686_12_gram499_run : box27686_12_gram493_right.bind (run row27686Orientation.signs 8 0x87a3a051a3414375507375a154a1a451) = box27686_12_gram499_run0 :=
  box27686_12_gram499_run0_eq

private def box27686_12_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram499_run0 0 0 1 7 (-133860098220041) false).map Grid.toRows)
private def box27686_12_gram499_left : Option (Grid 12) := box27686_12_gram499_leftRows.map Grid.ofRows
private theorem box27686_12_gram499_left_eq : splitChild? row27686Orientation.signs box27686_12_gram499_run0 0 0 1 7 (-133860098220041) false = box27686_12_gram499_left := by decide +kernel

private def box27686_12_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram499_run0 0 0 1 7 (-133860098220041) true).map Grid.toRows)
private def box27686_12_gram499_right : Option (Grid 12) := box27686_12_gram499_rightRows.map Grid.ofRows
private theorem box27686_12_gram499_right_eq : splitChild? row27686Orientation.signs box27686_12_gram499_run0 0 0 1 7 (-133860098220041) true = box27686_12_gram499_right := by decide +kernel

private def box27686_12_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram499_left.bind (run row27686Orientation.signs 21 0xa175719497a375a3a98391737351a34175319870a940974071a5a375807375a1a4715371437175317031))).map Grid.toRows)
private def box27686_12_gram500_run0 : Option (Grid 12) := box27686_12_gram500_run0Rows.map Grid.ofRows
private theorem box27686_12_gram500_run0_eq : (box27686_12_gram499_left.bind (run row27686Orientation.signs 21 0xa175719497a375a3a98391737351a34175319870a940974071a5a375807375a1a4715371437175317031)) = box27686_12_gram500_run0 := by decide +kernel

private theorem box27686_12_gram500_run : box27686_12_gram499_left.bind (run row27686Orientation.signs 21 0xa175719497a375a3a98391737351a34175319870a940974071a5a375807375a1a4715371437175317031) = box27686_12_gram500_run0 :=
  box27686_12_gram500_run0_eq

def box27686_12_gram500 : Tree 12 := .close 21 0xa175719497a375a3a98391737351a34175319870a940974071a5a375807375a1a4715371437175317031
private theorem box27686_12_gram500_checked : box27686_12_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram499_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram500_run (by decide +kernel)

private def box27686_12_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram499_right.bind (run row27686Orientation.signs 9 0x5031974087a35371a341403175a1a4714371))).map Grid.toRows)
private def box27686_12_gram501_run0 : Option (Grid 12) := box27686_12_gram501_run0Rows.map Grid.ofRows
private theorem box27686_12_gram501_run0_eq : (box27686_12_gram499_right.bind (run row27686Orientation.signs 9 0x5031974087a35371a341403175a1a4714371)) = box27686_12_gram501_run0 := by decide +kernel

private theorem box27686_12_gram501_run : box27686_12_gram499_right.bind (run row27686Orientation.signs 9 0x5031974087a35371a341403175a1a4714371) = box27686_12_gram501_run0 :=
  box27686_12_gram501_run0_eq

private def box27686_12_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram501_run0 0 0 3 7 (26281139228100) false).map Grid.toRows)
private def box27686_12_gram501_left : Option (Grid 12) := box27686_12_gram501_leftRows.map Grid.ofRows
private theorem box27686_12_gram501_left_eq : splitChild? row27686Orientation.signs box27686_12_gram501_run0 0 0 3 7 (26281139228100) false = box27686_12_gram501_left := by decide +kernel

private def box27686_12_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram501_run0 0 0 3 7 (26281139228100) true).map Grid.toRows)
private def box27686_12_gram501_right : Option (Grid 12) := box27686_12_gram501_rightRows.map Grid.ofRows
private theorem box27686_12_gram501_right_eq : splitChild? row27686Orientation.signs box27686_12_gram501_run0 0 0 3 7 (26281139228100) true = box27686_12_gram501_right := by decide +kernel

private def box27686_12_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram501_left.bind (run row27686Orientation.signs 19 0x87939840974084a787938493984084a7879384939073807398714031974087a3917343717031))).map Grid.toRows)
private def box27686_12_gram502_run0 : Option (Grid 12) := box27686_12_gram502_run0Rows.map Grid.ofRows
private theorem box27686_12_gram502_run0_eq : (box27686_12_gram501_left.bind (run row27686Orientation.signs 19 0x87939840974084a787938493984084a7879384939073807398714031974087a3917343717031)) = box27686_12_gram502_run0 := by decide +kernel

private theorem box27686_12_gram502_run : box27686_12_gram501_left.bind (run row27686Orientation.signs 19 0x87939840974084a787938493984084a7879384939073807398714031974087a3917343717031) = box27686_12_gram502_run0 :=
  box27686_12_gram502_run0_eq

private def box27686_12_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram502_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram502_left : Option (Grid 12) := box27686_12_gram502_leftRows.map Grid.ofRows
private theorem box27686_12_gram502_left_eq : splitChild? row27686Orientation.signs box27686_12_gram502_run0 0 0 1 10 (148025120143701) false = box27686_12_gram502_left := by decide +kernel

private def box27686_12_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram502_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram502_right : Option (Grid 12) := box27686_12_gram502_rightRows.map Grid.ofRows
private theorem box27686_12_gram502_right_eq : splitChild? row27686Orientation.signs box27686_12_gram502_run0 0 0 1 10 (148025120143701) true = box27686_12_gram502_right := by decide +kernel

private def box27686_12_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram502_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341))).map Grid.toRows)
private def box27686_12_gram503_run0 : Option (Grid 12) := box27686_12_gram503_run0Rows.map Grid.ofRows
private theorem box27686_12_gram503_run0_eq : (box27686_12_gram502_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341)) = box27686_12_gram503_run0 := by decide +kernel

private theorem box27686_12_gram503_run : box27686_12_gram502_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341) = box27686_12_gram503_run0 :=
  box27686_12_gram503_run0_eq

def box27686_12_gram503 : Tree 12 := .close 8 0xa094a983a341a490a983a073a471a341
private theorem box27686_12_gram503_checked : box27686_12_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram502_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram503_run (by decide +kernel)

private def box27686_12_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram502_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_12_gram504_run0 : Option (Grid 12) := box27686_12_gram504_run0Rows.map Grid.ofRows
private theorem box27686_12_gram504_run0_eq : (box27686_12_gram502_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_12_gram504_run0 := by decide +kernel

private theorem box27686_12_gram504_run : box27686_12_gram502_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_12_gram504_run0 :=
  box27686_12_gram504_run0_eq

private def box27686_12_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram504_run0 0 0 1 7 (-123493380264909) false).map Grid.toRows)
private def box27686_12_gram504_left : Option (Grid 12) := box27686_12_gram504_leftRows.map Grid.ofRows
private theorem box27686_12_gram504_left_eq : splitChild? row27686Orientation.signs box27686_12_gram504_run0 0 0 1 7 (-123493380264909) false = box27686_12_gram504_left := by decide +kernel

private def box27686_12_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram504_run0 0 0 1 7 (-123493380264909) true).map Grid.toRows)
private def box27686_12_gram504_right : Option (Grid 12) := box27686_12_gram504_rightRows.map Grid.ofRows
private theorem box27686_12_gram504_right_eq : splitChild? row27686Orientation.signs box27686_12_gram504_run0 0 0 1 7 (-123493380264909) true = box27686_12_gram504_right := by decide +kernel

private def box27686_12_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram504_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_12_gram505_run0 : Option (Grid 12) := box27686_12_gram505_run0Rows.map Grid.ofRows
private theorem box27686_12_gram505_run0_eq : (box27686_12_gram504_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_12_gram505_run0 := by decide +kernel

private theorem box27686_12_gram505_run : box27686_12_gram504_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_12_gram505_run0 :=
  box27686_12_gram505_run0_eq

def box27686_12_gram505 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_12_gram505_checked : box27686_12_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram504_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram505_run (by decide +kernel)

private def box27686_12_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram504_right.bind (run row27686Orientation.signs 15 0x431043a940a990a490a3a983a073a3414031a940a073a471a37143717031))).map Grid.toRows)
private def box27686_12_gram506_run0 : Option (Grid 12) := box27686_12_gram506_run0Rows.map Grid.ofRows
private theorem box27686_12_gram506_run0_eq : (box27686_12_gram504_right.bind (run row27686Orientation.signs 15 0x431043a940a990a490a3a983a073a3414031a940a073a471a37143717031)) = box27686_12_gram506_run0 := by decide +kernel

private theorem box27686_12_gram506_run : box27686_12_gram504_right.bind (run row27686Orientation.signs 15 0x431043a940a990a490a3a983a073a3414031a940a073a471a37143717031) = box27686_12_gram506_run0 :=
  box27686_12_gram506_run0_eq

def box27686_12_gram506 : Tree 12 := .close 15 0x431043a940a990a490a3a983a073a3414031a940a073a471a37143717031
private theorem box27686_12_gram506_checked : box27686_12_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram504_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram506_run (by decide +kernel)

def box27686_12_gram504 : Tree 12 := .split 1 0x75a1 1 7 (-123493380264909) box27686_12_gram505 box27686_12_gram506
private theorem box27686_12_gram504_checked : box27686_12_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram502_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram504_run box27686_12_gram504_left_eq box27686_12_gram504_right_eq box27686_12_gram505_checked box27686_12_gram506_checked

def box27686_12_gram502 : Tree 12 := .split 19 0x87939840974084a787938493984084a7879384939073807398714031974087a3917343717031 1 10 (148025120143701) box27686_12_gram503 box27686_12_gram504
private theorem box27686_12_gram502_checked : box27686_12_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram501_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram502_run box27686_12_gram502_left_eq box27686_12_gram502_right_eq box27686_12_gram503_checked box27686_12_gram504_checked

private def box27686_12_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram501_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b2a3ba73b573a273527321735371a34132a0a490b3a9b7a8a37587a375a38793ba83a983b783a273a073907353717051a341503132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341403132a0a490a9409740a375437587a375a3a9839873a273a0735471a341a4903270a37575a38793a9839073537170519840974084a7a37587a375a387938493a073907380737051a3415031403198709740a37587a390738073537143713271705175317031))).map Grid.toRows)
private def box27686_12_gram507_run0 : Option (Grid 12) := box27686_12_gram507_run0Rows.map Grid.ofRows
private theorem box27686_12_gram507_run0_eq : (box27686_12_gram501_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b2a3ba73b573a273527321735371a34132a0a490b3a9b7a8a37587a375a38793ba83a983b783a273a073907353717051a341503132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341403132a0a490a9409740a375437587a375a3a9839873a273a0735471a341a4903270a37575a38793a9839073537170519840974084a7a37587a375a387938493a073907380737051a3415031403198709740a37587a390738073537143713271705175317031)) = box27686_12_gram507_run0 := by decide +kernel

private def box27686_12_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram507_run0.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b2a3ba73b573a273527321735371a34132a0a490b3a9b7a8a37587a375a38793ba83a983b783a273a073907353717051a341503132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341403132a0a490a9409740a375437587a375a3a9839873a273a0735471a341a4903270a37575a3))).map Grid.toRows)
private def box27686_12_gram507_run32 : Option (Grid 12) := box27686_12_gram507_run32Rows.map Grid.ofRows
private theorem box27686_12_gram507_run32_eq : (box27686_12_gram507_run0.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b2a3ba73b573a273527321735371a34132a0a490b3a9b7a8a37587a375a38793ba83a983b783a273a073907353717051a341503132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341403132a0a490a9409740a375437587a375a3a9839873a273a0735471a341a4903270a37575a3)) = box27686_12_gram507_run32 := by decide +kernel

private def box27686_12_gram507_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram507_run32.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b2a3ba73b573a273527321735371a34132a0a490b3a9b7a8a37587a375a38793ba83a983b783a273a073907353717051a341503132a0a490a9409740))).map Grid.toRows)
private def box27686_12_gram507_run64 : Option (Grid 12) := box27686_12_gram507_run64Rows.map Grid.ofRows
private theorem box27686_12_gram507_run64_eq : (box27686_12_gram507_run32.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b2a3ba73b573a273527321735371a34132a0a490b3a9b7a8a37587a375a38793ba83a983b783a273a073907353717051a341503132a0a490a9409740)) = box27686_12_gram507_run64 := by decide +kernel

private def box27686_12_gram507_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram507_run64.bind (run row27686Orientation.signs 2 0xa152a251))).map Grid.toRows)
private def box27686_12_gram507_run96 : Option (Grid 12) := box27686_12_gram507_run96Rows.map Grid.ofRows
private theorem box27686_12_gram507_run96_eq : (box27686_12_gram507_run64.bind (run row27686Orientation.signs 2 0xa152a251)) = box27686_12_gram507_run96 := by decide +kernel

private theorem box27686_12_gram507_run : box27686_12_gram501_right.bind (run row27686Orientation.signs 98 0xa152a25152b6b265b2a3ba73b573a273527321735371a34132a0a490b3a9b7a8a37587a375a38793ba83a983b783a273a073907353717051a341503132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341403132a0a490a9409740a375437587a375a3a9839873a273a0735471a341a4903270a37575a38793a9839073537170519840974084a7a37587a375a387938493a073907380737051a3415031403198709740a37587a390738073537143713271705175317031) = box27686_12_gram507_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0xa152a25152b6b265b2a3ba73b573a273527321735371a34132a0a490b3a9b7a8a37587a375a38793ba83a983b783a273a073907353717051a341503132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341403132a0a490a9409740a375437587a375a3a9839873a273a0735471a341a4903270a37575a38793a9839073537170519840974084a7a37587a375a387938493a073907380737051a3415031403198709740a37587a390738073537143713271705175317031 box27686_12_gram507_run0_eq (run_from_eq row27686Orientation.signs 32 34 0xa152a25152b6b265b2a3ba73b573a273527321735371a34132a0a490b3a9b7a8a37587a375a38793ba83a983b783a273a073907353717051a341503132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341403132a0a490a9409740a375437587a375a3a9839873a273a0735471a341a4903270a37575a3 box27686_12_gram507_run32_eq (run_from_eq row27686Orientation.signs 32 2 0xa152a25152b6b265b2a3ba73b573a273527321735371a34132a0a490b3a9b7a8a37587a375a38793ba83a983b783a273a073907353717051a341503132a0a490a9409740 box27686_12_gram507_run64_eq (box27686_12_gram507_run96_eq)))

def box27686_12_gram507 : Tree 12 := .close 98 0xa152a25152b6b265b2a3ba73b573a273527321735371a34132a0a490b3a9b7a8a37587a375a38793ba83a983b783a273a073907353717051a341503132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341403132a0a490a9409740a375437587a375a3a9839873a273a0735471a341a4903270a37575a38793a9839073537170519840974084a7a37587a375a387938493a073907380737051a3415031403198709740a37587a390738073537143713271705175317031
private theorem box27686_12_gram507_checked : box27686_12_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram501_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram507_run (by decide +kernel)

def box27686_12_gram501 : Tree 12 := .split 9 0x5031974087a35371a341403175a1a4714371 3 7 (26281139228100) box27686_12_gram502 box27686_12_gram507
private theorem box27686_12_gram501_checked : box27686_12_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram499_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram501_run box27686_12_gram501_left_eq box27686_12_gram501_right_eq box27686_12_gram502_checked box27686_12_gram507_checked

def box27686_12_gram499 : Tree 12 := .split 8 0x87a3a051a3414375507375a154a1a451 1 7 (-133860098220041) box27686_12_gram500 box27686_12_gram501
private theorem box27686_12_gram499_checked : box27686_12_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram493_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram499_run box27686_12_gram499_left_eq box27686_12_gram499_right_eq box27686_12_gram500_checked box27686_12_gram501_checked

def box27686_12_gram493 : Tree 12 := .split 1 0x7031 1 10 (136392300865726) box27686_12_gram494 box27686_12_gram499
private theorem box27686_12_gram493_checked : box27686_12_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram492_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram493_run box27686_12_gram493_left_eq box27686_12_gram493_right_eq box27686_12_gram494_checked box27686_12_gram499_checked

private def box27686_12_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram492_right.bind (run row27686Orientation.signs 3 0x507375317031))).map Grid.toRows)
private def box27686_12_gram508_run0 : Option (Grid 12) := box27686_12_gram508_run0Rows.map Grid.ofRows
private theorem box27686_12_gram508_run0_eq : (box27686_12_gram492_right.bind (run row27686Orientation.signs 3 0x507375317031)) = box27686_12_gram508_run0 := by decide +kernel

private theorem box27686_12_gram508_run : box27686_12_gram492_right.bind (run row27686Orientation.signs 3 0x507375317031) = box27686_12_gram508_run0 :=
  box27686_12_gram508_run0_eq

private def box27686_12_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram508_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram508_left : Option (Grid 12) := box27686_12_gram508_leftRows.map Grid.ofRows
private theorem box27686_12_gram508_left_eq : splitChild? row27686Orientation.signs box27686_12_gram508_run0 0 0 1 10 (136392300865726) false = box27686_12_gram508_left := by decide +kernel

private def box27686_12_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram508_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram508_right : Option (Grid 12) := box27686_12_gram508_rightRows.map Grid.ofRows
private theorem box27686_12_gram508_right_eq : splitChild? row27686Orientation.signs box27686_12_gram508_run0 0 0 1 10 (136392300865726) true = box27686_12_gram508_right := by decide +kernel

private def box27686_12_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram508_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_12_gram509_run0 : Option (Grid 12) := box27686_12_gram509_run0Rows.map Grid.ofRows
private theorem box27686_12_gram509_run0_eq : (box27686_12_gram508_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_12_gram509_run0 := by decide +kernel

private theorem box27686_12_gram509_run : box27686_12_gram508_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_12_gram509_run0 :=
  box27686_12_gram509_run0_eq

private def box27686_12_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram509_run0 0 0 1 7 (-133860098220041) false).map Grid.toRows)
private def box27686_12_gram509_left : Option (Grid 12) := box27686_12_gram509_leftRows.map Grid.ofRows
private theorem box27686_12_gram509_left_eq : splitChild? row27686Orientation.signs box27686_12_gram509_run0 0 0 1 7 (-133860098220041) false = box27686_12_gram509_left := by decide +kernel

private def box27686_12_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram509_run0 0 0 1 7 (-133860098220041) true).map Grid.toRows)
private def box27686_12_gram509_right : Option (Grid 12) := box27686_12_gram509_rightRows.map Grid.ofRows
private theorem box27686_12_gram509_right_eq : splitChild? row27686Orientation.signs box27686_12_gram509_run0 0 0 1 7 (-133860098220041) true = box27686_12_gram509_right := by decide +kernel

private def box27686_12_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram509_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_12_gram510_run0 : Option (Grid 12) := box27686_12_gram510_run0Rows.map Grid.ofRows
private theorem box27686_12_gram510_run0_eq : (box27686_12_gram509_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_12_gram510_run0 := by decide +kernel

private theorem box27686_12_gram510_run : box27686_12_gram509_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_12_gram510_run0 :=
  box27686_12_gram510_run0_eq

def box27686_12_gram510 : Tree 12 := .close 2 0x71a57531
private theorem box27686_12_gram510_checked : box27686_12_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram509_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram510_run (by decide +kernel)

private def box27686_12_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram509_right.bind (run row27686Orientation.signs 25 0xa983a34198a0a490a9839870a940974087a380a3a0734351a3414031a3755471537143517051507375a154a1a47143717031))).map Grid.toRows)
private def box27686_12_gram511_run0 : Option (Grid 12) := box27686_12_gram511_run0Rows.map Grid.ofRows
private theorem box27686_12_gram511_run0_eq : (box27686_12_gram509_right.bind (run row27686Orientation.signs 25 0xa983a34198a0a490a9839870a940974087a380a3a0734351a3414031a3755471537143517051507375a154a1a47143717031)) = box27686_12_gram511_run0 := by decide +kernel

private theorem box27686_12_gram511_run : box27686_12_gram509_right.bind (run row27686Orientation.signs 25 0xa983a34198a0a490a9839870a940974087a380a3a0734351a3414031a3755471537143517051507375a154a1a47143717031) = box27686_12_gram511_run0 :=
  box27686_12_gram511_run0_eq

def box27686_12_gram511 : Tree 12 := .close 25 0xa983a34198a0a490a9839870a940974087a380a3a0734351a3414031a3755471537143517051507375a154a1a47143717031
private theorem box27686_12_gram511_checked : box27686_12_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram509_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram511_run (by decide +kernel)

def box27686_12_gram509 : Tree 12 := .split 1 0xa051 1 7 (-133860098220041) box27686_12_gram510 box27686_12_gram511
private theorem box27686_12_gram509_checked : box27686_12_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram508_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram509_run box27686_12_gram509_left_eq box27686_12_gram509_right_eq box27686_12_gram510_checked box27686_12_gram511_checked

private def box27686_12_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram508_right.bind (run row27686Orientation.signs 6 0x31a771a5a37575a1753171a5))).map Grid.toRows)
private def box27686_12_gram512_run0 : Option (Grid 12) := box27686_12_gram512_run0Rows.map Grid.ofRows
private theorem box27686_12_gram512_run0_eq : (box27686_12_gram508_right.bind (run row27686Orientation.signs 6 0x31a771a5a37575a1753171a5)) = box27686_12_gram512_run0 := by decide +kernel

private theorem box27686_12_gram512_run : box27686_12_gram508_right.bind (run row27686Orientation.signs 6 0x31a771a5a37575a1753171a5) = box27686_12_gram512_run0 :=
  box27686_12_gram512_run0_eq

def box27686_12_gram512 : Tree 12 := .close 6 0x31a771a5a37575a1753171a5
private theorem box27686_12_gram512_checked : box27686_12_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram508_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram512_run (by decide +kernel)

def box27686_12_gram508 : Tree 12 := .split 3 0x507375317031 1 10 (136392300865726) box27686_12_gram509 box27686_12_gram512
private theorem box27686_12_gram508_checked : box27686_12_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram492_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram508_run box27686_12_gram508_left_eq box27686_12_gram508_right_eq box27686_12_gram509_checked box27686_12_gram512_checked

def box27686_12_gram492 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (38275011048465) box27686_12_gram493 box27686_12_gram508
private theorem box27686_12_gram492_checked : box27686_12_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram490_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram492_run box27686_12_gram492_left_eq box27686_12_gram492_right_eq box27686_12_gram493_checked box27686_12_gram508_checked

def box27686_12_gram490 : Tree 12 := .split 0 0x0 1 7 (-154593534130305) box27686_12_gram491 box27686_12_gram492
private theorem box27686_12_gram490_checked : box27686_12_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram489_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram490_run box27686_12_gram490_left_eq box27686_12_gram490_right_eq box27686_12_gram491_checked box27686_12_gram492_checked

private def box27686_12_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram489_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351))).map Grid.toRows)
private def box27686_12_gram513_run0 : Option (Grid 12) := box27686_12_gram513_run0Rows.map Grid.ofRows
private theorem box27686_12_gram513_run0_eq : (box27686_12_gram489_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351)) = box27686_12_gram513_run0 := by decide +kernel

private theorem box27686_12_gram513_run : box27686_12_gram489_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351) = box27686_12_gram513_run0 :=
  box27686_12_gram513_run0_eq

private def box27686_12_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram513_run0 0 0 1 7 (-141088245655618) false).map Grid.toRows)
private def box27686_12_gram513_left : Option (Grid 12) := box27686_12_gram513_leftRows.map Grid.ofRows
private theorem box27686_12_gram513_left_eq : splitChild? row27686Orientation.signs box27686_12_gram513_run0 0 0 1 7 (-141088245655618) false = box27686_12_gram513_left := by decide +kernel

private def box27686_12_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram513_run0 0 0 1 7 (-141088245655618) true).map Grid.toRows)
private def box27686_12_gram513_right : Option (Grid 12) := box27686_12_gram513_rightRows.map Grid.ofRows
private theorem box27686_12_gram513_right_eq : splitChild? row27686Orientation.signs box27686_12_gram513_run0 0 0 1 7 (-141088245655618) true = box27686_12_gram513_right := by decide +kernel

private def box27686_12_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram513_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_12_gram514_run0 : Option (Grid 12) := box27686_12_gram514_run0Rows.map Grid.ofRows
private theorem box27686_12_gram514_run0_eq : (box27686_12_gram513_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_12_gram514_run0 := by decide +kernel

private theorem box27686_12_gram514_run : box27686_12_gram513_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_12_gram514_run0 :=
  box27686_12_gram514_run0_eq

def box27686_12_gram514 : Tree 12 := .close 1 0x7531
private theorem box27686_12_gram514_checked : box27686_12_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram513_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram514_run (by decide +kernel)

private def box27686_12_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram513_right.bind (run row27686Orientation.signs 10 0x957397407351703175a3a3517351507353719741))).map Grid.toRows)
private def box27686_12_gram515_run0 : Option (Grid 12) := box27686_12_gram515_run0Rows.map Grid.ofRows
private theorem box27686_12_gram515_run0_eq : (box27686_12_gram513_right.bind (run row27686Orientation.signs 10 0x957397407351703175a3a3517351507353719741)) = box27686_12_gram515_run0 := by decide +kernel

private theorem box27686_12_gram515_run : box27686_12_gram513_right.bind (run row27686Orientation.signs 10 0x957397407351703175a3a3517351507353719741) = box27686_12_gram515_run0 :=
  box27686_12_gram515_run0_eq

private def box27686_12_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram515_run0 0 0 1 10 (182923577977626) false).map Grid.toRows)
private def box27686_12_gram515_left : Option (Grid 12) := box27686_12_gram515_leftRows.map Grid.ofRows
private theorem box27686_12_gram515_left_eq : splitChild? row27686Orientation.signs box27686_12_gram515_run0 0 0 1 10 (182923577977626) false = box27686_12_gram515_left := by decide +kernel

private def box27686_12_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram515_run0 0 0 1 10 (182923577977626) true).map Grid.toRows)
private def box27686_12_gram515_right : Option (Grid 12) := box27686_12_gram515_rightRows.map Grid.ofRows
private theorem box27686_12_gram515_right_eq : splitChild? row27686Orientation.signs box27686_12_gram515_run0 0 0 1 10 (182923577977626) true = box27686_12_gram515_right := by decide +kernel

private def box27686_12_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram515_left.bind (run row27686Orientation.signs 4 0x4375985353719230))).map Grid.toRows)
private def box27686_12_gram516_run0 : Option (Grid 12) := box27686_12_gram516_run0Rows.map Grid.ofRows
private theorem box27686_12_gram516_run0_eq : (box27686_12_gram515_left.bind (run row27686Orientation.signs 4 0x4375985353719230)) = box27686_12_gram516_run0 := by decide +kernel

private theorem box27686_12_gram516_run : box27686_12_gram515_left.bind (run row27686Orientation.signs 4 0x4375985353719230) = box27686_12_gram516_run0 :=
  box27686_12_gram516_run0_eq

private def box27686_12_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram516_run0 0 0 1 7 (-127107453982698) false).map Grid.toRows)
private def box27686_12_gram516_left : Option (Grid 12) := box27686_12_gram516_leftRows.map Grid.ofRows
private theorem box27686_12_gram516_left_eq : splitChild? row27686Orientation.signs box27686_12_gram516_run0 0 0 1 7 (-127107453982698) false = box27686_12_gram516_left := by decide +kernel

private def box27686_12_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram516_run0 0 0 1 7 (-127107453982698) true).map Grid.toRows)
private def box27686_12_gram516_right : Option (Grid 12) := box27686_12_gram516_rightRows.map Grid.ofRows
private theorem box27686_12_gram516_right_eq : splitChild? row27686Orientation.signs box27686_12_gram516_run0 0 0 1 7 (-127107453982698) true = box27686_12_gram516_right := by decide +kernel

private def box27686_12_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram516_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_12_gram517_run0 : Option (Grid 12) := box27686_12_gram517_run0Rows.map Grid.ofRows
private theorem box27686_12_gram517_run0_eq : (box27686_12_gram516_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_12_gram517_run0 := by decide +kernel

private theorem box27686_12_gram517_run : box27686_12_gram516_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_12_gram517_run0 :=
  box27686_12_gram517_run0_eq

def box27686_12_gram517 : Tree 12 := .close 2 0xa1757531
private theorem box27686_12_gram517_checked : box27686_12_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram516_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram517_run (by decide +kernel)

private def box27686_12_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram516_right.bind (run row27686Orientation.signs 32 0xb398437587a375a3a9839873a2735371735132a087a375a38793a273a351735132a09740a2735371a051705170315031403132a075a3a273a3517351537132a075a3a273a351735132a05371437575a3a273a351735132a0a2735471537132a0984084a787a375a380a38493a2737351a051a3415031403132a0984084a787a375a380a38493a273a47153714371a351a0515031))).map Grid.toRows)
private def box27686_12_gram518_run0 : Option (Grid 12) := box27686_12_gram518_run0Rows.map Grid.ofRows
private theorem box27686_12_gram518_run0_eq : (box27686_12_gram516_right.bind (run row27686Orientation.signs 32 0xb398437587a375a3a9839873a2735371735132a087a375a38793a273a351735132a09740a2735371a051705170315031403132a075a3a273a3517351537132a075a3a273a351735132a05371437575a3a273a351735132a0a2735471537132a0984084a787a375a380a38493a2737351a051a3415031403132a0984084a787a375a380a38493a273a47153714371a351a0515031)) = box27686_12_gram518_run0 := by decide +kernel

private def box27686_12_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram518_run0.bind (run row27686Orientation.signs 32 0xb398437587a375a3a9839873a2735371735132a087a375a38793a273a351735132a09740a2735371a051705170315031403132a075a3a273a3517351537132a075a3a273a351735132a05371437575a3a273a351))).map Grid.toRows)
private def box27686_12_gram518_run32 : Option (Grid 12) := box27686_12_gram518_run32Rows.map Grid.ofRows
private theorem box27686_12_gram518_run32_eq : (box27686_12_gram518_run0.bind (run row27686Orientation.signs 32 0xb398437587a375a3a9839873a2735371735132a087a375a38793a273a351735132a09740a2735371a051705170315031403132a075a3a273a3517351537132a075a3a273a351735132a05371437575a3a273a351)) = box27686_12_gram518_run32 := by decide +kernel

private def box27686_12_gram518_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram518_run32.bind (run row27686Orientation.signs 10 0xb398437587a375a3a9839873a2735371735132a0))).map Grid.toRows)
private def box27686_12_gram518_run64 : Option (Grid 12) := box27686_12_gram518_run64Rows.map Grid.ofRows
private theorem box27686_12_gram518_run64_eq : (box27686_12_gram518_run32.bind (run row27686Orientation.signs 10 0xb398437587a375a3a9839873a2735371735132a0)) = box27686_12_gram518_run64 := by decide +kernel

private theorem box27686_12_gram518_run : box27686_12_gram516_right.bind (run row27686Orientation.signs 74 0xb398437587a375a3a9839873a2735371735132a087a375a38793a273a351735132a09740a2735371a051705170315031403132a075a3a273a3517351537132a075a3a273a351735132a05371437575a3a273a351735132a0a2735471537132a0984084a787a375a380a38493a2737351a051a3415031403132a0984084a787a375a380a38493a273a47153714371a351a0515031) = box27686_12_gram518_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb398437587a375a3a9839873a2735371735132a087a375a38793a273a351735132a09740a2735371a051705170315031403132a075a3a273a3517351537132a075a3a273a351735132a05371437575a3a273a351735132a0a2735471537132a0984084a787a375a380a38493a2737351a051a3415031403132a0984084a787a375a380a38493a273a47153714371a351a0515031 box27686_12_gram518_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb398437587a375a3a9839873a2735371735132a087a375a38793a273a351735132a09740a2735371a051705170315031403132a075a3a273a3517351537132a075a3a273a351735132a05371437575a3a273a351 box27686_12_gram518_run32_eq (box27686_12_gram518_run64_eq))

private def box27686_12_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram518_run64 0 0 1 10 (171290758699651) false).map Grid.toRows)
private def box27686_12_gram518_left : Option (Grid 12) := box27686_12_gram518_leftRows.map Grid.ofRows
private theorem box27686_12_gram518_left_eq : splitChild? row27686Orientation.signs box27686_12_gram518_run64 0 0 1 10 (171290758699651) false = box27686_12_gram518_left := by decide +kernel

private def box27686_12_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram518_run64 0 0 1 10 (171290758699651) true).map Grid.toRows)
private def box27686_12_gram518_right : Option (Grid 12) := box27686_12_gram518_rightRows.map Grid.ofRows
private theorem box27686_12_gram518_right_eq : splitChild? row27686Orientation.signs box27686_12_gram518_run64 0 0 1 10 (171290758699651) true = box27686_12_gram518_right := by decide +kernel

private def box27686_12_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram518_left.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a273827352732173907396715371a651a3517351a051703150314031a621862132a09740914061a5a675437587a375a370a381939873a27382732173907376a263725371a3517351a051703150314031a62132a09740914091a561a5a675437587a375a370a39573a273217390735371a3517351a051703150314031a62132a0a940974061a5a675437575a370a3a2732173907354715371a3517351a05170315031403132a09740437575a3a2739073a47154715371a3517351a051705170315031403132a0))).map Grid.toRows)
private def box27686_12_gram519_run0 : Option (Grid 12) := box27686_12_gram519_run0Rows.map Grid.ofRows
private theorem box27686_12_gram519_run0_eq : (box27686_12_gram518_left.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a273827352732173907396715371a651a3517351a051703150314031a621862132a09740914061a5a675437587a375a370a381939873a27382732173907376a263725371a3517351a051703150314031a62132a09740914091a561a5a675437587a375a370a39573a273217390735371a3517351a051703150314031a62132a0a940974061a5a675437575a370a3a2732173907354715371a3517351a05170315031403132a09740437575a3a2739073a47154715371a3517351a051705170315031403132a0)) = box27686_12_gram519_run0 := by decide +kernel

private def box27686_12_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram519_run0.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a273827352732173907396715371a651a3517351a051703150314031a621862132a09740914061a5a675437587a375a370a381939873a27382732173907376a263725371a3517351a051703150314031a62132a09740914091a561a5a675437587a375a370a39573a273217390735371a3517351a051703150314031a62132a0a940974061a5))).map Grid.toRows)
private def box27686_12_gram519_run32 : Option (Grid 12) := box27686_12_gram519_run32Rows.map Grid.ofRows
private theorem box27686_12_gram519_run32_eq : (box27686_12_gram519_run0.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a273827352732173907396715371a651a3517351a051703150314031a621862132a09740914061a5a675437587a375a370a381939873a27382732173907376a263725371a3517351a051703150314031a62132a09740914091a561a5a675437587a375a370a39573a273217390735371a3517351a051703150314031a62132a0a940974061a5)) = box27686_12_gram519_run32 := by decide +kernel

private def box27686_12_gram519_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram519_run32.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a273827352732173907396715371a651a3517351a051703150314031a621862132a09740914061a5a675437587a375a370a381939873a27382732173907376a263725371a351))).map Grid.toRows)
private def box27686_12_gram519_run64 : Option (Grid 12) := box27686_12_gram519_run64Rows.map Grid.ofRows
private theorem box27686_12_gram519_run64_eq : (box27686_12_gram519_run32.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a273827352732173907396715371a651a3517351a051703150314031a621862132a09740914061a5a675437587a375a370a381939873a27382732173907376a263725371a351)) = box27686_12_gram519_run64 := by decide +kernel

private def box27686_12_gram519_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram519_run64.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a27382735273))).map Grid.toRows)
private def box27686_12_gram519_run96 : Option (Grid 12) := box27686_12_gram519_run96Rows.map Grid.ofRows
private theorem box27686_12_gram519_run96_eq : (box27686_12_gram519_run64.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a27382735273)) = box27686_12_gram519_run96 := by decide +kernel

private def box27686_12_gram519_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram519_run96.bind (run row27686Orientation.signs 9 0xb98698a596a586a5a965a693a98396839573))).map Grid.toRows)
private def box27686_12_gram519_run128 : Option (Grid 12) := box27686_12_gram519_run128Rows.map Grid.ofRows
private theorem box27686_12_gram519_run128_eq : (box27686_12_gram519_run96.bind (run row27686Orientation.signs 9 0xb98698a596a586a5a965a693a98396839573)) = box27686_12_gram519_run128 := by decide +kernel

private theorem box27686_12_gram519_run : box27686_12_gram518_left.bind (run row27686Orientation.signs 137 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a273827352732173907396715371a651a3517351a051703150314031a621862132a09740914061a5a675437587a375a370a381939873a27382732173907376a263725371a3517351a051703150314031a62132a09740914091a561a5a675437587a375a370a39573a273217390735371a3517351a051703150314031a62132a0a940974061a5a675437575a370a3a2732173907354715371a3517351a05170315031403132a09740437575a3a2739073a47154715371a3517351a051705170315031403132a0) = box27686_12_gram519_run128 :=
  run_from_eq row27686Orientation.signs 32 105 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a273827352732173907396715371a651a3517351a051703150314031a621862132a09740914061a5a675437587a375a370a381939873a27382732173907376a263725371a3517351a051703150314031a62132a09740914091a561a5a675437587a375a370a39573a273217390735371a3517351a051703150314031a62132a0a940974061a5a675437575a370a3a2732173907354715371a3517351a05170315031403132a09740437575a3a2739073a47154715371a3517351a051705170315031403132a0 box27686_12_gram519_run0_eq (run_from_eq row27686Orientation.signs 32 73 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a273827352732173907396715371a651a3517351a051703150314031a621862132a09740914061a5a675437587a375a370a381939873a27382732173907376a263725371a3517351a051703150314031a62132a09740914091a561a5a675437587a375a370a39573a273217390735371a3517351a051703150314031a62132a0a940974061a5 box27686_12_gram519_run32_eq (run_from_eq row27686Orientation.signs 32 41 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a273827352732173907396715371a651a3517351a051703150314031a621862132a09740914061a5a675437587a375a370a381939873a27382732173907376a263725371a351 box27686_12_gram519_run64_eq (run_from_eq row27686Orientation.signs 32 9 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a27382735273 box27686_12_gram519_run96_eq (box27686_12_gram519_run128_eq))))

def box27686_12_gram519 : Tree 12 := .close 137 0xb98698a596a586a5a965a693a983968395738573956287328571637153718261a351735186217621632192a032a0a940974086b996b896a561a587a375a392a370a387938193a98398739573a273827352732173907396715371a651a3517351a051703150314031a621862132a09740914061a5a675437587a375a370a381939873a27382732173907376a263725371a3517351a051703150314031a62132a09740914091a561a5a675437587a375a370a39573a273217390735371a3517351a051703150314031a62132a0a940974061a5a675437575a370a3a2732173907354715371a3517351a05170315031403132a09740437575a3a2739073a47154715371a3517351a051705170315031403132a0
private theorem box27686_12_gram519_checked : box27686_12_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram518_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram519_run (by decide +kernel)

private def box27686_12_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram518_right.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b573957385738753b732b781a351735132a0974085b995b8b7a8b398b198b26587a375a390a370a38793b193ba839873b57395738573a2735273917385a153717351403132a0a9409740b7a8b3a8b398437587a375a381a390a370a38793ba83a983b7839873a3517351a05170314031a940))).map Grid.toRows)
private def box27686_12_gram520_run0 : Option (Grid 12) := box27686_12_gram520_run0Rows.map Grid.ofRows
private theorem box27686_12_gram520_run0_eq : (box27686_12_gram518_right.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b573957385738753b732b781a351735132a0974085b995b8b7a8b398b198b26587a375a390a370a38793b193ba839873b57395738573a2735273917385a153717351403132a0a9409740b7a8b3a8b398437587a375a381a390a370a38793ba83a983b7839873a3517351a05170314031a940)) = box27686_12_gram520_run0 := by decide +kernel

private def box27686_12_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram520_run0.bind (run row27686Orientation.signs 29 0xb795b78587a375a3b573957385738753b732b781a351735132a0974085b995b8b7a8b398b198b26587a375a390a370a38793b193ba839873b573))).map Grid.toRows)
private def box27686_12_gram520_run32 : Option (Grid 12) := box27686_12_gram520_run32Rows.map Grid.ofRows
private theorem box27686_12_gram520_run32_eq : (box27686_12_gram520_run0.bind (run row27686Orientation.signs 29 0xb795b78587a375a3b573957385738753b732b781a351735132a0974085b995b8b7a8b398b198b26587a375a390a370a38793b193ba839873b573)) = box27686_12_gram520_run32 := by decide +kernel

private theorem box27686_12_gram520_run : box27686_12_gram518_right.bind (run row27686Orientation.signs 61 0xb795b78587a375a3b573957385738753b732b781a351735132a0974085b995b8b7a8b398b198b26587a375a390a370a38793b193ba839873b57395738573a2735273917385a153717351403132a0a9409740b7a8b3a8b398437587a375a381a390a370a38793ba83a983b7839873a3517351a05170314031a940) = box27686_12_gram520_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb795b78587a375a3b573957385738753b732b781a351735132a0974085b995b8b7a8b398b198b26587a375a390a370a38793b193ba839873b57395738573a2735273917385a153717351403132a0a9409740b7a8b3a8b398437587a375a381a390a370a38793ba83a983b7839873a3517351a05170314031a940 box27686_12_gram520_run0_eq (box27686_12_gram520_run32_eq)

def box27686_12_gram520 : Tree 12 := .close 61 0xb795b78587a375a3b573957385738753b732b781a351735132a0974085b995b8b7a8b398b198b26587a375a390a370a38793b193ba839873b57395738573a2735273917385a153717351403132a0a9409740b7a8b3a8b398437587a375a381a390a370a38793ba83a983b7839873a3517351a05170314031a940
private theorem box27686_12_gram520_checked : box27686_12_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram518_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram520_run (by decide +kernel)

def box27686_12_gram518 : Tree 12 := .split 74 0xb398437587a375a3a9839873a2735371735132a087a375a38793a273a351735132a09740a2735371a051705170315031403132a075a3a273a3517351537132a075a3a273a351735132a05371437575a3a273a351735132a0a2735471537132a0984084a787a375a380a38493a2737351a051a3415031403132a0984084a787a375a380a38493a273a47153714371a351a0515031 1 10 (171290758699651) box27686_12_gram519 box27686_12_gram520
private theorem box27686_12_gram518_checked : box27686_12_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram516_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram518_run box27686_12_gram518_left_eq box27686_12_gram518_right_eq box27686_12_gram519_checked box27686_12_gram520_checked

def box27686_12_gram516 : Tree 12 := .split 4 0x4375985353719230 1 7 (-127107453982698) box27686_12_gram517 box27686_12_gram518
private theorem box27686_12_gram516_checked : box27686_12_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram515_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram516_run box27686_12_gram516_left_eq box27686_12_gram516_right_eq box27686_12_gram517_checked box27686_12_gram518_checked

private def box27686_12_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram515_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_12_gram521_run0 : Option (Grid 12) := box27686_12_gram521_run0Rows.map Grid.ofRows
private theorem box27686_12_gram521_run0_eq : (box27686_12_gram515_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_12_gram521_run0 := by decide +kernel

private theorem box27686_12_gram521_run : box27686_12_gram515_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_12_gram521_run0 :=
  box27686_12_gram521_run0_eq

def box27686_12_gram521 : Tree 12 := .close 1 0xa031
private theorem box27686_12_gram521_checked : box27686_12_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram515_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram521_run (by decide +kernel)

def box27686_12_gram515 : Tree 12 := .split 10 0x957397407351703175a3a3517351507353719741 1 10 (182923577977626) box27686_12_gram516 box27686_12_gram521
private theorem box27686_12_gram515_checked : box27686_12_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram513_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram515_run box27686_12_gram515_left_eq box27686_12_gram515_right_eq box27686_12_gram516_checked box27686_12_gram521_checked

def box27686_12_gram513 : Tree 12 := .split 5 0x954175a354a1a451a351 1 7 (-141088245655618) box27686_12_gram514 box27686_12_gram515
private theorem box27686_12_gram513_checked : box27686_12_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram489_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram513_run box27686_12_gram513_left_eq box27686_12_gram513_right_eq box27686_12_gram514_checked box27686_12_gram515_checked

def box27686_12_gram489 : Tree 12 := .split 3 0x713091737031 1 10 (159657939421676) box27686_12_gram490 box27686_12_gram513
private theorem box27686_12_gram489_checked : box27686_12_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram488_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram489_run box27686_12_gram489_left_eq box27686_12_gram489_right_eq box27686_12_gram490_checked box27686_12_gram513_checked

private def box27686_12_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram488_right.bind (run row27686Orientation.signs 7 0x703173217130321071a521737531))).map Grid.toRows)
private def box27686_12_gram522_run0 : Option (Grid 12) := box27686_12_gram522_run0Rows.map Grid.ofRows
private theorem box27686_12_gram522_run0_eq : (box27686_12_gram488_right.bind (run row27686Orientation.signs 7 0x703173217130321071a521737531)) = box27686_12_gram522_run0 := by decide +kernel

private theorem box27686_12_gram522_run : box27686_12_gram488_right.bind (run row27686Orientation.signs 7 0x703173217130321071a521737531) = box27686_12_gram522_run0 :=
  box27686_12_gram522_run0_eq

def box27686_12_gram522 : Tree 12 := .close 7 0x703173217130321071a521737531
private theorem box27686_12_gram522_checked : box27686_12_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram488_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram522_run (by decide +kernel)

def box27686_12_gram488 : Tree 12 := .split 0 0x0 3 7 (62262754689195) box27686_12_gram489 box27686_12_gram522
theorem box27686_12_gram488_checked : box27686_12_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram444_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram488_run box27686_12_gram488_left_eq box27686_12_gram488_right_eq box27686_12_gram489_checked box27686_12_gram522_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
