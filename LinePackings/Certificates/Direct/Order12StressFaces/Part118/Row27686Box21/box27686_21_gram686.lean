module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram686_run : box27686_21_gram650_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram650_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram650_right

private def box27686_21_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram650_right 0 0 3 7 (65466274463128) false).map Grid.toRows)
private def box27686_21_gram686_left : Option (Grid 12) := box27686_21_gram686_leftRows.map Grid.ofRows
private theorem box27686_21_gram686_left_eq : splitChild? row27686Orientation.signs box27686_21_gram650_right 0 0 3 7 (65466274463128) false = box27686_21_gram686_left := by decide +kernel

private def box27686_21_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram650_right 0 0 3 7 (65466274463128) true).map Grid.toRows)
private def box27686_21_gram686_right : Option (Grid 12) := box27686_21_gram686_rightRows.map Grid.ofRows
private theorem box27686_21_gram686_right_eq : splitChild? row27686Orientation.signs box27686_21_gram650_right 0 0 3 7 (65466274463128) true = box27686_21_gram686_right := by decide +kernel

private theorem box27686_21_gram687_run : box27686_21_gram686_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram686_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram686_left

private def box27686_21_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram686_left 0 0 1 10 (162126409134170) false).map Grid.toRows)
private def box27686_21_gram687_left : Option (Grid 12) := box27686_21_gram687_leftRows.map Grid.ofRows
private theorem box27686_21_gram687_left_eq : splitChild? row27686Orientation.signs box27686_21_gram686_left 0 0 1 10 (162126409134170) false = box27686_21_gram687_left := by decide +kernel

private def box27686_21_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram686_left 0 0 1 10 (162126409134170) true).map Grid.toRows)
private def box27686_21_gram687_right : Option (Grid 12) := box27686_21_gram687_rightRows.map Grid.ofRows
private theorem box27686_21_gram687_right_eq : splitChild? row27686Orientation.signs box27686_21_gram686_left 0 0 1 10 (162126409134170) true = box27686_21_gram687_right := by decide +kernel

private theorem box27686_21_gram688_run : box27686_21_gram687_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram687_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram687_left

private def box27686_21_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram687_left 0 0 1 7 (-151005128332512) false).map Grid.toRows)
private def box27686_21_gram688_left : Option (Grid 12) := box27686_21_gram688_leftRows.map Grid.ofRows
private theorem box27686_21_gram688_left_eq : splitChild? row27686Orientation.signs box27686_21_gram687_left 0 0 1 7 (-151005128332512) false = box27686_21_gram688_left := by decide +kernel

private def box27686_21_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram687_left 0 0 1 7 (-151005128332512) true).map Grid.toRows)
private def box27686_21_gram688_right : Option (Grid 12) := box27686_21_gram688_rightRows.map Grid.ofRows
private theorem box27686_21_gram688_right_eq : splitChild? row27686Orientation.signs box27686_21_gram687_left 0 0 1 7 (-151005128332512) true = box27686_21_gram688_right := by decide +kernel

private def box27686_21_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram688_left.bind (run row27686Orientation.signs 5 0x321021a771a532717531))).map Grid.toRows)
private def box27686_21_gram689_run0 : Option (Grid 12) := box27686_21_gram689_run0Rows.map Grid.ofRows
private theorem box27686_21_gram689_run0_eq : (box27686_21_gram688_left.bind (run row27686Orientation.signs 5 0x321021a771a532717531)) = box27686_21_gram689_run0 := by decide +kernel

private theorem box27686_21_gram689_run : box27686_21_gram688_left.bind (run row27686Orientation.signs 5 0x321021a771a532717531) = box27686_21_gram689_run0 :=
  box27686_21_gram689_run0_eq

def box27686_21_gram689 : Tree 12 := .close 5 0x321021a771a532717531
private theorem box27686_21_gram689_checked : box27686_21_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram688_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram689_run (by decide +kernel)

private def box27686_21_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram688_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_21_gram690_run0 : Option (Grid 12) := box27686_21_gram690_run0Rows.map Grid.ofRows
private theorem box27686_21_gram690_run0_eq : (box27686_21_gram688_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_21_gram690_run0 := by decide +kernel

private theorem box27686_21_gram690_run : box27686_21_gram688_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_21_gram690_run0 :=
  box27686_21_gram690_run0_eq

private def box27686_21_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram690_run0 0 0 3 7 (41735373854520) false).map Grid.toRows)
private def box27686_21_gram690_left : Option (Grid 12) := box27686_21_gram690_leftRows.map Grid.ofRows
private theorem box27686_21_gram690_left_eq : splitChild? row27686Orientation.signs box27686_21_gram690_run0 0 0 3 7 (41735373854520) false = box27686_21_gram690_left := by decide +kernel

private def box27686_21_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram690_run0 0 0 3 7 (41735373854520) true).map Grid.toRows)
private def box27686_21_gram690_right : Option (Grid 12) := box27686_21_gram690_rightRows.map Grid.ofRows
private theorem box27686_21_gram690_right_eq : splitChild? row27686Orientation.signs box27686_21_gram690_run0 0 0 3 7 (41735373854520) true = box27686_21_gram690_right := by decide +kernel

private def box27686_21_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram690_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_21_gram691_run0 : Option (Grid 12) := box27686_21_gram691_run0Rows.map Grid.ofRows
private theorem box27686_21_gram691_run0_eq : (box27686_21_gram690_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_21_gram691_run0 := by decide +kernel

private theorem box27686_21_gram691_run : box27686_21_gram690_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_21_gram691_run0 :=
  box27686_21_gram691_run0_eq

private def box27686_21_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram691_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram691_left : Option (Grid 12) := box27686_21_gram691_leftRows.map Grid.ofRows
private theorem box27686_21_gram691_left_eq : splitChild? row27686Orientation.signs box27686_21_gram691_run0 0 0 1 10 (139263774643868) false = box27686_21_gram691_left := by decide +kernel

private def box27686_21_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram691_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram691_right : Option (Grid 12) := box27686_21_gram691_rightRows.map Grid.ofRows
private theorem box27686_21_gram691_right_eq : splitChild? row27686Orientation.signs box27686_21_gram691_run0 0 0 1 10 (139263774643868) true = box27686_21_gram691_right := by decide +kernel

private def box27686_21_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram691_left.bind (run row27686Orientation.signs 6 0xa0514375507375a154a1a471))).map Grid.toRows)
private def box27686_21_gram692_run0 : Option (Grid 12) := box27686_21_gram692_run0Rows.map Grid.ofRows
private theorem box27686_21_gram692_run0_eq : (box27686_21_gram691_left.bind (run row27686Orientation.signs 6 0xa0514375507375a154a1a471)) = box27686_21_gram692_run0 := by decide +kernel

private theorem box27686_21_gram692_run : box27686_21_gram691_left.bind (run row27686Orientation.signs 6 0xa0514375507375a154a1a471) = box27686_21_gram692_run0 :=
  box27686_21_gram692_run0_eq

private def box27686_21_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram692_run0 0 0 1 7 (-133703134243040) false).map Grid.toRows)
private def box27686_21_gram692_left : Option (Grid 12) := box27686_21_gram692_leftRows.map Grid.ofRows
private theorem box27686_21_gram692_left_eq : splitChild? row27686Orientation.signs box27686_21_gram692_run0 0 0 1 7 (-133703134243040) false = box27686_21_gram692_left := by decide +kernel

private def box27686_21_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram692_run0 0 0 1 7 (-133703134243040) true).map Grid.toRows)
private def box27686_21_gram692_right : Option (Grid 12) := box27686_21_gram692_rightRows.map Grid.ofRows
private theorem box27686_21_gram692_right_eq : splitChild? row27686Orientation.signs box27686_21_gram692_run0 0 0 1 7 (-133703134243040) true = box27686_21_gram692_right := by decide +kernel

private def box27686_21_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram692_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a490a940a98390738073435140319870974087a380a3a073907354714351a34140319740a37575a1a47154715371437175317031))).map Grid.toRows)
private def box27686_21_gram693_run0 : Option (Grid 12) := box27686_21_gram693_run0Rows.map Grid.ofRows
private theorem box27686_21_gram693_run0_eq : (box27686_21_gram692_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a490a940a98390738073435140319870974087a380a3a073907354714351a34140319740a37575a1a47154715371437175317031)) = box27686_21_gram693_run0 := by decide +kernel

private theorem box27686_21_gram693_run : box27686_21_gram692_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a490a940a98390738073435140319870974087a380a3a073907354714351a34140319740a37575a1a47154715371437175317031) = box27686_21_gram693_run0 :=
  box27686_21_gram693_run0_eq

def box27686_21_gram693 : Tree 12 := .close 29 0xa983a34198a0a490a940a98390738073435140319870974087a380a3a073907354714351a34140319740a37575a1a47154715371437175317031
private theorem box27686_21_gram693_checked : box27686_21_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram692_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram693_run (by decide +kernel)

private def box27686_21_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram692_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_21_gram694_run0 : Option (Grid 12) := box27686_21_gram694_run0Rows.map Grid.ofRows
private theorem box27686_21_gram694_run0_eq : (box27686_21_gram692_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031)) = box27686_21_gram694_run0 := by decide +kernel

private theorem box27686_21_gram694_run : box27686_21_gram692_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031) = box27686_21_gram694_run0 :=
  box27686_21_gram694_run0_eq

private def box27686_21_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram694_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram694_left : Option (Grid 12) := box27686_21_gram694_leftRows.map Grid.ofRows
private theorem box27686_21_gram694_left_eq : splitChild? row27686Orientation.signs box27686_21_gram694_run0 0 0 3 7 (29869923550216) false = box27686_21_gram694_left := by decide +kernel

private def box27686_21_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram694_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram694_right : Option (Grid 12) := box27686_21_gram694_rightRows.map Grid.ofRows
private theorem box27686_21_gram694_right_eq : splitChild? row27686Orientation.signs box27686_21_gram694_run0 0 0 3 7 (29869923550216) true = box27686_21_gram694_right := by decide +kernel

private def box27686_21_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram694_left.bind (run row27686Orientation.signs 24 0xa094a9839073a34198a0a490a9409840974084a787938493a983a07390738073a34140319870974087a3807343717031))).map Grid.toRows)
private def box27686_21_gram695_run0 : Option (Grid 12) := box27686_21_gram695_run0Rows.map Grid.ofRows
private theorem box27686_21_gram695_run0_eq : (box27686_21_gram694_left.bind (run row27686Orientation.signs 24 0xa094a9839073a34198a0a490a9409840974084a787938493a983a07390738073a34140319870974087a3807343717031)) = box27686_21_gram695_run0 := by decide +kernel

private theorem box27686_21_gram695_run : box27686_21_gram694_left.bind (run row27686Orientation.signs 24 0xa094a9839073a34198a0a490a9409840974084a787938493a983a07390738073a34140319870974087a3807343717031) = box27686_21_gram695_run0 :=
  box27686_21_gram695_run0_eq

def box27686_21_gram695 : Tree 12 := .close 24 0xa094a9839073a34198a0a490a9409840974084a787938493a983a07390738073a34140319870974087a3807343717031
private theorem box27686_21_gram695_checked : box27686_21_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram694_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram695_run (by decide +kernel)

private def box27686_21_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram694_right.bind (run row27686Orientation.signs 20 0xa094a9839073a34198a0a490a9409740a983a0739073a34140319870974087a39073807343717031))).map Grid.toRows)
private def box27686_21_gram696_run0 : Option (Grid 12) := box27686_21_gram696_run0Rows.map Grid.ofRows
private theorem box27686_21_gram696_run0_eq : (box27686_21_gram694_right.bind (run row27686Orientation.signs 20 0xa094a9839073a34198a0a490a9409740a983a0739073a34140319870974087a39073807343717031)) = box27686_21_gram696_run0 := by decide +kernel

private theorem box27686_21_gram696_run : box27686_21_gram694_right.bind (run row27686Orientation.signs 20 0xa094a9839073a34198a0a490a9409740a983a0739073a34140319870974087a39073807343717031) = box27686_21_gram696_run0 :=
  box27686_21_gram696_run0_eq

def box27686_21_gram696 : Tree 12 := .close 20 0xa094a9839073a34198a0a490a9409740a983a0739073a34140319870974087a39073807343717031
private theorem box27686_21_gram696_checked : box27686_21_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram694_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram696_run (by decide +kernel)

def box27686_21_gram694 : Tree 12 := .split 7 0x974087a3a3414031a47143717031 3 7 (29869923550216) box27686_21_gram695 box27686_21_gram696
private theorem box27686_21_gram694_checked : box27686_21_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram692_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram694_run box27686_21_gram694_left_eq box27686_21_gram694_right_eq box27686_21_gram695_checked box27686_21_gram696_checked

def box27686_21_gram692 : Tree 12 := .split 6 0xa0514375507375a154a1a471 1 7 (-133703134243040) box27686_21_gram693 box27686_21_gram694
private theorem box27686_21_gram692_checked : box27686_21_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram691_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram692_run box27686_21_gram692_left_eq box27686_21_gram692_right_eq box27686_21_gram693_checked box27686_21_gram694_checked

private def box27686_21_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram691_right.bind (run row27686Orientation.signs 2 0x43515471))).map Grid.toRows)
private def box27686_21_gram697_run0 : Option (Grid 12) := box27686_21_gram697_run0Rows.map Grid.ofRows
private theorem box27686_21_gram697_run0_eq : (box27686_21_gram691_right.bind (run row27686Orientation.signs 2 0x43515471)) = box27686_21_gram697_run0 := by decide +kernel

private theorem box27686_21_gram697_run : box27686_21_gram691_right.bind (run row27686Orientation.signs 2 0x43515471) = box27686_21_gram697_run0 :=
  box27686_21_gram697_run0_eq

private def box27686_21_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram697_run0 0 0 1 7 (-133703134243040) false).map Grid.toRows)
private def box27686_21_gram697_left : Option (Grid 12) := box27686_21_gram697_leftRows.map Grid.ofRows
private theorem box27686_21_gram697_left_eq : splitChild? row27686Orientation.signs box27686_21_gram697_run0 0 0 1 7 (-133703134243040) false = box27686_21_gram697_left := by decide +kernel

private def box27686_21_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram697_run0 0 0 1 7 (-133703134243040) true).map Grid.toRows)
private def box27686_21_gram697_right : Option (Grid 12) := box27686_21_gram697_rightRows.map Grid.ofRows
private theorem box27686_21_gram697_right_eq : splitChild? row27686Orientation.signs box27686_21_gram697_run0 0 0 1 7 (-133703134243040) true = box27686_21_gram697_right := by decide +kernel

private def box27686_21_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram697_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_21_gram698_run0 : Option (Grid 12) := box27686_21_gram698_run0Rows.map Grid.ofRows
private theorem box27686_21_gram698_run0_eq : (box27686_21_gram697_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_21_gram698_run0 := by decide +kernel

private theorem box27686_21_gram698_run : box27686_21_gram697_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_21_gram698_run0 :=
  box27686_21_gram698_run0_eq

def box27686_21_gram698 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_21_gram698_checked : box27686_21_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram697_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram698_run (by decide +kernel)

private def box27686_21_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram697_right.bind (run row27686Orientation.signs 32 0x84a787938493984084a787938493984084a787938493984084a78793984084a784939073974098a370515031a94087a380a3a07353717051a3414031507375a1a47143717031))).map Grid.toRows)
private def box27686_21_gram699_run0 : Option (Grid 12) := box27686_21_gram699_run0Rows.map Grid.ofRows
private theorem box27686_21_gram699_run0_eq : (box27686_21_gram697_right.bind (run row27686Orientation.signs 32 0x84a787938493984084a787938493984084a787938493984084a78793984084a784939073974098a370515031a94087a380a3a07353717051a3414031507375a1a47143717031)) = box27686_21_gram699_run0 := by decide +kernel

private def box27686_21_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram699_run0.bind (run row27686Orientation.signs 3 0x84a787938493))).map Grid.toRows)
private def box27686_21_gram699_run32 : Option (Grid 12) := box27686_21_gram699_run32Rows.map Grid.ofRows
private theorem box27686_21_gram699_run32_eq : (box27686_21_gram699_run0.bind (run row27686Orientation.signs 3 0x84a787938493)) = box27686_21_gram699_run32 := by decide +kernel

private theorem box27686_21_gram699_run : box27686_21_gram697_right.bind (run row27686Orientation.signs 35 0x84a787938493984084a787938493984084a787938493984084a78793984084a784939073974098a370515031a94087a380a3a07353717051a3414031507375a1a47143717031) = box27686_21_gram699_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x84a787938493984084a787938493984084a787938493984084a78793984084a784939073974098a370515031a94087a380a3a07353717051a3414031507375a1a47143717031 box27686_21_gram699_run0_eq (box27686_21_gram699_run32_eq)

private def box27686_21_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram699_run32 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram699_left : Option (Grid 12) := box27686_21_gram699_leftRows.map Grid.ofRows
private theorem box27686_21_gram699_left_eq : splitChild? row27686Orientation.signs box27686_21_gram699_run32 0 0 3 7 (29869923550216) false = box27686_21_gram699_left := by decide +kernel

private def box27686_21_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram699_run32 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram699_right : Option (Grid 12) := box27686_21_gram699_rightRows.map Grid.ofRows
private theorem box27686_21_gram699_right_eq : splitChild? row27686Orientation.signs box27686_21_gram699_run32 0 0 3 7 (29869923550216) true = box27686_21_gram699_right := by decide +kernel

private def box27686_21_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram699_left.bind (run row27686Orientation.signs 10 0x98739173907340319840974084a787a343717031))).map Grid.toRows)
private def box27686_21_gram700_run0 : Option (Grid 12) := box27686_21_gram700_run0Rows.map Grid.ofRows
private theorem box27686_21_gram700_run0_eq : (box27686_21_gram699_left.bind (run row27686Orientation.signs 10 0x98739173907340319840974084a787a343717031)) = box27686_21_gram700_run0 := by decide +kernel

private theorem box27686_21_gram700_run : box27686_21_gram699_left.bind (run row27686Orientation.signs 10 0x98739173907340319840974084a787a343717031) = box27686_21_gram700_run0 :=
  box27686_21_gram700_run0_eq

private def box27686_21_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram700_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram700_left : Option (Grid 12) := box27686_21_gram700_leftRows.map Grid.ofRows
private theorem box27686_21_gram700_left_eq : splitChild? row27686Orientation.signs box27686_21_gram700_run0 0 0 1 10 (150695091889019) false = box27686_21_gram700_left := by decide +kernel

private def box27686_21_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram700_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram700_right : Option (Grid 12) := box27686_21_gram700_rightRows.map Grid.ofRows
private theorem box27686_21_gram700_right_eq : splitChild? row27686Orientation.signs box27686_21_gram700_run0 0 0 1 10 (150695091889019) true = box27686_21_gram700_right := by decide +kernel

private def box27686_21_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram700_left.bind (run row27686Orientation.signs 14 0x913090a4a094917497a3a983a073a341a490a983a073a471a051a341))).map Grid.toRows)
private def box27686_21_gram701_run0 : Option (Grid 12) := box27686_21_gram701_run0Rows.map Grid.ofRows
private theorem box27686_21_gram701_run0_eq : (box27686_21_gram700_left.bind (run row27686Orientation.signs 14 0x913090a4a094917497a3a983a073a341a490a983a073a471a051a341)) = box27686_21_gram701_run0 := by decide +kernel

private theorem box27686_21_gram701_run : box27686_21_gram700_left.bind (run row27686Orientation.signs 14 0x913090a4a094917497a3a983a073a341a490a983a073a471a051a341) = box27686_21_gram701_run0 :=
  box27686_21_gram701_run0_eq

def box27686_21_gram701 : Tree 12 := .close 14 0x913090a4a094917497a3a983a073a341a490a983a073a471a051a341
private theorem box27686_21_gram701_checked : box27686_21_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram700_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram701_run (by decide +kernel)

private def box27686_21_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram700_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b573b732b3a9a9b8b7a8ba65b265b5735273a62132a0b7a861a5ba65b573a2732173a62132a0b7a8b39861a58793ba83b7839873a2732173a62132a0a9409740b39861a587939873a27321739073a62132a09740a273217390736152403132a097404375a2735273217390735471537132a09740a273907332a09740a273403132a0a675437587a375a370a3a273a0735371a34132a0a273a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram702_run0 : Option (Grid 12) := box27686_21_gram702_run0Rows.map Grid.ofRows
private theorem box27686_21_gram702_run0_eq : (box27686_21_gram700_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b573b732b3a9a9b8b7a8ba65b265b5735273a62132a0b7a861a5ba65b573a2732173a62132a0b7a8b39861a58793ba83b7839873a2732173a62132a0a9409740b39861a587939873a27321739073a62132a09740a273217390736152403132a097404375a2735273217390735471537132a09740a273907332a09740a273403132a0a675437587a375a370a3a273a0735371a34132a0a273a07375a154a1a471a051a341)) = box27686_21_gram702_run0 := by decide +kernel

private def box27686_21_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram702_run0.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b573b732b3a9a9b8b7a8ba65b265b5735273a62132a0b7a861a5ba65b573a2732173a62132a0b7a8b39861a58793ba83b7839873a2732173a62132a0a9409740b39861a587939873a27321739073a62132a09740a273217390736152403132a097404375))).map Grid.toRows)
private def box27686_21_gram702_run32 : Option (Grid 12) := box27686_21_gram702_run32Rows.map Grid.ofRows
private theorem box27686_21_gram702_run32_eq : (box27686_21_gram702_run0.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b573b732b3a9a9b8b7a8ba65b265b5735273a62132a0b7a861a5ba65b573a2732173a62132a0b7a8b39861a58793ba83b7839873a2732173a62132a0a9409740b39861a587939873a27321739073a62132a09740a273217390736152403132a097404375)) = box27686_21_gram702_run32 := by decide +kernel

private def box27686_21_gram702_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram702_run32.bind (run row27686Orientation.signs 22 0x21b6b1a561a5b2a3b573b732b3a9a9b8b7a8ba65b265b5735273a62132a0b7a861a5ba65b573a2732173a621))).map Grid.toRows)
private def box27686_21_gram702_run64 : Option (Grid 12) := box27686_21_gram702_run64Rows.map Grid.ofRows
private theorem box27686_21_gram702_run64_eq : (box27686_21_gram702_run32.bind (run row27686Orientation.signs 22 0x21b6b1a561a5b2a3b573b732b3a9a9b8b7a8ba65b265b5735273a62132a0b7a861a5ba65b573a2732173a621)) = box27686_21_gram702_run64 := by decide +kernel

private theorem box27686_21_gram702_run : box27686_21_gram700_right.bind (run row27686Orientation.signs 86 0x21b6b1a561a5b2a3b573b732b3a9a9b8b7a8ba65b265b5735273a62132a0b7a861a5ba65b573a2732173a62132a0b7a8b39861a58793ba83b7839873a2732173a62132a0a9409740b39861a587939873a27321739073a62132a09740a273217390736152403132a097404375a2735273217390735471537132a09740a273907332a09740a273403132a0a675437587a375a370a3a273a0735371a34132a0a273a07375a154a1a471a051a341) = box27686_21_gram702_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x21b6b1a561a5b2a3b573b732b3a9a9b8b7a8ba65b265b5735273a62132a0b7a861a5ba65b573a2732173a62132a0b7a8b39861a58793ba83b7839873a2732173a62132a0a9409740b39861a587939873a27321739073a62132a09740a273217390736152403132a097404375a2735273217390735471537132a09740a273907332a09740a273403132a0a675437587a375a370a3a273a0735371a34132a0a273a07375a154a1a471a051a341 box27686_21_gram702_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x21b6b1a561a5b2a3b573b732b3a9a9b8b7a8ba65b265b5735273a62132a0b7a861a5ba65b573a2732173a62132a0b7a8b39861a58793ba83b7839873a2732173a62132a0a9409740b39861a587939873a27321739073a62132a09740a273217390736152403132a097404375 box27686_21_gram702_run32_eq (box27686_21_gram702_run64_eq))

def box27686_21_gram702 : Tree 12 := .close 86 0x21b6b1a561a5b2a3b573b732b3a9a9b8b7a8ba65b265b5735273a62132a0b7a861a5ba65b573a2732173a62132a0b7a8b39861a58793ba83b7839873a2732173a62132a0a9409740b39861a587939873a27321739073a62132a09740a273217390736152403132a097404375a2735273217390735471537132a09740a273907332a09740a273403132a0a675437587a375a370a3a273a0735371a34132a0a273a07375a154a1a471a051a341
private theorem box27686_21_gram702_checked : box27686_21_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram700_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram702_run (by decide +kernel)

def box27686_21_gram700 : Tree 12 := .split 10 0x98739173907340319840974084a787a343717031 1 10 (150695091889019) box27686_21_gram701 box27686_21_gram702
private theorem box27686_21_gram700_checked : box27686_21_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram699_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram700_run box27686_21_gram700_left_eq box27686_21_gram700_right_eq box27686_21_gram701_checked box27686_21_gram702_checked

private def box27686_21_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram699_right.bind (run row27686Orientation.signs 21 0x91a7a197a1757194917497a375a3a98398739173a3419740a37587a375a3879353714371753170319840))).map Grid.toRows)
private def box27686_21_gram703_run0 : Option (Grid 12) := box27686_21_gram703_run0Rows.map Grid.ofRows
private theorem box27686_21_gram703_run0_eq : (box27686_21_gram699_right.bind (run row27686Orientation.signs 21 0x91a7a197a1757194917497a375a3a98398739173a3419740a37587a375a3879353714371753170319840)) = box27686_21_gram703_run0 := by decide +kernel

private theorem box27686_21_gram703_run : box27686_21_gram699_right.bind (run row27686Orientation.signs 21 0x91a7a197a1757194917497a375a3a98398739173a3419740a37587a375a3879353714371753170319840) = box27686_21_gram703_run0 :=
  box27686_21_gram703_run0_eq

def box27686_21_gram703 : Tree 12 := .close 21 0x91a7a197a1757194917497a375a3a98398739173a3419740a37587a375a3879353714371753170319840
private theorem box27686_21_gram703_checked : box27686_21_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram699_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram703_run (by decide +kernel)

def box27686_21_gram699 : Tree 12 := .split 35 0x84a787938493984084a787938493984084a787938493984084a78793984084a784939073974098a370515031a94087a380a3a07353717051a3414031507375a1a47143717031 3 7 (29869923550216) box27686_21_gram700 box27686_21_gram703
private theorem box27686_21_gram699_checked : box27686_21_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram697_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram699_run box27686_21_gram699_left_eq box27686_21_gram699_right_eq box27686_21_gram700_checked box27686_21_gram703_checked

def box27686_21_gram697 : Tree 12 := .split 2 0x43515471 1 7 (-133703134243040) box27686_21_gram698 box27686_21_gram699
private theorem box27686_21_gram697_checked : box27686_21_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram691_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram697_run box27686_21_gram697_left_eq box27686_21_gram697_right_eq box27686_21_gram698_checked box27686_21_gram699_checked

def box27686_21_gram691 : Tree 12 := .split 1 0x7031 1 10 (139263774643868) box27686_21_gram692 box27686_21_gram697
private theorem box27686_21_gram691_checked : box27686_21_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram690_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram691_run box27686_21_gram691_left_eq box27686_21_gram691_right_eq box27686_21_gram692_checked box27686_21_gram697_checked

private def box27686_21_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram690_right.bind (run row27686Orientation.signs 8 0x32102130321021305073327175317031))).map Grid.toRows)
private def box27686_21_gram704_run0 : Option (Grid 12) := box27686_21_gram704_run0Rows.map Grid.ofRows
private theorem box27686_21_gram704_run0_eq : (box27686_21_gram690_right.bind (run row27686Orientation.signs 8 0x32102130321021305073327175317031)) = box27686_21_gram704_run0 := by decide +kernel

private theorem box27686_21_gram704_run : box27686_21_gram690_right.bind (run row27686Orientation.signs 8 0x32102130321021305073327175317031) = box27686_21_gram704_run0 :=
  box27686_21_gram704_run0_eq

private def box27686_21_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram704_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram704_left : Option (Grid 12) := box27686_21_gram704_leftRows.map Grid.ofRows
private theorem box27686_21_gram704_left_eq : splitChild? row27686Orientation.signs box27686_21_gram704_run0 0 0 1 10 (139263774643868) false = box27686_21_gram704_left := by decide +kernel

private def box27686_21_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram704_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram704_right : Option (Grid 12) := box27686_21_gram704_rightRows.map Grid.ofRows
private theorem box27686_21_gram704_right_eq : splitChild? row27686Orientation.signs box27686_21_gram704_run0 0 0 1 10 (139263774643868) true = box27686_21_gram704_right := by decide +kernel

private def box27686_21_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram704_left.bind (run row27686Orientation.signs 3 0x75a154a1a051))).map Grid.toRows)
private def box27686_21_gram705_run0 : Option (Grid 12) := box27686_21_gram705_run0Rows.map Grid.ofRows
private theorem box27686_21_gram705_run0_eq : (box27686_21_gram704_left.bind (run row27686Orientation.signs 3 0x75a154a1a051)) = box27686_21_gram705_run0 := by decide +kernel

private theorem box27686_21_gram705_run : box27686_21_gram704_left.bind (run row27686Orientation.signs 3 0x75a154a1a051) = box27686_21_gram705_run0 :=
  box27686_21_gram705_run0_eq

private def box27686_21_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram705_run0 0 0 1 7 (-133703134243040) false).map Grid.toRows)
private def box27686_21_gram705_left : Option (Grid 12) := box27686_21_gram705_leftRows.map Grid.ofRows
private theorem box27686_21_gram705_left_eq : splitChild? row27686Orientation.signs box27686_21_gram705_run0 0 0 1 7 (-133703134243040) false = box27686_21_gram705_left := by decide +kernel

private def box27686_21_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram705_run0 0 0 1 7 (-133703134243040) true).map Grid.toRows)
private def box27686_21_gram705_right : Option (Grid 12) := box27686_21_gram705_rightRows.map Grid.ofRows
private theorem box27686_21_gram705_right_eq : splitChild? row27686Orientation.signs box27686_21_gram705_run0 0 0 1 7 (-133703134243040) true = box27686_21_gram705_right := by decide +kernel

private def box27686_21_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram705_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_21_gram706_run0 : Option (Grid 12) := box27686_21_gram706_run0Rows.map Grid.ofRows
private theorem box27686_21_gram706_run0_eq : (box27686_21_gram705_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_21_gram706_run0 := by decide +kernel

private theorem box27686_21_gram706_run : box27686_21_gram705_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_21_gram706_run0 :=
  box27686_21_gram706_run0_eq

def box27686_21_gram706 : Tree 12 := .close 2 0xa7517531
private theorem box27686_21_gram706_checked : box27686_21_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram705_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram706_run (by decide +kernel)

private def box27686_21_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram705_right.bind (run row27686Orientation.signs 16 0xa094a983403198a0a940983080a3a983a073a341a37575a1a471537143714351))).map Grid.toRows)
private def box27686_21_gram707_run0 : Option (Grid 12) := box27686_21_gram707_run0Rows.map Grid.ofRows
private theorem box27686_21_gram707_run0_eq : (box27686_21_gram705_right.bind (run row27686Orientation.signs 16 0xa094a983403198a0a940983080a3a983a073a341a37575a1a471537143714351)) = box27686_21_gram707_run0 := by decide +kernel

private theorem box27686_21_gram707_run : box27686_21_gram705_right.bind (run row27686Orientation.signs 16 0xa094a983403198a0a940983080a3a983a073a341a37575a1a471537143714351) = box27686_21_gram707_run0 :=
  box27686_21_gram707_run0_eq

def box27686_21_gram707 : Tree 12 := .close 16 0xa094a983403198a0a940983080a3a983a073a341a37575a1a471537143714351
private theorem box27686_21_gram707_checked : box27686_21_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram705_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram707_run (by decide +kernel)

def box27686_21_gram705 : Tree 12 := .split 3 0x75a154a1a051 1 7 (-133703134243040) box27686_21_gram706 box27686_21_gram707
private theorem box27686_21_gram705_checked : box27686_21_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram704_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram705_run box27686_21_gram705_left_eq box27686_21_gram705_right_eq box27686_21_gram706_checked box27686_21_gram707_checked

private def box27686_21_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram704_right.bind (run row27686Orientation.signs 2 0x732171a5))).map Grid.toRows)
private def box27686_21_gram708_run0 : Option (Grid 12) := box27686_21_gram708_run0Rows.map Grid.ofRows
private theorem box27686_21_gram708_run0_eq : (box27686_21_gram704_right.bind (run row27686Orientation.signs 2 0x732171a5)) = box27686_21_gram708_run0 := by decide +kernel

private theorem box27686_21_gram708_run : box27686_21_gram704_right.bind (run row27686Orientation.signs 2 0x732171a5) = box27686_21_gram708_run0 :=
  box27686_21_gram708_run0_eq

def box27686_21_gram708 : Tree 12 := .close 2 0x732171a5
private theorem box27686_21_gram708_checked : box27686_21_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram704_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram708_run (by decide +kernel)

def box27686_21_gram704 : Tree 12 := .split 8 0x32102130321021305073327175317031 1 10 (139263774643868) box27686_21_gram705 box27686_21_gram708
private theorem box27686_21_gram704_checked : box27686_21_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram690_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram704_run box27686_21_gram704_left_eq box27686_21_gram704_right_eq box27686_21_gram705_checked box27686_21_gram708_checked

def box27686_21_gram690 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (41735373854520) box27686_21_gram691 box27686_21_gram704
private theorem box27686_21_gram690_checked : box27686_21_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram688_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram690_run box27686_21_gram690_left_eq box27686_21_gram690_right_eq box27686_21_gram691_checked box27686_21_gram704_checked

def box27686_21_gram688 : Tree 12 := .split 0 0x0 1 7 (-151005128332512) box27686_21_gram689 box27686_21_gram690
private theorem box27686_21_gram688_checked : box27686_21_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram687_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram688_run box27686_21_gram688_left_eq box27686_21_gram688_right_eq box27686_21_gram689_checked box27686_21_gram690_checked

private def box27686_21_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram687_right.bind (run row27686Orientation.signs 32 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35175a3715353717351974175a391737153735175a3a351a931))).map Grid.toRows)
private def box27686_21_gram709_run0 : Option (Grid 12) := box27686_21_gram709_run0Rows.map Grid.ofRows
private theorem box27686_21_gram709_run0_eq : (box27686_21_gram687_right.bind (run row27686Orientation.signs 32 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35175a3715353717351974175a391737153735175a3a351a931)) = box27686_21_gram709_run0 := by decide +kernel

private def box27686_21_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram709_run0.bind (run row27686Orientation.signs 26 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351))).map Grid.toRows)
private def box27686_21_gram709_run32 : Option (Grid 12) := box27686_21_gram709_run32Rows.map Grid.ofRows
private theorem box27686_21_gram709_run32_eq : (box27686_21_gram709_run0.bind (run row27686Orientation.signs 26 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351)) = box27686_21_gram709_run32 := by decide +kernel

private theorem box27686_21_gram709_run : box27686_21_gram687_right.bind (run row27686Orientation.signs 58 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35175a3715353717351974175a391737153735175a3a351a931) = box27686_21_gram709_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35175a3715353717351974175a391737153735175a3a351a931 box27686_21_gram709_run0_eq (box27686_21_gram709_run32_eq)

private def box27686_21_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram709_run32 0 0 1 10 (181213634079971) false).map Grid.toRows)
private def box27686_21_gram709_left : Option (Grid 12) := box27686_21_gram709_leftRows.map Grid.ofRows
private theorem box27686_21_gram709_left_eq : splitChild? row27686Orientation.signs box27686_21_gram709_run32 0 0 1 10 (181213634079971) false = box27686_21_gram709_left := by decide +kernel

private def box27686_21_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram709_run32 0 0 1 10 (181213634079971) true).map Grid.toRows)
private def box27686_21_gram709_right : Option (Grid 12) := box27686_21_gram709_rightRows.map Grid.ofRows
private theorem box27686_21_gram709_right_eq : splitChild? row27686Orientation.signs box27686_21_gram709_run32 0 0 1 10 (181213634079971) true = box27686_21_gram709_right := by decide +kernel

private def box27686_21_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram709_left.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371a35173517031403132a09740b398437587a375a370a387939873a27352732173a0739073715354715371a35173517031403132a09740437587a375a370a38793a2739073715354715371a35173517031403132a098409740437575a380a370a38493a273a0739073715354715371a3517351437575a3715354715371a35173517031403132a0974084a7a475437598a387a375a370a37153a47154715371a351735170314031a940437575a3a273715380a1a47154715371a451a3517351a051))).map Grid.toRows)
private def box27686_21_gram710_run0 : Option (Grid 12) := box27686_21_gram710_run0Rows.map Grid.ofRows
private theorem box27686_21_gram710_run0_eq : (box27686_21_gram709_left.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371a35173517031403132a09740b398437587a375a370a387939873a27352732173a0739073715354715371a35173517031403132a09740437587a375a370a38793a2739073715354715371a35173517031403132a098409740437575a380a370a38493a273a0739073715354715371a3517351437575a3715354715371a35173517031403132a0974084a7a475437598a387a375a370a37153a47154715371a351735170314031a940437575a3a273715380a1a47154715371a451a3517351a051)) = box27686_21_gram710_run0 := by decide +kernel

private def box27686_21_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram710_run0.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371a35173517031403132a09740b398437587a375a370a387939873a27352732173a0739073715354715371a35173517031403132a09740437587a375a370a38793a2739073715354715371a35173517031403132a098409740437575a380a370a38493a273a0739073715354715371a3517351437575a3715354715371a3517351))).map Grid.toRows)
private def box27686_21_gram710_run32 : Option (Grid 12) := box27686_21_gram710_run32Rows.map Grid.ofRows
private theorem box27686_21_gram710_run32_eq : (box27686_21_gram710_run0.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371a35173517031403132a09740b398437587a375a370a387939873a27352732173a0739073715354715371a35173517031403132a09740437587a375a370a38793a2739073715354715371a35173517031403132a098409740437575a380a370a38493a273a0739073715354715371a3517351437575a3715354715371a3517351)) = box27686_21_gram710_run32 := by decide +kernel

private def box27686_21_gram710_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram710_run32.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371a35173517031403132a09740b398437587a375a370a387939873a27352732173a0739073715354715371a35173517031403132a09740437587a375a370a38793))).map Grid.toRows)
private def box27686_21_gram710_run64 : Option (Grid 12) := box27686_21_gram710_run64Rows.map Grid.ofRows
private theorem box27686_21_gram710_run64_eq : (box27686_21_gram710_run32.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371a35173517031403132a09740b398437587a375a370a387939873a27352732173a0739073715354715371a35173517031403132a09740437587a375a370a38793)) = box27686_21_gram710_run64 := by decide +kernel

private def box27686_21_gram710_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram710_run64.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371))).map Grid.toRows)
private def box27686_21_gram710_run96 : Option (Grid 12) := box27686_21_gram710_run96Rows.map Grid.ofRows
private theorem box27686_21_gram710_run96_eq : (box27686_21_gram710_run64.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371)) = box27686_21_gram710_run96 := by decide +kernel

private def box27686_21_gram710_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram710_run96.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573))).map Grid.toRows)
private def box27686_21_gram710_run128 : Option (Grid 12) := box27686_21_gram710_run128Rows.map Grid.ofRows
private theorem box27686_21_gram710_run128_eq : (box27686_21_gram710_run96.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573)) = box27686_21_gram710_run128 := by decide +kernel

private def box27686_21_gram710_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram710_run128.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a6537153))).map Grid.toRows)
private def box27686_21_gram710_run160 : Option (Grid 12) := box27686_21_gram710_run160Rows.map Grid.ofRows
private theorem box27686_21_gram710_run160_eq : (box27686_21_gram710_run128.bind (run row27686Orientation.signs 32 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a6537153)) = box27686_21_gram710_run160 := by decide +kernel

private def box27686_21_gram710_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram710_run160.bind (run row27686Orientation.signs 16 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a3517351))).map Grid.toRows)
private def box27686_21_gram710_run192 : Option (Grid 12) := box27686_21_gram710_run192Rows.map Grid.ofRows
private theorem box27686_21_gram710_run192_eq : (box27686_21_gram710_run160.bind (run row27686Orientation.signs 16 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a3517351)) = box27686_21_gram710_run192 := by decide +kernel

private theorem box27686_21_gram710_run : box27686_21_gram709_left.bind (run row27686Orientation.signs 208 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371a35173517031403132a09740b398437587a375a370a387939873a27352732173a0739073715354715371a35173517031403132a09740437587a375a370a38793a2739073715354715371a35173517031403132a098409740437575a380a370a38493a273a0739073715354715371a3517351437575a3715354715371a35173517031403132a0974084a7a475437598a387a375a370a37153a47154715371a351735170314031a940437575a3a273715380a1a47154715371a451a3517351a051) = box27686_21_gram710_run192 :=
  run_from_eq row27686Orientation.signs 32 176 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371a35173517031403132a09740b398437587a375a370a387939873a27352732173a0739073715354715371a35173517031403132a09740437587a375a370a38793a2739073715354715371a35173517031403132a098409740437575a380a370a38493a273a0739073715354715371a3517351437575a3715354715371a35173517031403132a0974084a7a475437598a387a375a370a37153a47154715371a351735170314031a940437575a3a273715380a1a47154715371a451a3517351a051 box27686_21_gram710_run0_eq (run_from_eq row27686Orientation.signs 32 144 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371a35173517031403132a09740b398437587a375a370a387939873a27352732173a0739073715354715371a35173517031403132a09740437587a375a370a38793a2739073715354715371a35173517031403132a098409740437575a380a370a38493a273a0739073715354715371a3517351437575a3715354715371a3517351 box27686_21_gram710_run32_eq (run_from_eq row27686Orientation.signs 32 112 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371a35173517031403132a09740b398437587a375a370a387939873a27352732173a0739073715354715371a35173517031403132a09740437587a375a370a38793 box27686_21_gram710_run64_eq (run_from_eq row27686Orientation.signs 32 80 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371 box27686_21_gram710_run96_eq (run_from_eq row27686Orientation.signs 32 48 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573 box27686_21_gram710_run128_eq (run_from_eq row27686Orientation.signs 32 16 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a6537153 box27686_21_gram710_run160_eq (box27686_21_gram710_run192_eq))))))

def box27686_21_gram710 : Tree 12 := .close 208 0x73b5b795b78587a375a3b573957385738753b3a2ba32b7325371b261a351735132a0974085b9b3a9a9b895b8b7a8b19885a791a561a5a675a375b175a175b7a387a375a381a370a38793a9739873b57395738573a2732173a0739073a65371537053b7926352ba325371a35173517031403132a09740632095b8b7a8b1a8b39885a7b3754375b26587a375a392a370a38793ba83a983b783a9739873b5738573a2735273a0739073715354715371a3517351605170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273a07390737153615254715371a35173517031403132a09740b398437587a375a370a387939873a27352732173a0739073715354715371a35173517031403132a09740437587a375a370a38793a2739073715354715371a35173517031403132a098409740437575a380a370a38493a273a0739073715354715371a3517351437575a3715354715371a35173517031403132a0974084a7a475437598a387a375a370a37153a47154715371a351735170314031a940437575a3a273715380a1a47154715371a451a3517351a051
private theorem box27686_21_gram710_checked : box27686_21_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram709_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram710_run (by decide +kernel)

private def box27686_21_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram709_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram711_run0 : Option (Grid 12) := box27686_21_gram711_run0Rows.map Grid.ofRows
private theorem box27686_21_gram711_run0_eq : (box27686_21_gram709_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram711_run0 := by decide +kernel

private theorem box27686_21_gram711_run : box27686_21_gram709_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram711_run0 :=
  box27686_21_gram711_run0_eq

def box27686_21_gram711 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram711_checked : box27686_21_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram709_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram711_run (by decide +kernel)

def box27686_21_gram709 : Tree 12 := .split 58 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35175a3715353717351974175a391737153735175a3a351a931 1 10 (181213634079971) box27686_21_gram710 box27686_21_gram711
private theorem box27686_21_gram709_checked : box27686_21_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram687_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram709_run box27686_21_gram709_left_eq box27686_21_gram709_right_eq box27686_21_gram710_checked box27686_21_gram711_checked

def box27686_21_gram687 : Tree 12 := .split 0 0x0 1 10 (162126409134170) box27686_21_gram688 box27686_21_gram709
private theorem box27686_21_gram687_checked : box27686_21_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram686_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram687_run box27686_21_gram687_left_eq box27686_21_gram687_right_eq box27686_21_gram688_checked box27686_21_gram709_checked

private def box27686_21_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram686_right.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_21_gram712_run0 : Option (Grid 12) := box27686_21_gram712_run0Rows.map Grid.ofRows
private theorem box27686_21_gram712_run0_eq : (box27686_21_gram686_right.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_21_gram712_run0 := by decide +kernel

private theorem box27686_21_gram712_run : box27686_21_gram686_right.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_21_gram712_run0 :=
  box27686_21_gram712_run0_eq

def box27686_21_gram712 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_21_gram712_checked : box27686_21_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram686_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram712_run (by decide +kernel)

def box27686_21_gram686 : Tree 12 := .split 0 0x0 3 7 (65466274463128) box27686_21_gram687 box27686_21_gram712
theorem box27686_21_gram686_checked : box27686_21_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram650_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram686_run box27686_21_gram686_left_eq box27686_21_gram686_right_eq box27686_21_gram687_checked box27686_21_gram712_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
