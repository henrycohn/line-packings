module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram516_run : box27686_1_gram488_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram488_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram488_right

private def box27686_1_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram488_right 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram516_left : Option (Grid 12) := box27686_1_gram516_leftRows.map Grid.ofRows
private theorem box27686_1_gram516_left_eq : splitChild? row27686Orientation.signs box27686_1_gram488_right 0 0 1 7 (-85399659460456) false = box27686_1_gram516_left := by decide +kernel

private def box27686_1_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram488_right 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram516_right : Option (Grid 12) := box27686_1_gram516_rightRows.map Grid.ofRows
private theorem box27686_1_gram516_right_eq : splitChild? row27686Orientation.signs box27686_1_gram488_right 0 0 1 7 (-85399659460456) true = box27686_1_gram516_right := by decide +kernel

private def box27686_1_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram516_left.bind (run row27686Orientation.signs 8 0x403143714351a9415073a47154717031))).map Grid.toRows)
private def box27686_1_gram517_run0 : Option (Grid 12) := box27686_1_gram517_run0Rows.map Grid.ofRows
private theorem box27686_1_gram517_run0_eq : (box27686_1_gram516_left.bind (run row27686Orientation.signs 8 0x403143714351a9415073a47154717031)) = box27686_1_gram517_run0 := by decide +kernel

private theorem box27686_1_gram517_run : box27686_1_gram516_left.bind (run row27686Orientation.signs 8 0x403143714351a9415073a47154717031) = box27686_1_gram517_run0 :=
  box27686_1_gram517_run0_eq

private def box27686_1_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram517_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram517_left : Option (Grid 12) := box27686_1_gram517_leftRows.map Grid.ofRows
private theorem box27686_1_gram517_left_eq : splitChild? row27686Orientation.signs box27686_1_gram517_run0 0 0 1 10 (132902723294452) false = box27686_1_gram517_left := by decide +kernel

private def box27686_1_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram517_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram517_right : Option (Grid 12) := box27686_1_gram517_rightRows.map Grid.ofRows
private theorem box27686_1_gram517_right_eq : splitChild? row27686Orientation.signs box27686_1_gram517_run0 0 0 1 10 (132902723294452) true = box27686_1_gram517_right := by decide +kernel

private def box27686_1_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram517_left.bind (run row27686Orientation.signs 19 0x7193978387a18741819091748493978398a09830807387a187a3a983a073a341a940a471a051))).map Grid.toRows)
private def box27686_1_gram518_run0 : Option (Grid 12) := box27686_1_gram518_run0Rows.map Grid.ofRows
private theorem box27686_1_gram518_run0_eq : (box27686_1_gram517_left.bind (run row27686Orientation.signs 19 0x7193978387a18741819091748493978398a09830807387a187a3a983a073a341a940a471a051)) = box27686_1_gram518_run0 := by decide +kernel

private theorem box27686_1_gram518_run : box27686_1_gram517_left.bind (run row27686Orientation.signs 19 0x7193978387a18741819091748493978398a09830807387a187a3a983a073a341a940a471a051) = box27686_1_gram518_run0 :=
  box27686_1_gram518_run0_eq

def box27686_1_gram518 : Tree 12 := .close 19 0x7193978387a18741819091748493978398a09830807387a187a3a983a073a341a940a471a051
private theorem box27686_1_gram518_checked : box27686_1_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram517_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram518_run (by decide +kernel)

private def box27686_1_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram517_right.bind (run row27686Orientation.signs 5 0x97a3a341a940a471a051))).map Grid.toRows)
private def box27686_1_gram519_run0 : Option (Grid 12) := box27686_1_gram519_run0Rows.map Grid.ofRows
private theorem box27686_1_gram519_run0_eq : (box27686_1_gram517_right.bind (run row27686Orientation.signs 5 0x97a3a341a940a471a051)) = box27686_1_gram519_run0 := by decide +kernel

private theorem box27686_1_gram519_run : box27686_1_gram517_right.bind (run row27686Orientation.signs 5 0x97a3a341a940a471a051) = box27686_1_gram519_run0 :=
  box27686_1_gram519_run0_eq

private def box27686_1_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram519_run0 0 0 3 7 (46291544848772) false).map Grid.toRows)
private def box27686_1_gram519_left : Option (Grid 12) := box27686_1_gram519_leftRows.map Grid.ofRows
private theorem box27686_1_gram519_left_eq : splitChild? row27686Orientation.signs box27686_1_gram519_run0 0 0 3 7 (46291544848772) false = box27686_1_gram519_left := by decide +kernel

private def box27686_1_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram519_run0 0 0 3 7 (46291544848772) true).map Grid.toRows)
private def box27686_1_gram519_right : Option (Grid 12) := box27686_1_gram519_rightRows.map Grid.ofRows
private theorem box27686_1_gram519_right_eq : splitChild? row27686Orientation.signs box27686_1_gram519_run0 0 0 3 7 (46291544848772) true = box27686_1_gram519_right := by decide +kernel

private def box27686_1_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram519_left.bind (run row27686Orientation.signs 12 0x984084939840849380739871974084a787a3914343717031))).map Grid.toRows)
private def box27686_1_gram520_run0 : Option (Grid 12) := box27686_1_gram520_run0Rows.map Grid.ofRows
private theorem box27686_1_gram520_run0_eq : (box27686_1_gram519_left.bind (run row27686Orientation.signs 12 0x984084939840849380739871974084a787a3914343717031)) = box27686_1_gram520_run0 := by decide +kernel

private theorem box27686_1_gram520_run : box27686_1_gram519_left.bind (run row27686Orientation.signs 12 0x984084939840849380739871974084a787a3914343717031) = box27686_1_gram520_run0 :=
  box27686_1_gram520_run0_eq

private def box27686_1_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram520_run0 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram520_left : Option (Grid 12) := box27686_1_gram520_leftRows.map Grid.ofRows
private theorem box27686_1_gram520_left_eq : splitChild? row27686Orientation.signs box27686_1_gram520_run0 0 0 1 7 (-97275425418955) false = box27686_1_gram520_left := by decide +kernel

private def box27686_1_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram520_run0 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram520_right : Option (Grid 12) := box27686_1_gram520_rightRows.map Grid.ofRows
private theorem box27686_1_gram520_right_eq : splitChild? row27686Orientation.signs box27686_1_gram520_run0 0 0 1 7 (-97275425418955) true = box27686_1_gram520_right := by decide +kernel

private def box27686_1_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram520_left.bind (run row27686Orientation.signs 15 0xa09490a3a983a341403198a0a490a940a983a0738073a471a37143717031))).map Grid.toRows)
private def box27686_1_gram521_run0 : Option (Grid 12) := box27686_1_gram521_run0Rows.map Grid.ofRows
private theorem box27686_1_gram521_run0_eq : (box27686_1_gram520_left.bind (run row27686Orientation.signs 15 0xa09490a3a983a341403198a0a490a940a983a0738073a471a37143717031)) = box27686_1_gram521_run0 := by decide +kernel

private theorem box27686_1_gram521_run : box27686_1_gram520_left.bind (run row27686Orientation.signs 15 0xa09490a3a983a341403198a0a490a940a983a0738073a471a37143717031) = box27686_1_gram521_run0 :=
  box27686_1_gram521_run0_eq

def box27686_1_gram521 : Tree 12 := .close 15 0xa09490a3a983a341403198a0a490a940a983a0738073a471a37143717031
private theorem box27686_1_gram521_checked : box27686_1_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram520_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram521_run (by decide +kernel)

private def box27686_1_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram520_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b3a9b398a983b7818741a341a490a940984084a7b79487a390a380a387938493a9835273a073a341403198a03270a9409840974084a787a38493b193a983a0738073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram522_run0 : Option (Grid 12) := box27686_1_gram522_run0Rows.map Grid.ofRows
private theorem box27686_1_gram522_run0_eq : (box27686_1_gram520_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b3a9b398a983b7818741a341a490a940984084a7b79487a390a380a387938493a9835273a073a341403198a03270a9409840974084a787a38493b193a983a0738073914375a1a471a37143717031)) = box27686_1_gram522_run0 := by decide +kernel

private def box27686_1_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram522_run0.bind (run row27686Orientation.signs 11 0x52b6b2a3b573a273b3a9b398a983b7818741a341a490))).map Grid.toRows)
private def box27686_1_gram522_run32 : Option (Grid 12) := box27686_1_gram522_run32Rows.map Grid.ofRows
private theorem box27686_1_gram522_run32_eq : (box27686_1_gram522_run0.bind (run row27686Orientation.signs 11 0x52b6b2a3b573a273b3a9b398a983b7818741a341a490)) = box27686_1_gram522_run32 := by decide +kernel

private theorem box27686_1_gram522_run : box27686_1_gram520_right.bind (run row27686Orientation.signs 43 0x52b6b2a3b573a273b3a9b398a983b7818741a341a490a940984084a7b79487a390a380a387938493a9835273a073a341403198a03270a9409840974084a787a38493b193a983a0738073914375a1a471a37143717031) = box27686_1_gram522_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b2a3b573a273b3a9b398a983b7818741a341a490a940984084a7b79487a390a380a387938493a9835273a073a341403198a03270a9409840974084a787a38493b193a983a0738073914375a1a471a37143717031 box27686_1_gram522_run0_eq (box27686_1_gram522_run32_eq)

def box27686_1_gram522 : Tree 12 := .close 43 0x52b6b2a3b573a273b3a9b398a983b7818741a341a490a940984084a7b79487a390a380a387938493a9835273a073a341403198a03270a9409840974084a787a38493b193a983a0738073914375a1a471a37143717031
private theorem box27686_1_gram522_checked : box27686_1_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram520_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram522_run (by decide +kernel)

def box27686_1_gram520 : Tree 12 := .split 12 0x984084939840849380739871974084a787a3914343717031 1 7 (-97275425418955) box27686_1_gram521 box27686_1_gram522
private theorem box27686_1_gram520_checked : box27686_1_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram519_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram520_run box27686_1_gram520_left_eq box27686_1_gram520_right_eq box27686_1_gram521_checked box27686_1_gram522_checked

private def box27686_1_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram519_right.bind (run row27686Orientation.signs 8 0x98408073a341403184a787a384934371))).map Grid.toRows)
private def box27686_1_gram523_run0 : Option (Grid 12) := box27686_1_gram523_run0Rows.map Grid.ofRows
private theorem box27686_1_gram523_run0_eq : (box27686_1_gram519_right.bind (run row27686Orientation.signs 8 0x98408073a341403184a787a384934371)) = box27686_1_gram523_run0 := by decide +kernel

private theorem box27686_1_gram523_run : box27686_1_gram519_right.bind (run row27686Orientation.signs 8 0x98408073a341403184a787a384934371) = box27686_1_gram523_run0 :=
  box27686_1_gram523_run0_eq

private def box27686_1_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram523_run0 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram523_left : Option (Grid 12) := box27686_1_gram523_leftRows.map Grid.ofRows
private theorem box27686_1_gram523_left_eq : splitChild? row27686Orientation.signs box27686_1_gram523_run0 0 0 1 7 (-97275425418955) false = box27686_1_gram523_left := by decide +kernel

private def box27686_1_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram523_run0 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram523_right : Option (Grid 12) := box27686_1_gram523_rightRows.map Grid.ofRows
private theorem box27686_1_gram523_right_eq : splitChild? row27686Orientation.signs box27686_1_gram523_run0 0 0 1 7 (-97275425418955) true = box27686_1_gram523_right := by decide +kernel

private def box27686_1_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram523_left.bind (run row27686Orientation.signs 13 0xa983a34198a0a9409840a3758493a073807375a1a47175317031))).map Grid.toRows)
private def box27686_1_gram524_run0 : Option (Grid 12) := box27686_1_gram524_run0Rows.map Grid.ofRows
private theorem box27686_1_gram524_run0_eq : (box27686_1_gram523_left.bind (run row27686Orientation.signs 13 0xa983a34198a0a9409840a3758493a073807375a1a47175317031)) = box27686_1_gram524_run0 := by decide +kernel

private theorem box27686_1_gram524_run : box27686_1_gram523_left.bind (run row27686Orientation.signs 13 0xa983a34198a0a9409840a3758493a073807375a1a47175317031) = box27686_1_gram524_run0 :=
  box27686_1_gram524_run0_eq

def box27686_1_gram524 : Tree 12 := .close 13 0xa983a34198a0a9409840a3758493a073807375a1a47175317031
private theorem box27686_1_gram524_checked : box27686_1_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram523_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram524_run (by decide +kernel)

private def box27686_1_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram523_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b781b3a9b39887938193a9839873a3413270a94098409740914084a7b79487a38493b193a0738073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram525_run0 : Option (Grid 12) := box27686_1_gram525_run0Rows.map Grid.ofRows
private theorem box27686_1_gram525_run0_eq : (box27686_1_gram523_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b781b3a9b39887938193a9839873a3413270a94098409740914084a7b79487a38493b193a0738073914375a1a471a37143717031)) = box27686_1_gram525_run0 := by decide +kernel

private theorem box27686_1_gram525_run : box27686_1_gram523_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b781b3a9b39887938193a9839873a3413270a94098409740914084a7b79487a38493b193a0738073914375a1a471a37143717031) = box27686_1_gram525_run0 :=
  box27686_1_gram525_run0_eq

def box27686_1_gram525 : Tree 12 := .close 31 0x52b6b2a3b573a2735273b781b3a9b39887938193a9839873a3413270a94098409740914084a7b79487a38493b193a0738073914375a1a471a37143717031
private theorem box27686_1_gram525_checked : box27686_1_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram523_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram525_run (by decide +kernel)

def box27686_1_gram523 : Tree 12 := .split 8 0x98408073a341403184a787a384934371 1 7 (-97275425418955) box27686_1_gram524 box27686_1_gram525
private theorem box27686_1_gram523_checked : box27686_1_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram519_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram523_run box27686_1_gram523_left_eq box27686_1_gram523_right_eq box27686_1_gram524_checked box27686_1_gram525_checked

def box27686_1_gram519 : Tree 12 := .split 5 0x97a3a341a940a471a051 3 7 (46291544848772) box27686_1_gram520 box27686_1_gram523
private theorem box27686_1_gram519_checked : box27686_1_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram517_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram519_run box27686_1_gram519_left_eq box27686_1_gram519_right_eq box27686_1_gram520_checked box27686_1_gram523_checked

def box27686_1_gram517 : Tree 12 := .split 8 0x403143714351a9415073a47154717031 1 10 (132902723294452) box27686_1_gram518 box27686_1_gram519
private theorem box27686_1_gram517_checked : box27686_1_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram516_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram517_run box27686_1_gram517_left_eq box27686_1_gram517_right_eq box27686_1_gram518_checked box27686_1_gram519_checked

private def box27686_1_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram516_right.bind (run row27686Orientation.signs 8 0x403192304371a941437575a1a4715471))).map Grid.toRows)
private def box27686_1_gram526_run0 : Option (Grid 12) := box27686_1_gram526_run0Rows.map Grid.ofRows
private theorem box27686_1_gram526_run0_eq : (box27686_1_gram516_right.bind (run row27686Orientation.signs 8 0x403192304371a941437575a1a4715471)) = box27686_1_gram526_run0 := by decide +kernel

private theorem box27686_1_gram526_run : box27686_1_gram516_right.bind (run row27686Orientation.signs 8 0x403192304371a941437575a1a4715471) = box27686_1_gram526_run0 :=
  box27686_1_gram526_run0_eq

private def box27686_1_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram526_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram526_left : Option (Grid 12) := box27686_1_gram526_leftRows.map Grid.ofRows
private theorem box27686_1_gram526_left_eq : splitChild? row27686Orientation.signs box27686_1_gram526_run0 0 0 1 10 (132902723294452) false = box27686_1_gram526_left := by decide +kernel

private def box27686_1_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram526_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram526_right : Option (Grid 12) := box27686_1_gram526_rightRows.map Grid.ofRows
private theorem box27686_1_gram526_right_eq : splitChild? row27686Orientation.signs box27686_1_gram526_run0 0 0 1 10 (132902723294452) true = box27686_1_gram526_right := by decide +kernel

private def box27686_1_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram526_left.bind (run row27686Orientation.signs 5 0xa0515041a34154a1a471))).map Grid.toRows)
private def box27686_1_gram527_run0 : Option (Grid 12) := box27686_1_gram527_run0Rows.map Grid.ofRows
private theorem box27686_1_gram527_run0_eq : (box27686_1_gram526_left.bind (run row27686Orientation.signs 5 0xa0515041a34154a1a471)) = box27686_1_gram527_run0 := by decide +kernel

private theorem box27686_1_gram527_run : box27686_1_gram526_left.bind (run row27686Orientation.signs 5 0xa0515041a34154a1a471) = box27686_1_gram527_run0 :=
  box27686_1_gram527_run0_eq

private def box27686_1_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram527_run0 0 0 3 7 (46291544848772) false).map Grid.toRows)
private def box27686_1_gram527_left : Option (Grid 12) := box27686_1_gram527_leftRows.map Grid.ofRows
private theorem box27686_1_gram527_left_eq : splitChild? row27686Orientation.signs box27686_1_gram527_run0 0 0 3 7 (46291544848772) false = box27686_1_gram527_left := by decide +kernel

private def box27686_1_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram527_run0 0 0 3 7 (46291544848772) true).map Grid.toRows)
private def box27686_1_gram527_right : Option (Grid 12) := box27686_1_gram527_rightRows.map Grid.ofRows
private theorem box27686_1_gram527_right_eq : splitChild? row27686Orientation.signs box27686_1_gram527_run0 0 0 3 7 (46291544848772) true = box27686_1_gram527_right := by decide +kernel

private def box27686_1_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram527_left.bind (run row27686Orientation.signs 32 0xb3989174978387a18193917398409783807387a18091847191749783817387a1817387a1874181738741847184a7874184939840849384a098108473a073807387a1a341403187a39143a37143717031))).map Grid.toRows)
private def box27686_1_gram528_run0 : Option (Grid 12) := box27686_1_gram528_run0Rows.map Grid.ofRows
private theorem box27686_1_gram528_run0_eq : (box27686_1_gram527_left.bind (run row27686Orientation.signs 32 0xb3989174978387a18193917398409783807387a18091847191749783817387a1817387a1874181738741847184a7874184939840849384a098108473a073807387a1a341403187a39143a37143717031)) = box27686_1_gram528_run0 := by decide +kernel

private def box27686_1_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram528_run0.bind (run row27686Orientation.signs 8 0xb3989174978387a18193917398409783))).map Grid.toRows)
private def box27686_1_gram528_run32 : Option (Grid 12) := box27686_1_gram528_run32Rows.map Grid.ofRows
private theorem box27686_1_gram528_run32_eq : (box27686_1_gram528_run0.bind (run row27686Orientation.signs 8 0xb3989174978387a18193917398409783)) = box27686_1_gram528_run32 := by decide +kernel

private theorem box27686_1_gram528_run : box27686_1_gram527_left.bind (run row27686Orientation.signs 40 0xb3989174978387a18193917398409783807387a18091847191749783817387a1817387a1874181738741847184a7874184939840849384a098108473a073807387a1a341403187a39143a37143717031) = box27686_1_gram528_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb3989174978387a18193917398409783807387a18091847191749783817387a1817387a1874181738741847184a7874184939840849384a098108473a073807387a1a341403187a39143a37143717031 box27686_1_gram528_run0_eq (box27686_1_gram528_run32_eq)

private def box27686_1_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram528_run32 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram528_left : Option (Grid 12) := box27686_1_gram528_leftRows.map Grid.ofRows
private theorem box27686_1_gram528_left_eq : splitChild? row27686Orientation.signs box27686_1_gram528_run32 0 0 1 7 (-73523893501957) false = box27686_1_gram528_left := by decide +kernel

private def box27686_1_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram528_run32 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram528_right : Option (Grid 12) := box27686_1_gram528_rightRows.map Grid.ofRows
private theorem box27686_1_gram528_right_eq : splitChild? row27686Orientation.signs box27686_1_gram528_run32 0 0 1 7 (-73523893501957) true = box27686_1_gram528_right := by decide +kernel

private def box27686_1_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram528_left.bind (run row27686Orientation.signs 10 0xa0848493a083807387a18091a471a37143717031))).map Grid.toRows)
private def box27686_1_gram529_run0 : Option (Grid 12) := box27686_1_gram529_run0Rows.map Grid.ofRows
private theorem box27686_1_gram529_run0_eq : (box27686_1_gram528_left.bind (run row27686Orientation.signs 10 0xa0848493a083807387a18091a471a37143717031)) = box27686_1_gram529_run0 := by decide +kernel

private theorem box27686_1_gram529_run : box27686_1_gram528_left.bind (run row27686Orientation.signs 10 0xa0848493a083807387a18091a471a37143717031) = box27686_1_gram529_run0 :=
  box27686_1_gram529_run0_eq

def box27686_1_gram529 : Tree 12 := .close 10 0xa0848493a083807387a18091a471a37143717031
private theorem box27686_1_gram529_checked : box27686_1_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram528_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram529_run (by decide +kernel)

private def box27686_1_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram528_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273ba81b78153718741a341a4903270a940b398b198b794b1938193a9839873917375a1437197317031))).map Grid.toRows)
private def box27686_1_gram530_run0 : Option (Grid 12) := box27686_1_gram530_run0Rows.map Grid.ofRows
private theorem box27686_1_gram530_run0_eq : (box27686_1_gram528_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273ba81b78153718741a341a4903270a940b398b198b794b1938193a9839873917375a1437197317031)) = box27686_1_gram530_run0 := by decide +kernel

private theorem box27686_1_gram530_run : box27686_1_gram528_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273ba81b78153718741a341a4903270a940b398b198b794b1938193a9839873917375a1437197317031) = box27686_1_gram530_run0 :=
  box27686_1_gram530_run0_eq

def box27686_1_gram530 : Tree 12 := .close 25 0x52b6b2a3b573a2735273ba81b78153718741a341a4903270a940b398b198b794b1938193a9839873917375a1437197317031
private theorem box27686_1_gram530_checked : box27686_1_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram528_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram530_run (by decide +kernel)

def box27686_1_gram528 : Tree 12 := .split 40 0xb3989174978387a18193917398409783807387a18091847191749783817387a1817387a1874181738741847184a7874184939840849384a098108473a073807387a1a341403187a39143a37143717031 1 7 (-73523893501957) box27686_1_gram529 box27686_1_gram530
private theorem box27686_1_gram528_checked : box27686_1_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram527_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram528_run box27686_1_gram528_left_eq box27686_1_gram528_right_eq box27686_1_gram529_checked box27686_1_gram530_checked

private def box27686_1_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram527_right.bind (run row27686Orientation.signs 32 0x981091a881a77194a9748193978398739173807387a18091a4818741973184908190981084a791749783807387a18741903181939173984091748493a9839783847198a084a0a94098408473807387a1403187a38493a983a073a37143717031))).map Grid.toRows)
private def box27686_1_gram531_run0 : Option (Grid 12) := box27686_1_gram531_run0Rows.map Grid.ofRows
private theorem box27686_1_gram531_run0_eq : (box27686_1_gram527_right.bind (run row27686Orientation.signs 32 0x981091a881a77194a9748193978398739173807387a18091a4818741973184908190981084a791749783807387a18741903181939173984091748493a9839783847198a084a0a94098408473807387a1403187a38493a983a073a37143717031)) = box27686_1_gram531_run0 := by decide +kernel

private def box27686_1_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram531_run0.bind (run row27686Orientation.signs 16 0x981091a881a77194a9748193978398739173807387a18091a481874197318490))).map Grid.toRows)
private def box27686_1_gram531_run32 : Option (Grid 12) := box27686_1_gram531_run32Rows.map Grid.ofRows
private theorem box27686_1_gram531_run32_eq : (box27686_1_gram531_run0.bind (run row27686Orientation.signs 16 0x981091a881a77194a9748193978398739173807387a18091a481874197318490)) = box27686_1_gram531_run32 := by decide +kernel

private theorem box27686_1_gram531_run : box27686_1_gram527_right.bind (run row27686Orientation.signs 48 0x981091a881a77194a9748193978398739173807387a18091a4818741973184908190981084a791749783807387a18741903181939173984091748493a9839783847198a084a0a94098408473807387a1403187a38493a983a073a37143717031) = box27686_1_gram531_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x981091a881a77194a9748193978398739173807387a18091a4818741973184908190981084a791749783807387a18741903181939173984091748493a9839783847198a084a0a94098408473807387a1403187a38493a983a073a37143717031 box27686_1_gram531_run0_eq (box27686_1_gram531_run32_eq)

def box27686_1_gram531 : Tree 12 := .close 48 0x981091a881a77194a9748193978398739173807387a18091a4818741973184908190981084a791749783807387a18741903181939173984091748493a9839783847198a084a0a94098408473807387a1403187a38493a983a073a37143717031
private theorem box27686_1_gram531_checked : box27686_1_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram527_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram531_run (by decide +kernel)

def box27686_1_gram527 : Tree 12 := .split 5 0xa0515041a34154a1a471 3 7 (46291544848772) box27686_1_gram528 box27686_1_gram531
private theorem box27686_1_gram527_checked : box27686_1_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram526_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram527_run box27686_1_gram527_left_eq box27686_1_gram527_right_eq box27686_1_gram528_checked box27686_1_gram531_checked

private def box27686_1_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram526_right.bind (run row27686Orientation.signs 5 0xa051504161a554a1a471))).map Grid.toRows)
private def box27686_1_gram532_run0 : Option (Grid 12) := box27686_1_gram532_run0Rows.map Grid.ofRows
private theorem box27686_1_gram532_run0_eq : (box27686_1_gram526_right.bind (run row27686Orientation.signs 5 0xa051504161a554a1a471)) = box27686_1_gram532_run0 := by decide +kernel

private theorem box27686_1_gram532_run : box27686_1_gram526_right.bind (run row27686Orientation.signs 5 0xa051504161a554a1a471) = box27686_1_gram532_run0 :=
  box27686_1_gram532_run0_eq

private def box27686_1_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram532_run0 0 0 3 7 (46291544848772) false).map Grid.toRows)
private def box27686_1_gram532_left : Option (Grid 12) := box27686_1_gram532_leftRows.map Grid.ofRows
private theorem box27686_1_gram532_left_eq : splitChild? row27686Orientation.signs box27686_1_gram532_run0 0 0 3 7 (46291544848772) false = box27686_1_gram532_left := by decide +kernel

private def box27686_1_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram532_run0 0 0 3 7 (46291544848772) true).map Grid.toRows)
private def box27686_1_gram532_right : Option (Grid 12) := box27686_1_gram532_rightRows.map Grid.ofRows
private theorem box27686_1_gram532_right_eq : splitChild? row27686Orientation.signs box27686_1_gram532_run0 0 0 3 7 (46291544848772) true = box27686_1_gram532_right := by decide +kernel

private def box27686_1_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram532_left.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_1_gram533_run0 : Option (Grid 12) := box27686_1_gram533_run0Rows.map Grid.ofRows
private theorem box27686_1_gram533_run0_eq : (box27686_1_gram532_left.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_1_gram533_run0 := by decide +kernel

private theorem box27686_1_gram533_run : box27686_1_gram532_left.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_1_gram533_run0 :=
  box27686_1_gram533_run0_eq

private def box27686_1_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram533_run0 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram533_left : Option (Grid 12) := box27686_1_gram533_leftRows.map Grid.ofRows
private theorem box27686_1_gram533_left_eq : splitChild? row27686Orientation.signs box27686_1_gram533_run0 0 0 1 7 (-73523893501957) false = box27686_1_gram533_left := by decide +kernel

private def box27686_1_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram533_run0 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram533_right : Option (Grid 12) := box27686_1_gram533_rightRows.map Grid.ofRows
private theorem box27686_1_gram533_right_eq : splitChild? row27686Orientation.signs box27686_1_gram533_run0 0 0 1 7 (-73523893501957) true = box27686_1_gram533_right := by decide +kernel

private def box27686_1_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram533_left.bind (run row27686Orientation.signs 32 0x409884a798b6807396718621762196b882a761a576a28741a621862184a782a761a5879384938193978398738273a62198409740914084a797a387a38493a273217380738091a34140313270a940981087a380739143a471a37143717031))).map Grid.toRows)
private def box27686_1_gram534_run0 : Option (Grid 12) := box27686_1_gram534_run0Rows.map Grid.ofRows
private theorem box27686_1_gram534_run0_eq : (box27686_1_gram533_left.bind (run row27686Orientation.signs 32 0x409884a798b6807396718621762196b882a761a576a28741a621862184a782a761a5879384938193978398738273a62198409740914084a797a387a38493a273217380738091a34140313270a940981087a380739143a471a37143717031)) = box27686_1_gram534_run0 := by decide +kernel

private def box27686_1_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram534_run0.bind (run row27686Orientation.signs 15 0x409884a798b6807396718621762196b882a761a576a28741a621862184a7))).map Grid.toRows)
private def box27686_1_gram534_run32 : Option (Grid 12) := box27686_1_gram534_run32Rows.map Grid.ofRows
private theorem box27686_1_gram534_run32_eq : (box27686_1_gram534_run0.bind (run row27686Orientation.signs 15 0x409884a798b6807396718621762196b882a761a576a28741a621862184a7)) = box27686_1_gram534_run32 := by decide +kernel

private theorem box27686_1_gram534_run : box27686_1_gram533_left.bind (run row27686Orientation.signs 47 0x409884a798b6807396718621762196b882a761a576a28741a621862184a782a761a5879384938193978398738273a62198409740914084a797a387a38493a273217380738091a34140313270a940981087a380739143a471a37143717031) = box27686_1_gram534_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x409884a798b6807396718621762196b882a761a576a28741a621862184a782a761a5879384938193978398738273a62198409740914084a797a387a38493a273217380738091a34140313270a940981087a380739143a471a37143717031 box27686_1_gram534_run0_eq (box27686_1_gram534_run32_eq)

def box27686_1_gram534 : Tree 12 := .close 47 0x409884a798b6807396718621762196b882a761a576a28741a621862184a782a761a5879384938193978398738273a62198409740914084a797a387a38493a273217380738091a34140313270a940981087a380739143a471a37143717031
private theorem box27686_1_gram534_checked : box27686_1_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram533_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram534_run (by decide +kernel)

private def box27686_1_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram533_right.bind (run row27686Orientation.signs 32 0x719661a5917497a3a693a983a173a38296716371826186b998b661a596719731a62186217621a94098409740914061a5849376a29731a621984061a582738073a62184a787a38493a2732173a0736372a341403132709143a471a37143717031))).map Grid.toRows)
private def box27686_1_gram535_run0 : Option (Grid 12) := box27686_1_gram535_run0Rows.map Grid.ofRows
private theorem box27686_1_gram535_run0_eq : (box27686_1_gram533_right.bind (run row27686Orientation.signs 32 0x719661a5917497a3a693a983a173a38296716371826186b998b661a596719731a62186217621a94098409740914061a5849376a29731a621984061a582738073a62184a787a38493a2732173a0736372a341403132709143a471a37143717031)) = box27686_1_gram535_run0 := by decide +kernel

private def box27686_1_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram535_run0.bind (run row27686Orientation.signs 16 0x719661a5917497a3a693a983a173a38296716371826186b998b661a596719731))).map Grid.toRows)
private def box27686_1_gram535_run32 : Option (Grid 12) := box27686_1_gram535_run32Rows.map Grid.ofRows
private theorem box27686_1_gram535_run32_eq : (box27686_1_gram535_run0.bind (run row27686Orientation.signs 16 0x719661a5917497a3a693a983a173a38296716371826186b998b661a596719731)) = box27686_1_gram535_run32 := by decide +kernel

private theorem box27686_1_gram535_run : box27686_1_gram533_right.bind (run row27686Orientation.signs 48 0x719661a5917497a3a693a983a173a38296716371826186b998b661a596719731a62186217621a94098409740914061a5849376a29731a621984061a582738073a62184a787a38493a2732173a0736372a341403132709143a471a37143717031) = box27686_1_gram535_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x719661a5917497a3a693a983a173a38296716371826186b998b661a596719731a62186217621a94098409740914061a5849376a29731a621984061a582738073a62184a787a38493a2732173a0736372a341403132709143a471a37143717031 box27686_1_gram535_run0_eq (box27686_1_gram535_run32_eq)

def box27686_1_gram535 : Tree 12 := .close 48 0x719661a5917497a3a693a983a173a38296716371826186b998b661a596719731a62186217621a94098409740914061a5849376a29731a621984061a582738073a62184a787a38493a2732173a0736372a341403132709143a471a37143717031
private theorem box27686_1_gram535_checked : box27686_1_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram533_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram535_run (by decide +kernel)

def box27686_1_gram533 : Tree 12 := .split 2 0x87a3a341 1 7 (-73523893501957) box27686_1_gram534 box27686_1_gram535
private theorem box27686_1_gram533_checked : box27686_1_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram532_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram533_run box27686_1_gram533_left_eq box27686_1_gram533_right_eq box27686_1_gram534_checked box27686_1_gram535_checked

private theorem box27686_1_gram536_run : box27686_1_gram532_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram532_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram532_right

private def box27686_1_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram532_right 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram536_left : Option (Grid 12) := box27686_1_gram536_leftRows.map Grid.ofRows
private theorem box27686_1_gram536_left_eq : splitChild? row27686Orientation.signs box27686_1_gram532_right 0 0 1 7 (-73523893501957) false = box27686_1_gram536_left := by decide +kernel

private def box27686_1_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram532_right 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram536_right : Option (Grid 12) := box27686_1_gram536_rightRows.map Grid.ofRows
private theorem box27686_1_gram536_right_eq : splitChild? row27686Orientation.signs box27686_1_gram532_right 0 0 1 7 (-73523893501957) true = box27686_1_gram536_right := by decide +kernel

private def box27686_1_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram536_left.bind (run row27686Orientation.signs 32 0x64939673769264929672647263729762769163b996b8b39861a576a29672a6218621984084a782a761a590a3819380738741a62192a0a490a9409840914084a761a597a392a390a3879384938193a98398738273807376a24231a62142a0a94098409740914084a797a387a380a38493a2732173a073a34140313270a9409143a47143717031))).map Grid.toRows)
private def box27686_1_gram537_run0 : Option (Grid 12) := box27686_1_gram537_run0Rows.map Grid.ofRows
private theorem box27686_1_gram537_run0_eq : (box27686_1_gram536_left.bind (run row27686Orientation.signs 32 0x64939673769264929672647263729762769163b996b8b39861a576a29672a6218621984084a782a761a590a3819380738741a62192a0a490a9409840914084a761a597a392a390a3879384938193a98398738273807376a24231a62142a0a94098409740914084a797a387a380a38493a2732173a073a34140313270a9409143a47143717031)) = box27686_1_gram537_run0 := by decide +kernel

private def box27686_1_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram537_run0.bind (run row27686Orientation.signs 32 0x64939673769264929672647263729762769163b996b8b39861a576a29672a6218621984084a782a761a590a3819380738741a62192a0a490a9409840914084a761a597a392a3))).map Grid.toRows)
private def box27686_1_gram537_run32 : Option (Grid 12) := box27686_1_gram537_run32Rows.map Grid.ofRows
private theorem box27686_1_gram537_run32_eq : (box27686_1_gram537_run0.bind (run row27686Orientation.signs 32 0x64939673769264929672647263729762769163b996b8b39861a576a29672a6218621984084a782a761a590a3819380738741a62192a0a490a9409840914084a761a597a392a3)) = box27686_1_gram537_run32 := by decide +kernel

private def box27686_1_gram537_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram537_run32.bind (run row27686Orientation.signs 3 0x649396737692))).map Grid.toRows)
private def box27686_1_gram537_run64 : Option (Grid 12) := box27686_1_gram537_run64Rows.map Grid.ofRows
private theorem box27686_1_gram537_run64_eq : (box27686_1_gram537_run32.bind (run row27686Orientation.signs 3 0x649396737692)) = box27686_1_gram537_run64 := by decide +kernel

private theorem box27686_1_gram537_run : box27686_1_gram536_left.bind (run row27686Orientation.signs 67 0x64939673769264929672647263729762769163b996b8b39861a576a29672a6218621984084a782a761a590a3819380738741a62192a0a490a9409840914084a761a597a392a390a3879384938193a98398738273807376a24231a62142a0a94098409740914084a797a387a380a38493a2732173a073a34140313270a9409143a47143717031) = box27686_1_gram537_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x64939673769264929672647263729762769163b996b8b39861a576a29672a6218621984084a782a761a590a3819380738741a62192a0a490a9409840914084a761a597a392a390a3879384938193a98398738273807376a24231a62142a0a94098409740914084a797a387a380a38493a2732173a073a34140313270a9409143a47143717031 box27686_1_gram537_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x64939673769264929672647263729762769163b996b8b39861a576a29672a6218621984084a782a761a590a3819380738741a62192a0a490a9409840914084a761a597a392a3 box27686_1_gram537_run32_eq (box27686_1_gram537_run64_eq))

def box27686_1_gram537 : Tree 12 := .close 67 0x64939673769264929672647263729762769163b996b8b39861a576a29672a6218621984084a782a761a590a3819380738741a62192a0a490a9409840914084a761a597a392a390a3879384938193a98398738273807376a24231a62142a0a94098409740914084a797a387a380a38493a2732173a073a34140313270a9409143a47143717031
private theorem box27686_1_gram537_checked : box27686_1_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram536_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram537_run (by decide +kernel)

private def box27686_1_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram536_right.bind (run row27686Orientation.signs 32 0x97619741914096b8409884a798b661a587a390a380a3a983a073a382873296718261a621862186b998b661a596719731a62186217621a94098409740914061a5849376a297319031a6219840914061a582738073a62184a787a3a2732173a341403132709143a072a471a37143717031))).map Grid.toRows)
private def box27686_1_gram538_run0 : Option (Grid 12) := box27686_1_gram538_run0Rows.map Grid.ofRows
private theorem box27686_1_gram538_run0_eq : (box27686_1_gram536_right.bind (run row27686Orientation.signs 32 0x97619741914096b8409884a798b661a587a390a380a3a983a073a382873296718261a621862186b998b661a596719731a62186217621a94098409740914061a5849376a297319031a6219840914061a582738073a62184a787a3a2732173a341403132709143a072a471a37143717031)) = box27686_1_gram538_run0 := by decide +kernel

private def box27686_1_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram538_run0.bind (run row27686Orientation.signs 24 0x97619741914096b8409884a798b661a587a390a380a3a983a073a382873296718261a621862186b998b661a596719731))).map Grid.toRows)
private def box27686_1_gram538_run32 : Option (Grid 12) := box27686_1_gram538_run32Rows.map Grid.ofRows
private theorem box27686_1_gram538_run32_eq : (box27686_1_gram538_run0.bind (run row27686Orientation.signs 24 0x97619741914096b8409884a798b661a587a390a380a3a983a073a382873296718261a621862186b998b661a596719731)) = box27686_1_gram538_run32 := by decide +kernel

private theorem box27686_1_gram538_run : box27686_1_gram536_right.bind (run row27686Orientation.signs 56 0x97619741914096b8409884a798b661a587a390a380a3a983a073a382873296718261a621862186b998b661a596719731a62186217621a94098409740914061a5849376a297319031a6219840914061a582738073a62184a787a3a2732173a341403132709143a072a471a37143717031) = box27686_1_gram538_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x97619741914096b8409884a798b661a587a390a380a3a983a073a382873296718261a621862186b998b661a596719731a62186217621a94098409740914061a5849376a297319031a6219840914061a582738073a62184a787a3a2732173a341403132709143a072a471a37143717031 box27686_1_gram538_run0_eq (box27686_1_gram538_run32_eq)

def box27686_1_gram538 : Tree 12 := .close 56 0x97619741914096b8409884a798b661a587a390a380a3a983a073a382873296718261a621862186b998b661a596719731a62186217621a94098409740914061a5849376a297319031a6219840914061a582738073a62184a787a3a2732173a341403132709143a072a471a37143717031
private theorem box27686_1_gram538_checked : box27686_1_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram536_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram538_run (by decide +kernel)

def box27686_1_gram536 : Tree 12 := .split 0 0x0 1 7 (-73523893501957) box27686_1_gram537 box27686_1_gram538
private theorem box27686_1_gram536_checked : box27686_1_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram532_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram536_run box27686_1_gram536_left_eq box27686_1_gram536_right_eq box27686_1_gram537_checked box27686_1_gram538_checked

def box27686_1_gram532 : Tree 12 := .split 5 0xa051504161a554a1a471 3 7 (46291544848772) box27686_1_gram533 box27686_1_gram536
private theorem box27686_1_gram532_checked : box27686_1_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram526_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram532_run box27686_1_gram532_left_eq box27686_1_gram532_right_eq box27686_1_gram533_checked box27686_1_gram536_checked

def box27686_1_gram526 : Tree 12 := .split 8 0x403192304371a941437575a1a4715471 1 10 (132902723294452) box27686_1_gram527 box27686_1_gram532
private theorem box27686_1_gram526_checked : box27686_1_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram516_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram526_run box27686_1_gram526_left_eq box27686_1_gram526_right_eq box27686_1_gram527_checked box27686_1_gram532_checked

def box27686_1_gram516 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram517 box27686_1_gram526
theorem box27686_1_gram516_checked : box27686_1_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram488_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram516_run box27686_1_gram516_left_eq box27686_1_gram516_right_eq box27686_1_gram517_checked box27686_1_gram526_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
