module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram338_run : box27686_4_gram294_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram294_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram294_right

private def box27686_4_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram294_right 0 0 3 7 (59469459804884) false).map Grid.toRows)
private def box27686_4_gram338_left : Option (Grid 12) := box27686_4_gram338_leftRows.map Grid.ofRows
private theorem box27686_4_gram338_left_eq : splitChild? row27686Orientation.signs box27686_4_gram294_right 0 0 3 7 (59469459804884) false = box27686_4_gram338_left := by decide +kernel

private def box27686_4_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram294_right 0 0 3 7 (59469459804884) true).map Grid.toRows)
private def box27686_4_gram338_right : Option (Grid 12) := box27686_4_gram338_rightRows.map Grid.ofRows
private theorem box27686_4_gram338_right_eq : splitChild? row27686Orientation.signs box27686_4_gram294_right 0 0 3 7 (59469459804884) true = box27686_4_gram338_right := by decide +kernel

private theorem box27686_4_gram339_run : box27686_4_gram338_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram338_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram338_left

private def box27686_4_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram338_left 0 0 1 10 (157471987160355) false).map Grid.toRows)
private def box27686_4_gram339_left : Option (Grid 12) := box27686_4_gram339_leftRows.map Grid.ofRows
private theorem box27686_4_gram339_left_eq : splitChild? row27686Orientation.signs box27686_4_gram338_left 0 0 1 10 (157471987160355) false = box27686_4_gram339_left := by decide +kernel

private def box27686_4_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram338_left 0 0 1 10 (157471987160355) true).map Grid.toRows)
private def box27686_4_gram339_right : Option (Grid 12) := box27686_4_gram339_rightRows.map Grid.ofRows
private theorem box27686_4_gram339_right_eq : splitChild? row27686Orientation.signs box27686_4_gram338_left 0 0 1 10 (157471987160355) true = box27686_4_gram339_right := by decide +kernel

private theorem box27686_4_gram340_run : box27686_4_gram339_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram339_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram339_left

private def box27686_4_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram339_left 0 0 1 7 (-157471987160356) false).map Grid.toRows)
private def box27686_4_gram340_left : Option (Grid 12) := box27686_4_gram340_leftRows.map Grid.ofRows
private theorem box27686_4_gram340_left_eq : splitChild? row27686Orientation.signs box27686_4_gram339_left 0 0 1 7 (-157471987160356) false = box27686_4_gram340_left := by decide +kernel

private def box27686_4_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram339_left 0 0 1 7 (-157471987160356) true).map Grid.toRows)
private def box27686_4_gram340_right : Option (Grid 12) := box27686_4_gram340_rightRows.map Grid.ofRows
private theorem box27686_4_gram340_right_eq : splitChild? row27686Orientation.signs box27686_4_gram339_left 0 0 1 7 (-157471987160356) true = box27686_4_gram340_right := by decide +kernel

private def box27686_4_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram340_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_4_gram341_run0 : Option (Grid 12) := box27686_4_gram341_run0Rows.map Grid.ofRows
private theorem box27686_4_gram341_run0_eq : (box27686_4_gram340_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_4_gram341_run0 := by decide +kernel

private theorem box27686_4_gram341_run : box27686_4_gram340_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_4_gram341_run0 :=
  box27686_4_gram341_run0_eq

def box27686_4_gram341 : Tree 12 := .close 2 0x31203271
private theorem box27686_4_gram341_checked : box27686_4_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram340_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram341_run (by decide +kernel)

private def box27686_4_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram340_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
private def box27686_4_gram342_run0 : Option (Grid 12) := box27686_4_gram342_run0Rows.map Grid.ofRows
private theorem box27686_4_gram342_run0_eq : (box27686_4_gram340_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_4_gram342_run0 := by decide +kernel

private theorem box27686_4_gram342_run : box27686_4_gram340_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_4_gram342_run0 :=
  box27686_4_gram342_run0_eq

private def box27686_4_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram342_run0 0 0 3 7 (35262457621391) false).map Grid.toRows)
private def box27686_4_gram342_left : Option (Grid 12) := box27686_4_gram342_leftRows.map Grid.ofRows
private theorem box27686_4_gram342_left_eq : splitChild? row27686Orientation.signs box27686_4_gram342_run0 0 0 3 7 (35262457621391) false = box27686_4_gram342_left := by decide +kernel

private def box27686_4_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram342_run0 0 0 3 7 (35262457621391) true).map Grid.toRows)
private def box27686_4_gram342_right : Option (Grid 12) := box27686_4_gram342_rightRows.map Grid.ofRows
private theorem box27686_4_gram342_right_eq : splitChild? row27686Orientation.signs box27686_4_gram342_run0 0 0 3 7 (35262457621391) true = box27686_4_gram342_right := by decide +kernel

private theorem box27686_4_gram343_run : box27686_4_gram342_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram342_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram342_left

private def box27686_4_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram342_left 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram343_left : Option (Grid 12) := box27686_4_gram343_leftRows.map Grid.ofRows
private theorem box27686_4_gram343_left_eq : splitChild? row27686Orientation.signs box27686_4_gram342_left 0 0 1 7 (-133852244287611) false = box27686_4_gram343_left := by decide +kernel

private def box27686_4_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram342_left 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram343_right : Option (Grid 12) := box27686_4_gram343_rightRows.map Grid.ofRows
private theorem box27686_4_gram343_right_eq : splitChild? row27686Orientation.signs box27686_4_gram342_left 0 0 1 7 (-133852244287611) true = box27686_4_gram343_right := by decide +kernel

private def box27686_4_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram343_left.bind (run row27686Orientation.signs 13 0x9073974090739740907397409574507375a1a471437175317031))).map Grid.toRows)
private def box27686_4_gram344_run0 : Option (Grid 12) := box27686_4_gram344_run0Rows.map Grid.ofRows
private theorem box27686_4_gram344_run0_eq : (box27686_4_gram343_left.bind (run row27686Orientation.signs 13 0x9073974090739740907397409574507375a1a471437175317031)) = box27686_4_gram344_run0 := by decide +kernel

private theorem box27686_4_gram344_run : box27686_4_gram343_left.bind (run row27686Orientation.signs 13 0x9073974090739740907397409574507375a1a471437175317031) = box27686_4_gram344_run0 :=
  box27686_4_gram344_run0_eq

private def box27686_4_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram344_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram344_left : Option (Grid 12) := box27686_4_gram344_leftRows.map Grid.ofRows
private theorem box27686_4_gram344_left_eq : splitChild? row27686Orientation.signs box27686_4_gram344_run0 0 0 1 10 (133852244287610) false = box27686_4_gram344_left := by decide +kernel

private def box27686_4_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram344_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram344_right : Option (Grid 12) := box27686_4_gram344_rightRows.map Grid.ofRows
private theorem box27686_4_gram344_right_eq : splitChild? row27686Orientation.signs box27686_4_gram344_run0 0 0 1 10 (133852244287610) true = box27686_4_gram344_right := by decide +kernel

private def box27686_4_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram344_left.bind (run row27686Orientation.signs 32 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940974080a987a3a983a07380734351a3414031a490987080a987a380a3a983a073985354714351a370a9409573a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_4_gram345_run0 : Option (Grid 12) := box27686_4_gram345_run0Rows.map Grid.ofRows
private theorem box27686_4_gram345_run0_eq : (box27686_4_gram344_left.bind (run row27686Orientation.signs 32 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940974080a987a3a983a07380734351a3414031a490987080a987a380a3a983a073985354714351a370a9409573a07375a154a1a471a051a341)) = box27686_4_gram345_run0 := by decide +kernel

private def box27686_4_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram345_run0.bind (run row27686Orientation.signs 14 0xa983a341a490a940984080a984a7a09787a387938493a98390738073))).map Grid.toRows)
private def box27686_4_gram345_run32 : Option (Grid 12) := box27686_4_gram345_run32Rows.map Grid.ofRows
private theorem box27686_4_gram345_run32_eq : (box27686_4_gram345_run0.bind (run row27686Orientation.signs 14 0xa983a341a490a940984080a984a7a09787a387938493a98390738073)) = box27686_4_gram345_run32 := by decide +kernel

private theorem box27686_4_gram345_run : box27686_4_gram344_left.bind (run row27686Orientation.signs 46 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940974080a987a3a983a07380734351a3414031a490987080a987a380a3a983a073985354714351a370a9409573a07375a154a1a471a051a341) = box27686_4_gram345_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940974080a987a3a983a07380734351a3414031a490987080a987a380a3a983a073985354714351a370a9409573a07375a154a1a471a051a341 box27686_4_gram345_run0_eq (box27686_4_gram345_run32_eq)

def box27686_4_gram345 : Tree 12 := .close 46 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940974080a987a3a983a07380734351a3414031a490987080a987a380a3a983a073985354714351a370a9409573a07375a154a1a471a051a341
private theorem box27686_4_gram345_checked : box27686_4_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram344_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram345_run (by decide +kernel)

private def box27686_4_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram344_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a49080a3a9839870a940a37587a380a3a07375a1a051a341))).map Grid.toRows)
private def box27686_4_gram346_run0 : Option (Grid 12) := box27686_4_gram346_run0Rows.map Grid.ofRows
private theorem box27686_4_gram346_run0_eq : (box27686_4_gram344_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a49080a3a9839870a940a37587a380a3a07375a1a051a341)) = box27686_4_gram346_run0 := by decide +kernel

private theorem box27686_4_gram346_run : box27686_4_gram344_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a49080a3a9839870a940a37587a380a3a07375a1a051a341) = box27686_4_gram346_run0 :=
  box27686_4_gram346_run0_eq

def box27686_4_gram346 : Tree 12 := .close 15 0xa983a34198a0a49080a3a9839870a940a37587a380a3a07375a1a051a341
private theorem box27686_4_gram346_checked : box27686_4_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram344_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram346_run (by decide +kernel)

def box27686_4_gram344 : Tree 12 := .split 13 0x9073974090739740907397409574507375a1a471437175317031 1 10 (133852244287610) box27686_4_gram345 box27686_4_gram346
private theorem box27686_4_gram344_checked : box27686_4_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram343_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram344_run box27686_4_gram344_left_eq box27686_4_gram344_right_eq box27686_4_gram345_checked box27686_4_gram346_checked

private def box27686_4_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram343_right.bind (run row27686Orientation.signs 7 0x97409541507375a1437197417031))).map Grid.toRows)
private def box27686_4_gram347_run0 : Option (Grid 12) := box27686_4_gram347_run0Rows.map Grid.ofRows
private theorem box27686_4_gram347_run0_eq : (box27686_4_gram343_right.bind (run row27686Orientation.signs 7 0x97409541507375a1437197417031)) = box27686_4_gram347_run0 := by decide +kernel

private theorem box27686_4_gram347_run : box27686_4_gram343_right.bind (run row27686Orientation.signs 7 0x97409541507375a1437197417031) = box27686_4_gram347_run0 :=
  box27686_4_gram347_run0_eq

private def box27686_4_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram347_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram347_left : Option (Grid 12) := box27686_4_gram347_leftRows.map Grid.ofRows
private theorem box27686_4_gram347_left_eq : splitChild? row27686Orientation.signs box27686_4_gram347_run0 0 0 1 10 (133852244287610) false = box27686_4_gram347_left := by decide +kernel

private def box27686_4_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram347_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram347_right : Option (Grid 12) := box27686_4_gram347_rightRows.map Grid.ofRows
private theorem box27686_4_gram347_right_eq : splitChild? row27686Orientation.signs box27686_4_gram347_run0 0 0 1 10 (133852244287610) true = box27686_4_gram347_right := by decide +kernel

private def box27686_4_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram347_left.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_4_gram348_run0 : Option (Grid 12) := box27686_4_gram348_run0Rows.map Grid.ofRows
private theorem box27686_4_gram348_run0_eq : (box27686_4_gram347_left.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_4_gram348_run0 := by decide +kernel

private theorem box27686_4_gram348_run : box27686_4_gram347_left.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_4_gram348_run0 :=
  box27686_4_gram348_run0_eq

private def box27686_4_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram348_run0 0 0 3 7 (23158956529644) false).map Grid.toRows)
private def box27686_4_gram348_left : Option (Grid 12) := box27686_4_gram348_leftRows.map Grid.ofRows
private theorem box27686_4_gram348_left_eq : splitChild? row27686Orientation.signs box27686_4_gram348_run0 0 0 3 7 (23158956529644) false = box27686_4_gram348_left := by decide +kernel

private def box27686_4_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram348_run0 0 0 3 7 (23158956529644) true).map Grid.toRows)
private def box27686_4_gram348_right : Option (Grid 12) := box27686_4_gram348_rightRows.map Grid.ofRows
private theorem box27686_4_gram348_right_eq : splitChild? row27686Orientation.signs box27686_4_gram348_run0 0 0 3 7 (23158956529644) true = box27686_4_gram348_right := by decide +kernel

private def box27686_4_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram348_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a983a07380739871a341a49087a3a983a0739871a341a49087a3a9839173a07390739871a341a490a9409740a9839173907398714031974087a39173a0739073a37143717031))).map Grid.toRows)
private def box27686_4_gram349_run0 : Option (Grid 12) := box27686_4_gram349_run0Rows.map Grid.ofRows
private theorem box27686_4_gram349_run0_eq : (box27686_4_gram348_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a983a07380739871a341a49087a3a983a0739871a341a49087a3a9839173a07390739871a341a490a9409740a9839173907398714031974087a39173a0739073a37143717031)) = box27686_4_gram349_run0 := by decide +kernel

private def box27686_4_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram349_run0.bind (run row27686Orientation.signs 12 0x73a88793a341a490984084a787a387938493a983a0738073))).map Grid.toRows)
private def box27686_4_gram349_run32 : Option (Grid 12) := box27686_4_gram349_run32Rows.map Grid.ofRows
private theorem box27686_4_gram349_run32_eq : (box27686_4_gram349_run0.bind (run row27686Orientation.signs 12 0x73a88793a341a490984084a787a387938493a983a0738073)) = box27686_4_gram349_run32 := by decide +kernel

private theorem box27686_4_gram349_run : box27686_4_gram348_left.bind (run row27686Orientation.signs 44 0x73a88793a341a490984084a787a387938493a983a07380739871a341a49087a3a983a0739871a341a49087a3a9839173a07390739871a341a490a9409740a9839173907398714031974087a39173a0739073a37143717031) = box27686_4_gram349_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x73a88793a341a490984084a787a387938493a983a07380739871a341a49087a3a983a0739871a341a49087a3a9839173a07390739871a341a490a9409740a9839173907398714031974087a39173a0739073a37143717031 box27686_4_gram349_run0_eq (box27686_4_gram349_run32_eq)

def box27686_4_gram349 : Tree 12 := .close 44 0x73a88793a341a490984084a787a387938493a983a07380739871a341a49087a3a983a0739871a341a49087a3a9839173a07390739871a341a490a9409740a9839173907398714031974087a39173a0739073a37143717031
private theorem box27686_4_gram349_checked : box27686_4_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram348_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram349_run (by decide +kernel)

private def box27686_4_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram348_right.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a940a983a073907380739871974087a3a341403143717031))).map Grid.toRows)
private def box27686_4_gram350_run0 : Option (Grid 12) := box27686_4_gram350_run0Rows.map Grid.ofRows
private theorem box27686_4_gram350_run0_eq : (box27686_4_gram348_right.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a940a983a073907380739871974087a3a341403143717031)) = box27686_4_gram350_run0 := by decide +kernel

private theorem box27686_4_gram350_run : box27686_4_gram348_right.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a940a983a073907380739871974087a3a341403143717031) = box27686_4_gram350_run0 :=
  box27686_4_gram350_run0_eq

def box27686_4_gram350 : Tree 12 := .close 16 0xa983a34198a0a490a940a983a073907380739871974087a3a341403143717031
private theorem box27686_4_gram350_checked : box27686_4_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram348_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram350_run (by decide +kernel)

def box27686_4_gram348 : Tree 12 := .split 3 0xa341a471a051 3 7 (23158956529644) box27686_4_gram349 box27686_4_gram350
private theorem box27686_4_gram348_checked : box27686_4_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram347_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram348_run box27686_4_gram348_left_eq box27686_4_gram348_right_eq box27686_4_gram349_checked box27686_4_gram350_checked

private def box27686_4_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram347_right.bind (run row27686Orientation.signs 4 0xa34175a1a471a051))).map Grid.toRows)
private def box27686_4_gram351_run0 : Option (Grid 12) := box27686_4_gram351_run0Rows.map Grid.ofRows
private theorem box27686_4_gram351_run0_eq : (box27686_4_gram347_right.bind (run row27686Orientation.signs 4 0xa34175a1a471a051)) = box27686_4_gram351_run0 := by decide +kernel

private theorem box27686_4_gram351_run : box27686_4_gram347_right.bind (run row27686Orientation.signs 4 0xa34175a1a471a051) = box27686_4_gram351_run0 :=
  box27686_4_gram351_run0_eq

private def box27686_4_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram351_run0 0 0 3 7 (23158956529644) false).map Grid.toRows)
private def box27686_4_gram351_left : Option (Grid 12) := box27686_4_gram351_leftRows.map Grid.ofRows
private theorem box27686_4_gram351_left_eq : splitChild? row27686Orientation.signs box27686_4_gram351_run0 0 0 3 7 (23158956529644) false = box27686_4_gram351_left := by decide +kernel

private def box27686_4_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram351_run0 0 0 3 7 (23158956529644) true).map Grid.toRows)
private def box27686_4_gram351_right : Option (Grid 12) := box27686_4_gram351_rightRows.map Grid.ofRows
private theorem box27686_4_gram351_right_eq : splitChild? row27686Orientation.signs box27686_4_gram351_run0 0 0 3 7 (23158956529644) true = box27686_4_gram351_right := by decide +kernel

private def box27686_4_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram351_left.bind (run row27686Orientation.signs 10 0x974095739173907397408573403187a343717031))).map Grid.toRows)
private def box27686_4_gram352_run0 : Option (Grid 12) := box27686_4_gram352_run0Rows.map Grid.ofRows
private theorem box27686_4_gram352_run0_eq : (box27686_4_gram351_left.bind (run row27686Orientation.signs 10 0x974095739173907397408573403187a343717031)) = box27686_4_gram352_run0 := by decide +kernel

private theorem box27686_4_gram352_run : box27686_4_gram351_left.bind (run row27686Orientation.signs 10 0x974095739173907397408573403187a343717031) = box27686_4_gram352_run0 :=
  box27686_4_gram352_run0_eq

private def box27686_4_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram352_run0 0 0 1 7 (-122042372851239) false).map Grid.toRows)
private def box27686_4_gram352_left : Option (Grid 12) := box27686_4_gram352_leftRows.map Grid.ofRows
private theorem box27686_4_gram352_left_eq : splitChild? row27686Orientation.signs box27686_4_gram352_run0 0 0 1 7 (-122042372851239) false = box27686_4_gram352_left := by decide +kernel

private def box27686_4_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram352_run0 0 0 1 7 (-122042372851239) true).map Grid.toRows)
private def box27686_4_gram352_right : Option (Grid 12) := box27686_4_gram352_rightRows.map Grid.ofRows
private theorem box27686_4_gram352_right_eq : splitChild? row27686Orientation.signs box27686_4_gram352_run0 0 0 1 7 (-122042372851239) true = box27686_4_gram352_right := by decide +kernel

private def box27686_4_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram352_left.bind (run row27686Orientation.signs 22 0x73a88793a34198a0a490a9409840974084a58493a983a0739073807398538571a4715471a371537143717031))).map Grid.toRows)
private def box27686_4_gram353_run0 : Option (Grid 12) := box27686_4_gram353_run0Rows.map Grid.ofRows
private theorem box27686_4_gram353_run0_eq : (box27686_4_gram352_left.bind (run row27686Orientation.signs 22 0x73a88793a34198a0a490a9409840974084a58493a983a0739073807398538571a4715471a371537143717031)) = box27686_4_gram353_run0 := by decide +kernel

private theorem box27686_4_gram353_run : box27686_4_gram352_left.bind (run row27686Orientation.signs 22 0x73a88793a34198a0a490a9409840974084a58493a983a0739073807398538571a4715471a371537143717031) = box27686_4_gram353_run0 :=
  box27686_4_gram353_run0_eq

def box27686_4_gram353 : Tree 12 := .close 22 0x73a88793a34198a0a490a9409840974084a58493a983a0739073807398538571a4715471a371537143717031
private theorem box27686_4_gram353_checked : box27686_4_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram352_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram353_run (by decide +kernel)

private def box27686_4_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram352_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273a341a490b3a9b398b79497a3a983b783987352735371a34140313270a940984084a787a387938493a0739073807375a19871a471a37143717031))).map Grid.toRows)
private def box27686_4_gram354_run0 : Option (Grid 12) := box27686_4_gram354_run0Rows.map Grid.ofRows
private theorem box27686_4_gram354_run0_eq : (box27686_4_gram352_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273a341a490b3a9b398b79497a3a983b783987352735371a34140313270a940984084a787a387938493a0739073807375a19871a471a37143717031)) = box27686_4_gram354_run0 := by decide +kernel

private def box27686_4_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram354_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_4_gram354_run32 : Option (Grid 12) := box27686_4_gram354_run32Rows.map Grid.ofRows
private theorem box27686_4_gram354_run32_eq : (box27686_4_gram354_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_4_gram354_run32 := by decide +kernel

private theorem box27686_4_gram354_run : box27686_4_gram352_right.bind (run row27686Orientation.signs 33 0x52b6b2a3b573a273a341a490b3a9b398b79497a3a983b783987352735371a34140313270a940984084a787a387938493a0739073807375a19871a471a37143717031) = box27686_4_gram354_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3b573a273a341a490b3a9b398b79497a3a983b783987352735371a34140313270a940984084a787a387938493a0739073807375a19871a471a37143717031 box27686_4_gram354_run0_eq (box27686_4_gram354_run32_eq)

def box27686_4_gram354 : Tree 12 := .close 33 0x52b6b2a3b573a273a341a490b3a9b398b79497a3a983b783987352735371a34140313270a940984084a787a387938493a0739073807375a19871a471a37143717031
private theorem box27686_4_gram354_checked : box27686_4_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram352_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram354_run (by decide +kernel)

def box27686_4_gram352 : Tree 12 := .split 10 0x974095739173907397408573403187a343717031 1 7 (-122042372851239) box27686_4_gram353 box27686_4_gram354
private theorem box27686_4_gram352_checked : box27686_4_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram351_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram352_run box27686_4_gram352_left_eq box27686_4_gram352_right_eq box27686_4_gram353_checked box27686_4_gram354_checked

private def box27686_4_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram351_right.bind (run row27686Orientation.signs 17 0x8793984084a78793849390738790987097409073807387a3a3414031974043717031))).map Grid.toRows)
private def box27686_4_gram355_run0 : Option (Grid 12) := box27686_4_gram355_run0Rows.map Grid.ofRows
private theorem box27686_4_gram355_run0_eq : (box27686_4_gram351_right.bind (run row27686Orientation.signs 17 0x8793984084a78793849390738790987097409073807387a3a3414031974043717031)) = box27686_4_gram355_run0 := by decide +kernel

private theorem box27686_4_gram355_run : box27686_4_gram351_right.bind (run row27686Orientation.signs 17 0x8793984084a78793849390738790987097409073807387a3a3414031974043717031) = box27686_4_gram355_run0 :=
  box27686_4_gram355_run0_eq

private def box27686_4_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram355_run0 0 0 1 7 (-122042372851239) false).map Grid.toRows)
private def box27686_4_gram355_left : Option (Grid 12) := box27686_4_gram355_leftRows.map Grid.ofRows
private theorem box27686_4_gram355_left_eq : splitChild? row27686Orientation.signs box27686_4_gram355_run0 0 0 1 7 (-122042372851239) false = box27686_4_gram355_left := by decide +kernel

private def box27686_4_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram355_run0 0 0 1 7 (-122042372851239) true).map Grid.toRows)
private def box27686_4_gram355_right : Option (Grid 12) := box27686_4_gram355_rightRows.map Grid.ofRows
private theorem box27686_4_gram355_right_eq : splitChild? row27686Orientation.signs box27686_4_gram355_run0 0 0 1 7 (-122042372851239) true = box27686_4_gram355_right := by decide +kernel

private def box27686_4_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram355_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_4_gram356_run0 : Option (Grid 12) := box27686_4_gram356_run0Rows.map Grid.ofRows
private theorem box27686_4_gram356_run0_eq : (box27686_4_gram355_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_4_gram356_run0 := by decide +kernel

private theorem box27686_4_gram356_run : box27686_4_gram355_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_4_gram356_run0 :=
  box27686_4_gram356_run0_eq

def box27686_4_gram356 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_4_gram356_checked : box27686_4_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram355_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram356_run (by decide +kernel)

private def box27686_4_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram355_right.bind (run row27686Orientation.signs 15 0xa094a9839073a3414031a490a9409740a983a0739073a471a37143717031))).map Grid.toRows)
private def box27686_4_gram357_run0 : Option (Grid 12) := box27686_4_gram357_run0Rows.map Grid.ofRows
private theorem box27686_4_gram357_run0_eq : (box27686_4_gram355_right.bind (run row27686Orientation.signs 15 0xa094a9839073a3414031a490a9409740a983a0739073a471a37143717031)) = box27686_4_gram357_run0 := by decide +kernel

private theorem box27686_4_gram357_run : box27686_4_gram355_right.bind (run row27686Orientation.signs 15 0xa094a9839073a3414031a490a9409740a983a0739073a471a37143717031) = box27686_4_gram357_run0 :=
  box27686_4_gram357_run0_eq

def box27686_4_gram357 : Tree 12 := .close 15 0xa094a9839073a3414031a490a9409740a983a0739073a471a37143717031
private theorem box27686_4_gram357_checked : box27686_4_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram355_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram357_run (by decide +kernel)

def box27686_4_gram355 : Tree 12 := .split 17 0x8793984084a78793849390738790987097409073807387a3a3414031974043717031 1 7 (-122042372851239) box27686_4_gram356 box27686_4_gram357
private theorem box27686_4_gram355_checked : box27686_4_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram351_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram355_run box27686_4_gram355_left_eq box27686_4_gram355_right_eq box27686_4_gram356_checked box27686_4_gram357_checked

def box27686_4_gram351 : Tree 12 := .split 4 0xa34175a1a471a051 3 7 (23158956529644) box27686_4_gram352 box27686_4_gram355
private theorem box27686_4_gram351_checked : box27686_4_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram347_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram351_run box27686_4_gram351_left_eq box27686_4_gram351_right_eq box27686_4_gram352_checked box27686_4_gram355_checked

def box27686_4_gram347 : Tree 12 := .split 7 0x97409541507375a1437197417031 1 10 (133852244287610) box27686_4_gram348 box27686_4_gram351
private theorem box27686_4_gram347_checked : box27686_4_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram343_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram347_run box27686_4_gram347_left_eq box27686_4_gram347_right_eq box27686_4_gram348_checked box27686_4_gram351_checked

def box27686_4_gram343 : Tree 12 := .split 0 0x0 1 7 (-133852244287611) box27686_4_gram344 box27686_4_gram347
private theorem box27686_4_gram343_checked : box27686_4_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram342_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram343_run box27686_4_gram343_left_eq box27686_4_gram343_right_eq box27686_4_gram344_checked box27686_4_gram347_checked

private def box27686_4_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram342_right.bind (run row27686Orientation.signs 2 0x97417531))).map Grid.toRows)
private def box27686_4_gram358_run0 : Option (Grid 12) := box27686_4_gram358_run0Rows.map Grid.ofRows
private theorem box27686_4_gram358_run0_eq : (box27686_4_gram342_right.bind (run row27686Orientation.signs 2 0x97417531)) = box27686_4_gram358_run0 := by decide +kernel

private theorem box27686_4_gram358_run : box27686_4_gram342_right.bind (run row27686Orientation.signs 2 0x97417531) = box27686_4_gram358_run0 :=
  box27686_4_gram358_run0_eq

private def box27686_4_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram358_run0 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram358_left : Option (Grid 12) := box27686_4_gram358_leftRows.map Grid.ofRows
private theorem box27686_4_gram358_left_eq : splitChild? row27686Orientation.signs box27686_4_gram358_run0 0 0 1 7 (-133852244287611) false = box27686_4_gram358_left := by decide +kernel

private def box27686_4_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram358_run0 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram358_right : Option (Grid 12) := box27686_4_gram358_rightRows.map Grid.ofRows
private theorem box27686_4_gram358_right_eq : splitChild? row27686Orientation.signs box27686_4_gram358_run0 0 0 1 7 (-133852244287611) true = box27686_4_gram358_right := by decide +kernel

private def box27686_4_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram358_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_4_gram359_run0 : Option (Grid 12) := box27686_4_gram359_run0Rows.map Grid.ofRows
private theorem box27686_4_gram359_run0_eq : (box27686_4_gram358_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_4_gram359_run0 := by decide +kernel

private theorem box27686_4_gram359_run : box27686_4_gram358_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_4_gram359_run0 :=
  box27686_4_gram359_run0_eq

def box27686_4_gram359 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_4_gram359_checked : box27686_4_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram358_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram359_run (by decide +kernel)

private def box27686_4_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram358_right.bind (run row27686Orientation.signs 4 0x507375a143717031))).map Grid.toRows)
private def box27686_4_gram360_run0 : Option (Grid 12) := box27686_4_gram360_run0Rows.map Grid.ofRows
private theorem box27686_4_gram360_run0_eq : (box27686_4_gram358_right.bind (run row27686Orientation.signs 4 0x507375a143717031)) = box27686_4_gram360_run0 := by decide +kernel

private theorem box27686_4_gram360_run : box27686_4_gram358_right.bind (run row27686Orientation.signs 4 0x507375a143717031) = box27686_4_gram360_run0 :=
  box27686_4_gram360_run0_eq

private def box27686_4_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram360_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram360_left : Option (Grid 12) := box27686_4_gram360_leftRows.map Grid.ofRows
private theorem box27686_4_gram360_left_eq : splitChild? row27686Orientation.signs box27686_4_gram360_run0 0 0 1 10 (133852244287610) false = box27686_4_gram360_left := by decide +kernel

private def box27686_4_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram360_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram360_right : Option (Grid 12) := box27686_4_gram360_rightRows.map Grid.ofRows
private theorem box27686_4_gram360_right_eq : splitChild? row27686Orientation.signs box27686_4_gram360_run0 0 0 1 10 (133852244287610) true = box27686_4_gram360_right := by decide +kernel

private def box27686_4_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram360_left.bind (run row27686Orientation.signs 8 0x9740a3414031435175a154a1a471a051))).map Grid.toRows)
private def box27686_4_gram361_run0 : Option (Grid 12) := box27686_4_gram361_run0Rows.map Grid.ofRows
private theorem box27686_4_gram361_run0_eq : (box27686_4_gram360_left.bind (run row27686Orientation.signs 8 0x9740a3414031435175a154a1a471a051)) = box27686_4_gram361_run0 := by decide +kernel

private theorem box27686_4_gram361_run : box27686_4_gram360_left.bind (run row27686Orientation.signs 8 0x9740a3414031435175a154a1a471a051) = box27686_4_gram361_run0 :=
  box27686_4_gram361_run0_eq

private def box27686_4_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram361_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram361_left : Option (Grid 12) := box27686_4_gram361_leftRows.map Grid.ofRows
private theorem box27686_4_gram361_left_eq : splitChild? row27686Orientation.signs box27686_4_gram361_run0 0 0 3 7 (47365958713137) false = box27686_4_gram361_left := by decide +kernel

private def box27686_4_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram361_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram361_right : Option (Grid 12) := box27686_4_gram361_rightRows.map Grid.ofRows
private theorem box27686_4_gram361_right_eq : splitChild? row27686Orientation.signs box27686_4_gram361_run0 0 0 3 7 (47365958713137) true = box27686_4_gram361_right := by decide +kernel

private def box27686_4_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram361_left.bind (run row27686Orientation.signs 18 0xa983a34198a0a4909870a940a983a07390738073a3419870974087a38073a37143717031))).map Grid.toRows)
private def box27686_4_gram362_run0 : Option (Grid 12) := box27686_4_gram362_run0Rows.map Grid.ofRows
private theorem box27686_4_gram362_run0_eq : (box27686_4_gram361_left.bind (run row27686Orientation.signs 18 0xa983a34198a0a4909870a940a983a07390738073a3419870974087a38073a37143717031)) = box27686_4_gram362_run0 := by decide +kernel

private theorem box27686_4_gram362_run : box27686_4_gram361_left.bind (run row27686Orientation.signs 18 0xa983a34198a0a4909870a940a983a07390738073a3419870974087a38073a37143717031) = box27686_4_gram362_run0 :=
  box27686_4_gram362_run0_eq

def box27686_4_gram362 : Tree 12 := .close 18 0xa983a34198a0a4909870a940a983a07390738073a3419870974087a38073a37143717031
private theorem box27686_4_gram362_checked : box27686_4_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram361_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram362_run (by decide +kernel)

private def box27686_4_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram361_right.bind (run row27686Orientation.signs 16 0xa983a3419870a9409740a37587a3a0739073807353714371705175317031a370))).map Grid.toRows)
private def box27686_4_gram363_run0 : Option (Grid 12) := box27686_4_gram363_run0Rows.map Grid.ofRows
private theorem box27686_4_gram363_run0_eq : (box27686_4_gram361_right.bind (run row27686Orientation.signs 16 0xa983a3419870a9409740a37587a3a0739073807353714371705175317031a370)) = box27686_4_gram363_run0 := by decide +kernel

private theorem box27686_4_gram363_run : box27686_4_gram361_right.bind (run row27686Orientation.signs 16 0xa983a3419870a9409740a37587a3a0739073807353714371705175317031a370) = box27686_4_gram363_run0 :=
  box27686_4_gram363_run0_eq

def box27686_4_gram363 : Tree 12 := .close 16 0xa983a3419870a9409740a37587a3a0739073807353714371705175317031a370
private theorem box27686_4_gram363_checked : box27686_4_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram361_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram363_run (by decide +kernel)

def box27686_4_gram361 : Tree 12 := .split 8 0x9740a3414031435175a154a1a471a051 3 7 (47365958713137) box27686_4_gram362 box27686_4_gram363
private theorem box27686_4_gram361_checked : box27686_4_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram360_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram361_run box27686_4_gram361_left_eq box27686_4_gram361_right_eq box27686_4_gram362_checked box27686_4_gram363_checked

private def box27686_4_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram360_right.bind (run row27686Orientation.signs 18 0xa9839870a9409740a37587a375a380a3a0735371a3414031a375437575a154a1a471a051))).map Grid.toRows)
private def box27686_4_gram364_run0 : Option (Grid 12) := box27686_4_gram364_run0Rows.map Grid.ofRows
private theorem box27686_4_gram364_run0_eq : (box27686_4_gram360_right.bind (run row27686Orientation.signs 18 0xa9839870a9409740a37587a375a380a3a0735371a3414031a375437575a154a1a471a051)) = box27686_4_gram364_run0 := by decide +kernel

private theorem box27686_4_gram364_run : box27686_4_gram360_right.bind (run row27686Orientation.signs 18 0xa9839870a9409740a37587a375a380a3a0735371a3414031a375437575a154a1a471a051) = box27686_4_gram364_run0 :=
  box27686_4_gram364_run0_eq

def box27686_4_gram364 : Tree 12 := .close 18 0xa9839870a9409740a37587a375a380a3a0735371a3414031a375437575a154a1a471a051
private theorem box27686_4_gram364_checked : box27686_4_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram360_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram364_run (by decide +kernel)

def box27686_4_gram360 : Tree 12 := .split 4 0x507375a143717031 1 10 (133852244287610) box27686_4_gram361 box27686_4_gram364
private theorem box27686_4_gram360_checked : box27686_4_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram358_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram360_run box27686_4_gram360_left_eq box27686_4_gram360_right_eq box27686_4_gram361_checked box27686_4_gram364_checked

def box27686_4_gram358 : Tree 12 := .split 2 0x97417531 1 7 (-133852244287611) box27686_4_gram359 box27686_4_gram360
private theorem box27686_4_gram358_checked : box27686_4_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram342_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram358_run box27686_4_gram358_left_eq box27686_4_gram358_right_eq box27686_4_gram359_checked box27686_4_gram360_checked

def box27686_4_gram342 : Tree 12 := .split 4 0x4351a94154a1a471 3 7 (35262457621391) box27686_4_gram343 box27686_4_gram358
private theorem box27686_4_gram342_checked : box27686_4_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram340_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram342_run box27686_4_gram342_left_eq box27686_4_gram342_right_eq box27686_4_gram343_checked box27686_4_gram358_checked

def box27686_4_gram340 : Tree 12 := .split 0 0x0 1 7 (-157471987160356) box27686_4_gram341 box27686_4_gram342
private theorem box27686_4_gram340_checked : box27686_4_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram339_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram340_run box27686_4_gram340_left_eq box27686_4_gram340_right_eq box27686_4_gram341_checked box27686_4_gram342_checked

private def box27686_4_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram339_right.bind (run row27686Orientation.signs 2 0x75a3a351))).map Grid.toRows)
private def box27686_4_gram365_run0 : Option (Grid 12) := box27686_4_gram365_run0Rows.map Grid.ofRows
private theorem box27686_4_gram365_run0_eq : (box27686_4_gram339_right.bind (run row27686Orientation.signs 2 0x75a3a351)) = box27686_4_gram365_run0 := by decide +kernel

private theorem box27686_4_gram365_run : box27686_4_gram339_right.bind (run row27686Orientation.signs 2 0x75a3a351) = box27686_4_gram365_run0 :=
  box27686_4_gram365_run0_eq

private def box27686_4_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram365_run0 0 0 1 7 (-140729588109478) false).map Grid.toRows)
private def box27686_4_gram365_left : Option (Grid 12) := box27686_4_gram365_leftRows.map Grid.ofRows
private theorem box27686_4_gram365_left_eq : splitChild? row27686Orientation.signs box27686_4_gram365_run0 0 0 1 7 (-140729588109478) false = box27686_4_gram365_left := by decide +kernel

private def box27686_4_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram365_run0 0 0 1 7 (-140729588109478) true).map Grid.toRows)
private def box27686_4_gram365_right : Option (Grid 12) := box27686_4_gram365_rightRows.map Grid.ofRows
private theorem box27686_4_gram365_right_eq : splitChild? row27686Orientation.signs box27686_4_gram365_run0 0 0 1 7 (-140729588109478) true = box27686_4_gram365_right := by decide +kernel

private def box27686_4_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram365_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_4_gram366_run0 : Option (Grid 12) := box27686_4_gram366_run0Rows.map Grid.ofRows
private theorem box27686_4_gram366_run0_eq : (box27686_4_gram365_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_4_gram366_run0 := by decide +kernel

private theorem box27686_4_gram366_run : box27686_4_gram365_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_4_gram366_run0 :=
  box27686_4_gram366_run0_eq

def box27686_4_gram366 : Tree 12 := .close 1 0x7531
private theorem box27686_4_gram366_checked : box27686_4_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram365_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram366_run (by decide +kernel)

private def box27686_4_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram365_right.bind (run row27686Orientation.signs 6 0x97419173a9415073a4717031))).map Grid.toRows)
private def box27686_4_gram367_run0 : Option (Grid 12) := box27686_4_gram367_run0Rows.map Grid.ofRows
private theorem box27686_4_gram367_run0_eq : (box27686_4_gram365_right.bind (run row27686Orientation.signs 6 0x97419173a9415073a4717031)) = box27686_4_gram367_run0 := by decide +kernel

private theorem box27686_4_gram367_run : box27686_4_gram365_right.bind (run row27686Orientation.signs 6 0x97419173a9415073a4717031) = box27686_4_gram367_run0 :=
  box27686_4_gram367_run0_eq

private def box27686_4_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram367_run0 0 0 1 10 (181091730033100) false).map Grid.toRows)
private def box27686_4_gram367_left : Option (Grid 12) := box27686_4_gram367_leftRows.map Grid.ofRows
private theorem box27686_4_gram367_left_eq : splitChild? row27686Orientation.signs box27686_4_gram367_run0 0 0 1 10 (181091730033100) false = box27686_4_gram367_left := by decide +kernel

private def box27686_4_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram367_run0 0 0 1 10 (181091730033100) true).map Grid.toRows)
private def box27686_4_gram367_right : Option (Grid 12) := box27686_4_gram367_rightRows.map Grid.ofRows
private theorem box27686_4_gram367_right_eq : splitChild? row27686Orientation.signs box27686_4_gram367_run0 0 0 1 10 (181091730033100) true = box27686_4_gram367_right := by decide +kernel

private def box27686_4_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram367_left.bind (run row27686Orientation.signs 8 0x75a3a3517351a0515031a47153719230))).map Grid.toRows)
private def box27686_4_gram368_run0 : Option (Grid 12) := box27686_4_gram368_run0Rows.map Grid.ofRows
private theorem box27686_4_gram368_run0_eq : (box27686_4_gram367_left.bind (run row27686Orientation.signs 8 0x75a3a3517351a0515031a47153719230)) = box27686_4_gram368_run0 := by decide +kernel

private theorem box27686_4_gram368_run : box27686_4_gram367_left.bind (run row27686Orientation.signs 8 0x75a3a3517351a0515031a47153719230) = box27686_4_gram368_run0 :=
  box27686_4_gram368_run0_eq

private def box27686_4_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram368_run0 0 0 3 7 (29988796523022) false).map Grid.toRows)
private def box27686_4_gram368_left : Option (Grid 12) := box27686_4_gram368_leftRows.map Grid.ofRows
private theorem box27686_4_gram368_left_eq : splitChild? row27686Orientation.signs box27686_4_gram368_run0 0 0 3 7 (29988796523022) false = box27686_4_gram368_left := by decide +kernel

private def box27686_4_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram368_run0 0 0 3 7 (29988796523022) true).map Grid.toRows)
private def box27686_4_gram368_right : Option (Grid 12) := box27686_4_gram368_rightRows.map Grid.ofRows
private theorem box27686_4_gram368_right_eq : splitChild? row27686Orientation.signs box27686_4_gram368_run0 0 0 3 7 (29988796523022) true = box27686_4_gram368_right := by decide +kernel

private def box27686_4_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram368_left.bind (run row27686Orientation.signs 32 0x84a78793984084a787938493984084a78793984084934031984084a7437587a375a38493a351984084938073547153719840974084a7437587a375a370a384938073a3514031437598a387a3547153717031a940))).map Grid.toRows)
private def box27686_4_gram369_run0 : Option (Grid 12) := box27686_4_gram369_run0Rows.map Grid.ofRows
private theorem box27686_4_gram369_run0_eq : (box27686_4_gram368_left.bind (run row27686Orientation.signs 32 0x84a78793984084a787938493984084a78793984084934031984084a7437587a375a38493a351984084938073547153719840974084a7437587a375a370a384938073a3514031437598a387a3547153717031a940)) = box27686_4_gram369_run0 := by decide +kernel

private def box27686_4_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram369_run0.bind (run row27686Orientation.signs 10 0x84a78793984084a787938493984084a787939840))).map Grid.toRows)
private def box27686_4_gram369_run32 : Option (Grid 12) := box27686_4_gram369_run32Rows.map Grid.ofRows
private theorem box27686_4_gram369_run32_eq : (box27686_4_gram369_run0.bind (run row27686Orientation.signs 10 0x84a78793984084a787938493984084a787939840)) = box27686_4_gram369_run32 := by decide +kernel

private theorem box27686_4_gram369_run : box27686_4_gram368_left.bind (run row27686Orientation.signs 42 0x84a78793984084a787938493984084a78793984084934031984084a7437587a375a38493a351984084938073547153719840974084a7437587a375a370a384938073a3514031437598a387a3547153717031a940) = box27686_4_gram369_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x84a78793984084a787938493984084a78793984084934031984084a7437587a375a38493a351984084938073547153719840974084a7437587a375a370a384938073a3514031437598a387a3547153717031a940 box27686_4_gram369_run0_eq (box27686_4_gram369_run32_eq)

private def box27686_4_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram369_run32 0 0 1 7 (-125481044762172) false).map Grid.toRows)
private def box27686_4_gram369_left : Option (Grid 12) := box27686_4_gram369_leftRows.map Grid.ofRows
private theorem box27686_4_gram369_left_eq : splitChild? row27686Orientation.signs box27686_4_gram369_run32 0 0 1 7 (-125481044762172) false = box27686_4_gram369_left := by decide +kernel

private def box27686_4_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram369_run32 0 0 1 7 (-125481044762172) true).map Grid.toRows)
private def box27686_4_gram369_right : Option (Grid 12) := box27686_4_gram369_rightRows.map Grid.ofRows
private theorem box27686_4_gram369_right_eq : splitChild? row27686Orientation.signs box27686_4_gram369_run32 0 0 1 7 (-125481044762172) true = box27686_4_gram369_right := by decide +kernel

private def box27686_4_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram369_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531))).map Grid.toRows)
private def box27686_4_gram370_run0 : Option (Grid 12) := box27686_4_gram370_run0Rows.map Grid.ofRows
private theorem box27686_4_gram370_run0_eq : (box27686_4_gram369_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531)) = box27686_4_gram370_run0 := by decide +kernel

private theorem box27686_4_gram370_run : box27686_4_gram369_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531) = box27686_4_gram370_run0 :=
  box27686_4_gram370_run0_eq

def box27686_4_gram370 : Tree 12 := .close 5 0xa751753171a5a1757531
private theorem box27686_4_gram370_checked : box27686_4_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram369_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram370_run (by decide +kernel)

private def box27686_4_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram369_right.bind (run row27686Orientation.signs 32 0xa27332a0a273a35132a0a273537132a075a3a273a35132a0a273537187a375a3a351917390735371974075a387939073a3414031327098409740a471847143717031))).map Grid.toRows)
private def box27686_4_gram371_run0 : Option (Grid 12) := box27686_4_gram371_run0Rows.map Grid.ofRows
private theorem box27686_4_gram371_run0_eq : (box27686_4_gram369_right.bind (run row27686Orientation.signs 32 0xa27332a0a273a35132a0a273537132a075a3a273a35132a0a273537187a375a3a351917390735371974075a387939073a3414031327098409740a471847143717031)) = box27686_4_gram371_run0 := by decide +kernel

private def box27686_4_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram371_run0.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
private def box27686_4_gram371_run32 : Option (Grid 12) := box27686_4_gram371_run32Rows.map Grid.ofRows
private theorem box27686_4_gram371_run32_eq : (box27686_4_gram371_run0.bind (run row27686Orientation.signs 1 0xa273)) = box27686_4_gram371_run32 := by decide +kernel

private theorem box27686_4_gram371_run : box27686_4_gram369_right.bind (run row27686Orientation.signs 33 0xa27332a0a273a35132a0a273537132a075a3a273a35132a0a273537187a375a3a351917390735371974075a387939073a3414031327098409740a471847143717031) = box27686_4_gram371_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa27332a0a273a35132a0a273537132a075a3a273a35132a0a273537187a375a3a351917390735371974075a387939073a3414031327098409740a471847143717031 box27686_4_gram371_run0_eq (box27686_4_gram371_run32_eq)

private def box27686_4_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram371_run32 0 0 1 10 (169281858596727) false).map Grid.toRows)
private def box27686_4_gram371_left : Option (Grid 12) := box27686_4_gram371_leftRows.map Grid.ofRows
private theorem box27686_4_gram371_left_eq : splitChild? row27686Orientation.signs box27686_4_gram371_run32 0 0 1 10 (169281858596727) false = box27686_4_gram371_left := by decide +kernel

private def box27686_4_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram371_run32 0 0 1 10 (169281858596727) true).map Grid.toRows)
private def box27686_4_gram371_right : Option (Grid 12) := box27686_4_gram371_rightRows.map Grid.ofRows
private theorem box27686_4_gram371_right_eq : splitChild? row27686Orientation.signs box27686_4_gram371_run32 0 0 1 10 (169281858596727) true = box27686_4_gram371_right := by decide +kernel

private def box27686_4_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram371_left.bind (run row27686Orientation.signs 32 0x76a3a6937693967376927691967163717621632192a032a096b861a5a273217376a2a651a621862132a061a5a27382732173a62132a0a94061a59873a27321736372a0515031a62132a087a3a983a27321735371a34132a061a5a27375a1a471a051a34132a0))).map Grid.toRows)
private def box27686_4_gram372_run0 : Option (Grid 12) := box27686_4_gram372_run0Rows.map Grid.ofRows
private theorem box27686_4_gram372_run0_eq : (box27686_4_gram371_left.bind (run row27686Orientation.signs 32 0x76a3a6937693967376927691967163717621632192a032a096b861a5a273217376a2a651a621862132a061a5a27382732173a62132a0a94061a59873a27321736372a0515031a62132a087a3a983a27321735371a34132a061a5a27375a1a471a051a34132a0)) = box27686_4_gram372_run0 := by decide +kernel

private def box27686_4_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram372_run0.bind (run row27686Orientation.signs 19 0x76a3a6937693967376927691967163717621632192a032a096b861a5a273217376a2a651a621))).map Grid.toRows)
private def box27686_4_gram372_run32 : Option (Grid 12) := box27686_4_gram372_run32Rows.map Grid.ofRows
private theorem box27686_4_gram372_run32_eq : (box27686_4_gram372_run0.bind (run row27686Orientation.signs 19 0x76a3a6937693967376927691967163717621632192a032a096b861a5a273217376a2a651a621)) = box27686_4_gram372_run32 := by decide +kernel

private theorem box27686_4_gram372_run : box27686_4_gram371_left.bind (run row27686Orientation.signs 51 0x76a3a6937693967376927691967163717621632192a032a096b861a5a273217376a2a651a621862132a061a5a27382732173a62132a0a94061a59873a27321736372a0515031a62132a087a3a983a27321735371a34132a061a5a27375a1a471a051a34132a0) = box27686_4_gram372_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x76a3a6937693967376927691967163717621632192a032a096b861a5a273217376a2a651a621862132a061a5a27382732173a62132a0a94061a59873a27321736372a0515031a62132a087a3a983a27321735371a34132a061a5a27375a1a471a051a34132a0 box27686_4_gram372_run0_eq (box27686_4_gram372_run32_eq)

def box27686_4_gram372 : Tree 12 := .close 51 0x76a3a6937693967376927691967163717621632192a032a096b861a5a273217376a2a651a621862132a061a5a27382732173a62132a0a94061a59873a27321736372a0515031a62132a087a3a983a27321735371a34132a061a5a27375a1a471a051a34132a0
private theorem box27686_4_gram372_checked : box27686_4_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram371_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram372_run (by decide +kernel)

private def box27686_4_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram371_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273a35132a0b7a8b3988793ba83b7839873a273537132a09740b39887a375a370a39873a273a351a051))).map Grid.toRows)
private def box27686_4_gram373_run0 : Option (Grid 12) := box27686_4_gram373_run0Rows.map Grid.ofRows
private theorem box27686_4_gram373_run0_eq : (box27686_4_gram371_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273a35132a0b7a8b3988793ba83b7839873a273537132a09740b39887a375a370a39873a273a351a051)) = box27686_4_gram373_run0 := by decide +kernel

private theorem box27686_4_gram373_run : box27686_4_gram371_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273a35132a0b7a8b3988793ba83b7839873a273537132a09740b39887a375a370a39873a273a351a051) = box27686_4_gram373_run0 :=
  box27686_4_gram373_run0_eq

def box27686_4_gram373 : Tree 12 := .close 25 0x52b6b2a3b573a2735273a35132a0b7a8b3988793ba83b7839873a273537132a09740b39887a375a370a39873a273a351a051
private theorem box27686_4_gram373_checked : box27686_4_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram371_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram373_run (by decide +kernel)

def box27686_4_gram371 : Tree 12 := .split 33 0xa27332a0a273a35132a0a273537132a075a3a273a35132a0a273537187a375a3a351917390735371974075a387939073a3414031327098409740a471847143717031 1 10 (169281858596727) box27686_4_gram372 box27686_4_gram373
private theorem box27686_4_gram371_checked : box27686_4_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram369_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram371_run box27686_4_gram371_left_eq box27686_4_gram371_right_eq box27686_4_gram372_checked box27686_4_gram373_checked

def box27686_4_gram369 : Tree 12 := .split 42 0x84a78793984084a787938493984084a78793984084934031984084a7437587a375a38493a351984084938073547153719840974084a7437587a375a370a384938073a3514031437598a387a3547153717031a940 1 7 (-125481044762172) box27686_4_gram370 box27686_4_gram371
private theorem box27686_4_gram369_checked : box27686_4_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram368_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram369_run box27686_4_gram369_left_eq box27686_4_gram369_right_eq box27686_4_gram370_checked box27686_4_gram371_checked

private def box27686_4_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram368_right.bind (run row27686Orientation.signs 12 0xa7535371a3517351753171a5a375a17575a3537173517531))).map Grid.toRows)
private def box27686_4_gram374_run0 : Option (Grid 12) := box27686_4_gram374_run0Rows.map Grid.ofRows
private theorem box27686_4_gram374_run0_eq : (box27686_4_gram368_right.bind (run row27686Orientation.signs 12 0xa7535371a3517351753171a5a375a17575a3537173517531)) = box27686_4_gram374_run0 := by decide +kernel

private theorem box27686_4_gram374_run : box27686_4_gram368_right.bind (run row27686Orientation.signs 12 0xa7535371a3517351753171a5a375a17575a3537173517531) = box27686_4_gram374_run0 :=
  box27686_4_gram374_run0_eq

def box27686_4_gram374 : Tree 12 := .close 12 0xa7535371a3517351753171a5a375a17575a3537173517531
private theorem box27686_4_gram374_checked : box27686_4_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram368_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram374_run (by decide +kernel)

def box27686_4_gram368 : Tree 12 := .split 8 0x75a3a3517351a0515031a47153719230 3 7 (29988796523022) box27686_4_gram369 box27686_4_gram374
private theorem box27686_4_gram368_checked : box27686_4_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram367_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram368_run box27686_4_gram368_left_eq box27686_4_gram368_right_eq box27686_4_gram369_checked box27686_4_gram374_checked

private def box27686_4_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram367_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_4_gram375_run0 : Option (Grid 12) := box27686_4_gram375_run0Rows.map Grid.ofRows
private theorem box27686_4_gram375_run0_eq : (box27686_4_gram367_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_4_gram375_run0 := by decide +kernel

private theorem box27686_4_gram375_run : box27686_4_gram367_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_4_gram375_run0 :=
  box27686_4_gram375_run0_eq

def box27686_4_gram375 : Tree 12 := .close 1 0xa531
private theorem box27686_4_gram375_checked : box27686_4_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram367_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram375_run (by decide +kernel)

def box27686_4_gram367 : Tree 12 := .split 6 0x97419173a9415073a4717031 1 10 (181091730033100) box27686_4_gram368 box27686_4_gram375
private theorem box27686_4_gram367_checked : box27686_4_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram365_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram367_run box27686_4_gram367_left_eq box27686_4_gram367_right_eq box27686_4_gram368_checked box27686_4_gram375_checked

def box27686_4_gram365 : Tree 12 := .split 2 0x75a3a351 1 7 (-140729588109478) box27686_4_gram366 box27686_4_gram367
private theorem box27686_4_gram365_checked : box27686_4_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram339_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram365_run box27686_4_gram365_left_eq box27686_4_gram365_right_eq box27686_4_gram366_checked box27686_4_gram367_checked

def box27686_4_gram339 : Tree 12 := .split 0 0x0 1 10 (157471987160355) box27686_4_gram340 box27686_4_gram365
private theorem box27686_4_gram339_checked : box27686_4_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram338_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram339_run box27686_4_gram339_left_eq box27686_4_gram339_right_eq box27686_4_gram340_checked box27686_4_gram365_checked

private def box27686_4_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram338_right.bind (run row27686Orientation.signs 9 0x71a5a175713232717531321071a521737531))).map Grid.toRows)
private def box27686_4_gram376_run0 : Option (Grid 12) := box27686_4_gram376_run0Rows.map Grid.ofRows
private theorem box27686_4_gram376_run0_eq : (box27686_4_gram338_right.bind (run row27686Orientation.signs 9 0x71a5a175713232717531321071a521737531)) = box27686_4_gram376_run0 := by decide +kernel

private theorem box27686_4_gram376_run : box27686_4_gram338_right.bind (run row27686Orientation.signs 9 0x71a5a175713232717531321071a521737531) = box27686_4_gram376_run0 :=
  box27686_4_gram376_run0_eq

def box27686_4_gram376 : Tree 12 := .close 9 0x71a5a175713232717531321071a521737531
private theorem box27686_4_gram376_checked : box27686_4_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram338_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram376_run (by decide +kernel)

def box27686_4_gram338 : Tree 12 := .split 0 0x0 3 7 (59469459804884) box27686_4_gram339 box27686_4_gram376
theorem box27686_4_gram338_checked : box27686_4_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram294_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram338_run box27686_4_gram338_left_eq box27686_4_gram338_right_eq box27686_4_gram339_checked box27686_4_gram376_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
