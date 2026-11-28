module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram338_run : box27686_3_gram296_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram296_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram296_right

private def box27686_3_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram296_right 0 0 3 7 (59123870560233) false).map Grid.toRows)
private def box27686_3_gram338_left : Option (Grid 12) := box27686_3_gram338_leftRows.map Grid.ofRows
private theorem box27686_3_gram338_left_eq : splitChild? row27686Orientation.signs box27686_3_gram296_right 0 0 3 7 (59123870560233) false = box27686_3_gram338_left := by decide +kernel

private def box27686_3_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram296_right 0 0 3 7 (59123870560233) true).map Grid.toRows)
private def box27686_3_gram338_right : Option (Grid 12) := box27686_3_gram338_rightRows.map Grid.ofRows
private theorem box27686_3_gram338_right_eq : splitChild? row27686Orientation.signs box27686_3_gram296_right 0 0 3 7 (59123870560233) true = box27686_3_gram338_right := by decide +kernel

private theorem box27686_3_gram339_run : box27686_3_gram338_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram338_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram338_left

private def box27686_3_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram338_left 0 0 1 10 (157199288622896) false).map Grid.toRows)
private def box27686_3_gram339_left : Option (Grid 12) := box27686_3_gram339_leftRows.map Grid.ofRows
private theorem box27686_3_gram339_left_eq : splitChild? row27686Orientation.signs box27686_3_gram338_left 0 0 1 10 (157199288622896) false = box27686_3_gram339_left := by decide +kernel

private def box27686_3_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram338_left 0 0 1 10 (157199288622896) true).map Grid.toRows)
private def box27686_3_gram339_right : Option (Grid 12) := box27686_3_gram339_rightRows.map Grid.ofRows
private theorem box27686_3_gram339_right_eq : splitChild? row27686Orientation.signs box27686_3_gram338_left 0 0 1 10 (157199288622896) true = box27686_3_gram339_right := by decide +kernel

private theorem box27686_3_gram340_run : box27686_3_gram339_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram339_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram339_left

private def box27686_3_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram339_left 0 0 1 7 (-157199288622897) false).map Grid.toRows)
private def box27686_3_gram340_left : Option (Grid 12) := box27686_3_gram340_leftRows.map Grid.ofRows
private theorem box27686_3_gram340_left_eq : splitChild? row27686Orientation.signs box27686_3_gram339_left 0 0 1 7 (-157199288622897) false = box27686_3_gram340_left := by decide +kernel

private def box27686_3_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram339_left 0 0 1 7 (-157199288622897) true).map Grid.toRows)
private def box27686_3_gram340_right : Option (Grid 12) := box27686_3_gram340_rightRows.map Grid.ofRows
private theorem box27686_3_gram340_right_eq : splitChild? row27686Orientation.signs box27686_3_gram339_left 0 0 1 7 (-157199288622897) true = box27686_3_gram340_right := by decide +kernel

private def box27686_3_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram340_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_3_gram341_run0 : Option (Grid 12) := box27686_3_gram341_run0Rows.map Grid.ofRows
private theorem box27686_3_gram341_run0_eq : (box27686_3_gram340_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_3_gram341_run0 := by decide +kernel

private theorem box27686_3_gram341_run : box27686_3_gram340_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_3_gram341_run0 :=
  box27686_3_gram341_run0_eq

def box27686_3_gram341 : Tree 12 := .close 2 0x31203271
private theorem box27686_3_gram341_checked : box27686_3_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram340_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram341_run (by decide +kernel)

private def box27686_3_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram340_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
private def box27686_3_gram342_run0 : Option (Grid 12) := box27686_3_gram342_run0Rows.map Grid.ofRows
private theorem box27686_3_gram342_run0_eq : (box27686_3_gram340_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_3_gram342_run0 := by decide +kernel

private theorem box27686_3_gram342_run : box27686_3_gram340_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_3_gram342_run0 :=
  box27686_3_gram342_run0_eq

private def box27686_3_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram342_run0 0 0 3 7 (34890056494875) false).map Grid.toRows)
private def box27686_3_gram342_left : Option (Grid 12) := box27686_3_gram342_leftRows.map Grid.ofRows
private theorem box27686_3_gram342_left_eq : splitChild? row27686Orientation.signs box27686_3_gram342_run0 0 0 3 7 (34890056494875) false = box27686_3_gram342_left := by decide +kernel

private def box27686_3_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram342_run0 0 0 3 7 (34890056494875) true).map Grid.toRows)
private def box27686_3_gram342_right : Option (Grid 12) := box27686_3_gram342_rightRows.map Grid.ofRows
private theorem box27686_3_gram342_right_eq : splitChild? row27686Orientation.signs box27686_3_gram342_run0 0 0 3 7 (34890056494875) true = box27686_3_gram342_right := by decide +kernel

private theorem box27686_3_gram343_run : box27686_3_gram342_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram342_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram342_left

private def box27686_3_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram342_left 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram343_left : Option (Grid 12) := box27686_3_gram343_leftRows.map Grid.ofRows
private theorem box27686_3_gram343_left_eq : splitChild? row27686Orientation.signs box27686_3_gram342_left 0 0 1 7 (-133535555458156) false = box27686_3_gram343_left := by decide +kernel

private def box27686_3_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram342_left 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram343_right : Option (Grid 12) := box27686_3_gram343_rightRows.map Grid.ofRows
private theorem box27686_3_gram343_right_eq : splitChild? row27686Orientation.signs box27686_3_gram342_left 0 0 1 7 (-133535555458156) true = box27686_3_gram343_right := by decide +kernel

private def box27686_3_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram343_left.bind (run row27686Orientation.signs 11 0x9740907397404031437143759574507375a175317031))).map Grid.toRows)
private def box27686_3_gram344_run0 : Option (Grid 12) := box27686_3_gram344_run0Rows.map Grid.ofRows
private theorem box27686_3_gram344_run0_eq : (box27686_3_gram343_left.bind (run row27686Orientation.signs 11 0x9740907397404031437143759574507375a175317031)) = box27686_3_gram344_run0 := by decide +kernel

private theorem box27686_3_gram344_run : box27686_3_gram343_left.bind (run row27686Orientation.signs 11 0x9740907397404031437143759574507375a175317031) = box27686_3_gram344_run0 :=
  box27686_3_gram344_run0_eq

private def box27686_3_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram344_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram344_left : Option (Grid 12) := box27686_3_gram344_leftRows.map Grid.ofRows
private theorem box27686_3_gram344_left_eq : splitChild? row27686Orientation.signs box27686_3_gram344_run0 0 0 1 10 (133535555458154) false = box27686_3_gram344_left := by decide +kernel

private def box27686_3_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram344_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram344_right : Option (Grid 12) := box27686_3_gram344_rightRows.map Grid.ofRows
private theorem box27686_3_gram344_right_eq : splitChild? row27686Orientation.signs box27686_3_gram344_run0 0 0 1 10 (133535555458154) true = box27686_3_gram344_right := by decide +kernel

private def box27686_3_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram344_left.bind (run row27686Orientation.signs 32 0xa983a341a490a940984080a984a7a09787a387938493a98380734351a341a490987080a987a3a983807354a1a341a490a94087a3a983a0739853a370957375a1a471a051a341))).map Grid.toRows)
private def box27686_3_gram345_run0 : Option (Grid 12) := box27686_3_gram345_run0Rows.map Grid.ofRows
private theorem box27686_3_gram345_run0_eq : (box27686_3_gram344_left.bind (run row27686Orientation.signs 32 0xa983a341a490a940984080a984a7a09787a387938493a98380734351a341a490987080a987a3a983807354a1a341a490a94087a3a983a0739853a370957375a1a471a051a341)) = box27686_3_gram345_run0 := by decide +kernel

private def box27686_3_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram345_run0.bind (run row27686Orientation.signs 3 0xa983a341a490))).map Grid.toRows)
private def box27686_3_gram345_run32 : Option (Grid 12) := box27686_3_gram345_run32Rows.map Grid.ofRows
private theorem box27686_3_gram345_run32_eq : (box27686_3_gram345_run0.bind (run row27686Orientation.signs 3 0xa983a341a490)) = box27686_3_gram345_run32 := by decide +kernel

private theorem box27686_3_gram345_run : box27686_3_gram344_left.bind (run row27686Orientation.signs 35 0xa983a341a490a940984080a984a7a09787a387938493a98380734351a341a490987080a987a3a983807354a1a341a490a94087a3a983a0739853a370957375a1a471a051a341) = box27686_3_gram345_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa983a341a490a940984080a984a7a09787a387938493a98380734351a341a490987080a987a3a983807354a1a341a490a94087a3a983a0739853a370957375a1a471a051a341 box27686_3_gram345_run0_eq (box27686_3_gram345_run32_eq)

def box27686_3_gram345 : Tree 12 := .close 35 0xa983a341a490a940984080a984a7a09787a387938493a98380734351a341a490987080a987a3a983807354a1a341a490a94087a3a983a0739853a370957375a1a471a051a341
private theorem box27686_3_gram345_checked : box27686_3_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram344_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram345_run (by decide +kernel)

private def box27686_3_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram344_right.bind (run row27686Orientation.signs 13 0xa983a3419870a94087a380a3a375a07375a1a471a451a051a341))).map Grid.toRows)
private def box27686_3_gram346_run0 : Option (Grid 12) := box27686_3_gram346_run0Rows.map Grid.ofRows
private theorem box27686_3_gram346_run0_eq : (box27686_3_gram344_right.bind (run row27686Orientation.signs 13 0xa983a3419870a94087a380a3a375a07375a1a471a451a051a341)) = box27686_3_gram346_run0 := by decide +kernel

private theorem box27686_3_gram346_run : box27686_3_gram344_right.bind (run row27686Orientation.signs 13 0xa983a3419870a94087a380a3a375a07375a1a471a451a051a341) = box27686_3_gram346_run0 :=
  box27686_3_gram346_run0_eq

def box27686_3_gram346 : Tree 12 := .close 13 0xa983a3419870a94087a380a3a375a07375a1a471a451a051a341
private theorem box27686_3_gram346_checked : box27686_3_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram344_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram346_run (by decide +kernel)

def box27686_3_gram344 : Tree 12 := .split 11 0x9740907397404031437143759574507375a175317031 1 10 (133535555458154) box27686_3_gram345 box27686_3_gram346
private theorem box27686_3_gram344_checked : box27686_3_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram343_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram344_run box27686_3_gram344_left_eq box27686_3_gram344_right_eq box27686_3_gram345_checked box27686_3_gram346_checked

private def box27686_3_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram343_right.bind (run row27686Orientation.signs 7 0x97409541507375a1437197417031))).map Grid.toRows)
private def box27686_3_gram347_run0 : Option (Grid 12) := box27686_3_gram347_run0Rows.map Grid.ofRows
private theorem box27686_3_gram347_run0_eq : (box27686_3_gram343_right.bind (run row27686Orientation.signs 7 0x97409541507375a1437197417031)) = box27686_3_gram347_run0 := by decide +kernel

private theorem box27686_3_gram347_run : box27686_3_gram343_right.bind (run row27686Orientation.signs 7 0x97409541507375a1437197417031) = box27686_3_gram347_run0 :=
  box27686_3_gram347_run0_eq

private def box27686_3_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram347_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram347_left : Option (Grid 12) := box27686_3_gram347_leftRows.map Grid.ofRows
private theorem box27686_3_gram347_left_eq : splitChild? row27686Orientation.signs box27686_3_gram347_run0 0 0 1 10 (133535555458154) false = box27686_3_gram347_left := by decide +kernel

private def box27686_3_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram347_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram347_right : Option (Grid 12) := box27686_3_gram347_rightRows.map Grid.ofRows
private theorem box27686_3_gram347_right_eq : splitChild? row27686Orientation.signs box27686_3_gram347_run0 0 0 1 10 (133535555458154) true = box27686_3_gram347_right := by decide +kernel

private def box27686_3_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram347_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_3_gram348_run0 : Option (Grid 12) := box27686_3_gram348_run0Rows.map Grid.ofRows
private theorem box27686_3_gram348_run0_eq : (box27686_3_gram347_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_3_gram348_run0 := by decide +kernel

private theorem box27686_3_gram348_run : box27686_3_gram347_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_3_gram348_run0 :=
  box27686_3_gram348_run0_eq

private def box27686_3_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram348_run0 0 0 3 7 (22773149462196) false).map Grid.toRows)
private def box27686_3_gram348_left : Option (Grid 12) := box27686_3_gram348_leftRows.map Grid.ofRows
private theorem box27686_3_gram348_left_eq : splitChild? row27686Orientation.signs box27686_3_gram348_run0 0 0 3 7 (22773149462196) false = box27686_3_gram348_left := by decide +kernel

private def box27686_3_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram348_run0 0 0 3 7 (22773149462196) true).map Grid.toRows)
private def box27686_3_gram348_right : Option (Grid 12) := box27686_3_gram348_rightRows.map Grid.ofRows
private theorem box27686_3_gram348_right_eq : splitChild? row27686Orientation.signs box27686_3_gram348_run0 0 0 3 7 (22773149462196) true = box27686_3_gram348_right := by decide +kernel

private def box27686_3_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram348_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a983a07380739871a341a49087a3a9839173a07390739871a341a490a9409740a9839173907398714031974087a39173a073a37143717031))).map Grid.toRows)
private def box27686_3_gram349_run0 : Option (Grid 12) := box27686_3_gram349_run0Rows.map Grid.ofRows
private theorem box27686_3_gram349_run0_eq : (box27686_3_gram348_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a983a07380739871a341a49087a3a9839173a07390739871a341a490a9409740a9839173907398714031974087a39173a073a37143717031)) = box27686_3_gram349_run0 := by decide +kernel

private def box27686_3_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram349_run0.bind (run row27686Orientation.signs 5 0x73a88793a341a4909840))).map Grid.toRows)
private def box27686_3_gram349_run32 : Option (Grid 12) := box27686_3_gram349_run32Rows.map Grid.ofRows
private theorem box27686_3_gram349_run32_eq : (box27686_3_gram349_run0.bind (run row27686Orientation.signs 5 0x73a88793a341a4909840)) = box27686_3_gram349_run32 := by decide +kernel

private theorem box27686_3_gram349_run : box27686_3_gram348_left.bind (run row27686Orientation.signs 37 0x73a88793a341a490984084a787a387938493a983a07380739871a341a49087a3a9839173a07390739871a341a490a9409740a9839173907398714031974087a39173a073a37143717031) = box27686_3_gram349_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x73a88793a341a490984084a787a387938493a983a07380739871a341a49087a3a9839173a07390739871a341a490a9409740a9839173907398714031974087a39173a073a37143717031 box27686_3_gram349_run0_eq (box27686_3_gram349_run32_eq)

def box27686_3_gram349 : Tree 12 := .close 37 0x73a88793a341a490984084a787a387938493a983a07380739871a341a49087a3a9839173a07390739871a341a490a9409740a9839173907398714031974087a39173a073a37143717031
private theorem box27686_3_gram349_checked : box27686_3_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram348_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram349_run (by decide +kernel)

private def box27686_3_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram348_right.bind (run row27686Orientation.signs 23 0xa09790a4a094a98390739871a341a490974087a3a9839173a0739073a34140319870a940974087a3807343717031))).map Grid.toRows)
private def box27686_3_gram350_run0 : Option (Grid 12) := box27686_3_gram350_run0Rows.map Grid.ofRows
private theorem box27686_3_gram350_run0_eq : (box27686_3_gram348_right.bind (run row27686Orientation.signs 23 0xa09790a4a094a98390739871a341a490974087a3a9839173a0739073a34140319870a940974087a3807343717031)) = box27686_3_gram350_run0 := by decide +kernel

private theorem box27686_3_gram350_run : box27686_3_gram348_right.bind (run row27686Orientation.signs 23 0xa09790a4a094a98390739871a341a490974087a3a9839173a0739073a34140319870a940974087a3807343717031) = box27686_3_gram350_run0 :=
  box27686_3_gram350_run0_eq

def box27686_3_gram350 : Tree 12 := .close 23 0xa09790a4a094a98390739871a341a490974087a3a9839173a0739073a34140319870a940974087a3807343717031
private theorem box27686_3_gram350_checked : box27686_3_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram348_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram350_run (by decide +kernel)

def box27686_3_gram348 : Tree 12 := .split 4 0x87a3a341a471a051 3 7 (22773149462196) box27686_3_gram349 box27686_3_gram350
private theorem box27686_3_gram348_checked : box27686_3_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram347_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram348_run box27686_3_gram348_left_eq box27686_3_gram348_right_eq box27686_3_gram349_checked box27686_3_gram350_checked

private def box27686_3_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram347_right.bind (run row27686Orientation.signs 4 0xa34175a1a471a051))).map Grid.toRows)
private def box27686_3_gram351_run0 : Option (Grid 12) := box27686_3_gram351_run0Rows.map Grid.ofRows
private theorem box27686_3_gram351_run0_eq : (box27686_3_gram347_right.bind (run row27686Orientation.signs 4 0xa34175a1a471a051)) = box27686_3_gram351_run0 := by decide +kernel

private theorem box27686_3_gram351_run : box27686_3_gram347_right.bind (run row27686Orientation.signs 4 0xa34175a1a471a051) = box27686_3_gram351_run0 :=
  box27686_3_gram351_run0_eq

private def box27686_3_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram351_run0 0 0 3 7 (22773149462196) false).map Grid.toRows)
private def box27686_3_gram351_left : Option (Grid 12) := box27686_3_gram351_leftRows.map Grid.ofRows
private theorem box27686_3_gram351_left_eq : splitChild? row27686Orientation.signs box27686_3_gram351_run0 0 0 3 7 (22773149462196) false = box27686_3_gram351_left := by decide +kernel

private def box27686_3_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram351_run0 0 0 3 7 (22773149462196) true).map Grid.toRows)
private def box27686_3_gram351_right : Option (Grid 12) := box27686_3_gram351_rightRows.map Grid.ofRows
private theorem box27686_3_gram351_right_eq : splitChild? row27686Orientation.signs box27686_3_gram351_run0 0 0 3 7 (22773149462196) true = box27686_3_gram351_right := by decide +kernel

private def box27686_3_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram351_left.bind (run row27686Orientation.signs 6 0x957385739173974087a37031))).map Grid.toRows)
private def box27686_3_gram352_run0 : Option (Grid 12) := box27686_3_gram352_run0Rows.map Grid.ofRows
private theorem box27686_3_gram352_run0_eq : (box27686_3_gram351_left.bind (run row27686Orientation.signs 6 0x957385739173974087a37031)) = box27686_3_gram352_run0 := by decide +kernel

private theorem box27686_3_gram352_run : box27686_3_gram351_left.bind (run row27686Orientation.signs 6 0x957385739173974087a37031) = box27686_3_gram352_run0 :=
  box27686_3_gram352_run0_eq

private def box27686_3_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram352_run0 0 0 1 7 (-121703688875785) false).map Grid.toRows)
private def box27686_3_gram352_left : Option (Grid 12) := box27686_3_gram352_leftRows.map Grid.ofRows
private theorem box27686_3_gram352_left_eq : splitChild? row27686Orientation.signs box27686_3_gram352_run0 0 0 1 7 (-121703688875785) false = box27686_3_gram352_left := by decide +kernel

private def box27686_3_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram352_run0 0 0 1 7 (-121703688875785) true).map Grid.toRows)
private def box27686_3_gram352_right : Option (Grid 12) := box27686_3_gram352_rightRows.map Grid.ofRows
private theorem box27686_3_gram352_right_eq : splitChild? row27686Orientation.signs box27686_3_gram352_run0 0 0 1 7 (-121703688875785) true = box27686_3_gram352_right := by decide +kernel

private def box27686_3_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram352_left.bind (run row27686Orientation.signs 23 0xa094a0848493a9839873a341403198a0a490a94097409810a983a0739073807398539143a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram353_run0 : Option (Grid 12) := box27686_3_gram353_run0Rows.map Grid.ofRows
private theorem box27686_3_gram353_run0_eq : (box27686_3_gram352_left.bind (run row27686Orientation.signs 23 0xa094a0848493a9839873a341403198a0a490a94097409810a983a0739073807398539143a471a371537143717031)) = box27686_3_gram353_run0 := by decide +kernel

private theorem box27686_3_gram353_run : box27686_3_gram352_left.bind (run row27686Orientation.signs 23 0xa094a0848493a9839873a341403198a0a490a94097409810a983a0739073807398539143a471a371537143717031) = box27686_3_gram353_run0 :=
  box27686_3_gram353_run0_eq

def box27686_3_gram353 : Tree 12 := .close 23 0xa094a0848493a9839873a341403198a0a490a94097409810a983a0739073807398539143a471a371537143717031
private theorem box27686_3_gram353_checked : box27686_3_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram352_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram353_run (by decide +kernel)

private def box27686_3_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram352_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b781a341a490b3a9b398b79497a38793b193a983987352733270a9409840974084a787a387938493a07390738073914375a19871a471a37143717031))).map Grid.toRows)
private def box27686_3_gram354_run0 : Option (Grid 12) := box27686_3_gram354_run0Rows.map Grid.ofRows
private theorem box27686_3_gram354_run0_eq : (box27686_3_gram352_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b781a341a490b3a9b398b79497a38793b193a983987352733270a9409840974084a787a387938493a07390738073914375a19871a471a37143717031)) = box27686_3_gram354_run0 := by decide +kernel

private def box27686_3_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram354_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3))).map Grid.toRows)
private def box27686_3_gram354_run32 : Option (Grid 12) := box27686_3_gram354_run32Rows.map Grid.ofRows
private theorem box27686_3_gram354_run32_eq : (box27686_3_gram354_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3)) = box27686_3_gram354_run32 := by decide +kernel

private theorem box27686_3_gram354_run : box27686_3_gram352_right.bind (run row27686Orientation.signs 34 0x52b6b2a3b573a273b781a341a490b3a9b398b79497a38793b193a983987352733270a9409840974084a787a387938493a07390738073914375a19871a471a37143717031) = box27686_3_gram354_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b2a3b573a273b781a341a490b3a9b398b79497a38793b193a983987352733270a9409840974084a787a387938493a07390738073914375a19871a471a37143717031 box27686_3_gram354_run0_eq (box27686_3_gram354_run32_eq)

def box27686_3_gram354 : Tree 12 := .close 34 0x52b6b2a3b573a273b781a341a490b3a9b398b79497a38793b193a983987352733270a9409840974084a787a387938493a07390738073914375a19871a471a37143717031
private theorem box27686_3_gram354_checked : box27686_3_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram352_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram354_run (by decide +kernel)

def box27686_3_gram352 : Tree 12 := .split 6 0x957385739173974087a37031 1 7 (-121703688875785) box27686_3_gram353 box27686_3_gram354
private theorem box27686_3_gram352_checked : box27686_3_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram351_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram352_run box27686_3_gram352_left_eq box27686_3_gram352_right_eq box27686_3_gram353_checked box27686_3_gram354_checked

private def box27686_3_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram351_right.bind (run row27686Orientation.signs 17 0x984087938493984084a787938790987090738073974087a38493a341403143717031))).map Grid.toRows)
private def box27686_3_gram355_run0 : Option (Grid 12) := box27686_3_gram355_run0Rows.map Grid.ofRows
private theorem box27686_3_gram355_run0_eq : (box27686_3_gram351_right.bind (run row27686Orientation.signs 17 0x984087938493984084a787938790987090738073974087a38493a341403143717031)) = box27686_3_gram355_run0 := by decide +kernel

private theorem box27686_3_gram355_run : box27686_3_gram351_right.bind (run row27686Orientation.signs 17 0x984087938493984084a787938790987090738073974087a38493a341403143717031) = box27686_3_gram355_run0 :=
  box27686_3_gram355_run0_eq

private def box27686_3_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram355_run0 0 0 1 7 (-121703688875785) false).map Grid.toRows)
private def box27686_3_gram355_left : Option (Grid 12) := box27686_3_gram355_leftRows.map Grid.ofRows
private theorem box27686_3_gram355_left_eq : splitChild? row27686Orientation.signs box27686_3_gram355_run0 0 0 1 7 (-121703688875785) false = box27686_3_gram355_left := by decide +kernel

private def box27686_3_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram355_run0 0 0 1 7 (-121703688875785) true).map Grid.toRows)
private def box27686_3_gram355_right : Option (Grid 12) := box27686_3_gram355_rightRows.map Grid.ofRows
private theorem box27686_3_gram355_right_eq : splitChild? row27686Orientation.signs box27686_3_gram355_run0 0 0 1 7 (-121703688875785) true = box27686_3_gram355_right := by decide +kernel

private def box27686_3_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram355_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_3_gram356_run0 : Option (Grid 12) := box27686_3_gram356_run0Rows.map Grid.ofRows
private theorem box27686_3_gram356_run0_eq : (box27686_3_gram355_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_3_gram356_run0 := by decide +kernel

private theorem box27686_3_gram356_run : box27686_3_gram355_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_3_gram356_run0 :=
  box27686_3_gram356_run0_eq

def box27686_3_gram356 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_3_gram356_checked : box27686_3_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram355_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram356_run (by decide +kernel)

private def box27686_3_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram355_right.bind (run row27686Orientation.signs 10 0xa094a983a3414031a490a983a073a471a3714371))).map Grid.toRows)
private def box27686_3_gram357_run0 : Option (Grid 12) := box27686_3_gram357_run0Rows.map Grid.ofRows
private theorem box27686_3_gram357_run0_eq : (box27686_3_gram355_right.bind (run row27686Orientation.signs 10 0xa094a983a3414031a490a983a073a471a3714371)) = box27686_3_gram357_run0 := by decide +kernel

private theorem box27686_3_gram357_run : box27686_3_gram355_right.bind (run row27686Orientation.signs 10 0xa094a983a3414031a490a983a073a471a3714371) = box27686_3_gram357_run0 :=
  box27686_3_gram357_run0_eq

def box27686_3_gram357 : Tree 12 := .close 10 0xa094a983a3414031a490a983a073a471a3714371
private theorem box27686_3_gram357_checked : box27686_3_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram355_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram357_run (by decide +kernel)

def box27686_3_gram355 : Tree 12 := .split 17 0x984087938493984084a787938790987090738073974087a38493a341403143717031 1 7 (-121703688875785) box27686_3_gram356 box27686_3_gram357
private theorem box27686_3_gram355_checked : box27686_3_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram351_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram355_run box27686_3_gram355_left_eq box27686_3_gram355_right_eq box27686_3_gram356_checked box27686_3_gram357_checked

def box27686_3_gram351 : Tree 12 := .split 4 0xa34175a1a471a051 3 7 (22773149462196) box27686_3_gram352 box27686_3_gram355
private theorem box27686_3_gram351_checked : box27686_3_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram347_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram351_run box27686_3_gram351_left_eq box27686_3_gram351_right_eq box27686_3_gram352_checked box27686_3_gram355_checked

def box27686_3_gram347 : Tree 12 := .split 7 0x97409541507375a1437197417031 1 10 (133535555458154) box27686_3_gram348 box27686_3_gram351
private theorem box27686_3_gram347_checked : box27686_3_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram343_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram347_run box27686_3_gram347_left_eq box27686_3_gram347_right_eq box27686_3_gram348_checked box27686_3_gram351_checked

def box27686_3_gram343 : Tree 12 := .split 0 0x0 1 7 (-133535555458156) box27686_3_gram344 box27686_3_gram347
private theorem box27686_3_gram343_checked : box27686_3_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram342_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram343_run box27686_3_gram343_left_eq box27686_3_gram343_right_eq box27686_3_gram344_checked box27686_3_gram347_checked

private def box27686_3_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram342_right.bind (run row27686Orientation.signs 2 0x97417531))).map Grid.toRows)
private def box27686_3_gram358_run0 : Option (Grid 12) := box27686_3_gram358_run0Rows.map Grid.ofRows
private theorem box27686_3_gram358_run0_eq : (box27686_3_gram342_right.bind (run row27686Orientation.signs 2 0x97417531)) = box27686_3_gram358_run0 := by decide +kernel

private theorem box27686_3_gram358_run : box27686_3_gram342_right.bind (run row27686Orientation.signs 2 0x97417531) = box27686_3_gram358_run0 :=
  box27686_3_gram358_run0_eq

private def box27686_3_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram358_run0 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram358_left : Option (Grid 12) := box27686_3_gram358_leftRows.map Grid.ofRows
private theorem box27686_3_gram358_left_eq : splitChild? row27686Orientation.signs box27686_3_gram358_run0 0 0 1 7 (-133535555458156) false = box27686_3_gram358_left := by decide +kernel

private def box27686_3_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram358_run0 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram358_right : Option (Grid 12) := box27686_3_gram358_rightRows.map Grid.ofRows
private theorem box27686_3_gram358_right_eq : splitChild? row27686Orientation.signs box27686_3_gram358_run0 0 0 1 7 (-133535555458156) true = box27686_3_gram358_right := by decide +kernel

private def box27686_3_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram358_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_3_gram359_run0 : Option (Grid 12) := box27686_3_gram359_run0Rows.map Grid.ofRows
private theorem box27686_3_gram359_run0_eq : (box27686_3_gram358_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_3_gram359_run0 := by decide +kernel

private theorem box27686_3_gram359_run : box27686_3_gram358_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_3_gram359_run0 :=
  box27686_3_gram359_run0_eq

def box27686_3_gram359 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_3_gram359_checked : box27686_3_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram358_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram359_run (by decide +kernel)

private def box27686_3_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram358_right.bind (run row27686Orientation.signs 4 0x507375a143717031))).map Grid.toRows)
private def box27686_3_gram360_run0 : Option (Grid 12) := box27686_3_gram360_run0Rows.map Grid.ofRows
private theorem box27686_3_gram360_run0_eq : (box27686_3_gram358_right.bind (run row27686Orientation.signs 4 0x507375a143717031)) = box27686_3_gram360_run0 := by decide +kernel

private theorem box27686_3_gram360_run : box27686_3_gram358_right.bind (run row27686Orientation.signs 4 0x507375a143717031) = box27686_3_gram360_run0 :=
  box27686_3_gram360_run0_eq

private def box27686_3_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram360_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram360_left : Option (Grid 12) := box27686_3_gram360_leftRows.map Grid.ofRows
private theorem box27686_3_gram360_left_eq : splitChild? row27686Orientation.signs box27686_3_gram360_run0 0 0 1 10 (133535555458154) false = box27686_3_gram360_left := by decide +kernel

private def box27686_3_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram360_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram360_right : Option (Grid 12) := box27686_3_gram360_rightRows.map Grid.ofRows
private theorem box27686_3_gram360_right_eq : splitChild? row27686Orientation.signs box27686_3_gram360_run0 0 0 1 10 (133535555458154) true = box27686_3_gram360_right := by decide +kernel

private def box27686_3_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram360_left.bind (run row27686Orientation.signs 9 0x974087a3a3414031435175a154a1a471a051))).map Grid.toRows)
private def box27686_3_gram361_run0 : Option (Grid 12) := box27686_3_gram361_run0Rows.map Grid.ofRows
private theorem box27686_3_gram361_run0_eq : (box27686_3_gram360_left.bind (run row27686Orientation.signs 9 0x974087a3a3414031435175a154a1a471a051)) = box27686_3_gram361_run0 := by decide +kernel

private theorem box27686_3_gram361_run : box27686_3_gram360_left.bind (run row27686Orientation.signs 9 0x974087a3a3414031435175a154a1a471a051) = box27686_3_gram361_run0 :=
  box27686_3_gram361_run0_eq

private def box27686_3_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram361_run0 0 0 3 7 (47006963527554) false).map Grid.toRows)
private def box27686_3_gram361_left : Option (Grid 12) := box27686_3_gram361_leftRows.map Grid.ofRows
private theorem box27686_3_gram361_left_eq : splitChild? row27686Orientation.signs box27686_3_gram361_run0 0 0 3 7 (47006963527554) false = box27686_3_gram361_left := by decide +kernel

private def box27686_3_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram361_run0 0 0 3 7 (47006963527554) true).map Grid.toRows)
private def box27686_3_gram361_right : Option (Grid 12) := box27686_3_gram361_rightRows.map Grid.ofRows
private theorem box27686_3_gram361_right_eq : splitChild? row27686Orientation.signs box27686_3_gram361_run0 0 0 3 7 (47006963527554) true = box27686_3_gram361_right := by decide +kernel

private def box27686_3_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram361_left.bind (run row27686Orientation.signs 18 0xa983a34198a0a4909870a9409740a983a07390738073a3414031974087a3a37143717031))).map Grid.toRows)
private def box27686_3_gram362_run0 : Option (Grid 12) := box27686_3_gram362_run0Rows.map Grid.ofRows
private theorem box27686_3_gram362_run0_eq : (box27686_3_gram361_left.bind (run row27686Orientation.signs 18 0xa983a34198a0a4909870a9409740a983a07390738073a3414031974087a3a37143717031)) = box27686_3_gram362_run0 := by decide +kernel

private theorem box27686_3_gram362_run : box27686_3_gram361_left.bind (run row27686Orientation.signs 18 0xa983a34198a0a4909870a9409740a983a07390738073a3414031974087a3a37143717031) = box27686_3_gram362_run0 :=
  box27686_3_gram362_run0_eq

def box27686_3_gram362 : Tree 12 := .close 18 0xa983a34198a0a4909870a9409740a983a07390738073a3414031974087a3a37143717031
private theorem box27686_3_gram362_checked : box27686_3_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram361_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram362_run (by decide +kernel)

private def box27686_3_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram361_right.bind (run row27686Orientation.signs 16 0xa983a3419870a9409740a37587a3a0739073807343717051873175317031a370))).map Grid.toRows)
private def box27686_3_gram363_run0 : Option (Grid 12) := box27686_3_gram363_run0Rows.map Grid.ofRows
private theorem box27686_3_gram363_run0_eq : (box27686_3_gram361_right.bind (run row27686Orientation.signs 16 0xa983a3419870a9409740a37587a3a0739073807343717051873175317031a370)) = box27686_3_gram363_run0 := by decide +kernel

private theorem box27686_3_gram363_run : box27686_3_gram361_right.bind (run row27686Orientation.signs 16 0xa983a3419870a9409740a37587a3a0739073807343717051873175317031a370) = box27686_3_gram363_run0 :=
  box27686_3_gram363_run0_eq

def box27686_3_gram363 : Tree 12 := .close 16 0xa983a3419870a9409740a37587a3a0739073807343717051873175317031a370
private theorem box27686_3_gram363_checked : box27686_3_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram361_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram363_run (by decide +kernel)

def box27686_3_gram361 : Tree 12 := .split 9 0x974087a3a3414031435175a154a1a471a051 3 7 (47006963527554) box27686_3_gram362 box27686_3_gram363
private theorem box27686_3_gram361_checked : box27686_3_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram360_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram361_run box27686_3_gram361_left_eq box27686_3_gram361_right_eq box27686_3_gram362_checked box27686_3_gram363_checked

private def box27686_3_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram360_right.bind (run row27686Orientation.signs 18 0xa9839870a9409740a37587a375a380a3a0735371a3414031a375437575a154a1a471a051))).map Grid.toRows)
private def box27686_3_gram364_run0 : Option (Grid 12) := box27686_3_gram364_run0Rows.map Grid.ofRows
private theorem box27686_3_gram364_run0_eq : (box27686_3_gram360_right.bind (run row27686Orientation.signs 18 0xa9839870a9409740a37587a375a380a3a0735371a3414031a375437575a154a1a471a051)) = box27686_3_gram364_run0 := by decide +kernel

private theorem box27686_3_gram364_run : box27686_3_gram360_right.bind (run row27686Orientation.signs 18 0xa9839870a9409740a37587a375a380a3a0735371a3414031a375437575a154a1a471a051) = box27686_3_gram364_run0 :=
  box27686_3_gram364_run0_eq

def box27686_3_gram364 : Tree 12 := .close 18 0xa9839870a9409740a37587a375a380a3a0735371a3414031a375437575a154a1a471a051
private theorem box27686_3_gram364_checked : box27686_3_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram360_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram364_run (by decide +kernel)

def box27686_3_gram360 : Tree 12 := .split 4 0x507375a143717031 1 10 (133535555458154) box27686_3_gram361 box27686_3_gram364
private theorem box27686_3_gram360_checked : box27686_3_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram358_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram360_run box27686_3_gram360_left_eq box27686_3_gram360_right_eq box27686_3_gram361_checked box27686_3_gram364_checked

def box27686_3_gram358 : Tree 12 := .split 2 0x97417531 1 7 (-133535555458156) box27686_3_gram359 box27686_3_gram360
private theorem box27686_3_gram358_checked : box27686_3_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram342_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram358_run box27686_3_gram358_left_eq box27686_3_gram358_right_eq box27686_3_gram359_checked box27686_3_gram360_checked

def box27686_3_gram342 : Tree 12 := .split 4 0x4351a94154a1a471 3 7 (34890056494875) box27686_3_gram343 box27686_3_gram358
private theorem box27686_3_gram342_checked : box27686_3_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram340_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram342_run box27686_3_gram342_left_eq box27686_3_gram342_right_eq box27686_3_gram343_checked box27686_3_gram358_checked

def box27686_3_gram340 : Tree 12 := .split 0 0x0 1 7 (-157199288622897) box27686_3_gram341 box27686_3_gram342
private theorem box27686_3_gram340_checked : box27686_3_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram339_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram340_run box27686_3_gram340_left_eq box27686_3_gram340_right_eq box27686_3_gram341_checked box27686_3_gram342_checked

private def box27686_3_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram339_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351))).map Grid.toRows)
private def box27686_3_gram365_run0 : Option (Grid 12) := box27686_3_gram365_run0Rows.map Grid.ofRows
private theorem box27686_3_gram365_run0_eq : (box27686_3_gram339_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351)) = box27686_3_gram365_run0 := by decide +kernel

private theorem box27686_3_gram365_run : box27686_3_gram339_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351) = box27686_3_gram365_run0 :=
  box27686_3_gram365_run0_eq

private def box27686_3_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram365_run0 0 0 1 7 (-140666024256627) false).map Grid.toRows)
private def box27686_3_gram365_left : Option (Grid 12) := box27686_3_gram365_leftRows.map Grid.ofRows
private theorem box27686_3_gram365_left_eq : splitChild? row27686Orientation.signs box27686_3_gram365_run0 0 0 1 7 (-140666024256627) false = box27686_3_gram365_left := by decide +kernel

private def box27686_3_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram365_run0 0 0 1 7 (-140666024256627) true).map Grid.toRows)
private def box27686_3_gram365_right : Option (Grid 12) := box27686_3_gram365_rightRows.map Grid.ofRows
private theorem box27686_3_gram365_right_eq : splitChild? row27686Orientation.signs box27686_3_gram365_run0 0 0 1 7 (-140666024256627) true = box27686_3_gram365_right := by decide +kernel

private def box27686_3_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram365_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_3_gram366_run0 : Option (Grid 12) := box27686_3_gram366_run0Rows.map Grid.ofRows
private theorem box27686_3_gram366_run0_eq : (box27686_3_gram365_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_3_gram366_run0 := by decide +kernel

private theorem box27686_3_gram366_run : box27686_3_gram365_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_3_gram366_run0 :=
  box27686_3_gram366_run0_eq

def box27686_3_gram366 : Tree 12 := .close 1 0x7531
private theorem box27686_3_gram366_checked : box27686_3_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram365_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram366_run (by decide +kernel)

private def box27686_3_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram365_right.bind (run row27686Orientation.signs 5 0xa9745073a47197417031))).map Grid.toRows)
private def box27686_3_gram367_run0 : Option (Grid 12) := box27686_3_gram367_run0Rows.map Grid.ofRows
private theorem box27686_3_gram367_run0_eq : (box27686_3_gram365_right.bind (run row27686Orientation.signs 5 0xa9745073a47197417031)) = box27686_3_gram367_run0 := by decide +kernel

private theorem box27686_3_gram367_run : box27686_3_gram365_right.bind (run row27686Orientation.signs 5 0xa9745073a47197417031) = box27686_3_gram367_run0 :=
  box27686_3_gram367_run0_eq

private def box27686_3_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram367_run0 0 0 1 10 (180863021787637) false).map Grid.toRows)
private def box27686_3_gram367_left : Option (Grid 12) := box27686_3_gram367_leftRows.map Grid.ofRows
private theorem box27686_3_gram367_left_eq : splitChild? row27686Orientation.signs box27686_3_gram367_run0 0 0 1 10 (180863021787637) false = box27686_3_gram367_left := by decide +kernel

private def box27686_3_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram367_run0 0 0 1 10 (180863021787637) true).map Grid.toRows)
private def box27686_3_gram367_right : Option (Grid 12) := box27686_3_gram367_rightRows.map Grid.ofRows
private theorem box27686_3_gram367_right_eq : splitChild? row27686Orientation.signs box27686_3_gram367_run0 0 0 1 10 (180863021787637) true = box27686_3_gram367_right := by decide +kernel

private def box27686_3_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram367_left.bind (run row27686Orientation.signs 9 0x537175a3a35197419173a4715371a4519230))).map Grid.toRows)
private def box27686_3_gram368_run0 : Option (Grid 12) := box27686_3_gram368_run0Rows.map Grid.ofRows
private theorem box27686_3_gram368_run0_eq : (box27686_3_gram367_left.bind (run row27686Orientation.signs 9 0x537175a3a35197419173a4715371a4519230)) = box27686_3_gram368_run0 := by decide +kernel

private theorem box27686_3_gram368_run : box27686_3_gram367_left.bind (run row27686Orientation.signs 9 0x537175a3a35197419173a4715371a4519230) = box27686_3_gram368_run0 :=
  box27686_3_gram368_run0_eq

private def box27686_3_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram368_run0 0 0 3 7 (30347589043938) false).map Grid.toRows)
private def box27686_3_gram368_left : Option (Grid 12) := box27686_3_gram368_leftRows.map Grid.ofRows
private theorem box27686_3_gram368_left_eq : splitChild? row27686Orientation.signs box27686_3_gram368_run0 0 0 3 7 (30347589043938) false = box27686_3_gram368_left := by decide +kernel

private def box27686_3_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram368_run0 0 0 3 7 (30347589043938) true).map Grid.toRows)
private def box27686_3_gram368_right : Option (Grid 12) := box27686_3_gram368_rightRows.map Grid.ofRows
private theorem box27686_3_gram368_right_eq : splitChild? row27686Orientation.signs box27686_3_gram368_run0 0 0 3 7 (30347589043938) true = box27686_3_gram368_right := by decide +kernel

private def box27686_3_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram368_left.bind (run row27686Orientation.signs 32 0x84a78793984084a7879398408493984084939840437575a38493984084938073547153714031984084a7437587a375a38493a351984084a7437587a375a3849380735371a35140319740437598a387a375a370a3547153714031a940437575a35471a351a05170315031))).map Grid.toRows)
private def box27686_3_gram369_run0 : Option (Grid 12) := box27686_3_gram369_run0Rows.map Grid.ofRows
private theorem box27686_3_gram369_run0_eq : (box27686_3_gram368_left.bind (run row27686Orientation.signs 32 0x84a78793984084a7879398408493984084939840437575a38493984084938073547153714031984084a7437587a375a38493a351984084a7437587a375a3849380735371a35140319740437598a387a375a370a3547153714031a940437575a35471a351a05170315031)) = box27686_3_gram369_run0 := by decide +kernel

private def box27686_3_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram369_run0.bind (run row27686Orientation.signs 21 0x84a78793984084a7879398408493984084939840437575a38493984084938073547153714031984084a7))).map Grid.toRows)
private def box27686_3_gram369_run32 : Option (Grid 12) := box27686_3_gram369_run32Rows.map Grid.ofRows
private theorem box27686_3_gram369_run32_eq : (box27686_3_gram369_run0.bind (run row27686Orientation.signs 21 0x84a78793984084a7879398408493984084939840437575a38493984084938073547153714031984084a7)) = box27686_3_gram369_run32 := by decide +kernel

private theorem box27686_3_gram369_run : box27686_3_gram368_left.bind (run row27686Orientation.signs 53 0x84a78793984084a7879398408493984084939840437575a38493984084938073547153714031984084a7437587a375a38493a351984084a7437587a375a3849380735371a35140319740437598a387a375a370a3547153714031a940437575a35471a351a05170315031) = box27686_3_gram369_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x84a78793984084a7879398408493984084939840437575a38493984084938073547153714031984084a7437587a375a38493a351984084a7437587a375a3849380735371a35140319740437598a387a375a370a3547153714031a940437575a35471a351a05170315031 box27686_3_gram369_run0_eq (box27686_3_gram369_run32_eq)

private def box27686_3_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram369_run32 0 0 1 7 (-125268923275021) false).map Grid.toRows)
private def box27686_3_gram369_left : Option (Grid 12) := box27686_3_gram369_leftRows.map Grid.ofRows
private theorem box27686_3_gram369_left_eq : splitChild? row27686Orientation.signs box27686_3_gram369_run32 0 0 1 7 (-125268923275021) false = box27686_3_gram369_left := by decide +kernel

private def box27686_3_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram369_run32 0 0 1 7 (-125268923275021) true).map Grid.toRows)
private def box27686_3_gram369_right : Option (Grid 12) := box27686_3_gram369_rightRows.map Grid.ofRows
private theorem box27686_3_gram369_right_eq : splitChild? row27686Orientation.signs box27686_3_gram369_run32 0 0 1 7 (-125268923275021) true = box27686_3_gram369_right := by decide +kernel

private def box27686_3_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram369_left.bind (run row27686Orientation.signs 7 0xa751753171a5a17575a353717531))).map Grid.toRows)
private def box27686_3_gram370_run0 : Option (Grid 12) := box27686_3_gram370_run0Rows.map Grid.ofRows
private theorem box27686_3_gram370_run0_eq : (box27686_3_gram369_left.bind (run row27686Orientation.signs 7 0xa751753171a5a17575a353717531)) = box27686_3_gram370_run0 := by decide +kernel

private theorem box27686_3_gram370_run : box27686_3_gram369_left.bind (run row27686Orientation.signs 7 0xa751753171a5a17575a353717531) = box27686_3_gram370_run0 :=
  box27686_3_gram370_run0_eq

def box27686_3_gram370 : Tree 12 := .close 7 0xa751753171a5a17575a353717531
private theorem box27686_3_gram370_checked : box27686_3_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram369_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram370_run (by decide +kernel)

private def box27686_3_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram369_right.bind (run row27686Orientation.signs 32 0xb39887a375a3a2735371a351a051503132a075a39873a2735371a35132a087a375a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a35132a0974075a387939873a273917390735371a35132a0974087a375a38793a27390735371974075a35371a341403132709840a471847143717031))).map Grid.toRows)
private def box27686_3_gram371_run0 : Option (Grid 12) := box27686_3_gram371_run0Rows.map Grid.ofRows
private theorem box27686_3_gram371_run0_eq : (box27686_3_gram369_right.bind (run row27686Orientation.signs 32 0xb39887a375a3a2735371a351a051503132a075a39873a2735371a35132a087a375a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a35132a0974075a387939873a273917390735371a35132a0974087a375a38793a27390735371974075a35371a341403132709840a471847143717031)) = box27686_3_gram371_run0 := by decide +kernel

private def box27686_3_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram371_run0.bind (run row27686Orientation.signs 30 0xb39887a375a3a2735371a351a051503132a075a39873a2735371a35132a087a375a3a2735371a35132a075a3a2735371a35132a075a3a2735371a351))).map Grid.toRows)
private def box27686_3_gram371_run32 : Option (Grid 12) := box27686_3_gram371_run32Rows.map Grid.ofRows
private theorem box27686_3_gram371_run32_eq : (box27686_3_gram371_run0.bind (run row27686Orientation.signs 30 0xb39887a375a3a2735371a351a051503132a075a39873a2735371a35132a087a375a3a2735371a35132a075a3a2735371a35132a075a3a2735371a351)) = box27686_3_gram371_run32 := by decide +kernel

private theorem box27686_3_gram371_run : box27686_3_gram369_right.bind (run row27686Orientation.signs 62 0xb39887a375a3a2735371a351a051503132a075a39873a2735371a35132a087a375a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a35132a0974075a387939873a273917390735371a35132a0974087a375a38793a27390735371974075a35371a341403132709840a471847143717031) = box27686_3_gram371_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb39887a375a3a2735371a351a051503132a075a39873a2735371a35132a087a375a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a35132a0974075a387939873a273917390735371a35132a0974087a375a38793a27390735371974075a35371a341403132709840a471847143717031 box27686_3_gram371_run0_eq (box27686_3_gram371_run32_eq)

private def box27686_3_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram371_run32 0 0 1 10 (169031155205266) false).map Grid.toRows)
private def box27686_3_gram371_left : Option (Grid 12) := box27686_3_gram371_leftRows.map Grid.ofRows
private theorem box27686_3_gram371_left_eq : splitChild? row27686Orientation.signs box27686_3_gram371_run32 0 0 1 10 (169031155205266) false = box27686_3_gram371_left := by decide +kernel

private def box27686_3_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram371_run32 0 0 1 10 (169031155205266) true).map Grid.toRows)
private def box27686_3_gram371_right : Option (Grid 12) := box27686_3_gram371_rightRows.map Grid.ofRows
private theorem box27686_3_gram371_right_eq : splitChild? row27686Orientation.signs box27686_3_gram371_run32 0 0 1 10 (169031155205266) true = box27686_3_gram371_right := by decide +kernel

private def box27686_3_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram371_left.bind (run row27686Orientation.signs 32 0x529696a5a69396716371a621632196b861a55273217376a2a6516351a621862192a061a5a2738273a62132a0a94061a5a2732173a62132a087a39573a2732173a34132a061a5a983a471a051a341))).map Grid.toRows)
private def box27686_3_gram372_run0 : Option (Grid 12) := box27686_3_gram372_run0Rows.map Grid.ofRows
private theorem box27686_3_gram372_run0_eq : (box27686_3_gram371_left.bind (run row27686Orientation.signs 32 0x529696a5a69396716371a621632196b861a55273217376a2a6516351a621862192a061a5a2738273a62132a0a94061a5a2732173a62132a087a39573a2732173a34132a061a5a983a471a051a341)) = box27686_3_gram372_run0 := by decide +kernel

private def box27686_3_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram372_run0.bind (run row27686Orientation.signs 7 0x529696a5a69396716371a6216321))).map Grid.toRows)
private def box27686_3_gram372_run32 : Option (Grid 12) := box27686_3_gram372_run32Rows.map Grid.ofRows
private theorem box27686_3_gram372_run32_eq : (box27686_3_gram372_run0.bind (run row27686Orientation.signs 7 0x529696a5a69396716371a6216321)) = box27686_3_gram372_run32 := by decide +kernel

private theorem box27686_3_gram372_run : box27686_3_gram371_left.bind (run row27686Orientation.signs 39 0x529696a5a69396716371a621632196b861a55273217376a2a6516351a621862192a061a5a2738273a62132a0a94061a5a2732173a62132a087a39573a2732173a34132a061a5a983a471a051a341) = box27686_3_gram372_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x529696a5a69396716371a621632196b861a55273217376a2a6516351a621862192a061a5a2738273a62132a0a94061a5a2732173a62132a087a39573a2732173a34132a061a5a983a471a051a341 box27686_3_gram372_run0_eq (box27686_3_gram372_run32_eq)

def box27686_3_gram372 : Tree 12 := .close 39 0x529696a5a69396716371a621632196b861a55273217376a2a6516351a621862192a061a5a2738273a62132a0a94061a5a2732173a62132a087a39573a2732173a34132a061a5a983a471a051a341
private theorem box27686_3_gram372_checked : box27686_3_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram371_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram372_run (by decide +kernel)

private def box27686_3_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram371_right.bind (run row27686Orientation.signs 32 0xb273b763b75376a2b3a2b792b562a652735263525371a62132a0b7a8b39852b661a5a675b26575a3b2a392a3a9839873b573a27352732173a653b7926352ba325371a35192a032a0a9409740b7a8b398b26587a375a392a390a38793a9839873b573a273527363725371a351a041403132a0a9409740b7a8b398437587a375a390a370a3a983b7839873a27354a1a4715371a351a05132a0a940))).map Grid.toRows)
private def box27686_3_gram373_run0 : Option (Grid 12) := box27686_3_gram373_run0Rows.map Grid.ofRows
private theorem box27686_3_gram373_run0_eq : (box27686_3_gram371_right.bind (run row27686Orientation.signs 32 0xb273b763b75376a2b3a2b792b562a652735263525371a62132a0b7a8b39852b661a5a675b26575a3b2a392a3a9839873b573a27352732173a653b7926352ba325371a35192a032a0a9409740b7a8b398b26587a375a392a390a38793a9839873b573a273527363725371a351a041403132a0a9409740b7a8b398437587a375a390a370a3a983b7839873a27354a1a4715371a351a05132a0a940)) = box27686_3_gram373_run0 := by decide +kernel

private def box27686_3_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram373_run0.bind (run row27686Orientation.signs 32 0xb273b763b75376a2b3a2b792b562a652735263525371a62132a0b7a8b39852b661a5a675b26575a3b2a392a3a9839873b573a27352732173a653b7926352ba325371a35192a032a0a9409740b7a8b398b26587a375a392a390a3))).map Grid.toRows)
private def box27686_3_gram373_run32 : Option (Grid 12) := box27686_3_gram373_run32Rows.map Grid.ofRows
private theorem box27686_3_gram373_run32_eq : (box27686_3_gram373_run0.bind (run row27686Orientation.signs 32 0xb273b763b75376a2b3a2b792b562a652735263525371a62132a0b7a8b39852b661a5a675b26575a3b2a392a3a9839873b573a27352732173a653b7926352ba325371a35192a032a0a9409740b7a8b398b26587a375a392a390a3)) = box27686_3_gram373_run32 := by decide +kernel

private def box27686_3_gram373_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram373_run32.bind (run row27686Orientation.signs 13 0xb273b763b75376a2b3a2b792b562a652735263525371a62132a0))).map Grid.toRows)
private def box27686_3_gram373_run64 : Option (Grid 12) := box27686_3_gram373_run64Rows.map Grid.ofRows
private theorem box27686_3_gram373_run64_eq : (box27686_3_gram373_run32.bind (run row27686Orientation.signs 13 0xb273b763b75376a2b3a2b792b562a652735263525371a62132a0)) = box27686_3_gram373_run64 := by decide +kernel

private theorem box27686_3_gram373_run : box27686_3_gram371_right.bind (run row27686Orientation.signs 77 0xb273b763b75376a2b3a2b792b562a652735263525371a62132a0b7a8b39852b661a5a675b26575a3b2a392a3a9839873b573a27352732173a653b7926352ba325371a35192a032a0a9409740b7a8b398b26587a375a392a390a38793a9839873b573a273527363725371a351a041403132a0a9409740b7a8b398437587a375a390a370a3a983b7839873a27354a1a4715371a351a05132a0a940) = box27686_3_gram373_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0xb273b763b75376a2b3a2b792b562a652735263525371a62132a0b7a8b39852b661a5a675b26575a3b2a392a3a9839873b573a27352732173a653b7926352ba325371a35192a032a0a9409740b7a8b398b26587a375a392a390a38793a9839873b573a273527363725371a351a041403132a0a9409740b7a8b398437587a375a390a370a3a983b7839873a27354a1a4715371a351a05132a0a940 box27686_3_gram373_run0_eq (run_from_eq row27686Orientation.signs 32 13 0xb273b763b75376a2b3a2b792b562a652735263525371a62132a0b7a8b39852b661a5a675b26575a3b2a392a3a9839873b573a27352732173a653b7926352ba325371a35192a032a0a9409740b7a8b398b26587a375a392a390a3 box27686_3_gram373_run32_eq (box27686_3_gram373_run64_eq))

def box27686_3_gram373 : Tree 12 := .close 77 0xb273b763b75376a2b3a2b792b562a652735263525371a62132a0b7a8b39852b661a5a675b26575a3b2a392a3a9839873b573a27352732173a653b7926352ba325371a35192a032a0a9409740b7a8b398b26587a375a392a390a38793a9839873b573a273527363725371a351a041403132a0a9409740b7a8b398437587a375a390a370a3a983b7839873a27354a1a4715371a351a05132a0a940
private theorem box27686_3_gram373_checked : box27686_3_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram371_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram373_run (by decide +kernel)

def box27686_3_gram371 : Tree 12 := .split 62 0xb39887a375a3a2735371a351a051503132a075a39873a2735371a35132a087a375a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a35132a0974075a387939873a273917390735371a35132a0974087a375a38793a27390735371974075a35371a341403132709840a471847143717031 1 10 (169031155205266) box27686_3_gram372 box27686_3_gram373
private theorem box27686_3_gram371_checked : box27686_3_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram369_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram371_run box27686_3_gram371_left_eq box27686_3_gram371_right_eq box27686_3_gram372_checked box27686_3_gram373_checked

def box27686_3_gram369 : Tree 12 := .split 53 0x84a78793984084a7879398408493984084939840437575a38493984084938073547153714031984084a7437587a375a38493a351984084a7437587a375a3849380735371a35140319740437598a387a375a370a3547153714031a940437575a35471a351a05170315031 1 7 (-125268923275021) box27686_3_gram370 box27686_3_gram371
private theorem box27686_3_gram369_checked : box27686_3_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram368_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram369_run box27686_3_gram369_left_eq box27686_3_gram369_right_eq box27686_3_gram370_checked box27686_3_gram371_checked

private def box27686_3_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram368_right.bind (run row27686Orientation.signs 13 0xa7535371a3517351753171a5a375a17575a35371a35173517531))).map Grid.toRows)
private def box27686_3_gram374_run0 : Option (Grid 12) := box27686_3_gram374_run0Rows.map Grid.ofRows
private theorem box27686_3_gram374_run0_eq : (box27686_3_gram368_right.bind (run row27686Orientation.signs 13 0xa7535371a3517351753171a5a375a17575a35371a35173517531)) = box27686_3_gram374_run0 := by decide +kernel

private theorem box27686_3_gram374_run : box27686_3_gram368_right.bind (run row27686Orientation.signs 13 0xa7535371a3517351753171a5a375a17575a35371a35173517531) = box27686_3_gram374_run0 :=
  box27686_3_gram374_run0_eq

def box27686_3_gram374 : Tree 12 := .close 13 0xa7535371a3517351753171a5a375a17575a35371a35173517531
private theorem box27686_3_gram374_checked : box27686_3_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram368_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram374_run (by decide +kernel)

def box27686_3_gram368 : Tree 12 := .split 9 0x537175a3a35197419173a4715371a4519230 3 7 (30347589043938) box27686_3_gram369 box27686_3_gram374
private theorem box27686_3_gram368_checked : box27686_3_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram367_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram368_run box27686_3_gram368_left_eq box27686_3_gram368_right_eq box27686_3_gram369_checked box27686_3_gram374_checked

private def box27686_3_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram367_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_3_gram375_run0 : Option (Grid 12) := box27686_3_gram375_run0Rows.map Grid.ofRows
private theorem box27686_3_gram375_run0_eq : (box27686_3_gram367_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_3_gram375_run0 := by decide +kernel

private theorem box27686_3_gram375_run : box27686_3_gram367_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_3_gram375_run0 :=
  box27686_3_gram375_run0_eq

def box27686_3_gram375 : Tree 12 := .close 1 0xa531
private theorem box27686_3_gram375_checked : box27686_3_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram367_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram375_run (by decide +kernel)

def box27686_3_gram367 : Tree 12 := .split 5 0xa9745073a47197417031 1 10 (180863021787637) box27686_3_gram368 box27686_3_gram375
private theorem box27686_3_gram367_checked : box27686_3_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram365_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram367_run box27686_3_gram367_left_eq box27686_3_gram367_right_eq box27686_3_gram368_checked box27686_3_gram375_checked

def box27686_3_gram365 : Tree 12 := .split 5 0x954175a354a1a451a351 1 7 (-140666024256627) box27686_3_gram366 box27686_3_gram367
private theorem box27686_3_gram365_checked : box27686_3_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram339_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram365_run box27686_3_gram365_left_eq box27686_3_gram365_right_eq box27686_3_gram366_checked box27686_3_gram367_checked

def box27686_3_gram339 : Tree 12 := .split 0 0x0 1 10 (157199288622896) box27686_3_gram340 box27686_3_gram365
private theorem box27686_3_gram339_checked : box27686_3_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram338_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram339_run box27686_3_gram339_left_eq box27686_3_gram339_right_eq box27686_3_gram340_checked box27686_3_gram365_checked

private def box27686_3_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram338_right.bind (run row27686Orientation.signs 4 0x3120327171a57531))).map Grid.toRows)
private def box27686_3_gram376_run0 : Option (Grid 12) := box27686_3_gram376_run0Rows.map Grid.ofRows
private theorem box27686_3_gram376_run0_eq : (box27686_3_gram338_right.bind (run row27686Orientation.signs 4 0x3120327171a57531)) = box27686_3_gram376_run0 := by decide +kernel

private theorem box27686_3_gram376_run : box27686_3_gram338_right.bind (run row27686Orientation.signs 4 0x3120327171a57531) = box27686_3_gram376_run0 :=
  box27686_3_gram376_run0_eq

def box27686_3_gram376 : Tree 12 := .close 4 0x3120327171a57531
private theorem box27686_3_gram376_checked : box27686_3_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram338_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram376_run (by decide +kernel)

def box27686_3_gram338 : Tree 12 := .split 0 0x0 3 7 (59123870560233) box27686_3_gram339 box27686_3_gram376
theorem box27686_3_gram338_checked : box27686_3_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram296_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram338_run box27686_3_gram338_left_eq box27686_3_gram338_right_eq box27686_3_gram339_checked box27686_3_gram376_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
