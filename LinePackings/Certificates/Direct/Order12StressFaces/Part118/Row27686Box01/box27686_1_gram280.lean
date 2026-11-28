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
private theorem box27686_1_gram280_run : box27686_1_gram240_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram240_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram240_right

private def box27686_1_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram240_right 0 0 3 7 (58435065940824) false).map Grid.toRows)
private def box27686_1_gram280_left : Option (Grid 12) := box27686_1_gram280_leftRows.map Grid.ofRows
private theorem box27686_1_gram280_left_eq : splitChild? row27686Orientation.signs box27686_1_gram240_right 0 0 3 7 (58435065940824) false = box27686_1_gram280_left := by decide +kernel

private def box27686_1_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram240_right 0 0 3 7 (58435065940824) true).map Grid.toRows)
private def box27686_1_gram280_right : Option (Grid 12) := box27686_1_gram280_rightRows.map Grid.ofRows
private theorem box27686_1_gram280_right_eq : splitChild? row27686Orientation.signs box27686_1_gram240_right 0 0 3 7 (58435065940824) true = box27686_1_gram280_right := by decide +kernel

private theorem box27686_1_gram281_run : box27686_1_gram280_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram280_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram280_left

private def box27686_1_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram280_left 0 0 1 7 (-156654255211450) false).map Grid.toRows)
private def box27686_1_gram281_left : Option (Grid 12) := box27686_1_gram281_leftRows.map Grid.ofRows
private theorem box27686_1_gram281_left_eq : splitChild? row27686Orientation.signs box27686_1_gram280_left 0 0 1 7 (-156654255211450) false = box27686_1_gram281_left := by decide +kernel

private def box27686_1_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram280_left 0 0 1 7 (-156654255211450) true).map Grid.toRows)
private def box27686_1_gram281_right : Option (Grid 12) := box27686_1_gram281_rightRows.map Grid.ofRows
private theorem box27686_1_gram281_right_eq : splitChild? row27686Orientation.signs box27686_1_gram280_left 0 0 1 7 (-156654255211450) true = box27686_1_gram281_right := by decide +kernel

private def box27686_1_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram281_left.bind (run row27686Orientation.signs 32 0xa983a973a372a25152319821a3217321a970974021303210a9749174a273a351a251a0519231523170317321532150219270974082307130213032109173217332717031))).map Grid.toRows)
private def box27686_1_gram282_run0 : Option (Grid 12) := box27686_1_gram282_run0Rows.map Grid.ofRows
private theorem box27686_1_gram282_run0_eq : (box27686_1_gram281_left.bind (run row27686Orientation.signs 32 0xa983a973a372a25152319821a3217321a970974021303210a9749174a273a351a251a0519231523170317321532150219270974082307130213032109173217332717031)) = box27686_1_gram282_run0 := by decide +kernel

private def box27686_1_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram282_run0.bind (run row27686Orientation.signs 2 0xa983a973))).map Grid.toRows)
private def box27686_1_gram282_run32 : Option (Grid 12) := box27686_1_gram282_run32Rows.map Grid.ofRows
private theorem box27686_1_gram282_run32_eq : (box27686_1_gram282_run0.bind (run row27686Orientation.signs 2 0xa983a973)) = box27686_1_gram282_run32 := by decide +kernel

private theorem box27686_1_gram282_run : box27686_1_gram281_left.bind (run row27686Orientation.signs 34 0xa983a973a372a25152319821a3217321a970974021303210a9749174a273a351a251a0519231523170317321532150219270974082307130213032109173217332717031) = box27686_1_gram282_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa983a973a372a25152319821a3217321a970974021303210a9749174a273a351a251a0519231523170317321532150219270974082307130213032109173217332717031 box27686_1_gram282_run0_eq (box27686_1_gram282_run32_eq)

def box27686_1_gram282 : Tree 12 := .close 34 0xa983a973a372a25152319821a3217321a970974021303210a9749174a273a351a251a0519231523170317321532150219270974082307130213032109173217332717031
private theorem box27686_1_gram282_checked : box27686_1_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram281_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram282_run (by decide +kernel)

private theorem box27686_1_gram283_run : box27686_1_gram281_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram281_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram281_right

private def box27686_1_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram281_right 0 0 1 10 (156654255211450) false).map Grid.toRows)
private def box27686_1_gram283_left : Option (Grid 12) := box27686_1_gram283_leftRows.map Grid.ofRows
private theorem box27686_1_gram283_left_eq : splitChild? row27686Orientation.signs box27686_1_gram281_right 0 0 1 10 (156654255211450) false = box27686_1_gram283_left := by decide +kernel

private def box27686_1_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram281_right 0 0 1 10 (156654255211450) true).map Grid.toRows)
private def box27686_1_gram283_right : Option (Grid 12) := box27686_1_gram283_rightRows.map Grid.ofRows
private theorem box27686_1_gram283_right_eq : splitChild? row27686Orientation.signs box27686_1_gram281_right 0 0 1 10 (156654255211450) true = box27686_1_gram283_right := by decide +kernel

private def box27686_1_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram283_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
private def box27686_1_gram284_run0 : Option (Grid 12) := box27686_1_gram284_run0Rows.map Grid.ofRows
private theorem box27686_1_gram284_run0_eq : (box27686_1_gram283_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_1_gram284_run0 := by decide +kernel

private theorem box27686_1_gram284_run : box27686_1_gram283_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_1_gram284_run0 :=
  box27686_1_gram284_run0_eq

private def box27686_1_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram284_run0 0 0 3 7 (34148023756720) false).map Grid.toRows)
private def box27686_1_gram284_left : Option (Grid 12) := box27686_1_gram284_leftRows.map Grid.ofRows
private theorem box27686_1_gram284_left_eq : splitChild? row27686Orientation.signs box27686_1_gram284_run0 0 0 3 7 (34148023756720) false = box27686_1_gram284_left := by decide +kernel

private def box27686_1_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram284_run0 0 0 3 7 (34148023756720) true).map Grid.toRows)
private def box27686_1_gram284_right : Option (Grid 12) := box27686_1_gram284_rightRows.map Grid.ofRows
private theorem box27686_1_gram284_right_eq : splitChild? row27686Orientation.signs box27686_1_gram284_run0 0 0 3 7 (34148023756720) true = box27686_1_gram284_right := by decide +kernel

private theorem box27686_1_gram285_run : box27686_1_gram284_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram284_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram284_left

private def box27686_1_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram284_left 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram285_left : Option (Grid 12) := box27686_1_gram285_leftRows.map Grid.ofRows
private theorem box27686_1_gram285_left_eq : splitChild? row27686Orientation.signs box27686_1_gram284_left 0 0 1 7 (-132902723294452) false = box27686_1_gram285_left := by decide +kernel

private def box27686_1_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram284_left 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram285_right : Option (Grid 12) := box27686_1_gram285_rightRows.map Grid.ofRows
private theorem box27686_1_gram285_right_eq : splitChild? row27686Orientation.signs box27686_1_gram284_left 0 0 1 7 (-132902723294452) true = box27686_1_gram285_right := by decide +kernel

private def box27686_1_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram285_left.bind (run row27686Orientation.signs 11 0x9740907397404031437143759574507375a175317031))).map Grid.toRows)
private def box27686_1_gram286_run0 : Option (Grid 12) := box27686_1_gram286_run0Rows.map Grid.ofRows
private theorem box27686_1_gram286_run0_eq : (box27686_1_gram285_left.bind (run row27686Orientation.signs 11 0x9740907397404031437143759574507375a175317031)) = box27686_1_gram286_run0 := by decide +kernel

private theorem box27686_1_gram286_run : box27686_1_gram285_left.bind (run row27686Orientation.signs 11 0x9740907397404031437143759574507375a175317031) = box27686_1_gram286_run0 :=
  box27686_1_gram286_run0_eq

private def box27686_1_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram286_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram286_left : Option (Grid 12) := box27686_1_gram286_leftRows.map Grid.ofRows
private theorem box27686_1_gram286_left_eq : splitChild? row27686Orientation.signs box27686_1_gram286_run0 0 0 1 10 (132902723294452) false = box27686_1_gram286_left := by decide +kernel

private def box27686_1_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram286_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram286_right : Option (Grid 12) := box27686_1_gram286_rightRows.map Grid.ofRows
private theorem box27686_1_gram286_right_eq : splitChild? row27686Orientation.signs box27686_1_gram286_run0 0 0 1 10 (132902723294452) true = box27686_1_gram286_right := by decide +kernel

private def box27686_1_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram286_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a490984080a984a787a387938493a983a07380734351a341a490987080a987a3a983807354a1a341a490a94087a3a98390739853a041a370957375a1a471a051a341))).map Grid.toRows)
private def box27686_1_gram287_run0 : Option (Grid 12) := box27686_1_gram287_run0Rows.map Grid.ofRows
private theorem box27686_1_gram287_run0_eq : (box27686_1_gram286_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a490984080a984a787a387938493a983a07380734351a341a490987080a987a3a983807354a1a341a490a94087a3a98390739853a041a370957375a1a471a051a341)) = box27686_1_gram287_run0 := by decide +kernel

private def box27686_1_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram287_run0.bind (run row27686Orientation.signs 5 0xa094a983a073a341a490))).map Grid.toRows)
private def box27686_1_gram287_run32 : Option (Grid 12) := box27686_1_gram287_run32Rows.map Grid.ofRows
private theorem box27686_1_gram287_run32_eq : (box27686_1_gram287_run0.bind (run row27686Orientation.signs 5 0xa094a983a073a341a490)) = box27686_1_gram287_run32 := by decide +kernel

private theorem box27686_1_gram287_run : box27686_1_gram286_left.bind (run row27686Orientation.signs 37 0xa094a983a073a341a490984080a984a787a387938493a983a07380734351a341a490987080a987a3a983807354a1a341a490a94087a3a98390739853a041a370957375a1a471a051a341) = box27686_1_gram287_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa094a983a073a341a490984080a984a787a387938493a983a07380734351a341a490987080a987a3a983807354a1a341a490a94087a3a98390739853a041a370957375a1a471a051a341 box27686_1_gram287_run0_eq (box27686_1_gram287_run32_eq)

def box27686_1_gram287 : Tree 12 := .close 37 0xa094a983a073a341a490984080a984a787a387938493a983a07380734351a341a490987080a987a3a983807354a1a341a490a94087a3a98390739853a041a370957375a1a471a051a341
private theorem box27686_1_gram287_checked : box27686_1_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram286_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram287_run (by decide +kernel)

private def box27686_1_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram286_right.bind (run row27686Orientation.signs 16 0xa983a34198a0a490987080a3a983a041a940a37587a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_1_gram288_run0 : Option (Grid 12) := box27686_1_gram288_run0Rows.map Grid.ofRows
private theorem box27686_1_gram288_run0_eq : (box27686_1_gram286_right.bind (run row27686Orientation.signs 16 0xa983a34198a0a490987080a3a983a041a940a37587a3a07375a1a471a051a341)) = box27686_1_gram288_run0 := by decide +kernel

private theorem box27686_1_gram288_run : box27686_1_gram286_right.bind (run row27686Orientation.signs 16 0xa983a34198a0a490987080a3a983a041a940a37587a3a07375a1a471a051a341) = box27686_1_gram288_run0 :=
  box27686_1_gram288_run0_eq

def box27686_1_gram288 : Tree 12 := .close 16 0xa983a34198a0a490987080a3a983a041a940a37587a3a07375a1a471a051a341
private theorem box27686_1_gram288_checked : box27686_1_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram286_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram288_run (by decide +kernel)

def box27686_1_gram286 : Tree 12 := .split 11 0x9740907397404031437143759574507375a175317031 1 10 (132902723294452) box27686_1_gram287 box27686_1_gram288
private theorem box27686_1_gram286_checked : box27686_1_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram285_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram286_run box27686_1_gram286_left_eq box27686_1_gram286_right_eq box27686_1_gram287_checked box27686_1_gram288_checked

private def box27686_1_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram285_right.bind (run row27686Orientation.signs 5 0x9740507375a197417031))).map Grid.toRows)
private def box27686_1_gram289_run0 : Option (Grid 12) := box27686_1_gram289_run0Rows.map Grid.ofRows
private theorem box27686_1_gram289_run0_eq : (box27686_1_gram285_right.bind (run row27686Orientation.signs 5 0x9740507375a197417031)) = box27686_1_gram289_run0 := by decide +kernel

private theorem box27686_1_gram289_run : box27686_1_gram285_right.bind (run row27686Orientation.signs 5 0x9740507375a197417031) = box27686_1_gram289_run0 :=
  box27686_1_gram289_run0_eq

private def box27686_1_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram289_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram289_left : Option (Grid 12) := box27686_1_gram289_leftRows.map Grid.ofRows
private theorem box27686_1_gram289_left_eq : splitChild? row27686Orientation.signs box27686_1_gram289_run0 0 0 1 10 (132902723294452) false = box27686_1_gram289_left := by decide +kernel

private def box27686_1_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram289_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram289_right : Option (Grid 12) := box27686_1_gram289_rightRows.map Grid.ofRows
private theorem box27686_1_gram289_right_eq : splitChild? row27686Orientation.signs box27686_1_gram289_run0 0 0 1 10 (132902723294452) true = box27686_1_gram289_right := by decide +kernel

private def box27686_1_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram289_left.bind (run row27686Orientation.signs 5 0xa34175a154a1a471a051))).map Grid.toRows)
private def box27686_1_gram290_run0 : Option (Grid 12) := box27686_1_gram290_run0Rows.map Grid.ofRows
private theorem box27686_1_gram290_run0_eq : (box27686_1_gram289_left.bind (run row27686Orientation.signs 5 0xa34175a154a1a471a051)) = box27686_1_gram290_run0 := by decide +kernel

private theorem box27686_1_gram290_run : box27686_1_gram289_left.bind (run row27686Orientation.signs 5 0xa34175a154a1a471a051) = box27686_1_gram290_run0 :=
  box27686_1_gram290_run0_eq

private def box27686_1_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram290_run0 0 0 3 7 (22004502664668) false).map Grid.toRows)
private def box27686_1_gram290_left : Option (Grid 12) := box27686_1_gram290_leftRows.map Grid.ofRows
private theorem box27686_1_gram290_left_eq : splitChild? row27686Orientation.signs box27686_1_gram290_run0 0 0 3 7 (22004502664668) false = box27686_1_gram290_left := by decide +kernel

private def box27686_1_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram290_run0 0 0 3 7 (22004502664668) true).map Grid.toRows)
private def box27686_1_gram290_right : Option (Grid 12) := box27686_1_gram290_rightRows.map Grid.ofRows
private theorem box27686_1_gram290_right_eq : splitChild? row27686Orientation.signs box27686_1_gram290_run0 0 0 3 7 (22004502664668) true = box27686_1_gram290_right := by decide +kernel

private def box27686_1_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram290_left.bind (run row27686Orientation.signs 31 0xa094a9839873a073a341a490984084a787a387938493a983a073a341a490a940984084a58493a9838573907380739871974087a39173a073a37143717031))).map Grid.toRows)
private def box27686_1_gram291_run0 : Option (Grid 12) := box27686_1_gram291_run0Rows.map Grid.ofRows
private theorem box27686_1_gram291_run0_eq : (box27686_1_gram290_left.bind (run row27686Orientation.signs 31 0xa094a9839873a073a341a490984084a787a387938493a983a073a341a490a940984084a58493a9838573907380739871974087a39173a073a37143717031)) = box27686_1_gram291_run0 := by decide +kernel

private theorem box27686_1_gram291_run : box27686_1_gram290_left.bind (run row27686Orientation.signs 31 0xa094a9839873a073a341a490984084a787a387938493a983a073a341a490a940984084a58493a9838573907380739871974087a39173a073a37143717031) = box27686_1_gram291_run0 :=
  box27686_1_gram291_run0_eq

def box27686_1_gram291 : Tree 12 := .close 31 0xa094a9839873a073a341a490984084a787a387938493a983a073a341a490a940984084a58493a9838573907380739871974087a39173a073a37143717031
private theorem box27686_1_gram291_checked : box27686_1_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram290_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram291_run (by decide +kernel)

private def box27686_1_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram290_right.bind (run row27686Orientation.signs 19 0xa094a9839871a341a490974087a3a9839173a0739871a3414031974087a39173a37143717031))).map Grid.toRows)
private def box27686_1_gram292_run0 : Option (Grid 12) := box27686_1_gram292_run0Rows.map Grid.ofRows
private theorem box27686_1_gram292_run0_eq : (box27686_1_gram290_right.bind (run row27686Orientation.signs 19 0xa094a9839871a341a490974087a3a9839173a0739871a3414031974087a39173a37143717031)) = box27686_1_gram292_run0 := by decide +kernel

private theorem box27686_1_gram292_run : box27686_1_gram290_right.bind (run row27686Orientation.signs 19 0xa094a9839871a341a490974087a3a9839173a0739871a3414031974087a39173a37143717031) = box27686_1_gram292_run0 :=
  box27686_1_gram292_run0_eq

def box27686_1_gram292 : Tree 12 := .close 19 0xa094a9839871a341a490974087a3a9839173a0739871a3414031974087a39173a37143717031
private theorem box27686_1_gram292_checked : box27686_1_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram290_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram292_run (by decide +kernel)

def box27686_1_gram290 : Tree 12 := .split 5 0xa34175a154a1a471a051 3 7 (22004502664668) box27686_1_gram291 box27686_1_gram292
private theorem box27686_1_gram290_checked : box27686_1_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram289_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram290_run box27686_1_gram290_left_eq box27686_1_gram290_right_eq box27686_1_gram291_checked box27686_1_gram292_checked

private def box27686_1_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram289_right.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_1_gram293_run0 : Option (Grid 12) := box27686_1_gram293_run0Rows.map Grid.ofRows
private theorem box27686_1_gram293_run0_eq : (box27686_1_gram289_right.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_1_gram293_run0 := by decide +kernel

private theorem box27686_1_gram293_run : box27686_1_gram289_right.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_1_gram293_run0 :=
  box27686_1_gram293_run0_eq

private def box27686_1_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram293_run0 0 0 3 7 (22004502664668) false).map Grid.toRows)
private def box27686_1_gram293_left : Option (Grid 12) := box27686_1_gram293_leftRows.map Grid.ofRows
private theorem box27686_1_gram293_left_eq : splitChild? row27686Orientation.signs box27686_1_gram293_run0 0 0 3 7 (22004502664668) false = box27686_1_gram293_left := by decide +kernel

private def box27686_1_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram293_run0 0 0 3 7 (22004502664668) true).map Grid.toRows)
private def box27686_1_gram293_right : Option (Grid 12) := box27686_1_gram293_rightRows.map Grid.ofRows
private theorem box27686_1_gram293_right_eq : splitChild? row27686Orientation.signs box27686_1_gram293_run0 0 0 3 7 (22004502664668) true = box27686_1_gram293_right := by decide +kernel

private def box27686_1_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram293_left.bind (run row27686Orientation.signs 5 0x974087a3914343717031))).map Grid.toRows)
private def box27686_1_gram294_run0 : Option (Grid 12) := box27686_1_gram294_run0Rows.map Grid.ofRows
private theorem box27686_1_gram294_run0_eq : (box27686_1_gram293_left.bind (run row27686Orientation.signs 5 0x974087a3914343717031)) = box27686_1_gram294_run0 := by decide +kernel

private theorem box27686_1_gram294_run : box27686_1_gram293_left.bind (run row27686Orientation.signs 5 0x974087a3914343717031) = box27686_1_gram294_run0 :=
  box27686_1_gram294_run0_eq

private def box27686_1_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram294_run0 0 0 1 7 (-121026957335953) false).map Grid.toRows)
private def box27686_1_gram294_left : Option (Grid 12) := box27686_1_gram294_leftRows.map Grid.ofRows
private theorem box27686_1_gram294_left_eq : splitChild? row27686Orientation.signs box27686_1_gram294_run0 0 0 1 7 (-121026957335953) false = box27686_1_gram294_left := by decide +kernel

private def box27686_1_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram294_run0 0 0 1 7 (-121026957335953) true).map Grid.toRows)
private def box27686_1_gram294_right : Option (Grid 12) := box27686_1_gram294_rightRows.map Grid.ofRows
private theorem box27686_1_gram294_right_eq : splitChild? row27686Orientation.signs box27686_1_gram294_run0 0 0 1 7 (-121026957335953) true = box27686_1_gram294_right := by decide +kernel

private def box27686_1_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram294_left.bind (run row27686Orientation.signs 24 0xa094a0848493a98390738073a341403198a0a490a9409740981087a3a983a0739073807391439871a471a37143717031))).map Grid.toRows)
private def box27686_1_gram295_run0 : Option (Grid 12) := box27686_1_gram295_run0Rows.map Grid.ofRows
private theorem box27686_1_gram295_run0_eq : (box27686_1_gram294_left.bind (run row27686Orientation.signs 24 0xa094a0848493a98390738073a341403198a0a490a9409740981087a3a983a0739073807391439871a471a37143717031)) = box27686_1_gram295_run0 := by decide +kernel

private theorem box27686_1_gram295_run : box27686_1_gram294_left.bind (run row27686Orientation.signs 24 0xa094a0848493a98390738073a341403198a0a490a9409740981087a3a983a0739073807391439871a471a37143717031) = box27686_1_gram295_run0 :=
  box27686_1_gram295_run0_eq

def box27686_1_gram295 : Tree 12 := .close 24 0xa094a0848493a98390738073a341403198a0a490a9409740981087a3a983a0739073807391439871a471a37143717031
private theorem box27686_1_gram295_checked : box27686_1_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram294_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram295_run (by decide +kernel)

private def box27686_1_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram294_right.bind (run row27686Orientation.signs 27 0xa094a0848493a9838073a341a490a940a9839873a07390738471a34140319840974084a787a38793849380739871a471a37143717031))).map Grid.toRows)
private def box27686_1_gram296_run0 : Option (Grid 12) := box27686_1_gram296_run0Rows.map Grid.ofRows
private theorem box27686_1_gram296_run0_eq : (box27686_1_gram294_right.bind (run row27686Orientation.signs 27 0xa094a0848493a9838073a341a490a940a9839873a07390738471a34140319840974084a787a38793849380739871a471a37143717031)) = box27686_1_gram296_run0 := by decide +kernel

private theorem box27686_1_gram296_run : box27686_1_gram294_right.bind (run row27686Orientation.signs 27 0xa094a0848493a9838073a341a490a940a9839873a07390738471a34140319840974084a787a38793849380739871a471a37143717031) = box27686_1_gram296_run0 :=
  box27686_1_gram296_run0_eq

def box27686_1_gram296 : Tree 12 := .close 27 0xa094a0848493a9838073a341a490a940a9839873a07390738471a34140319840974084a787a38793849380739871a471a37143717031
private theorem box27686_1_gram296_checked : box27686_1_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram294_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram296_run (by decide +kernel)

def box27686_1_gram294 : Tree 12 := .split 5 0x974087a3914343717031 1 7 (-121026957335953) box27686_1_gram295 box27686_1_gram296
private theorem box27686_1_gram294_checked : box27686_1_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram293_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram294_run box27686_1_gram294_left_eq box27686_1_gram294_right_eq box27686_1_gram295_checked box27686_1_gram296_checked

private def box27686_1_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram293_right.bind (run row27686Orientation.signs 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031))).map Grid.toRows)
private def box27686_1_gram297_run0 : Option (Grid 12) := box27686_1_gram297_run0Rows.map Grid.ofRows
private theorem box27686_1_gram297_run0_eq : (box27686_1_gram293_right.bind (run row27686Orientation.signs 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031)) = box27686_1_gram297_run0 := by decide +kernel

private theorem box27686_1_gram297_run : box27686_1_gram293_right.bind (run row27686Orientation.signs 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031) = box27686_1_gram297_run0 :=
  box27686_1_gram297_run0_eq

private def box27686_1_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram297_run0 0 0 1 7 (-121026957335953) false).map Grid.toRows)
private def box27686_1_gram297_left : Option (Grid 12) := box27686_1_gram297_leftRows.map Grid.ofRows
private theorem box27686_1_gram297_left_eq : splitChild? row27686Orientation.signs box27686_1_gram297_run0 0 0 1 7 (-121026957335953) false = box27686_1_gram297_left := by decide +kernel

private def box27686_1_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram297_run0 0 0 1 7 (-121026957335953) true).map Grid.toRows)
private def box27686_1_gram297_right : Option (Grid 12) := box27686_1_gram297_rightRows.map Grid.ofRows
private theorem box27686_1_gram297_right_eq : splitChild? row27686Orientation.signs box27686_1_gram297_run0 0 0 1 7 (-121026957335953) true = box27686_1_gram297_right := by decide +kernel

private def box27686_1_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram297_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531))).map Grid.toRows)
private def box27686_1_gram298_run0 : Option (Grid 12) := box27686_1_gram298_run0Rows.map Grid.ofRows
private theorem box27686_1_gram298_run0_eq : (box27686_1_gram297_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531)) = box27686_1_gram298_run0 := by decide +kernel

private theorem box27686_1_gram298_run : box27686_1_gram297_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531) = box27686_1_gram298_run0 :=
  box27686_1_gram298_run0_eq

def box27686_1_gram298 : Tree 12 := .close 4 0x73a8a37575a17531
private theorem box27686_1_gram298_checked : box27686_1_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram297_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram298_run (by decide +kernel)

private def box27686_1_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram297_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a471a3714371))).map Grid.toRows)
private def box27686_1_gram299_run0 : Option (Grid 12) := box27686_1_gram299_run0Rows.map Grid.ofRows
private theorem box27686_1_gram299_run0_eq : (box27686_1_gram297_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a471a3714371)) = box27686_1_gram299_run0 := by decide +kernel

private theorem box27686_1_gram299_run : box27686_1_gram297_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a983a073a471a3714371) = box27686_1_gram299_run0 :=
  box27686_1_gram299_run0_eq

def box27686_1_gram299 : Tree 12 := .close 9 0xa094a983a341a490a983a073a471a3714371
private theorem box27686_1_gram299_checked : box27686_1_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram297_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram299_run (by decide +kernel)

def box27686_1_gram297 : Tree 12 := .split 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031 1 7 (-121026957335953) box27686_1_gram298 box27686_1_gram299
private theorem box27686_1_gram297_checked : box27686_1_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram293_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram297_run box27686_1_gram297_left_eq box27686_1_gram297_right_eq box27686_1_gram298_checked box27686_1_gram299_checked

def box27686_1_gram293 : Tree 12 := .split 3 0xa341a471a051 3 7 (22004502664668) box27686_1_gram294 box27686_1_gram297
private theorem box27686_1_gram293_checked : box27686_1_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram289_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram293_run box27686_1_gram293_left_eq box27686_1_gram293_right_eq box27686_1_gram294_checked box27686_1_gram297_checked

def box27686_1_gram289 : Tree 12 := .split 5 0x9740507375a197417031 1 10 (132902723294452) box27686_1_gram290 box27686_1_gram293
private theorem box27686_1_gram289_checked : box27686_1_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram285_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram289_run box27686_1_gram289_left_eq box27686_1_gram289_right_eq box27686_1_gram290_checked box27686_1_gram293_checked

def box27686_1_gram285 : Tree 12 := .split 0 0x0 1 7 (-132902723294452) box27686_1_gram286 box27686_1_gram289
private theorem box27686_1_gram285_checked : box27686_1_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram285_run box27686_1_gram285_left_eq box27686_1_gram285_right_eq box27686_1_gram286_checked box27686_1_gram289_checked

private def box27686_1_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram284_right.bind (run row27686Orientation.signs 2 0x97417531))).map Grid.toRows)
private def box27686_1_gram300_run0 : Option (Grid 12) := box27686_1_gram300_run0Rows.map Grid.ofRows
private theorem box27686_1_gram300_run0_eq : (box27686_1_gram284_right.bind (run row27686Orientation.signs 2 0x97417531)) = box27686_1_gram300_run0 := by decide +kernel

private theorem box27686_1_gram300_run : box27686_1_gram284_right.bind (run row27686Orientation.signs 2 0x97417531) = box27686_1_gram300_run0 :=
  box27686_1_gram300_run0_eq

private def box27686_1_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram300_run0 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram300_left : Option (Grid 12) := box27686_1_gram300_leftRows.map Grid.ofRows
private theorem box27686_1_gram300_left_eq : splitChild? row27686Orientation.signs box27686_1_gram300_run0 0 0 1 7 (-132902723294452) false = box27686_1_gram300_left := by decide +kernel

private def box27686_1_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram300_run0 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram300_right : Option (Grid 12) := box27686_1_gram300_rightRows.map Grid.ofRows
private theorem box27686_1_gram300_right_eq : splitChild? row27686Orientation.signs box27686_1_gram300_run0 0 0 1 7 (-132902723294452) true = box27686_1_gram300_right := by decide +kernel

private def box27686_1_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram300_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_1_gram301_run0 : Option (Grid 12) := box27686_1_gram301_run0Rows.map Grid.ofRows
private theorem box27686_1_gram301_run0_eq : (box27686_1_gram300_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_1_gram301_run0 := by decide +kernel

private theorem box27686_1_gram301_run : box27686_1_gram300_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_1_gram301_run0 :=
  box27686_1_gram301_run0_eq

def box27686_1_gram301 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_1_gram301_checked : box27686_1_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram300_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram301_run (by decide +kernel)

private def box27686_1_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram300_right.bind (run row27686Orientation.signs 4 0x507375a143717031))).map Grid.toRows)
private def box27686_1_gram302_run0 : Option (Grid 12) := box27686_1_gram302_run0Rows.map Grid.ofRows
private theorem box27686_1_gram302_run0_eq : (box27686_1_gram300_right.bind (run row27686Orientation.signs 4 0x507375a143717031)) = box27686_1_gram302_run0 := by decide +kernel

private theorem box27686_1_gram302_run : box27686_1_gram300_right.bind (run row27686Orientation.signs 4 0x507375a143717031) = box27686_1_gram302_run0 :=
  box27686_1_gram302_run0_eq

private def box27686_1_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram302_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram302_left : Option (Grid 12) := box27686_1_gram302_leftRows.map Grid.ofRows
private theorem box27686_1_gram302_left_eq : splitChild? row27686Orientation.signs box27686_1_gram302_run0 0 0 1 10 (132902723294452) false = box27686_1_gram302_left := by decide +kernel

private def box27686_1_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram302_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram302_right : Option (Grid 12) := box27686_1_gram302_rightRows.map Grid.ofRows
private theorem box27686_1_gram302_right_eq : splitChild? row27686Orientation.signs box27686_1_gram302_run0 0 0 1 10 (132902723294452) true = box27686_1_gram302_right := by decide +kernel

private def box27686_1_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram302_left.bind (run row27686Orientation.signs 10 0x974087a3a34140314351705175a154a1a471a051))).map Grid.toRows)
private def box27686_1_gram303_run0 : Option (Grid 12) := box27686_1_gram303_run0Rows.map Grid.ofRows
private theorem box27686_1_gram303_run0_eq : (box27686_1_gram302_left.bind (run row27686Orientation.signs 10 0x974087a3a34140314351705175a154a1a471a051)) = box27686_1_gram303_run0 := by decide +kernel

private theorem box27686_1_gram303_run : box27686_1_gram302_left.bind (run row27686Orientation.signs 10 0x974087a3a34140314351705175a154a1a471a051) = box27686_1_gram303_run0 :=
  box27686_1_gram303_run0_eq

private def box27686_1_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram303_run0 0 0 3 7 (46291544848772) false).map Grid.toRows)
private def box27686_1_gram303_left : Option (Grid 12) := box27686_1_gram303_leftRows.map Grid.ofRows
private theorem box27686_1_gram303_left_eq : splitChild? row27686Orientation.signs box27686_1_gram303_run0 0 0 3 7 (46291544848772) false = box27686_1_gram303_left := by decide +kernel

private def box27686_1_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram303_run0 0 0 3 7 (46291544848772) true).map Grid.toRows)
private def box27686_1_gram303_right : Option (Grid 12) := box27686_1_gram303_rightRows.map Grid.ofRows
private theorem box27686_1_gram303_right_eq : splitChild? row27686Orientation.signs box27686_1_gram303_run0 0 0 3 7 (46291544848772) true = box27686_1_gram303_right := by decide +kernel

private def box27686_1_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram303_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a9409830a983a073907380739870974087a38073a3717031))).map Grid.toRows)
private def box27686_1_gram304_run0 : Option (Grid 12) := box27686_1_gram304_run0Rows.map Grid.ofRows
private theorem box27686_1_gram304_run0_eq : (box27686_1_gram303_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a9409830a983a073907380739870974087a38073a3717031)) = box27686_1_gram304_run0 := by decide +kernel

private theorem box27686_1_gram304_run : box27686_1_gram303_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a9409830a983a073907380739870974087a38073a3717031) = box27686_1_gram304_run0 :=
  box27686_1_gram304_run0_eq

def box27686_1_gram304 : Tree 12 := .close 16 0xa983a34198a0a490a9409830a983a073907380739870974087a38073a3717031
private theorem box27686_1_gram304_checked : box27686_1_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram303_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram304_run (by decide +kernel)

private def box27686_1_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram303_right.bind (run row27686Orientation.signs 16 0xa983a3419870a9409740a37587a3a0739073807343717051873175317031a370))).map Grid.toRows)
private def box27686_1_gram305_run0 : Option (Grid 12) := box27686_1_gram305_run0Rows.map Grid.ofRows
private theorem box27686_1_gram305_run0_eq : (box27686_1_gram303_right.bind (run row27686Orientation.signs 16 0xa983a3419870a9409740a37587a3a0739073807343717051873175317031a370)) = box27686_1_gram305_run0 := by decide +kernel

private theorem box27686_1_gram305_run : box27686_1_gram303_right.bind (run row27686Orientation.signs 16 0xa983a3419870a9409740a37587a3a0739073807343717051873175317031a370) = box27686_1_gram305_run0 :=
  box27686_1_gram305_run0_eq

def box27686_1_gram305 : Tree 12 := .close 16 0xa983a3419870a9409740a37587a3a0739073807343717051873175317031a370
private theorem box27686_1_gram305_checked : box27686_1_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram303_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram305_run (by decide +kernel)

def box27686_1_gram303 : Tree 12 := .split 10 0x974087a3a34140314351705175a154a1a471a051 3 7 (46291544848772) box27686_1_gram304 box27686_1_gram305
private theorem box27686_1_gram303_checked : box27686_1_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram302_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram303_run box27686_1_gram303_left_eq box27686_1_gram303_right_eq box27686_1_gram304_checked box27686_1_gram305_checked

private def box27686_1_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram302_right.bind (run row27686Orientation.signs 19 0xa094a983a07398709740a37587a375a380a370a35371a3414031a375437575a154a1a471a051))).map Grid.toRows)
private def box27686_1_gram306_run0 : Option (Grid 12) := box27686_1_gram306_run0Rows.map Grid.ofRows
private theorem box27686_1_gram306_run0_eq : (box27686_1_gram302_right.bind (run row27686Orientation.signs 19 0xa094a983a07398709740a37587a375a380a370a35371a3414031a375437575a154a1a471a051)) = box27686_1_gram306_run0 := by decide +kernel

private theorem box27686_1_gram306_run : box27686_1_gram302_right.bind (run row27686Orientation.signs 19 0xa094a983a07398709740a37587a375a380a370a35371a3414031a375437575a154a1a471a051) = box27686_1_gram306_run0 :=
  box27686_1_gram306_run0_eq

def box27686_1_gram306 : Tree 12 := .close 19 0xa094a983a07398709740a37587a375a380a370a35371a3414031a375437575a154a1a471a051
private theorem box27686_1_gram306_checked : box27686_1_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram302_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram306_run (by decide +kernel)

def box27686_1_gram302 : Tree 12 := .split 4 0x507375a143717031 1 10 (132902723294452) box27686_1_gram303 box27686_1_gram306
private theorem box27686_1_gram302_checked : box27686_1_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram300_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram302_run box27686_1_gram302_left_eq box27686_1_gram302_right_eq box27686_1_gram303_checked box27686_1_gram306_checked

def box27686_1_gram300 : Tree 12 := .split 2 0x97417531 1 7 (-132902723294452) box27686_1_gram301 box27686_1_gram302
private theorem box27686_1_gram300_checked : box27686_1_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram284_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram300_run box27686_1_gram300_left_eq box27686_1_gram300_right_eq box27686_1_gram301_checked box27686_1_gram302_checked

def box27686_1_gram284 : Tree 12 := .split 4 0x4351a94154a1a471 3 7 (34148023756720) box27686_1_gram285 box27686_1_gram300
private theorem box27686_1_gram284_checked : box27686_1_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram283_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram284_run box27686_1_gram284_left_eq box27686_1_gram284_right_eq box27686_1_gram285_checked box27686_1_gram300_checked

private def box27686_1_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram283_right.bind (run row27686Orientation.signs 6 0xa941954175a3a471a451a351))).map Grid.toRows)
private def box27686_1_gram307_run0 : Option (Grid 12) := box27686_1_gram307_run0Rows.map Grid.ofRows
private theorem box27686_1_gram307_run0_eq : (box27686_1_gram283_right.bind (run row27686Orientation.signs 6 0xa941954175a3a471a451a351)) = box27686_1_gram307_run0 := by decide +kernel

private theorem box27686_1_gram307_run : box27686_1_gram283_right.bind (run row27686Orientation.signs 6 0xa941954175a3a471a451a351) = box27686_1_gram307_run0 :=
  box27686_1_gram307_run0_eq

private def box27686_1_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram307_run0 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram307_left : Option (Grid 12) := box27686_1_gram307_leftRows.map Grid.ofRows
private theorem box27686_1_gram307_left_eq : splitChild? row27686Orientation.signs box27686_1_gram307_run0 0 0 1 7 (-132902723294452) false = box27686_1_gram307_left := by decide +kernel

private def box27686_1_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram307_run0 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram307_right : Option (Grid 12) := box27686_1_gram307_rightRows.map Grid.ofRows
private theorem box27686_1_gram307_right_eq : splitChild? row27686Orientation.signs box27686_1_gram307_run0 0 0 1 7 (-132902723294452) true = box27686_1_gram307_right := by decide +kernel

private def box27686_1_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram307_left.bind (run row27686Orientation.signs 6 0x71a5a1757153537173517531))).map Grid.toRows)
private def box27686_1_gram308_run0 : Option (Grid 12) := box27686_1_gram308_run0Rows.map Grid.ofRows
private theorem box27686_1_gram308_run0_eq : (box27686_1_gram307_left.bind (run row27686Orientation.signs 6 0x71a5a1757153537173517531)) = box27686_1_gram308_run0 := by decide +kernel

private theorem box27686_1_gram308_run : box27686_1_gram307_left.bind (run row27686Orientation.signs 6 0x71a5a1757153537173517531) = box27686_1_gram308_run0 :=
  box27686_1_gram308_run0_eq

def box27686_1_gram308 : Tree 12 := .close 6 0x71a5a1757153537173517531
private theorem box27686_1_gram308_checked : box27686_1_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram307_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram308_run (by decide +kernel)

private def box27686_1_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram307_right.bind (run row27686Orientation.signs 13 0x75a35371a35175a35371735175a3a35173515073537197417031))).map Grid.toRows)
private def box27686_1_gram309_run0 : Option (Grid 12) := box27686_1_gram309_run0Rows.map Grid.ofRows
private theorem box27686_1_gram309_run0_eq : (box27686_1_gram307_right.bind (run row27686Orientation.signs 13 0x75a35371a35175a35371735175a3a35173515073537197417031)) = box27686_1_gram309_run0 := by decide +kernel

private theorem box27686_1_gram309_run : box27686_1_gram307_right.bind (run row27686Orientation.signs 13 0x75a35371a35175a35371735175a3a35173515073537197417031) = box27686_1_gram309_run0 :=
  box27686_1_gram309_run0_eq

private def box27686_1_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram309_run0 0 0 1 10 (180405787128448) false).map Grid.toRows)
private def box27686_1_gram309_left : Option (Grid 12) := box27686_1_gram309_leftRows.map Grid.ofRows
private theorem box27686_1_gram309_left_eq : splitChild? row27686Orientation.signs box27686_1_gram309_run0 0 0 1 10 (180405787128448) false = box27686_1_gram309_left := by decide +kernel

private def box27686_1_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram309_run0 0 0 1 10 (180405787128448) true).map Grid.toRows)
private def box27686_1_gram309_right : Option (Grid 12) := box27686_1_gram309_rightRows.map Grid.ofRows
private theorem box27686_1_gram309_right_eq : splitChild? row27686Orientation.signs box27686_1_gram309_run0 0 0 1 10 (180405787128448) true = box27686_1_gram309_right := by decide +kernel

private def box27686_1_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram309_left.bind (run row27686Orientation.signs 10 0x437598a387a3a940a471547153717351a0515031))).map Grid.toRows)
private def box27686_1_gram310_run0 : Option (Grid 12) := box27686_1_gram310_run0Rows.map Grid.ofRows
private theorem box27686_1_gram310_run0_eq : (box27686_1_gram309_left.bind (run row27686Orientation.signs 10 0x437598a387a3a940a471547153717351a0515031)) = box27686_1_gram310_run0 := by decide +kernel

private theorem box27686_1_gram310_run : box27686_1_gram309_left.bind (run row27686Orientation.signs 10 0x437598a387a3a940a471547153717351a0515031) = box27686_1_gram310_run0 :=
  box27686_1_gram310_run0_eq

private def box27686_1_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram310_run0 0 0 3 7 (29318181555558) false).map Grid.toRows)
private def box27686_1_gram310_left : Option (Grid 12) := box27686_1_gram310_leftRows.map Grid.ofRows
private theorem box27686_1_gram310_left_eq : splitChild? row27686Orientation.signs box27686_1_gram310_run0 0 0 3 7 (29318181555558) false = box27686_1_gram310_left := by decide +kernel

private def box27686_1_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram310_run0 0 0 3 7 (29318181555558) true).map Grid.toRows)
private def box27686_1_gram310_right : Option (Grid 12) := box27686_1_gram310_rightRows.map Grid.ofRows
private theorem box27686_1_gram310_right_eq : splitChild? row27686Orientation.signs box27686_1_gram310_run0 0 0 3 7 (29318181555558) true = box27686_1_gram310_right := by decide +kernel

private def box27686_1_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram310_left.bind (run row27686Orientation.signs 19 0x75a3a3519840849380738471537184a775a387939840974084a787a380a384934371a3517031))).map Grid.toRows)
private def box27686_1_gram311_run0 : Option (Grid 12) := box27686_1_gram311_run0Rows.map Grid.ofRows
private theorem box27686_1_gram311_run0_eq : (box27686_1_gram310_left.bind (run row27686Orientation.signs 19 0x75a3a3519840849380738471537184a775a387939840974084a787a380a384934371a3517031)) = box27686_1_gram311_run0 := by decide +kernel

private theorem box27686_1_gram311_run : box27686_1_gram310_left.bind (run row27686Orientation.signs 19 0x75a3a3519840849380738471537184a775a387939840974084a787a380a384934371a3517031) = box27686_1_gram311_run0 :=
  box27686_1_gram311_run0_eq

private def box27686_1_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram311_run0 0 0 1 7 (-121026957335953) false).map Grid.toRows)
private def box27686_1_gram311_left : Option (Grid 12) := box27686_1_gram311_leftRows.map Grid.ofRows
private theorem box27686_1_gram311_left_eq : splitChild? row27686Orientation.signs box27686_1_gram311_run0 0 0 1 7 (-121026957335953) false = box27686_1_gram311_left := by decide +kernel

private def box27686_1_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram311_run0 0 0 1 7 (-121026957335953) true).map Grid.toRows)
private def box27686_1_gram311_right : Option (Grid 12) := box27686_1_gram311_rightRows.map Grid.ofRows
private theorem box27686_1_gram311_right_eq : splitChild? row27686Orientation.signs box27686_1_gram311_run0 0 0 1 7 (-121026957335953) true = box27686_1_gram311_right := by decide +kernel

private def box27686_1_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram311_left.bind (run row27686Orientation.signs 16 0x907497a3a9839873a351874140319740a37575a3849384715371437175317031))).map Grid.toRows)
private def box27686_1_gram312_run0 : Option (Grid 12) := box27686_1_gram312_run0Rows.map Grid.ofRows
private theorem box27686_1_gram312_run0_eq : (box27686_1_gram311_left.bind (run row27686Orientation.signs 16 0x907497a3a9839873a351874140319740a37575a3849384715371437175317031)) = box27686_1_gram312_run0 := by decide +kernel

private theorem box27686_1_gram312_run : box27686_1_gram311_left.bind (run row27686Orientation.signs 16 0x907497a3a9839873a351874140319740a37575a3849384715371437175317031) = box27686_1_gram312_run0 :=
  box27686_1_gram312_run0_eq

def box27686_1_gram312 : Tree 12 := .close 16 0x907497a3a9839873a351874140319740a37575a3849384715371437175317031
private theorem box27686_1_gram312_checked : box27686_1_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram311_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram312_run (by decide +kernel)

private def box27686_1_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram311_right.bind (run row27686Orientation.signs 32 0xb7a8b39887a375a3b78398735371a35187a375a35371a351b39875a398735371a35187a375a35371a351974075a38793987390735371a351974075a3879390735371a351974075a390735371974075a390735371a341403132709740a47143717031))).map Grid.toRows)
private def box27686_1_gram313_run0 : Option (Grid 12) := box27686_1_gram313_run0Rows.map Grid.ofRows
private theorem box27686_1_gram313_run0_eq : (box27686_1_gram311_right.bind (run row27686Orientation.signs 32 0xb7a8b39887a375a3b78398735371a35187a375a35371a351b39875a398735371a35187a375a35371a351974075a38793987390735371a351974075a3879390735371a351974075a390735371974075a390735371a341403132709740a47143717031)) = box27686_1_gram313_run0 := by decide +kernel

private def box27686_1_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram313_run0.bind (run row27686Orientation.signs 17 0xb7a8b39887a375a3b78398735371a35187a375a35371a351b39875a398735371a351))).map Grid.toRows)
private def box27686_1_gram313_run32 : Option (Grid 12) := box27686_1_gram313_run32Rows.map Grid.ofRows
private theorem box27686_1_gram313_run32_eq : (box27686_1_gram313_run0.bind (run row27686Orientation.signs 17 0xb7a8b39887a375a3b78398735371a35187a375a35371a351b39875a398735371a351)) = box27686_1_gram313_run32 := by decide +kernel

private theorem box27686_1_gram313_run : box27686_1_gram311_right.bind (run row27686Orientation.signs 49 0xb7a8b39887a375a3b78398735371a35187a375a35371a351b39875a398735371a35187a375a35371a351974075a38793987390735371a351974075a3879390735371a351974075a390735371974075a390735371a341403132709740a47143717031) = box27686_1_gram313_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb7a8b39887a375a3b78398735371a35187a375a35371a351b39875a398735371a35187a375a35371a351974075a38793987390735371a351974075a3879390735371a351974075a390735371974075a390735371a341403132709740a47143717031 box27686_1_gram313_run0_eq (box27686_1_gram313_run32_eq)

private def box27686_1_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram313_run32 0 0 1 10 (168530021169949) false).map Grid.toRows)
private def box27686_1_gram313_left : Option (Grid 12) := box27686_1_gram313_leftRows.map Grid.ofRows
private theorem box27686_1_gram313_left_eq : splitChild? row27686Orientation.signs box27686_1_gram313_run32 0 0 1 10 (168530021169949) false = box27686_1_gram313_left := by decide +kernel

private def box27686_1_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram313_run32 0 0 1 10 (168530021169949) true).map Grid.toRows)
private def box27686_1_gram313_right : Option (Grid 12) := box27686_1_gram313_rightRows.map Grid.ofRows
private theorem box27686_1_gram313_right_eq : splitChild? row27686Orientation.signs box27686_1_gram313_run32 0 0 1 10 (168530021169949) true = box27686_1_gram313_right := by decide +kernel

private def box27686_1_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram313_left.bind (run row27686Orientation.signs 32 0x32b5b265b2a3b573a2735273ba3232a0b3a9b7a8b26587a3a983b783b573a2735273ba325371a34132a0a940b7a8b398b26587a39873b573a273527375a1a4715371a051a3415031))).map Grid.toRows)
private def box27686_1_gram314_run0 : Option (Grid 12) := box27686_1_gram314_run0Rows.map Grid.ofRows
private theorem box27686_1_gram314_run0_eq : (box27686_1_gram313_left.bind (run row27686Orientation.signs 32 0x32b5b265b2a3b573a2735273ba3232a0b3a9b7a8b26587a3a983b783b573a2735273ba325371a34132a0a940b7a8b398b26587a39873b573a273527375a1a4715371a051a3415031)) = box27686_1_gram314_run0 := by decide +kernel

private def box27686_1_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram314_run0.bind (run row27686Orientation.signs 4 0x32b5b265b2a3b573))).map Grid.toRows)
private def box27686_1_gram314_run32 : Option (Grid 12) := box27686_1_gram314_run32Rows.map Grid.ofRows
private theorem box27686_1_gram314_run32_eq : (box27686_1_gram314_run0.bind (run row27686Orientation.signs 4 0x32b5b265b2a3b573)) = box27686_1_gram314_run32 := by decide +kernel

private theorem box27686_1_gram314_run : box27686_1_gram313_left.bind (run row27686Orientation.signs 36 0x32b5b265b2a3b573a2735273ba3232a0b3a9b7a8b26587a3a983b783b573a2735273ba325371a34132a0a940b7a8b398b26587a39873b573a273527375a1a4715371a051a3415031) = box27686_1_gram314_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x32b5b265b2a3b573a2735273ba3232a0b3a9b7a8b26587a3a983b783b573a2735273ba325371a34132a0a940b7a8b398b26587a39873b573a273527375a1a4715371a051a3415031 box27686_1_gram314_run0_eq (box27686_1_gram314_run32_eq)

def box27686_1_gram314 : Tree 12 := .close 36 0x32b5b265b2a3b573a2735273ba3232a0b3a9b7a8b26587a3a983b783b573a2735273ba325371a34132a0a940b7a8b398b26587a39873b573a273527375a1a4715371a051a3415031
private theorem box27686_1_gram314_checked : box27686_1_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram313_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram314_run (by decide +kernel)

private def box27686_1_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram313_right.bind (run row27686Orientation.signs 12 0x52b6b2a3b573a27332a0b7a8ba83a273527375a1a351a051))).map Grid.toRows)
private def box27686_1_gram315_run0 : Option (Grid 12) := box27686_1_gram315_run0Rows.map Grid.ofRows
private theorem box27686_1_gram315_run0_eq : (box27686_1_gram313_right.bind (run row27686Orientation.signs 12 0x52b6b2a3b573a27332a0b7a8ba83a273527375a1a351a051)) = box27686_1_gram315_run0 := by decide +kernel

private theorem box27686_1_gram315_run : box27686_1_gram313_right.bind (run row27686Orientation.signs 12 0x52b6b2a3b573a27332a0b7a8ba83a273527375a1a351a051) = box27686_1_gram315_run0 :=
  box27686_1_gram315_run0_eq

def box27686_1_gram315 : Tree 12 := .close 12 0x52b6b2a3b573a27332a0b7a8ba83a273527375a1a351a051
private theorem box27686_1_gram315_checked : box27686_1_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram313_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram315_run (by decide +kernel)

def box27686_1_gram313 : Tree 12 := .split 49 0xb7a8b39887a375a3b78398735371a35187a375a35371a351b39875a398735371a35187a375a35371a351974075a38793987390735371a351974075a3879390735371a351974075a390735371974075a390735371a341403132709740a47143717031 1 10 (168530021169949) box27686_1_gram314 box27686_1_gram315
private theorem box27686_1_gram313_checked : box27686_1_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram311_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram313_run box27686_1_gram313_left_eq box27686_1_gram313_right_eq box27686_1_gram314_checked box27686_1_gram315_checked

def box27686_1_gram311 : Tree 12 := .split 19 0x75a3a3519840849380738471537184a775a387939840974084a787a380a384934371a3517031 1 7 (-121026957335953) box27686_1_gram312 box27686_1_gram313
private theorem box27686_1_gram311_checked : box27686_1_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram310_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram311_run box27686_1_gram311_left_eq box27686_1_gram311_right_eq box27686_1_gram312_checked box27686_1_gram313_checked

private def box27686_1_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram310_right.bind (run row27686Orientation.signs 24 0xa493a983a4714371a3517351a940984084a771a5a475a375a17587a375a38493a0738073547153714371a35175317031))).map Grid.toRows)
private def box27686_1_gram316_run0 : Option (Grid 12) := box27686_1_gram316_run0Rows.map Grid.ofRows
private theorem box27686_1_gram316_run0_eq : (box27686_1_gram310_right.bind (run row27686Orientation.signs 24 0xa493a983a4714371a3517351a940984084a771a5a475a375a17587a375a38493a0738073547153714371a35175317031)) = box27686_1_gram316_run0 := by decide +kernel

private theorem box27686_1_gram316_run : box27686_1_gram310_right.bind (run row27686Orientation.signs 24 0xa493a983a4714371a3517351a940984084a771a5a475a375a17587a375a38493a0738073547153714371a35175317031) = box27686_1_gram316_run0 :=
  box27686_1_gram316_run0_eq

def box27686_1_gram316 : Tree 12 := .close 24 0xa493a983a4714371a3517351a940984084a771a5a475a375a17587a375a38493a0738073547153714371a35175317031
private theorem box27686_1_gram316_checked : box27686_1_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram310_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram316_run (by decide +kernel)

def box27686_1_gram310 : Tree 12 := .split 10 0x437598a387a3a940a471547153717351a0515031 3 7 (29318181555558) box27686_1_gram311 box27686_1_gram316
private theorem box27686_1_gram310_checked : box27686_1_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram309_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram310_run box27686_1_gram310_left_eq box27686_1_gram310_right_eq box27686_1_gram311_checked box27686_1_gram316_checked

private def box27686_1_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram309_right.bind (run row27686Orientation.signs 32 0x85b995b89873b5739573857385a1b7815371735187419740b7a8b398705497a387a375a381a390a38493b193ba83a98398739173a1537153914384715371a3517351703150314031a94098409740b3a84375705497a387a375a381a390a380a354715371a3517351a03170314031a94084a743a7437587a375a3a983a47154715371a451a3517351a051a031))).map Grid.toRows)
private def box27686_1_gram317_run0 : Option (Grid 12) := box27686_1_gram317_run0Rows.map Grid.ofRows
private theorem box27686_1_gram317_run0_eq : (box27686_1_gram309_right.bind (run row27686Orientation.signs 32 0x85b995b89873b5739573857385a1b7815371735187419740b7a8b398705497a387a375a381a390a38493b193ba83a98398739173a1537153914384715371a3517351703150314031a94098409740b3a84375705497a387a375a381a390a380a354715371a3517351a03170314031a94084a743a7437587a375a3a983a47154715371a451a3517351a051a031)) = box27686_1_gram317_run0 := by decide +kernel

private def box27686_1_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram317_run0.bind (run row27686Orientation.signs 32 0x85b995b89873b5739573857385a1b7815371735187419740b7a8b398705497a387a375a381a390a38493b193ba83a98398739173a1537153914384715371a3517351703150314031a9409840))).map Grid.toRows)
private def box27686_1_gram317_run32 : Option (Grid 12) := box27686_1_gram317_run32Rows.map Grid.ofRows
private theorem box27686_1_gram317_run32_eq : (box27686_1_gram317_run0.bind (run row27686Orientation.signs 32 0x85b995b89873b5739573857385a1b7815371735187419740b7a8b398705497a387a375a381a390a38493b193ba83a98398739173a1537153914384715371a3517351703150314031a9409840)) = box27686_1_gram317_run32 := by decide +kernel

private def box27686_1_gram317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram317_run32.bind (run row27686Orientation.signs 6 0x85b995b89873b57395738573))).map Grid.toRows)
private def box27686_1_gram317_run64 : Option (Grid 12) := box27686_1_gram317_run64Rows.map Grid.ofRows
private theorem box27686_1_gram317_run64_eq : (box27686_1_gram317_run32.bind (run row27686Orientation.signs 6 0x85b995b89873b57395738573)) = box27686_1_gram317_run64 := by decide +kernel

private theorem box27686_1_gram317_run : box27686_1_gram309_right.bind (run row27686Orientation.signs 70 0x85b995b89873b5739573857385a1b7815371735187419740b7a8b398705497a387a375a381a390a38493b193ba83a98398739173a1537153914384715371a3517351703150314031a94098409740b3a84375705497a387a375a381a390a380a354715371a3517351a03170314031a94084a743a7437587a375a3a983a47154715371a451a3517351a051a031) = box27686_1_gram317_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x85b995b89873b5739573857385a1b7815371735187419740b7a8b398705497a387a375a381a390a38493b193ba83a98398739173a1537153914384715371a3517351703150314031a94098409740b3a84375705497a387a375a381a390a380a354715371a3517351a03170314031a94084a743a7437587a375a3a983a47154715371a451a3517351a051a031 box27686_1_gram317_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x85b995b89873b5739573857385a1b7815371735187419740b7a8b398705497a387a375a381a390a38493b193ba83a98398739173a1537153914384715371a3517351703150314031a9409840 box27686_1_gram317_run32_eq (box27686_1_gram317_run64_eq))

def box27686_1_gram317 : Tree 12 := .close 70 0x85b995b89873b5739573857385a1b7815371735187419740b7a8b398705497a387a375a381a390a38493b193ba83a98398739173a1537153914384715371a3517351703150314031a94098409740b3a84375705497a387a375a381a390a380a354715371a3517351a03170314031a94084a743a7437587a375a3a983a47154715371a451a3517351a051a031
private theorem box27686_1_gram317_checked : box27686_1_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram309_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram317_run (by decide +kernel)

def box27686_1_gram309 : Tree 12 := .split 13 0x75a35371a35175a35371735175a3a35173515073537197417031 1 10 (180405787128448) box27686_1_gram310 box27686_1_gram317
private theorem box27686_1_gram309_checked : box27686_1_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram307_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram309_run box27686_1_gram309_left_eq box27686_1_gram309_right_eq box27686_1_gram310_checked box27686_1_gram317_checked

def box27686_1_gram307 : Tree 12 := .split 6 0xa941954175a3a471a451a351 1 7 (-132902723294452) box27686_1_gram308 box27686_1_gram309
private theorem box27686_1_gram307_checked : box27686_1_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram283_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram307_run box27686_1_gram307_left_eq box27686_1_gram307_right_eq box27686_1_gram308_checked box27686_1_gram309_checked

def box27686_1_gram283 : Tree 12 := .split 0 0x0 1 10 (156654255211450) box27686_1_gram284 box27686_1_gram307
private theorem box27686_1_gram283_checked : box27686_1_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram281_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram283_run box27686_1_gram283_left_eq box27686_1_gram283_right_eq box27686_1_gram284_checked box27686_1_gram307_checked

def box27686_1_gram281 : Tree 12 := .split 0 0x0 1 7 (-156654255211450) box27686_1_gram282 box27686_1_gram283
private theorem box27686_1_gram281_checked : box27686_1_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram280_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram281_run box27686_1_gram281_left_eq box27686_1_gram281_right_eq box27686_1_gram282_checked box27686_1_gram283_checked

private def box27686_1_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram280_right.bind (run row27686Orientation.signs 10 0x73212130321071a532717531213071a532717531))).map Grid.toRows)
private def box27686_1_gram318_run0 : Option (Grid 12) := box27686_1_gram318_run0Rows.map Grid.ofRows
private theorem box27686_1_gram318_run0_eq : (box27686_1_gram280_right.bind (run row27686Orientation.signs 10 0x73212130321071a532717531213071a532717531)) = box27686_1_gram318_run0 := by decide +kernel

private theorem box27686_1_gram318_run : box27686_1_gram280_right.bind (run row27686Orientation.signs 10 0x73212130321071a532717531213071a532717531) = box27686_1_gram318_run0 :=
  box27686_1_gram318_run0_eq

def box27686_1_gram318 : Tree 12 := .close 10 0x73212130321071a532717531213071a532717531
private theorem box27686_1_gram318_checked : box27686_1_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram280_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram318_run (by decide +kernel)

def box27686_1_gram280 : Tree 12 := .split 0 0x0 3 7 (58435065940824) box27686_1_gram281 box27686_1_gram318
theorem box27686_1_gram280_checked : box27686_1_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram240_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram280_run box27686_1_gram280_left_eq box27686_1_gram280_right_eq box27686_1_gram281_checked box27686_1_gram318_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
