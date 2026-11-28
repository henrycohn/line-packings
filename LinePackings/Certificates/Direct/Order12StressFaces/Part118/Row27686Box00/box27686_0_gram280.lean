module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram280_run : box27686_0_gram240_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram240_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram240_right

private def box27686_0_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram240_right 0 0 3 7 (58091849134409) false).map Grid.toRows)
private def box27686_0_gram280_left : Option (Grid 12) := box27686_0_gram280_leftRows.map Grid.ofRows
private theorem box27686_0_gram280_left_eq : splitChild? row27686Orientation.signs box27686_0_gram240_right 0 0 3 7 (58091849134409) false = box27686_0_gram280_left := by decide +kernel

private def box27686_0_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram240_right 0 0 3 7 (58091849134409) true).map Grid.toRows)
private def box27686_0_gram280_right : Option (Grid 12) := box27686_0_gram280_rightRows.map Grid.ofRows
private theorem box27686_0_gram280_right_eq : splitChild? row27686Orientation.signs box27686_0_gram240_right 0 0 3 7 (58091849134409) true = box27686_0_gram280_right := by decide +kernel

private def box27686_0_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram280_left.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
private def box27686_0_gram281_run0 : Option (Grid 12) := box27686_0_gram281_run0Rows.map Grid.ofRows
private theorem box27686_0_gram281_run0_eq : (box27686_0_gram280_left.bind (run row27686Orientation.signs 1 0x2173)) = box27686_0_gram281_run0 := by decide +kernel

private theorem box27686_0_gram281_run : box27686_0_gram280_left.bind (run row27686Orientation.signs 1 0x2173) = box27686_0_gram281_run0 :=
  box27686_0_gram281_run0_eq

private def box27686_0_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram281_run0 0 0 1 7 (-156381920337463) false).map Grid.toRows)
private def box27686_0_gram281_left : Option (Grid 12) := box27686_0_gram281_leftRows.map Grid.ofRows
private theorem box27686_0_gram281_left_eq : splitChild? row27686Orientation.signs box27686_0_gram281_run0 0 0 1 7 (-156381920337463) false = box27686_0_gram281_left := by decide +kernel

private def box27686_0_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram281_run0 0 0 1 7 (-156381920337463) true).map Grid.toRows)
private def box27686_0_gram281_right : Option (Grid 12) := box27686_0_gram281_rightRows.map Grid.ofRows
private theorem box27686_0_gram281_right_eq : splitChild? row27686Orientation.signs box27686_0_gram281_run0 0 0 1 7 (-156381920337463) true = box27686_0_gram281_right := by decide +kernel

private def box27686_0_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram281_left.bind (run row27686Orientation.signs 32 0xa983a973a372a25152319821a3217321a940974021303210a9749174a27392739173a0739073a471a351a25152317031732153219740923082307130213032102173327170313210))).map Grid.toRows)
private def box27686_0_gram282_run0 : Option (Grid 12) := box27686_0_gram282_run0Rows.map Grid.ofRows
private theorem box27686_0_gram282_run0_eq : (box27686_0_gram281_left.bind (run row27686Orientation.signs 32 0xa983a973a372a25152319821a3217321a940974021303210a9749174a27392739173a0739073a471a351a25152317031732153219740923082307130213032102173327170313210)) = box27686_0_gram282_run0 := by decide +kernel

private def box27686_0_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram282_run0.bind (run row27686Orientation.signs 4 0xa983a973a372a251))).map Grid.toRows)
private def box27686_0_gram282_run32 : Option (Grid 12) := box27686_0_gram282_run32Rows.map Grid.ofRows
private theorem box27686_0_gram282_run32_eq : (box27686_0_gram282_run0.bind (run row27686Orientation.signs 4 0xa983a973a372a251)) = box27686_0_gram282_run32 := by decide +kernel

private theorem box27686_0_gram282_run : box27686_0_gram281_left.bind (run row27686Orientation.signs 36 0xa983a973a372a25152319821a3217321a940974021303210a9749174a27392739173a0739073a471a351a25152317031732153219740923082307130213032102173327170313210) = box27686_0_gram282_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa983a973a372a25152319821a3217321a940974021303210a9749174a27392739173a0739073a471a351a25152317031732153219740923082307130213032102173327170313210 box27686_0_gram282_run0_eq (box27686_0_gram282_run32_eq)

def box27686_0_gram282 : Tree 12 := .close 36 0xa983a973a372a25152319821a3217321a940974021303210a9749174a27392739173a0739073a471a351a25152317031732153219740923082307130213032102173327170313210
private theorem box27686_0_gram282_checked : box27686_0_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram281_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram282_run (by decide +kernel)

private theorem box27686_0_gram283_run : box27686_0_gram281_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram281_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram281_right

private def box27686_0_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram281_right 0 0 1 10 (156381920337462) false).map Grid.toRows)
private def box27686_0_gram283_left : Option (Grid 12) := box27686_0_gram283_leftRows.map Grid.ofRows
private theorem box27686_0_gram283_left_eq : splitChild? row27686Orientation.signs box27686_0_gram281_right 0 0 1 10 (156381920337462) false = box27686_0_gram283_left := by decide +kernel

private def box27686_0_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram281_right 0 0 1 10 (156381920337462) true).map Grid.toRows)
private def box27686_0_gram283_right : Option (Grid 12) := box27686_0_gram283_rightRows.map Grid.ofRows
private theorem box27686_0_gram283_right_eq : splitChild? row27686Orientation.signs box27686_0_gram281_right 0 0 1 10 (156381920337462) true = box27686_0_gram283_right := by decide +kernel

private def box27686_0_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram283_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
private def box27686_0_gram284_run0 : Option (Grid 12) := box27686_0_gram284_run0Rows.map Grid.ofRows
private theorem box27686_0_gram284_run0_eq : (box27686_0_gram283_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_0_gram284_run0 := by decide +kernel

private theorem box27686_0_gram284_run : box27686_0_gram283_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_0_gram284_run0 :=
  box27686_0_gram284_run0_eq

private def box27686_0_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram284_run0 0 0 3 7 (33778390474814) false).map Grid.toRows)
private def box27686_0_gram284_left : Option (Grid 12) := box27686_0_gram284_leftRows.map Grid.ofRows
private theorem box27686_0_gram284_left_eq : splitChild? row27686Orientation.signs box27686_0_gram284_run0 0 0 3 7 (33778390474814) false = box27686_0_gram284_left := by decide +kernel

private def box27686_0_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram284_run0 0 0 3 7 (33778390474814) true).map Grid.toRows)
private def box27686_0_gram284_right : Option (Grid 12) := box27686_0_gram284_rightRows.map Grid.ofRows
private theorem box27686_0_gram284_right_eq : splitChild? row27686Orientation.signs box27686_0_gram284_run0 0 0 3 7 (33778390474814) true = box27686_0_gram284_right := by decide +kernel

private def box27686_0_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram284_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_0_gram285_run0 : Option (Grid 12) := box27686_0_gram285_run0Rows.map Grid.ofRows
private theorem box27686_0_gram285_run0_eq : (box27686_0_gram284_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_0_gram285_run0 := by decide +kernel

private theorem box27686_0_gram285_run : box27686_0_gram284_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_0_gram285_run0 :=
  box27686_0_gram285_run0_eq

private def box27686_0_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram285_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram285_left : Option (Grid 12) := box27686_0_gram285_leftRows.map Grid.ofRows
private theorem box27686_0_gram285_left_eq : splitChild? row27686Orientation.signs box27686_0_gram285_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram285_left := by decide +kernel

private def box27686_0_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram285_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram285_right : Option (Grid 12) := box27686_0_gram285_rightRows.map Grid.ofRows
private theorem box27686_0_gram285_right_eq : splitChild? row27686Orientation.signs box27686_0_gram285_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram285_right := by decide +kernel

private def box27686_0_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram285_left.bind (run row27686Orientation.signs 9 0x97404031437143759574507375a175317031))).map Grid.toRows)
private def box27686_0_gram286_run0 : Option (Grid 12) := box27686_0_gram286_run0Rows.map Grid.ofRows
private theorem box27686_0_gram286_run0_eq : (box27686_0_gram285_left.bind (run row27686Orientation.signs 9 0x97404031437143759574507375a175317031)) = box27686_0_gram286_run0 := by decide +kernel

private theorem box27686_0_gram286_run : box27686_0_gram285_left.bind (run row27686Orientation.signs 9 0x97404031437143759574507375a175317031) = box27686_0_gram286_run0 :=
  box27686_0_gram286_run0_eq

private def box27686_0_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram286_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram286_left : Option (Grid 12) := box27686_0_gram286_leftRows.map Grid.ofRows
private theorem box27686_0_gram286_left_eq : splitChild? row27686Orientation.signs box27686_0_gram286_run0 0 0 1 10 (132586579960203) false = box27686_0_gram286_left := by decide +kernel

private def box27686_0_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram286_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram286_right : Option (Grid 12) := box27686_0_gram286_rightRows.map Grid.ofRows
private theorem box27686_0_gram286_right_eq : splitChild? row27686Orientation.signs box27686_0_gram286_run0 0 0 1 10 (132586579960203) true = box27686_0_gram286_right := by decide +kernel

private def box27686_0_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram286_left.bind (run row27686Orientation.signs 32 0xa983a341a490a940984080a984a787a387938493a983a073a341a4909870a983a07390738073a341a49098709740873080a987a3a983a07390738073a341a490a940974087a3a98390739853a041a370957375a1a471a051a341))).map Grid.toRows)
private def box27686_0_gram287_run0 : Option (Grid 12) := box27686_0_gram287_run0Rows.map Grid.ofRows
private theorem box27686_0_gram287_run0_eq : (box27686_0_gram286_left.bind (run row27686Orientation.signs 32 0xa983a341a490a940984080a984a787a387938493a983a073a341a4909870a983a07390738073a341a49098709740873080a987a3a983a07390738073a341a490a940974087a3a98390739853a041a370957375a1a471a051a341)) = box27686_0_gram287_run0 := by decide +kernel

private def box27686_0_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram287_run0.bind (run row27686Orientation.signs 13 0xa983a341a490a940984080a984a787a387938493a983a073a341))).map Grid.toRows)
private def box27686_0_gram287_run32 : Option (Grid 12) := box27686_0_gram287_run32Rows.map Grid.ofRows
private theorem box27686_0_gram287_run32_eq : (box27686_0_gram287_run0.bind (run row27686Orientation.signs 13 0xa983a341a490a940984080a984a787a387938493a983a073a341)) = box27686_0_gram287_run32 := by decide +kernel

private theorem box27686_0_gram287_run : box27686_0_gram286_left.bind (run row27686Orientation.signs 45 0xa983a341a490a940984080a984a787a387938493a983a073a341a4909870a983a07390738073a341a49098709740873080a987a3a983a07390738073a341a490a940974087a3a98390739853a041a370957375a1a471a051a341) = box27686_0_gram287_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa983a341a490a940984080a984a787a387938493a983a073a341a4909870a983a07390738073a341a49098709740873080a987a3a983a07390738073a341a490a940974087a3a98390739853a041a370957375a1a471a051a341 box27686_0_gram287_run0_eq (box27686_0_gram287_run32_eq)

def box27686_0_gram287 : Tree 12 := .close 45 0xa983a341a490a940984080a984a787a387938493a983a073a341a4909870a983a07390738073a341a49098709740873080a987a3a983a07390738073a341a490a940974087a3a98390739853a041a370957375a1a471a051a341
private theorem box27686_0_gram287_checked : box27686_0_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram286_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram287_run (by decide +kernel)

private def box27686_0_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram286_right.bind (run row27686Orientation.signs 17 0xa9839870a940a37587a380a3907353717051a341a041a375507375a1a471a451a051))).map Grid.toRows)
private def box27686_0_gram288_run0 : Option (Grid 12) := box27686_0_gram288_run0Rows.map Grid.ofRows
private theorem box27686_0_gram288_run0_eq : (box27686_0_gram286_right.bind (run row27686Orientation.signs 17 0xa9839870a940a37587a380a3907353717051a341a041a375507375a1a471a451a051)) = box27686_0_gram288_run0 := by decide +kernel

private theorem box27686_0_gram288_run : box27686_0_gram286_right.bind (run row27686Orientation.signs 17 0xa9839870a940a37587a380a3907353717051a341a041a375507375a1a471a451a051) = box27686_0_gram288_run0 :=
  box27686_0_gram288_run0_eq

def box27686_0_gram288 : Tree 12 := .close 17 0xa9839870a940a37587a380a3907353717051a341a041a375507375a1a471a451a051
private theorem box27686_0_gram288_checked : box27686_0_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram286_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram288_run (by decide +kernel)

def box27686_0_gram286 : Tree 12 := .split 9 0x97404031437143759574507375a175317031 1 10 (132586579960203) box27686_0_gram287 box27686_0_gram288
private theorem box27686_0_gram286_checked : box27686_0_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram285_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram286_run box27686_0_gram286_left_eq box27686_0_gram286_right_eq box27686_0_gram287_checked box27686_0_gram288_checked

private def box27686_0_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram285_right.bind (run row27686Orientation.signs 5 0x9740507375a197417031))).map Grid.toRows)
private def box27686_0_gram289_run0 : Option (Grid 12) := box27686_0_gram289_run0Rows.map Grid.ofRows
private theorem box27686_0_gram289_run0_eq : (box27686_0_gram285_right.bind (run row27686Orientation.signs 5 0x9740507375a197417031)) = box27686_0_gram289_run0 := by decide +kernel

private theorem box27686_0_gram289_run : box27686_0_gram285_right.bind (run row27686Orientation.signs 5 0x9740507375a197417031) = box27686_0_gram289_run0 :=
  box27686_0_gram289_run0_eq

private def box27686_0_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram289_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram289_left : Option (Grid 12) := box27686_0_gram289_leftRows.map Grid.ofRows
private theorem box27686_0_gram289_left_eq : splitChild? row27686Orientation.signs box27686_0_gram289_run0 0 0 1 10 (132586579960203) false = box27686_0_gram289_left := by decide +kernel

private def box27686_0_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram289_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram289_right : Option (Grid 12) := box27686_0_gram289_rightRows.map Grid.ofRows
private theorem box27686_0_gram289_right_eq : splitChild? row27686Orientation.signs box27686_0_gram289_run0 0 0 1 10 (132586579960203) true = box27686_0_gram289_right := by decide +kernel

private def box27686_0_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram289_left.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_0_gram290_run0 : Option (Grid 12) := box27686_0_gram290_run0Rows.map Grid.ofRows
private theorem box27686_0_gram290_run0_eq : (box27686_0_gram289_left.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_0_gram290_run0 := by decide +kernel

private theorem box27686_0_gram290_run : box27686_0_gram289_left.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_0_gram290_run0 :=
  box27686_0_gram290_run0_eq

private def box27686_0_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram290_run0 0 0 3 7 (21621661145016) false).map Grid.toRows)
private def box27686_0_gram290_left : Option (Grid 12) := box27686_0_gram290_leftRows.map Grid.ofRows
private theorem box27686_0_gram290_left_eq : splitChild? row27686Orientation.signs box27686_0_gram290_run0 0 0 3 7 (21621661145016) false = box27686_0_gram290_left := by decide +kernel

private def box27686_0_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram290_run0 0 0 3 7 (21621661145016) true).map Grid.toRows)
private def box27686_0_gram290_right : Option (Grid 12) := box27686_0_gram290_rightRows.map Grid.ofRows
private theorem box27686_0_gram290_right_eq : splitChild? row27686Orientation.signs box27686_0_gram290_run0 0 0 3 7 (21621661145016) true = box27686_0_gram290_right := by decide +kernel

private def box27686_0_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram290_left.bind (run row27686Orientation.signs 21 0x73a88793a341a490a9409840974084a787938493a98380739871a0414031974087a39173a37143717031))).map Grid.toRows)
private def box27686_0_gram291_run0 : Option (Grid 12) := box27686_0_gram291_run0Rows.map Grid.ofRows
private theorem box27686_0_gram291_run0_eq : (box27686_0_gram290_left.bind (run row27686Orientation.signs 21 0x73a88793a341a490a9409840974084a787938493a98380739871a0414031974087a39173a37143717031)) = box27686_0_gram291_run0 := by decide +kernel

private theorem box27686_0_gram291_run : box27686_0_gram290_left.bind (run row27686Orientation.signs 21 0x73a88793a341a490a9409840974084a787938493a98380739871a0414031974087a39173a37143717031) = box27686_0_gram291_run0 :=
  box27686_0_gram291_run0_eq

def box27686_0_gram291 : Tree 12 := .close 21 0x73a88793a341a490a9409840974084a787938493a98380739871a0414031974087a39173a37143717031
private theorem box27686_0_gram291_checked : box27686_0_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram290_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram291_run (by decide +kernel)

private def box27686_0_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram290_right.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490987087a3a983a073907380739871a3414031a940974087a39173a37143717031))).map Grid.toRows)
private def box27686_0_gram292_run0 : Option (Grid 12) := box27686_0_gram292_run0Rows.map Grid.ofRows
private theorem box27686_0_gram292_run0_eq : (box27686_0_gram290_right.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490987087a3a983a073907380739871a3414031a940974087a39173a37143717031)) = box27686_0_gram292_run0 := by decide +kernel

private theorem box27686_0_gram292_run : box27686_0_gram290_right.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490987087a3a983a073907380739871a3414031a940974087a39173a37143717031) = box27686_0_gram292_run0 :=
  box27686_0_gram292_run0_eq

def box27686_0_gram292 : Tree 12 := .close 21 0xa094a983a073a341a490987087a3a983a073907380739871a3414031a940974087a39173a37143717031
private theorem box27686_0_gram292_checked : box27686_0_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram290_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram292_run (by decide +kernel)

def box27686_0_gram290 : Tree 12 := .split 3 0xa341a471a051 3 7 (21621661145016) box27686_0_gram291 box27686_0_gram292
private theorem box27686_0_gram290_checked : box27686_0_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram289_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram290_run box27686_0_gram290_left_eq box27686_0_gram290_right_eq box27686_0_gram291_checked box27686_0_gram292_checked

private def box27686_0_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram289_right.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_0_gram293_run0 : Option (Grid 12) := box27686_0_gram293_run0Rows.map Grid.ofRows
private theorem box27686_0_gram293_run0_eq : (box27686_0_gram289_right.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_0_gram293_run0 := by decide +kernel

private theorem box27686_0_gram293_run : box27686_0_gram289_right.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_0_gram293_run0 :=
  box27686_0_gram293_run0_eq

private def box27686_0_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram293_run0 0 0 3 7 (21621661145016) false).map Grid.toRows)
private def box27686_0_gram293_left : Option (Grid 12) := box27686_0_gram293_leftRows.map Grid.ofRows
private theorem box27686_0_gram293_left_eq : splitChild? row27686Orientation.signs box27686_0_gram293_run0 0 0 3 7 (21621661145016) false = box27686_0_gram293_left := by decide +kernel

private def box27686_0_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram293_run0 0 0 3 7 (21621661145016) true).map Grid.toRows)
private def box27686_0_gram293_right : Option (Grid 12) := box27686_0_gram293_rightRows.map Grid.ofRows
private theorem box27686_0_gram293_right_eq : splitChild? row27686Orientation.signs box27686_0_gram293_run0 0 0 3 7 (21621661145016) true = box27686_0_gram293_right := by decide +kernel

private def box27686_0_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram293_left.bind (run row27686Orientation.signs 24 0x984084a787938493984084939840974084a7879384939073879180919871a9409740917380734031974087a343717031))).map Grid.toRows)
private def box27686_0_gram294_run0 : Option (Grid 12) := box27686_0_gram294_run0Rows.map Grid.ofRows
private theorem box27686_0_gram294_run0_eq : (box27686_0_gram293_left.bind (run row27686Orientation.signs 24 0x984084a787938493984084939840974084a7879384939073879180919871a9409740917380734031974087a343717031)) = box27686_0_gram294_run0 := by decide +kernel

private theorem box27686_0_gram294_run : box27686_0_gram293_left.bind (run row27686Orientation.signs 24 0x984084a787938493984084939840974084a7879384939073879180919871a9409740917380734031974087a343717031) = box27686_0_gram294_run0 :=
  box27686_0_gram294_run0_eq

private def box27686_0_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram294_run0 0 0 1 7 (-120688909771575) false).map Grid.toRows)
private def box27686_0_gram294_left : Option (Grid 12) := box27686_0_gram294_leftRows.map Grid.ofRows
private theorem box27686_0_gram294_left_eq : splitChild? row27686Orientation.signs box27686_0_gram294_run0 0 0 1 7 (-120688909771575) false = box27686_0_gram294_left := by decide +kernel

private def box27686_0_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram294_run0 0 0 1 7 (-120688909771575) true).map Grid.toRows)
private def box27686_0_gram294_right : Option (Grid 12) := box27686_0_gram294_rightRows.map Grid.ofRows
private theorem box27686_0_gram294_right_eq : splitChild? row27686Orientation.signs box27686_0_gram294_run0 0 0 1 7 (-120688909771575) true = box27686_0_gram294_right := by decide +kernel

private def box27686_0_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram294_left.bind (run row27686Orientation.signs 10 0xa983a341a490a940a983a073a471a37143717031))).map Grid.toRows)
private def box27686_0_gram295_run0 : Option (Grid 12) := box27686_0_gram295_run0Rows.map Grid.ofRows
private theorem box27686_0_gram295_run0_eq : (box27686_0_gram294_left.bind (run row27686Orientation.signs 10 0xa983a341a490a940a983a073a471a37143717031)) = box27686_0_gram295_run0 := by decide +kernel

private theorem box27686_0_gram295_run : box27686_0_gram294_left.bind (run row27686Orientation.signs 10 0xa983a341a490a940a983a073a471a37143717031) = box27686_0_gram295_run0 :=
  box27686_0_gram295_run0_eq

def box27686_0_gram295 : Tree 12 := .close 10 0xa983a341a490a940a983a073a471a37143717031
private theorem box27686_0_gram295_checked : box27686_0_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram294_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram295_run (by decide +kernel)

private def box27686_0_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram294_right.bind (run row27686Orientation.signs 20 0xa094a084a983987390738073a3414031a49084a797a387a38493a983a0739073a471a37143717031))).map Grid.toRows)
private def box27686_0_gram296_run0 : Option (Grid 12) := box27686_0_gram296_run0Rows.map Grid.ofRows
private theorem box27686_0_gram296_run0_eq : (box27686_0_gram294_right.bind (run row27686Orientation.signs 20 0xa094a084a983987390738073a3414031a49084a797a387a38493a983a0739073a471a37143717031)) = box27686_0_gram296_run0 := by decide +kernel

private theorem box27686_0_gram296_run : box27686_0_gram294_right.bind (run row27686Orientation.signs 20 0xa094a084a983987390738073a3414031a49084a797a387a38493a983a0739073a471a37143717031) = box27686_0_gram296_run0 :=
  box27686_0_gram296_run0_eq

def box27686_0_gram296 : Tree 12 := .close 20 0xa094a084a983987390738073a3414031a49084a797a387a38493a983a0739073a471a37143717031
private theorem box27686_0_gram296_checked : box27686_0_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram294_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram296_run (by decide +kernel)

def box27686_0_gram294 : Tree 12 := .split 24 0x984084a787938493984084939840974084a7879384939073879180919871a9409740917380734031974087a343717031 1 7 (-120688909771575) box27686_0_gram295 box27686_0_gram296
private theorem box27686_0_gram294_checked : box27686_0_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram293_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram294_run box27686_0_gram294_left_eq box27686_0_gram294_right_eq box27686_0_gram295_checked box27686_0_gram296_checked

private def box27686_0_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram293_right.bind (run row27686Orientation.signs 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031))).map Grid.toRows)
private def box27686_0_gram297_run0 : Option (Grid 12) := box27686_0_gram297_run0Rows.map Grid.ofRows
private theorem box27686_0_gram297_run0_eq : (box27686_0_gram293_right.bind (run row27686Orientation.signs 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031)) = box27686_0_gram297_run0 := by decide +kernel

private theorem box27686_0_gram297_run : box27686_0_gram293_right.bind (run row27686Orientation.signs 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031) = box27686_0_gram297_run0 :=
  box27686_0_gram297_run0_eq

private def box27686_0_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram297_run0 0 0 1 7 (-120688909771575) false).map Grid.toRows)
private def box27686_0_gram297_left : Option (Grid 12) := box27686_0_gram297_leftRows.map Grid.ofRows
private theorem box27686_0_gram297_left_eq : splitChild? row27686Orientation.signs box27686_0_gram297_run0 0 0 1 7 (-120688909771575) false = box27686_0_gram297_left := by decide +kernel

private def box27686_0_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram297_run0 0 0 1 7 (-120688909771575) true).map Grid.toRows)
private def box27686_0_gram297_right : Option (Grid 12) := box27686_0_gram297_rightRows.map Grid.ofRows
private theorem box27686_0_gram297_right_eq : splitChild? row27686Orientation.signs box27686_0_gram297_run0 0 0 1 7 (-120688909771575) true = box27686_0_gram297_right := by decide +kernel

private def box27686_0_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram297_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531))).map Grid.toRows)
private def box27686_0_gram298_run0 : Option (Grid 12) := box27686_0_gram298_run0Rows.map Grid.ofRows
private theorem box27686_0_gram298_run0_eq : (box27686_0_gram297_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531)) = box27686_0_gram298_run0 := by decide +kernel

private theorem box27686_0_gram298_run : box27686_0_gram297_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531) = box27686_0_gram298_run0 :=
  box27686_0_gram298_run0_eq

def box27686_0_gram298 : Tree 12 := .close 4 0x73a8a37575a17531
private theorem box27686_0_gram298_checked : box27686_0_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram297_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram298_run (by decide +kernel)

private def box27686_0_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram297_right.bind (run row27686Orientation.signs 13 0xa9839873a341a490a94087a3a983a0739073a471a37143717031))).map Grid.toRows)
private def box27686_0_gram299_run0 : Option (Grid 12) := box27686_0_gram299_run0Rows.map Grid.ofRows
private theorem box27686_0_gram299_run0_eq : (box27686_0_gram297_right.bind (run row27686Orientation.signs 13 0xa9839873a341a490a94087a3a983a0739073a471a37143717031)) = box27686_0_gram299_run0 := by decide +kernel

private theorem box27686_0_gram299_run : box27686_0_gram297_right.bind (run row27686Orientation.signs 13 0xa9839873a341a490a94087a3a983a0739073a471a37143717031) = box27686_0_gram299_run0 :=
  box27686_0_gram299_run0_eq

def box27686_0_gram299 : Tree 12 := .close 13 0xa9839873a341a490a94087a3a983a0739073a471a37143717031
private theorem box27686_0_gram299_checked : box27686_0_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram297_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram299_run (by decide +kernel)

def box27686_0_gram297 : Tree 12 := .split 16 0x8793984084a78793849398718790917390738073974087a3a341403143717031 1 7 (-120688909771575) box27686_0_gram298 box27686_0_gram299
private theorem box27686_0_gram297_checked : box27686_0_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram293_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram297_run box27686_0_gram297_left_eq box27686_0_gram297_right_eq box27686_0_gram298_checked box27686_0_gram299_checked

def box27686_0_gram293 : Tree 12 := .split 3 0xa341a471a051 3 7 (21621661145016) box27686_0_gram294 box27686_0_gram297
private theorem box27686_0_gram293_checked : box27686_0_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram289_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram293_run box27686_0_gram293_left_eq box27686_0_gram293_right_eq box27686_0_gram294_checked box27686_0_gram297_checked

def box27686_0_gram289 : Tree 12 := .split 5 0x9740507375a197417031 1 10 (132586579960203) box27686_0_gram290 box27686_0_gram293
private theorem box27686_0_gram289_checked : box27686_0_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram285_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram289_run box27686_0_gram289_left_eq box27686_0_gram289_right_eq box27686_0_gram290_checked box27686_0_gram293_checked

def box27686_0_gram285 : Tree 12 := .split 1 0x9173 1 7 (-132586579960204) box27686_0_gram286 box27686_0_gram289
private theorem box27686_0_gram285_checked : box27686_0_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram285_run box27686_0_gram285_left_eq box27686_0_gram285_right_eq box27686_0_gram286_checked box27686_0_gram289_checked

private def box27686_0_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram284_right.bind (run row27686Orientation.signs 3 0x974191737531))).map Grid.toRows)
private def box27686_0_gram300_run0 : Option (Grid 12) := box27686_0_gram300_run0Rows.map Grid.ofRows
private theorem box27686_0_gram300_run0_eq : (box27686_0_gram284_right.bind (run row27686Orientation.signs 3 0x974191737531)) = box27686_0_gram300_run0 := by decide +kernel

private theorem box27686_0_gram300_run : box27686_0_gram284_right.bind (run row27686Orientation.signs 3 0x974191737531) = box27686_0_gram300_run0 :=
  box27686_0_gram300_run0_eq

private def box27686_0_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram300_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram300_left : Option (Grid 12) := box27686_0_gram300_leftRows.map Grid.ofRows
private theorem box27686_0_gram300_left_eq : splitChild? row27686Orientation.signs box27686_0_gram300_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram300_left := by decide +kernel

private def box27686_0_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram300_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram300_right : Option (Grid 12) := box27686_0_gram300_rightRows.map Grid.ofRows
private theorem box27686_0_gram300_right_eq : splitChild? row27686Orientation.signs box27686_0_gram300_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram300_right := by decide +kernel

private def box27686_0_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram300_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_0_gram301_run0 : Option (Grid 12) := box27686_0_gram301_run0Rows.map Grid.ofRows
private theorem box27686_0_gram301_run0_eq : (box27686_0_gram300_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_0_gram301_run0 := by decide +kernel

private theorem box27686_0_gram301_run : box27686_0_gram300_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_0_gram301_run0 :=
  box27686_0_gram301_run0_eq

def box27686_0_gram301 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_0_gram301_checked : box27686_0_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram300_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram301_run (by decide +kernel)

private def box27686_0_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram300_right.bind (run row27686Orientation.signs 4 0x507375a143717031))).map Grid.toRows)
private def box27686_0_gram302_run0 : Option (Grid 12) := box27686_0_gram302_run0Rows.map Grid.ofRows
private theorem box27686_0_gram302_run0_eq : (box27686_0_gram300_right.bind (run row27686Orientation.signs 4 0x507375a143717031)) = box27686_0_gram302_run0 := by decide +kernel

private theorem box27686_0_gram302_run : box27686_0_gram300_right.bind (run row27686Orientation.signs 4 0x507375a143717031) = box27686_0_gram302_run0 :=
  box27686_0_gram302_run0_eq

private def box27686_0_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram302_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram302_left : Option (Grid 12) := box27686_0_gram302_leftRows.map Grid.ofRows
private theorem box27686_0_gram302_left_eq : splitChild? row27686Orientation.signs box27686_0_gram302_run0 0 0 1 10 (132586579960203) false = box27686_0_gram302_left := by decide +kernel

private def box27686_0_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram302_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram302_right : Option (Grid 12) := box27686_0_gram302_rightRows.map Grid.ofRows
private theorem box27686_0_gram302_right_eq : splitChild? row27686Orientation.signs box27686_0_gram302_run0 0 0 1 10 (132586579960203) true = box27686_0_gram302_right := by decide +kernel

private def box27686_0_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram302_left.bind (run row27686Orientation.signs 10 0x974087a3a341403143517051547175a1a471a051))).map Grid.toRows)
private def box27686_0_gram303_run0 : Option (Grid 12) := box27686_0_gram303_run0Rows.map Grid.ofRows
private theorem box27686_0_gram303_run0_eq : (box27686_0_gram302_left.bind (run row27686Orientation.signs 10 0x974087a3a341403143517051547175a1a471a051)) = box27686_0_gram303_run0 := by decide +kernel

private theorem box27686_0_gram303_run : box27686_0_gram302_left.bind (run row27686Orientation.signs 10 0x974087a3a341403143517051547175a1a471a051) = box27686_0_gram303_run0 :=
  box27686_0_gram303_run0_eq

private def box27686_0_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram303_run0 0 0 3 7 (45935119804611) false).map Grid.toRows)
private def box27686_0_gram303_left : Option (Grid 12) := box27686_0_gram303_leftRows.map Grid.ofRows
private theorem box27686_0_gram303_left_eq : splitChild? row27686Orientation.signs box27686_0_gram303_run0 0 0 3 7 (45935119804611) false = box27686_0_gram303_left := by decide +kernel

private def box27686_0_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram303_run0 0 0 3 7 (45935119804611) true).map Grid.toRows)
private def box27686_0_gram303_right : Option (Grid 12) := box27686_0_gram303_rightRows.map Grid.ofRows
private theorem box27686_0_gram303_right_eq : splitChild? row27686Orientation.signs box27686_0_gram303_run0 0 0 3 7 (45935119804611) true = box27686_0_gram303_right := by decide +kernel

private def box27686_0_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram303_left.bind (run row27686Orientation.signs 20 0xa083a073a341a49080a9a98390739871a341a490a940974087a3a9839173a0739073a37143717031))).map Grid.toRows)
private def box27686_0_gram304_run0 : Option (Grid 12) := box27686_0_gram304_run0Rows.map Grid.ofRows
private theorem box27686_0_gram304_run0_eq : (box27686_0_gram303_left.bind (run row27686Orientation.signs 20 0xa083a073a341a49080a9a98390739871a341a490a940974087a3a9839173a0739073a37143717031)) = box27686_0_gram304_run0 := by decide +kernel

private theorem box27686_0_gram304_run : box27686_0_gram303_left.bind (run row27686Orientation.signs 20 0xa083a073a341a49080a9a98390739871a341a490a940974087a3a9839173a0739073a37143717031) = box27686_0_gram304_run0 :=
  box27686_0_gram304_run0_eq

def box27686_0_gram304 : Tree 12 := .close 20 0xa083a073a341a49080a9a98390739871a341a490a940974087a3a9839173a0739073a37143717031
private theorem box27686_0_gram304_checked : box27686_0_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram303_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram304_run (by decide +kernel)

private def box27686_0_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram303_right.bind (run row27686Orientation.signs 15 0xa983a3419870a9409740a37587a3a073907380734371705175317031a370))).map Grid.toRows)
private def box27686_0_gram305_run0 : Option (Grid 12) := box27686_0_gram305_run0Rows.map Grid.ofRows
private theorem box27686_0_gram305_run0_eq : (box27686_0_gram303_right.bind (run row27686Orientation.signs 15 0xa983a3419870a9409740a37587a3a073907380734371705175317031a370)) = box27686_0_gram305_run0 := by decide +kernel

private theorem box27686_0_gram305_run : box27686_0_gram303_right.bind (run row27686Orientation.signs 15 0xa983a3419870a9409740a37587a3a073907380734371705175317031a370) = box27686_0_gram305_run0 :=
  box27686_0_gram305_run0_eq

def box27686_0_gram305 : Tree 12 := .close 15 0xa983a3419870a9409740a37587a3a073907380734371705175317031a370
private theorem box27686_0_gram305_checked : box27686_0_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram303_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram305_run (by decide +kernel)

def box27686_0_gram303 : Tree 12 := .split 10 0x974087a3a341403143517051547175a1a471a051 3 7 (45935119804611) box27686_0_gram304 box27686_0_gram305
private theorem box27686_0_gram303_checked : box27686_0_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram302_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram303_run box27686_0_gram303_left_eq box27686_0_gram303_right_eq box27686_0_gram304_checked box27686_0_gram305_checked

private def box27686_0_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram302_right.bind (run row27686Orientation.signs 22 0xa09490a3a493a98398739870a940974087a380a37051a3414031a3754375a073507375a154a1a471a051a341))).map Grid.toRows)
private def box27686_0_gram306_run0 : Option (Grid 12) := box27686_0_gram306_run0Rows.map Grid.ofRows
private theorem box27686_0_gram306_run0_eq : (box27686_0_gram302_right.bind (run row27686Orientation.signs 22 0xa09490a3a493a98398739870a940974087a380a37051a3414031a3754375a073507375a154a1a471a051a341)) = box27686_0_gram306_run0 := by decide +kernel

private theorem box27686_0_gram306_run : box27686_0_gram302_right.bind (run row27686Orientation.signs 22 0xa09490a3a493a98398739870a940974087a380a37051a3414031a3754375a073507375a154a1a471a051a341) = box27686_0_gram306_run0 :=
  box27686_0_gram306_run0_eq

def box27686_0_gram306 : Tree 12 := .close 22 0xa09490a3a493a98398739870a940974087a380a37051a3414031a3754375a073507375a154a1a471a051a341
private theorem box27686_0_gram306_checked : box27686_0_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram302_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram306_run (by decide +kernel)

def box27686_0_gram302 : Tree 12 := .split 4 0x507375a143717031 1 10 (132586579960203) box27686_0_gram303 box27686_0_gram306
private theorem box27686_0_gram302_checked : box27686_0_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram300_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram302_run box27686_0_gram302_left_eq box27686_0_gram302_right_eq box27686_0_gram303_checked box27686_0_gram306_checked

def box27686_0_gram300 : Tree 12 := .split 3 0x974191737531 1 7 (-132586579960204) box27686_0_gram301 box27686_0_gram302
private theorem box27686_0_gram300_checked : box27686_0_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram284_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram300_run box27686_0_gram300_left_eq box27686_0_gram300_right_eq box27686_0_gram301_checked box27686_0_gram302_checked

def box27686_0_gram284 : Tree 12 := .split 4 0x4351a94154a1a471 3 7 (33778390474814) box27686_0_gram285 box27686_0_gram300
private theorem box27686_0_gram284_checked : box27686_0_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram283_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram284_run box27686_0_gram284_left_eq box27686_0_gram284_right_eq box27686_0_gram285_checked box27686_0_gram300_checked

private def box27686_0_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram283_right.bind (run row27686Orientation.signs 7 0xa9419173735175a3a471a451a351))).map Grid.toRows)
private def box27686_0_gram307_run0 : Option (Grid 12) := box27686_0_gram307_run0Rows.map Grid.ofRows
private theorem box27686_0_gram307_run0_eq : (box27686_0_gram283_right.bind (run row27686Orientation.signs 7 0xa9419173735175a3a471a451a351)) = box27686_0_gram307_run0 := by decide +kernel

private theorem box27686_0_gram307_run : box27686_0_gram283_right.bind (run row27686Orientation.signs 7 0xa9419173735175a3a471a451a351) = box27686_0_gram307_run0 :=
  box27686_0_gram307_run0_eq

private def box27686_0_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram307_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram307_left : Option (Grid 12) := box27686_0_gram307_leftRows.map Grid.ofRows
private theorem box27686_0_gram307_left_eq : splitChild? row27686Orientation.signs box27686_0_gram307_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram307_left := by decide +kernel

private def box27686_0_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram307_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram307_right : Option (Grid 12) := box27686_0_gram307_rightRows.map Grid.ofRows
private theorem box27686_0_gram307_right_eq : splitChild? row27686Orientation.signs box27686_0_gram307_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram307_right := by decide +kernel

private def box27686_0_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram307_left.bind (run row27686Orientation.signs 6 0x71a5a1757153537173517531))).map Grid.toRows)
private def box27686_0_gram308_run0 : Option (Grid 12) := box27686_0_gram308_run0Rows.map Grid.ofRows
private theorem box27686_0_gram308_run0_eq : (box27686_0_gram307_left.bind (run row27686Orientation.signs 6 0x71a5a1757153537173517531)) = box27686_0_gram308_run0 := by decide +kernel

private theorem box27686_0_gram308_run : box27686_0_gram307_left.bind (run row27686Orientation.signs 6 0x71a5a1757153537173517531) = box27686_0_gram308_run0 :=
  box27686_0_gram308_run0_eq

def box27686_0_gram308 : Tree 12 := .close 6 0x71a5a1757153537173517531
private theorem box27686_0_gram308_checked : box27686_0_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram307_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram308_run (by decide +kernel)

private def box27686_0_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram307_right.bind (run row27686Orientation.signs 9 0x75a3a351537175a3a3515073537197417031))).map Grid.toRows)
private def box27686_0_gram309_run0 : Option (Grid 12) := box27686_0_gram309_run0Rows.map Grid.ofRows
private theorem box27686_0_gram309_run0_eq : (box27686_0_gram307_right.bind (run row27686Orientation.signs 9 0x75a3a351537175a3a3515073537197417031)) = box27686_0_gram309_run0 := by decide +kernel

private theorem box27686_0_gram309_run : box27686_0_gram307_right.bind (run row27686Orientation.signs 9 0x75a3a351537175a3a3515073537197417031) = box27686_0_gram309_run0 :=
  box27686_0_gram309_run0_eq

private def box27686_0_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram309_run0 0 0 1 10 (180177260714721) false).map Grid.toRows)
private def box27686_0_gram309_left : Option (Grid 12) := box27686_0_gram309_leftRows.map Grid.ofRows
private theorem box27686_0_gram309_left_eq : splitChild? row27686Orientation.signs box27686_0_gram309_run0 0 0 1 10 (180177260714721) false = box27686_0_gram309_left := by decide +kernel

private def box27686_0_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram309_run0 0 0 1 10 (180177260714721) true).map Grid.toRows)
private def box27686_0_gram309_right : Option (Grid 12) := box27686_0_gram309_rightRows.map Grid.ofRows
private theorem box27686_0_gram309_right_eq : splitChild? row27686Orientation.signs box27686_0_gram309_run0 0 0 1 10 (180177260714721) true = box27686_0_gram309_right := by decide +kernel

private def box27686_0_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram309_left.bind (run row27686Orientation.signs 16 0x98a387a3a940a05150314031437554715371735175a3a351a471537173519230))).map Grid.toRows)
private def box27686_0_gram310_run0 : Option (Grid 12) := box27686_0_gram310_run0Rows.map Grid.ofRows
private theorem box27686_0_gram310_run0_eq : (box27686_0_gram309_left.bind (run row27686Orientation.signs 16 0x98a387a3a940a05150314031437554715371735175a3a351a471537173519230)) = box27686_0_gram310_run0 := by decide +kernel

private theorem box27686_0_gram310_run : box27686_0_gram309_left.bind (run row27686Orientation.signs 16 0x98a387a3a940a05150314031437554715371735175a3a351a471537173519230) = box27686_0_gram310_run0 :=
  box27686_0_gram310_run0_eq

private def box27686_0_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram310_run0 0 0 3 7 (29591975588939) false).map Grid.toRows)
private def box27686_0_gram310_left : Option (Grid 12) := box27686_0_gram310_leftRows.map Grid.ofRows
private theorem box27686_0_gram310_left_eq : splitChild? row27686Orientation.signs box27686_0_gram310_run0 0 0 3 7 (29591975588939) false = box27686_0_gram310_left := by decide +kernel

private def box27686_0_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram310_run0 0 0 3 7 (29591975588939) true).map Grid.toRows)
private def box27686_0_gram310_right : Option (Grid 12) := box27686_0_gram310_rightRows.map Grid.ofRows
private theorem box27686_0_gram310_right_eq : splitChild? row27686Orientation.signs box27686_0_gram310_run0 0 0 3 7 (29591975588939) true = box27686_0_gram310_right := by decide +kernel

private def box27686_0_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram310_left.bind (run row27686Orientation.signs 14 0x9840847184a78793849340319840974084a7437587a380a384937031))).map Grid.toRows)
private def box27686_0_gram311_run0 : Option (Grid 12) := box27686_0_gram311_run0Rows.map Grid.ofRows
private theorem box27686_0_gram311_run0_eq : (box27686_0_gram310_left.bind (run row27686Orientation.signs 14 0x9840847184a78793849340319840974084a7437587a380a384937031)) = box27686_0_gram311_run0 := by decide +kernel

private theorem box27686_0_gram311_run : box27686_0_gram310_left.bind (run row27686Orientation.signs 14 0x9840847184a78793849340319840974084a7437587a380a384937031) = box27686_0_gram311_run0 :=
  box27686_0_gram311_run0_eq

private def box27686_0_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram311_run0 0 0 1 7 (-120688909771575) false).map Grid.toRows)
private def box27686_0_gram311_left : Option (Grid 12) := box27686_0_gram311_leftRows.map Grid.ofRows
private theorem box27686_0_gram311_left_eq : splitChild? row27686Orientation.signs box27686_0_gram311_run0 0 0 1 7 (-120688909771575) false = box27686_0_gram311_left := by decide +kernel

private def box27686_0_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram311_run0 0 0 1 7 (-120688909771575) true).map Grid.toRows)
private def box27686_0_gram311_right : Option (Grid 12) := box27686_0_gram311_rightRows.map Grid.ofRows
private theorem box27686_0_gram311_right_eq : splitChild? row27686Orientation.signs box27686_0_gram311_run0 0 0 1 7 (-120688909771575) true = box27686_0_gram311_right := by decide +kernel

private def box27686_0_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram311_left.bind (run row27686Orientation.signs 8 0xa09490a3a983a471a351a37553717531))).map Grid.toRows)
private def box27686_0_gram312_run0 : Option (Grid 12) := box27686_0_gram312_run0Rows.map Grid.ofRows
private theorem box27686_0_gram312_run0_eq : (box27686_0_gram311_left.bind (run row27686Orientation.signs 8 0xa09490a3a983a471a351a37553717531)) = box27686_0_gram312_run0 := by decide +kernel

private theorem box27686_0_gram312_run : box27686_0_gram311_left.bind (run row27686Orientation.signs 8 0xa09490a3a983a471a351a37553717531) = box27686_0_gram312_run0 :=
  box27686_0_gram312_run0_eq

def box27686_0_gram312 : Tree 12 := .close 8 0xa09490a3a983a471a351a37553717531
private theorem box27686_0_gram312_checked : box27686_0_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram311_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram312_run (by decide +kernel)

private def box27686_0_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram311_right.bind (run row27686Orientation.signs 32 0xb7a8b398b78398735371b39887a375a3a351537175a3a351537175a38793a3519740987390735371974087a375a387939073a3515371974075a35371a341a04140313270a47143717031))).map Grid.toRows)
private def box27686_0_gram313_run0 : Option (Grid 12) := box27686_0_gram313_run0Rows.map Grid.ofRows
private theorem box27686_0_gram313_run0_eq : (box27686_0_gram311_right.bind (run row27686Orientation.signs 32 0xb7a8b398b78398735371b39887a375a3a351537175a3a351537175a38793a3519740987390735371974087a375a387939073a3515371974075a35371a341a04140313270a47143717031)) = box27686_0_gram313_run0 := by decide +kernel

private def box27686_0_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram313_run0.bind (run row27686Orientation.signs 5 0xb7a8b398b78398735371))).map Grid.toRows)
private def box27686_0_gram313_run32 : Option (Grid 12) := box27686_0_gram313_run32Rows.map Grid.ofRows
private theorem box27686_0_gram313_run32_eq : (box27686_0_gram313_run0.bind (run row27686Orientation.signs 5 0xb7a8b398b78398735371)) = box27686_0_gram313_run32 := by decide +kernel

private theorem box27686_0_gram313_run : box27686_0_gram311_right.bind (run row27686Orientation.signs 37 0xb7a8b398b78398735371b39887a375a3a351537175a3a351537175a38793a3519740987390735371974087a375a387939073a3515371974075a35371a341a04140313270a47143717031) = box27686_0_gram313_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb7a8b398b78398735371b39887a375a3a351537175a3a351537175a38793a3519740987390735371974087a375a387939073a3515371974075a35371a341a04140313270a47143717031 box27686_0_gram313_run0_eq (box27686_0_gram313_run32_eq)

private def box27686_0_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram313_run32 0 0 1 10 (168279590526091) false).map Grid.toRows)
private def box27686_0_gram313_left : Option (Grid 12) := box27686_0_gram313_leftRows.map Grid.ofRows
private theorem box27686_0_gram313_left_eq : splitChild? row27686Orientation.signs box27686_0_gram313_run32 0 0 1 10 (168279590526091) false = box27686_0_gram313_left := by decide +kernel

private def box27686_0_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram313_run32 0 0 1 10 (168279590526091) true).map Grid.toRows)
private def box27686_0_gram313_right : Option (Grid 12) := box27686_0_gram313_rightRows.map Grid.ofRows
private theorem box27686_0_gram313_right_eq : splitChild? row27686Orientation.signs box27686_0_gram313_run32 0 0 1 10 (168279590526091) true = box27686_0_gram313_right := by decide +kernel

private def box27686_0_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram313_left.bind (run row27686Orientation.signs 11 0x52b6b2a3b573b3a9a983a341a940a2735273a471a051))).map Grid.toRows)
private def box27686_0_gram314_run0 : Option (Grid 12) := box27686_0_gram314_run0Rows.map Grid.ofRows
private theorem box27686_0_gram314_run0_eq : (box27686_0_gram313_left.bind (run row27686Orientation.signs 11 0x52b6b2a3b573b3a9a983a341a940a2735273a471a051)) = box27686_0_gram314_run0 := by decide +kernel

private theorem box27686_0_gram314_run : box27686_0_gram313_left.bind (run row27686Orientation.signs 11 0x52b6b2a3b573b3a9a983a341a940a2735273a471a051) = box27686_0_gram314_run0 :=
  box27686_0_gram314_run0_eq

def box27686_0_gram314 : Tree 12 := .close 11 0x52b6b2a3b573b3a9a983a341a940a2735273a471a051
private theorem box27686_0_gram314_checked : box27686_0_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram313_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram314_run (by decide +kernel)

private def box27686_0_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram313_right.bind (run row27686Orientation.signs 32 0xb073b763b75376537053b7925372b562b062b352735263526052b53275325371503192a032a0a9409740b7a8b39852b6b26575a3b2a392a390a3a983b0839873b573a2735273b7926372ba325371a341a04192a032a0a9409740b7a8b26587a375a390a3ba83a983b573a273527375a1a471a351a051a041a940))).map Grid.toRows)
private def box27686_0_gram315_run0 : Option (Grid 12) := box27686_0_gram315_run0Rows.map Grid.ofRows
private theorem box27686_0_gram315_run0_eq : (box27686_0_gram313_right.bind (run row27686Orientation.signs 32 0xb073b763b75376537053b7925372b562b062b352735263526052b53275325371503192a032a0a9409740b7a8b39852b6b26575a3b2a392a390a3a983b0839873b573a2735273b7926372ba325371a341a04192a032a0a9409740b7a8b26587a375a390a3ba83a983b573a273527375a1a471a351a051a041a940)) = box27686_0_gram315_run0 := by decide +kernel

private def box27686_0_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram315_run0.bind (run row27686Orientation.signs 29 0xb073b763b75376537053b7925372b562b062b352735263526052b53275325371503192a032a0a9409740b7a8b39852b6b26575a3b2a392a390a3))).map Grid.toRows)
private def box27686_0_gram315_run32 : Option (Grid 12) := box27686_0_gram315_run32Rows.map Grid.ofRows
private theorem box27686_0_gram315_run32_eq : (box27686_0_gram315_run0.bind (run row27686Orientation.signs 29 0xb073b763b75376537053b7925372b562b062b352735263526052b53275325371503192a032a0a9409740b7a8b39852b6b26575a3b2a392a390a3)) = box27686_0_gram315_run32 := by decide +kernel

private theorem box27686_0_gram315_run : box27686_0_gram313_right.bind (run row27686Orientation.signs 61 0xb073b763b75376537053b7925372b562b062b352735263526052b53275325371503192a032a0a9409740b7a8b39852b6b26575a3b2a392a390a3a983b0839873b573a2735273b7926372ba325371a341a04192a032a0a9409740b7a8b26587a375a390a3ba83a983b573a273527375a1a471a351a051a041a940) = box27686_0_gram315_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb073b763b75376537053b7925372b562b062b352735263526052b53275325371503192a032a0a9409740b7a8b39852b6b26575a3b2a392a390a3a983b0839873b573a2735273b7926372ba325371a341a04192a032a0a9409740b7a8b26587a375a390a3ba83a983b573a273527375a1a471a351a051a041a940 box27686_0_gram315_run0_eq (box27686_0_gram315_run32_eq)

def box27686_0_gram315 : Tree 12 := .close 61 0xb073b763b75376537053b7925372b562b062b352735263526052b53275325371503192a032a0a9409740b7a8b39852b6b26575a3b2a392a390a3a983b0839873b573a2735273b7926372ba325371a341a04192a032a0a9409740b7a8b26587a375a390a3ba83a983b573a273527375a1a471a351a051a041a940
private theorem box27686_0_gram315_checked : box27686_0_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram313_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram315_run (by decide +kernel)

def box27686_0_gram313 : Tree 12 := .split 37 0xb7a8b398b78398735371b39887a375a3a351537175a3a351537175a38793a3519740987390735371974087a375a387939073a3515371974075a35371a341a04140313270a47143717031 1 10 (168279590526091) box27686_0_gram314 box27686_0_gram315
private theorem box27686_0_gram313_checked : box27686_0_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram311_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram313_run box27686_0_gram313_left_eq box27686_0_gram313_right_eq box27686_0_gram314_checked box27686_0_gram315_checked

def box27686_0_gram311 : Tree 12 := .split 14 0x9840847184a78793849340319840974084a7437587a380a384937031 1 7 (-120688909771575) box27686_0_gram312 box27686_0_gram313
private theorem box27686_0_gram311_checked : box27686_0_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram310_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram311_run box27686_0_gram311_left_eq box27686_0_gram311_right_eq box27686_0_gram312_checked box27686_0_gram313_checked

private def box27686_0_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram310_right.bind (run row27686Orientation.signs 24 0xa493a983a4714371a3517351a940984084a771a5a475a375a17587a375a38493a0738073547153714371a35175317031))).map Grid.toRows)
private def box27686_0_gram316_run0 : Option (Grid 12) := box27686_0_gram316_run0Rows.map Grid.ofRows
private theorem box27686_0_gram316_run0_eq : (box27686_0_gram310_right.bind (run row27686Orientation.signs 24 0xa493a983a4714371a3517351a940984084a771a5a475a375a17587a375a38493a0738073547153714371a35175317031)) = box27686_0_gram316_run0 := by decide +kernel

private theorem box27686_0_gram316_run : box27686_0_gram310_right.bind (run row27686Orientation.signs 24 0xa493a983a4714371a3517351a940984084a771a5a475a375a17587a375a38493a0738073547153714371a35175317031) = box27686_0_gram316_run0 :=
  box27686_0_gram316_run0_eq

def box27686_0_gram316 : Tree 12 := .close 24 0xa493a983a4714371a3517351a940984084a771a5a475a375a17587a375a38493a0738073547153714371a35175317031
private theorem box27686_0_gram316_checked : box27686_0_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram310_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram316_run (by decide +kernel)

def box27686_0_gram310 : Tree 12 := .split 16 0x98a387a3a940a05150314031437554715371735175a3a351a471537173519230 3 7 (29591975588939) box27686_0_gram311 box27686_0_gram316
private theorem box27686_0_gram310_checked : box27686_0_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram309_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram310_run box27686_0_gram310_left_eq box27686_0_gram310_right_eq box27686_0_gram311_checked box27686_0_gram316_checked

private def box27686_0_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram309_right.bind (run row27686Orientation.signs 32 0xb753b562b781b281537173518741b7a8b1a8b398b198b2652165917497a375a381a38493b193a9839873b5738273527391732173a1537153b78184715371a3517351874132a09740b7a8b3a8b39843a787a375a381a390a38493b193ba83a983a9739873a2737153914384715371a3517351a0317031403132a098409740b3a84375705497a387a375a381a380a3a273847154715371a3517351a0317031503140313270a94084a743a74375705487a375a381a3a47154715371a451a3517351a051))).map Grid.toRows)
private def box27686_0_gram317_run0 : Option (Grid 12) := box27686_0_gram317_run0Rows.map Grid.ofRows
private theorem box27686_0_gram317_run0_eq : (box27686_0_gram309_right.bind (run row27686Orientation.signs 32 0xb753b562b781b281537173518741b7a8b1a8b398b198b2652165917497a375a381a38493b193a9839873b5738273527391732173a1537153b78184715371a3517351874132a09740b7a8b3a8b39843a787a375a381a390a38493b193ba83a983a9739873a2737153914384715371a3517351a0317031403132a098409740b3a84375705497a387a375a381a380a3a273847154715371a3517351a0317031503140313270a94084a743a74375705487a375a381a3a47154715371a451a3517351a051)) = box27686_0_gram317_run0 := by decide +kernel

private def box27686_0_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram317_run0.bind (run row27686Orientation.signs 32 0xb753b562b781b281537173518741b7a8b1a8b398b198b2652165917497a375a381a38493b193a9839873b5738273527391732173a1537153b78184715371a3517351874132a09740b7a8b3a8b39843a787a375a381a390a38493b193ba83a983a9739873a2737153914384715371a3517351a0317031403132a098409740b3a84375))).map Grid.toRows)
private def box27686_0_gram317_run32 : Option (Grid 12) := box27686_0_gram317_run32Rows.map Grid.ofRows
private theorem box27686_0_gram317_run32_eq : (box27686_0_gram317_run0.bind (run row27686Orientation.signs 32 0xb753b562b781b281537173518741b7a8b1a8b398b198b2652165917497a375a381a38493b193a9839873b5738273527391732173a1537153b78184715371a3517351874132a09740b7a8b3a8b39843a787a375a381a390a38493b193ba83a983a9739873a2737153914384715371a3517351a0317031403132a098409740b3a84375)) = box27686_0_gram317_run32 := by decide +kernel

private def box27686_0_gram317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram317_run32.bind (run row27686Orientation.signs 32 0xb753b562b781b281537173518741b7a8b1a8b398b198b2652165917497a375a381a38493b193a9839873b5738273527391732173a1537153b78184715371a3517351))).map Grid.toRows)
private def box27686_0_gram317_run64 : Option (Grid 12) := box27686_0_gram317_run64Rows.map Grid.ofRows
private theorem box27686_0_gram317_run64_eq : (box27686_0_gram317_run32.bind (run row27686Orientation.signs 32 0xb753b562b781b281537173518741b7a8b1a8b398b198b2652165917497a375a381a38493b193a9839873b5738273527391732173a1537153b78184715371a3517351)) = box27686_0_gram317_run64 := by decide +kernel

private def box27686_0_gram317_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram317_run64.bind (run row27686Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27686_0_gram317_run96 : Option (Grid 12) := box27686_0_gram317_run96Rows.map Grid.ofRows
private theorem box27686_0_gram317_run96_eq : (box27686_0_gram317_run64.bind (run row27686Orientation.signs 1 0xb753)) = box27686_0_gram317_run96 := by decide +kernel

private theorem box27686_0_gram317_run : box27686_0_gram309_right.bind (run row27686Orientation.signs 97 0xb753b562b781b281537173518741b7a8b1a8b398b198b2652165917497a375a381a38493b193a9839873b5738273527391732173a1537153b78184715371a3517351874132a09740b7a8b3a8b39843a787a375a381a390a38493b193ba83a983a9739873a2737153914384715371a3517351a0317031403132a098409740b3a84375705497a387a375a381a380a3a273847154715371a3517351a0317031503140313270a94084a743a74375705487a375a381a3a47154715371a451a3517351a051) = box27686_0_gram317_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0xb753b562b781b281537173518741b7a8b1a8b398b198b2652165917497a375a381a38493b193a9839873b5738273527391732173a1537153b78184715371a3517351874132a09740b7a8b3a8b39843a787a375a381a390a38493b193ba83a983a9739873a2737153914384715371a3517351a0317031403132a098409740b3a84375705497a387a375a381a380a3a273847154715371a3517351a0317031503140313270a94084a743a74375705487a375a381a3a47154715371a451a3517351a051 box27686_0_gram317_run0_eq (run_from_eq row27686Orientation.signs 32 33 0xb753b562b781b281537173518741b7a8b1a8b398b198b2652165917497a375a381a38493b193a9839873b5738273527391732173a1537153b78184715371a3517351874132a09740b7a8b3a8b39843a787a375a381a390a38493b193ba83a983a9739873a2737153914384715371a3517351a0317031403132a098409740b3a84375 box27686_0_gram317_run32_eq (run_from_eq row27686Orientation.signs 32 1 0xb753b562b781b281537173518741b7a8b1a8b398b198b2652165917497a375a381a38493b193a9839873b5738273527391732173a1537153b78184715371a3517351 box27686_0_gram317_run64_eq (box27686_0_gram317_run96_eq)))

def box27686_0_gram317 : Tree 12 := .close 97 0xb753b562b781b281537173518741b7a8b1a8b398b198b2652165917497a375a381a38493b193a9839873b5738273527391732173a1537153b78184715371a3517351874132a09740b7a8b3a8b39843a787a375a381a390a38493b193ba83a983a9739873a2737153914384715371a3517351a0317031403132a098409740b3a84375705497a387a375a381a380a3a273847154715371a3517351a0317031503140313270a94084a743a74375705487a375a381a3a47154715371a451a3517351a051
private theorem box27686_0_gram317_checked : box27686_0_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram309_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram317_run (by decide +kernel)

def box27686_0_gram309 : Tree 12 := .split 9 0x75a3a351537175a3a3515073537197417031 1 10 (180177260714721) box27686_0_gram310 box27686_0_gram317
private theorem box27686_0_gram309_checked : box27686_0_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram307_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram309_run box27686_0_gram309_left_eq box27686_0_gram309_right_eq box27686_0_gram310_checked box27686_0_gram317_checked

def box27686_0_gram307 : Tree 12 := .split 7 0xa9419173735175a3a471a451a351 1 7 (-132586579960204) box27686_0_gram308 box27686_0_gram309
private theorem box27686_0_gram307_checked : box27686_0_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram283_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram307_run box27686_0_gram307_left_eq box27686_0_gram307_right_eq box27686_0_gram308_checked box27686_0_gram309_checked

def box27686_0_gram283 : Tree 12 := .split 0 0x0 1 10 (156381920337462) box27686_0_gram284 box27686_0_gram307
private theorem box27686_0_gram283_checked : box27686_0_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram281_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram283_run box27686_0_gram283_left_eq box27686_0_gram283_right_eq box27686_0_gram284_checked box27686_0_gram307_checked

def box27686_0_gram281 : Tree 12 := .split 1 0x2173 1 7 (-156381920337463) box27686_0_gram282 box27686_0_gram283
private theorem box27686_0_gram281_checked : box27686_0_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram280_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram281_run box27686_0_gram281_left_eq box27686_0_gram281_right_eq box27686_0_gram282_checked box27686_0_gram283_checked

private def box27686_0_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram280_right.bind (run row27686Orientation.signs 14 0x732171302130321071a53271753170312130321071a5217332717531))).map Grid.toRows)
private def box27686_0_gram318_run0 : Option (Grid 12) := box27686_0_gram318_run0Rows.map Grid.ofRows
private theorem box27686_0_gram318_run0_eq : (box27686_0_gram280_right.bind (run row27686Orientation.signs 14 0x732171302130321071a53271753170312130321071a5217332717531)) = box27686_0_gram318_run0 := by decide +kernel

private theorem box27686_0_gram318_run : box27686_0_gram280_right.bind (run row27686Orientation.signs 14 0x732171302130321071a53271753170312130321071a5217332717531) = box27686_0_gram318_run0 :=
  box27686_0_gram318_run0_eq

def box27686_0_gram318 : Tree 12 := .close 14 0x732171302130321071a53271753170312130321071a5217332717531
private theorem box27686_0_gram318_checked : box27686_0_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram280_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram318_run (by decide +kernel)

def box27686_0_gram280 : Tree 12 := .split 0 0x0 3 7 (58091849134409) box27686_0_gram281 box27686_0_gram318
theorem box27686_0_gram280_checked : box27686_0_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram240_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram280_run box27686_0_gram280_left_eq box27686_0_gram280_right_eq box27686_0_gram281_checked box27686_0_gram318_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
