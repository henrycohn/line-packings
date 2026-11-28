module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_8_gram394_run : box27686_8_gram346_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram346_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram346_right

private def box27686_8_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram346_right 0 0 3 7 (60859746385644) false).map Grid.toRows)
private def box27686_8_gram394_left : Option (Grid 12) := box27686_8_gram394_leftRows.map Grid.ofRows
private theorem box27686_8_gram394_left_eq : splitChild? row27686Orientation.signs box27686_8_gram346_right 0 0 3 7 (60859746385644) false = box27686_8_gram394_left := by decide +kernel

private def box27686_8_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram346_right 0 0 3 7 (60859746385644) true).map Grid.toRows)
private def box27686_8_gram394_right : Option (Grid 12) := box27686_8_gram394_rightRows.map Grid.ofRows
private theorem box27686_8_gram394_right_eq : splitChild? row27686Orientation.signs box27686_8_gram346_right 0 0 3 7 (60859746385644) true = box27686_8_gram394_right := by decide +kernel

private def box27686_8_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram394_left.bind (run row27686Orientation.signs 2 0x71307031))).map Grid.toRows)
private def box27686_8_gram395_run0 : Option (Grid 12) := box27686_8_gram395_run0Rows.map Grid.ofRows
private theorem box27686_8_gram395_run0_eq : (box27686_8_gram394_left.bind (run row27686Orientation.signs 2 0x71307031)) = box27686_8_gram395_run0 := by decide +kernel

private theorem box27686_8_gram395_run : box27686_8_gram394_left.bind (run row27686Orientation.signs 2 0x71307031) = box27686_8_gram395_run0 :=
  box27686_8_gram395_run0_eq

private def box27686_8_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram395_run0 0 0 1 10 (158563993521760) false).map Grid.toRows)
private def box27686_8_gram395_left : Option (Grid 12) := box27686_8_gram395_leftRows.map Grid.ofRows
private theorem box27686_8_gram395_left_eq : splitChild? row27686Orientation.signs box27686_8_gram395_run0 0 0 1 10 (158563993521760) false = box27686_8_gram395_left := by decide +kernel

private def box27686_8_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram395_run0 0 0 1 10 (158563993521760) true).map Grid.toRows)
private def box27686_8_gram395_right : Option (Grid 12) := box27686_8_gram395_rightRows.map Grid.ofRows
private theorem box27686_8_gram395_right_eq : splitChild? row27686Orientation.signs box27686_8_gram395_run0 0 0 1 10 (158563993521760) true = box27686_8_gram395_right := by decide +kernel

private theorem box27686_8_gram396_run : box27686_8_gram395_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram395_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram395_left

private def box27686_8_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram395_left 0 0 1 7 (-156091656736394) false).map Grid.toRows)
private def box27686_8_gram396_left : Option (Grid 12) := box27686_8_gram396_leftRows.map Grid.ofRows
private theorem box27686_8_gram396_left_eq : splitChild? row27686Orientation.signs box27686_8_gram395_left 0 0 1 7 (-156091656736394) false = box27686_8_gram396_left := by decide +kernel

private def box27686_8_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram395_left 0 0 1 7 (-156091656736394) true).map Grid.toRows)
private def box27686_8_gram396_right : Option (Grid 12) := box27686_8_gram396_rightRows.map Grid.ofRows
private theorem box27686_8_gram396_right_eq : splitChild? row27686Orientation.signs box27686_8_gram395_left 0 0 1 7 (-156091656736394) true = box27686_8_gram396_right := by decide +kernel

private def box27686_8_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram396_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031))).map Grid.toRows)
private def box27686_8_gram397_run0 : Option (Grid 12) := box27686_8_gram397_run0Rows.map Grid.ofRows
private theorem box27686_8_gram397_run0_eq : (box27686_8_gram396_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031)) = box27686_8_gram397_run0 := by decide +kernel

private theorem box27686_8_gram397_run : box27686_8_gram396_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031) = box27686_8_gram397_run0 :=
  box27686_8_gram397_run0_eq

def box27686_8_gram397 : Tree 12 := .close 5 0x731071a575a175317031
private theorem box27686_8_gram397_checked : box27686_8_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram396_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram397_run (by decide +kernel)

private def box27686_8_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram396_right.bind (run row27686Orientation.signs 3 0xa941a4719741))).map Grid.toRows)
private def box27686_8_gram398_run0 : Option (Grid 12) := box27686_8_gram398_run0Rows.map Grid.ofRows
private theorem box27686_8_gram398_run0_eq : (box27686_8_gram396_right.bind (run row27686Orientation.signs 3 0xa941a4719741)) = box27686_8_gram398_run0 := by decide +kernel

private theorem box27686_8_gram398_run : box27686_8_gram396_right.bind (run row27686Orientation.signs 3 0xa941a4719741) = box27686_8_gram398_run0 :=
  box27686_8_gram398_run0_eq

private def box27686_8_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram398_run0 0 0 3 7 (36761313329966) false).map Grid.toRows)
private def box27686_8_gram398_left : Option (Grid 12) := box27686_8_gram398_leftRows.map Grid.ofRows
private theorem box27686_8_gram398_left_eq : splitChild? row27686Orientation.signs box27686_8_gram398_run0 0 0 3 7 (36761313329966) false = box27686_8_gram398_left := by decide +kernel

private def box27686_8_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram398_run0 0 0 3 7 (36761313329966) true).map Grid.toRows)
private def box27686_8_gram398_right : Option (Grid 12) := box27686_8_gram398_rightRows.map Grid.ofRows
private theorem box27686_8_gram398_right_eq : splitChild? row27686Orientation.signs box27686_8_gram398_run0 0 0 3 7 (36761313329966) true = box27686_8_gram398_right := by decide +kernel

private def box27686_8_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram398_left.bind (run row27686Orientation.signs 3 0x974191737031))).map Grid.toRows)
private def box27686_8_gram399_run0 : Option (Grid 12) := box27686_8_gram399_run0Rows.map Grid.ofRows
private theorem box27686_8_gram399_run0_eq : (box27686_8_gram398_left.bind (run row27686Orientation.signs 3 0x974191737031)) = box27686_8_gram399_run0 := by decide +kernel

private theorem box27686_8_gram399_run : box27686_8_gram398_left.bind (run row27686Orientation.signs 3 0x974191737031) = box27686_8_gram399_run0 :=
  box27686_8_gram399_run0_eq

private def box27686_8_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram399_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram399_left : Option (Grid 12) := box27686_8_gram399_leftRows.map Grid.ofRows
private theorem box27686_8_gram399_left_eq : splitChild? row27686Orientation.signs box27686_8_gram399_run0 0 0 1 10 (135120817922785) false = box27686_8_gram399_left := by decide +kernel

private def box27686_8_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram399_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram399_right : Option (Grid 12) := box27686_8_gram399_rightRows.map Grid.ofRows
private theorem box27686_8_gram399_right_eq : splitChild? row27686Orientation.signs box27686_8_gram399_run0 0 0 1 10 (135120817922785) true = box27686_8_gram399_right := by decide +kernel

private def box27686_8_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram399_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_8_gram400_run0 : Option (Grid 12) := box27686_8_gram400_run0Rows.map Grid.ofRows
private theorem box27686_8_gram400_run0_eq : (box27686_8_gram399_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_8_gram400_run0 := by decide +kernel

private theorem box27686_8_gram400_run : box27686_8_gram399_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_8_gram400_run0 :=
  box27686_8_gram400_run0_eq

private def box27686_8_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram400_run0 0 0 1 7 (-133884649530103) false).map Grid.toRows)
private def box27686_8_gram400_left : Option (Grid 12) := box27686_8_gram400_leftRows.map Grid.ofRows
private theorem box27686_8_gram400_left_eq : splitChild? row27686Orientation.signs box27686_8_gram400_run0 0 0 1 7 (-133884649530103) false = box27686_8_gram400_left := by decide +kernel

private def box27686_8_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram400_run0 0 0 1 7 (-133884649530103) true).map Grid.toRows)
private def box27686_8_gram400_right : Option (Grid 12) := box27686_8_gram400_rightRows.map Grid.ofRows
private theorem box27686_8_gram400_right_eq : splitChild? row27686Orientation.signs box27686_8_gram400_run0 0 0 1 7 (-133884649530103) true = box27686_8_gram400_right := by decide +kernel

private def box27686_8_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram400_left.bind (run row27686Orientation.signs 32 0x40a9a097a9839073a341a4909870a9409740873080a987a3a983a073907380734351a3414031a4909870a370a940974087a380a3a983a073907354714351a051a3414031a3709740507375a1a4715471437175317031))).map Grid.toRows)
private def box27686_8_gram401_run0 : Option (Grid 12) := box27686_8_gram401_run0Rows.map Grid.ofRows
private theorem box27686_8_gram401_run0_eq : (box27686_8_gram400_left.bind (run row27686Orientation.signs 32 0x40a9a097a9839073a341a4909870a9409740873080a987a3a983a073907380734351a3414031a4909870a370a940974087a380a3a983a073907354714351a051a3414031a3709740507375a1a4715471437175317031)) = box27686_8_gram401_run0 := by decide +kernel

private def box27686_8_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram401_run0.bind (run row27686Orientation.signs 11 0x40a9a097a9839073a341a4909870a9409740873080a9))).map Grid.toRows)
private def box27686_8_gram401_run32 : Option (Grid 12) := box27686_8_gram401_run32Rows.map Grid.ofRows
private theorem box27686_8_gram401_run32_eq : (box27686_8_gram401_run0.bind (run row27686Orientation.signs 11 0x40a9a097a9839073a341a4909870a9409740873080a9)) = box27686_8_gram401_run32 := by decide +kernel

private theorem box27686_8_gram401_run : box27686_8_gram400_left.bind (run row27686Orientation.signs 43 0x40a9a097a9839073a341a4909870a9409740873080a987a3a983a073907380734351a3414031a4909870a370a940974087a380a3a983a073907354714351a051a3414031a3709740507375a1a4715471437175317031) = box27686_8_gram401_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x40a9a097a9839073a341a4909870a9409740873080a987a3a983a073907380734351a3414031a4909870a370a940974087a380a3a983a073907354714351a051a3414031a3709740507375a1a4715471437175317031 box27686_8_gram401_run0_eq (box27686_8_gram401_run32_eq)

def box27686_8_gram401 : Tree 12 := .close 43 0x40a9a097a9839073a341a4909870a9409740873080a987a3a983a073907380734351a3414031a4909870a370a940974087a380a3a983a073907354714351a051a3414031a3709740507375a1a4715471437175317031
private theorem box27686_8_gram401_checked : box27686_8_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram400_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram401_run (by decide +kernel)

private def box27686_8_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram400_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_8_gram402_run0 : Option (Grid 12) := box27686_8_gram402_run0Rows.map Grid.ofRows
private theorem box27686_8_gram402_run0_eq : (box27686_8_gram400_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031)) = box27686_8_gram402_run0 := by decide +kernel

private theorem box27686_8_gram402_run : box27686_8_gram400_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031) = box27686_8_gram402_run0 :=
  box27686_8_gram402_run0_eq

private def box27686_8_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram402_run0 0 0 3 7 (24712096802127) false).map Grid.toRows)
private def box27686_8_gram402_left : Option (Grid 12) := box27686_8_gram402_leftRows.map Grid.ofRows
private theorem box27686_8_gram402_left_eq : splitChild? row27686Orientation.signs box27686_8_gram402_run0 0 0 3 7 (24712096802127) false = box27686_8_gram402_left := by decide +kernel

private def box27686_8_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram402_run0 0 0 3 7 (24712096802127) true).map Grid.toRows)
private def box27686_8_gram402_right : Option (Grid 12) := box27686_8_gram402_rightRows.map Grid.ofRows
private theorem box27686_8_gram402_right_eq : splitChild? row27686Orientation.signs box27686_8_gram402_run0 0 0 3 7 (24712096802127) true = box27686_8_gram402_right := by decide +kernel

private def box27686_8_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram402_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a983a073907380739871a341a490a940974087a3a9839173a07390739871a3414031974087a39173907343717031))).map Grid.toRows)
private def box27686_8_gram403_run0 : Option (Grid 12) := box27686_8_gram403_run0Rows.map Grid.ofRows
private theorem box27686_8_gram403_run0_eq : (box27686_8_gram402_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a983a073907380739871a341a490a940974087a3a9839173a07390739871a3414031974087a39173907343717031)) = box27686_8_gram403_run0 := by decide +kernel

private theorem box27686_8_gram403_run : box27686_8_gram402_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a983a073907380739871a341a490a940974087a3a9839173a07390739871a3414031974087a39173907343717031) = box27686_8_gram403_run0 :=
  box27686_8_gram403_run0_eq

def box27686_8_gram403 : Tree 12 := .close 32 0x73a88793a341a490984084a787a387938493a983a073907380739871a341a490a940974087a3a9839173a07390739871a3414031974087a39173907343717031
private theorem box27686_8_gram403_checked : box27686_8_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram402_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram403_run (by decide +kernel)

private def box27686_8_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram402_right.bind (run row27686Orientation.signs 19 0xa094a983a341a490987087a3a983a07390738073a34140319870974087a39073807343717031))).map Grid.toRows)
private def box27686_8_gram404_run0 : Option (Grid 12) := box27686_8_gram404_run0Rows.map Grid.ofRows
private theorem box27686_8_gram404_run0_eq : (box27686_8_gram402_right.bind (run row27686Orientation.signs 19 0xa094a983a341a490987087a3a983a07390738073a34140319870974087a39073807343717031)) = box27686_8_gram404_run0 := by decide +kernel

private theorem box27686_8_gram404_run : box27686_8_gram402_right.bind (run row27686Orientation.signs 19 0xa094a983a341a490987087a3a983a07390738073a34140319870974087a39073807343717031) = box27686_8_gram404_run0 :=
  box27686_8_gram404_run0_eq

def box27686_8_gram404 : Tree 12 := .close 19 0xa094a983a341a490987087a3a983a07390738073a34140319870974087a39073807343717031
private theorem box27686_8_gram404_checked : box27686_8_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram402_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram404_run (by decide +kernel)

def box27686_8_gram402 : Tree 12 := .split 7 0x974087a3a3414031a47143717031 3 7 (24712096802127) box27686_8_gram403 box27686_8_gram404
private theorem box27686_8_gram402_checked : box27686_8_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram400_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram402_run box27686_8_gram402_left_eq box27686_8_gram402_right_eq box27686_8_gram403_checked box27686_8_gram404_checked

def box27686_8_gram400 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133884649530103) box27686_8_gram401 box27686_8_gram402
private theorem box27686_8_gram400_checked : box27686_8_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram399_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram400_run box27686_8_gram400_left_eq box27686_8_gram400_right_eq box27686_8_gram401_checked box27686_8_gram402_checked

private def box27686_8_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram399_right.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_8_gram405_run0 : Option (Grid 12) := box27686_8_gram405_run0Rows.map Grid.ofRows
private theorem box27686_8_gram405_run0_eq : (box27686_8_gram399_right.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_8_gram405_run0 := by decide +kernel

private theorem box27686_8_gram405_run : box27686_8_gram399_right.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_8_gram405_run0 :=
  box27686_8_gram405_run0_eq

private def box27686_8_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram405_run0 0 0 1 7 (-133884649530103) false).map Grid.toRows)
private def box27686_8_gram405_left : Option (Grid 12) := box27686_8_gram405_leftRows.map Grid.ofRows
private theorem box27686_8_gram405_left_eq : splitChild? row27686Orientation.signs box27686_8_gram405_run0 0 0 1 7 (-133884649530103) false = box27686_8_gram405_left := by decide +kernel

private def box27686_8_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram405_run0 0 0 1 7 (-133884649530103) true).map Grid.toRows)
private def box27686_8_gram405_right : Option (Grid 12) := box27686_8_gram405_rightRows.map Grid.ofRows
private theorem box27686_8_gram405_right_eq : splitChild? row27686Orientation.signs box27686_8_gram405_run0 0 0 1 7 (-133884649530103) true = box27686_8_gram405_right := by decide +kernel

private def box27686_8_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram405_left.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531))).map Grid.toRows)
private def box27686_8_gram406_run0 : Option (Grid 12) := box27686_8_gram406_run0Rows.map Grid.ofRows
private theorem box27686_8_gram406_run0_eq : (box27686_8_gram405_left.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531)) = box27686_8_gram406_run0 := by decide +kernel

private theorem box27686_8_gram406_run : box27686_8_gram405_left.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531) = box27686_8_gram406_run0 :=
  box27686_8_gram406_run0_eq

def box27686_8_gram406 : Tree 12 := .close 6 0xa751753171a5753171a57531
private theorem box27686_8_gram406_checked : box27686_8_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram405_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram406_run (by decide +kernel)

private def box27686_8_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram405_right.bind (run row27686Orientation.signs 4 0xa3414031a4714371))).map Grid.toRows)
private def box27686_8_gram407_run0 : Option (Grid 12) := box27686_8_gram407_run0Rows.map Grid.ofRows
private theorem box27686_8_gram407_run0_eq : (box27686_8_gram405_right.bind (run row27686Orientation.signs 4 0xa3414031a4714371)) = box27686_8_gram407_run0 := by decide +kernel

private theorem box27686_8_gram407_run : box27686_8_gram405_right.bind (run row27686Orientation.signs 4 0xa3414031a4714371) = box27686_8_gram407_run0 :=
  box27686_8_gram407_run0_eq

private def box27686_8_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram407_run0 0 0 3 7 (24712096802127) false).map Grid.toRows)
private def box27686_8_gram407_left : Option (Grid 12) := box27686_8_gram407_leftRows.map Grid.ofRows
private theorem box27686_8_gram407_left_eq : splitChild? row27686Orientation.signs box27686_8_gram407_run0 0 0 3 7 (24712096802127) false = box27686_8_gram407_left := by decide +kernel

private def box27686_8_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram407_run0 0 0 3 7 (24712096802127) true).map Grid.toRows)
private def box27686_8_gram407_right : Option (Grid 12) := box27686_8_gram407_rightRows.map Grid.ofRows
private theorem box27686_8_gram407_right_eq : splitChild? row27686Orientation.signs box27686_8_gram407_run0 0 0 3 7 (24712096802127) true = box27686_8_gram407_right := by decide +kernel

private def box27686_8_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram407_left.bind (run row27686Orientation.signs 26 0x87939873984084a787938493984084a78793849390738073981087939173987197409173907380734031974087a3507343717031))).map Grid.toRows)
private def box27686_8_gram408_run0 : Option (Grid 12) := box27686_8_gram408_run0Rows.map Grid.ofRows
private theorem box27686_8_gram408_run0_eq : (box27686_8_gram407_left.bind (run row27686Orientation.signs 26 0x87939873984084a787938493984084a78793849390738073981087939173987197409173907380734031974087a3507343717031)) = box27686_8_gram408_run0 := by decide +kernel

private theorem box27686_8_gram408_run : box27686_8_gram407_left.bind (run row27686Orientation.signs 26 0x87939873984084a787938493984084a78793849390738073981087939173987197409173907380734031974087a3507343717031) = box27686_8_gram408_run0 :=
  box27686_8_gram408_run0_eq

private def box27686_8_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram408_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram408_left : Option (Grid 12) := box27686_8_gram408_leftRows.map Grid.ofRows
private theorem box27686_8_gram408_left_eq : splitChild? row27686Orientation.signs box27686_8_gram408_run0 0 0 1 10 (146842405722272) false = box27686_8_gram408_left := by decide +kernel

private def box27686_8_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram408_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram408_right : Option (Grid 12) := box27686_8_gram408_rightRows.map Grid.ofRows
private theorem box27686_8_gram408_right_eq : splitChild? row27686Orientation.signs box27686_8_gram408_run0 0 0 1 10 (146842405722272) true = box27686_8_gram408_right := by decide +kernel

private def box27686_8_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram408_left.bind (run row27686Orientation.signs 10 0xa094a983a073a341a490a940a983a471a051a341))).map Grid.toRows)
private def box27686_8_gram409_run0 : Option (Grid 12) := box27686_8_gram409_run0Rows.map Grid.ofRows
private theorem box27686_8_gram409_run0_eq : (box27686_8_gram408_left.bind (run row27686Orientation.signs 10 0xa094a983a073a341a490a940a983a471a051a341)) = box27686_8_gram409_run0 := by decide +kernel

private theorem box27686_8_gram409_run : box27686_8_gram408_left.bind (run row27686Orientation.signs 10 0xa094a983a073a341a490a940a983a471a051a341) = box27686_8_gram409_run0 :=
  box27686_8_gram409_run0_eq

def box27686_8_gram409 : Tree 12 := .close 10 0xa094a983a073a341a490a940a983a471a051a341
private theorem box27686_8_gram409_checked : box27686_8_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram408_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram409_run (by decide +kernel)

private def box27686_8_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram408_right.bind (run row27686Orientation.signs 7 0xa34184a787a375a1a471a051a341))).map Grid.toRows)
private def box27686_8_gram410_run0 : Option (Grid 12) := box27686_8_gram410_run0Rows.map Grid.ofRows
private theorem box27686_8_gram410_run0_eq : (box27686_8_gram408_right.bind (run row27686Orientation.signs 7 0xa34184a787a375a1a471a051a341)) = box27686_8_gram410_run0 := by decide +kernel

private theorem box27686_8_gram410_run : box27686_8_gram408_right.bind (run row27686Orientation.signs 7 0xa34184a787a375a1a471a051a341) = box27686_8_gram410_run0 :=
  box27686_8_gram410_run0_eq

private def box27686_8_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram410_run0 0 0 1 7 (-122781145926957) false).map Grid.toRows)
private def box27686_8_gram410_left : Option (Grid 12) := box27686_8_gram410_leftRows.map Grid.ofRows
private theorem box27686_8_gram410_left_eq : splitChild? row27686Orientation.signs box27686_8_gram410_run0 0 0 1 7 (-122781145926957) false = box27686_8_gram410_left := by decide +kernel

private def box27686_8_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram410_run0 0 0 1 7 (-122781145926957) true).map Grid.toRows)
private def box27686_8_gram410_right : Option (Grid 12) := box27686_8_gram410_rightRows.map Grid.ofRows
private theorem box27686_8_gram410_right_eq : splitChild? row27686Orientation.signs box27686_8_gram410_run0 0 0 1 7 (-122781145926957) true = box27686_8_gram410_right := by decide +kernel

private def box27686_8_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram410_left.bind (run row27686Orientation.signs 25 0xa083a07380535371a34170315031a49073a8a37585a480a48493a9838573a073907375a1a4715471a3715371437175317031))).map Grid.toRows)
private def box27686_8_gram411_run0 : Option (Grid 12) := box27686_8_gram411_run0Rows.map Grid.ofRows
private theorem box27686_8_gram411_run0_eq : (box27686_8_gram410_left.bind (run row27686Orientation.signs 25 0xa083a07380535371a34170315031a49073a8a37585a480a48493a9838573a073907375a1a4715471a3715371437175317031)) = box27686_8_gram411_run0 := by decide +kernel

private theorem box27686_8_gram411_run : box27686_8_gram410_left.bind (run row27686Orientation.signs 25 0xa083a07380535371a34170315031a49073a8a37585a480a48493a9838573a073907375a1a4715471a3715371437175317031) = box27686_8_gram411_run0 :=
  box27686_8_gram411_run0_eq

def box27686_8_gram411 : Tree 12 := .close 25 0xa083a07380535371a34170315031a49073a8a37585a480a48493a9838573a073907375a1a4715471a3715371437175317031
private theorem box27686_8_gram411_checked : box27686_8_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram410_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram411_run (by decide +kernel)

private def box27686_8_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram410_right.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371))).map Grid.toRows)
private def box27686_8_gram412_run0 : Option (Grid 12) := box27686_8_gram412_run0Rows.map Grid.ofRows
private theorem box27686_8_gram412_run0_eq : (box27686_8_gram410_right.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371)) = box27686_8_gram412_run0 := by decide +kernel

private theorem box27686_8_gram412_run : box27686_8_gram410_right.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371) = box27686_8_gram412_run0 :=
  box27686_8_gram412_run0_eq

def box27686_8_gram412 : Tree 12 := .close 6 0xa094a983a341a041a4714371
private theorem box27686_8_gram412_checked : box27686_8_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram410_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram412_run (by decide +kernel)

def box27686_8_gram410 : Tree 12 := .split 7 0xa34184a787a375a1a471a051a341 1 7 (-122781145926957) box27686_8_gram411 box27686_8_gram412
private theorem box27686_8_gram410_checked : box27686_8_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram408_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram410_run box27686_8_gram410_left_eq box27686_8_gram410_right_eq box27686_8_gram411_checked box27686_8_gram412_checked

def box27686_8_gram408 : Tree 12 := .split 26 0x87939873984084a787938493984084a78793849390738073981087939173987197409173907380734031974087a3507343717031 1 10 (146842405722272) box27686_8_gram409 box27686_8_gram410
private theorem box27686_8_gram408_checked : box27686_8_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram407_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram408_run box27686_8_gram408_left_eq box27686_8_gram408_right_eq box27686_8_gram409_checked box27686_8_gram410_checked

private def box27686_8_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram407_right.bind (run row27686Orientation.signs 14 0x984084a7879384938790987097408073403187a35073437175317031))).map Grid.toRows)
private def box27686_8_gram413_run0 : Option (Grid 12) := box27686_8_gram413_run0Rows.map Grid.ofRows
private theorem box27686_8_gram413_run0_eq : (box27686_8_gram407_right.bind (run row27686Orientation.signs 14 0x984084a7879384938790987097408073403187a35073437175317031)) = box27686_8_gram413_run0 := by decide +kernel

private theorem box27686_8_gram413_run : box27686_8_gram407_right.bind (run row27686Orientation.signs 14 0x984084a7879384938790987097408073403187a35073437175317031) = box27686_8_gram413_run0 :=
  box27686_8_gram413_run0_eq

private def box27686_8_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram413_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram413_left : Option (Grid 12) := box27686_8_gram413_leftRows.map Grid.ofRows
private theorem box27686_8_gram413_left_eq : splitChild? row27686Orientation.signs box27686_8_gram413_run0 0 0 1 10 (146842405722272) false = box27686_8_gram413_left := by decide +kernel

private def box27686_8_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram413_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram413_right : Option (Grid 12) := box27686_8_gram413_rightRows.map Grid.ofRows
private theorem box27686_8_gram413_right_eq : splitChild? row27686Orientation.signs box27686_8_gram413_run0 0 0 1 10 (146842405722272) true = box27686_8_gram413_right := by decide +kernel

private def box27686_8_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram413_left.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_8_gram414_run0 : Option (Grid 12) := box27686_8_gram414_run0Rows.map Grid.ofRows
private theorem box27686_8_gram414_run0_eq : (box27686_8_gram413_left.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a051a341)) = box27686_8_gram414_run0 := by decide +kernel

private theorem box27686_8_gram414_run : box27686_8_gram413_left.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a051a341) = box27686_8_gram414_run0 :=
  box27686_8_gram414_run0_eq

def box27686_8_gram414 : Tree 12 := .close 9 0xa983a341a490a940a983a073a471a051a341
private theorem box27686_8_gram414_checked : box27686_8_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram413_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram414_run (by decide +kernel)

private def box27686_8_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram413_right.bind (run row27686Orientation.signs 22 0xa09490a3a9839873a3414031a490a940437587a38793a983a07390735371a37570a375a154a1a471a051a341))).map Grid.toRows)
private def box27686_8_gram415_run0 : Option (Grid 12) := box27686_8_gram415_run0Rows.map Grid.ofRows
private theorem box27686_8_gram415_run0_eq : (box27686_8_gram413_right.bind (run row27686Orientation.signs 22 0xa09490a3a9839873a3414031a490a940437587a38793a983a07390735371a37570a375a154a1a471a051a341)) = box27686_8_gram415_run0 := by decide +kernel

private theorem box27686_8_gram415_run : box27686_8_gram413_right.bind (run row27686Orientation.signs 22 0xa09490a3a9839873a3414031a490a940437587a38793a983a07390735371a37570a375a154a1a471a051a341) = box27686_8_gram415_run0 :=
  box27686_8_gram415_run0_eq

def box27686_8_gram415 : Tree 12 := .close 22 0xa09490a3a9839873a3414031a490a940437587a38793a983a07390735371a37570a375a154a1a471a051a341
private theorem box27686_8_gram415_checked : box27686_8_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram413_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram415_run (by decide +kernel)

def box27686_8_gram413 : Tree 12 := .split 14 0x984084a7879384938790987097408073403187a35073437175317031 1 10 (146842405722272) box27686_8_gram414 box27686_8_gram415
private theorem box27686_8_gram413_checked : box27686_8_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram407_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram413_run box27686_8_gram413_left_eq box27686_8_gram413_right_eq box27686_8_gram414_checked box27686_8_gram415_checked

def box27686_8_gram407 : Tree 12 := .split 4 0xa3414031a4714371 3 7 (24712096802127) box27686_8_gram408 box27686_8_gram413
private theorem box27686_8_gram407_checked : box27686_8_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram405_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram407_run box27686_8_gram407_left_eq box27686_8_gram407_right_eq box27686_8_gram408_checked box27686_8_gram413_checked

def box27686_8_gram405 : Tree 12 := .split 3 0x437575a154a1 1 7 (-133884649530103) box27686_8_gram406 box27686_8_gram407
private theorem box27686_8_gram405_checked : box27686_8_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram399_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram405_run box27686_8_gram405_left_eq box27686_8_gram405_right_eq box27686_8_gram406_checked box27686_8_gram407_checked

def box27686_8_gram399 : Tree 12 := .split 3 0x974191737031 1 10 (135120817922785) box27686_8_gram400 box27686_8_gram405
private theorem box27686_8_gram399_checked : box27686_8_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram398_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram399_run box27686_8_gram399_left_eq box27686_8_gram399_right_eq box27686_8_gram400_checked box27686_8_gram405_checked

private def box27686_8_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram398_right.bind (run row27686Orientation.signs 2 0x75317031))).map Grid.toRows)
private def box27686_8_gram416_run0 : Option (Grid 12) := box27686_8_gram416_run0Rows.map Grid.ofRows
private theorem box27686_8_gram416_run0_eq : (box27686_8_gram398_right.bind (run row27686Orientation.signs 2 0x75317031)) = box27686_8_gram416_run0 := by decide +kernel

private theorem box27686_8_gram416_run : box27686_8_gram398_right.bind (run row27686Orientation.signs 2 0x75317031) = box27686_8_gram416_run0 :=
  box27686_8_gram416_run0_eq

private def box27686_8_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram416_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram416_left : Option (Grid 12) := box27686_8_gram416_leftRows.map Grid.ofRows
private theorem box27686_8_gram416_left_eq : splitChild? row27686Orientation.signs box27686_8_gram416_run0 0 0 1 10 (135120817922785) false = box27686_8_gram416_left := by decide +kernel

private def box27686_8_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram416_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram416_right : Option (Grid 12) := box27686_8_gram416_rightRows.map Grid.ofRows
private theorem box27686_8_gram416_right_eq : splitChild? row27686Orientation.signs box27686_8_gram416_run0 0 0 1 10 (135120817922785) true = box27686_8_gram416_right := by decide +kernel

private def box27686_8_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram416_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_8_gram417_run0 : Option (Grid 12) := box27686_8_gram417_run0Rows.map Grid.ofRows
private theorem box27686_8_gram417_run0_eq : (box27686_8_gram416_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_8_gram417_run0 := by decide +kernel

private theorem box27686_8_gram417_run : box27686_8_gram416_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_8_gram417_run0 :=
  box27686_8_gram417_run0_eq

private def box27686_8_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram417_run0 0 0 1 7 (-133884649530103) false).map Grid.toRows)
private def box27686_8_gram417_left : Option (Grid 12) := box27686_8_gram417_leftRows.map Grid.ofRows
private theorem box27686_8_gram417_left_eq : splitChild? row27686Orientation.signs box27686_8_gram417_run0 0 0 1 7 (-133884649530103) false = box27686_8_gram417_left := by decide +kernel

private def box27686_8_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram417_run0 0 0 1 7 (-133884649530103) true).map Grid.toRows)
private def box27686_8_gram417_right : Option (Grid 12) := box27686_8_gram417_rightRows.map Grid.ofRows
private theorem box27686_8_gram417_right_eq : splitChild? row27686Orientation.signs box27686_8_gram417_run0 0 0 1 7 (-133884649530103) true = box27686_8_gram417_right := by decide +kernel

private def box27686_8_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram417_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_8_gram418_run0 : Option (Grid 12) := box27686_8_gram418_run0Rows.map Grid.ofRows
private theorem box27686_8_gram418_run0_eq : (box27686_8_gram417_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_8_gram418_run0 := by decide +kernel

private theorem box27686_8_gram418_run : box27686_8_gram417_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_8_gram418_run0 :=
  box27686_8_gram418_run0_eq

def box27686_8_gram418 : Tree 12 := .close 2 0x71a57531
private theorem box27686_8_gram418_checked : box27686_8_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram417_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram418_run (by decide +kernel)

private def box27686_8_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram417_right.bind (run row27686Orientation.signs 32 0xa983a34198a0a49080a3a983a073a341a490a940984080a984a787a38493a983a0738073a3418790a490a940984084a787a38493a983a073a3418790a490974098a3a98380734031a94098a387a343514031a940a073547143517051a3414031a375507375a154a1a47143717031))).map Grid.toRows)
private def box27686_8_gram419_run0 : Option (Grid 12) := box27686_8_gram419_run0Rows.map Grid.ofRows
private theorem box27686_8_gram419_run0_eq : (box27686_8_gram417_right.bind (run row27686Orientation.signs 32 0xa983a34198a0a49080a3a983a073a341a490a940984080a984a787a38493a983a0738073a3418790a490a940984084a787a38493a983a073a3418790a490974098a3a98380734031a94098a387a343514031a940a073547143517051a3414031a375507375a154a1a47143717031)) = box27686_8_gram419_run0 := by decide +kernel

private def box27686_8_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram419_run0.bind (run row27686Orientation.signs 23 0xa983a34198a0a49080a3a983a073a341a490a940984080a984a787a38493a983a0738073a3418790a490a9409840))).map Grid.toRows)
private def box27686_8_gram419_run32 : Option (Grid 12) := box27686_8_gram419_run32Rows.map Grid.ofRows
private theorem box27686_8_gram419_run32_eq : (box27686_8_gram419_run0.bind (run row27686Orientation.signs 23 0xa983a34198a0a49080a3a983a073a341a490a940984080a984a787a38493a983a0738073a3418790a490a9409840)) = box27686_8_gram419_run32 := by decide +kernel

private theorem box27686_8_gram419_run : box27686_8_gram417_right.bind (run row27686Orientation.signs 55 0xa983a34198a0a49080a3a983a073a341a490a940984080a984a787a38493a983a0738073a3418790a490a940984084a787a38493a983a073a3418790a490974098a3a98380734031a94098a387a343514031a940a073547143517051a3414031a375507375a154a1a47143717031) = box27686_8_gram419_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa983a34198a0a49080a3a983a073a341a490a940984080a984a787a38493a983a0738073a3418790a490a940984084a787a38493a983a073a3418790a490974098a3a98380734031a94098a387a343514031a940a073547143517051a3414031a375507375a154a1a47143717031 box27686_8_gram419_run0_eq (box27686_8_gram419_run32_eq)

def box27686_8_gram419 : Tree 12 := .close 55 0xa983a34198a0a49080a3a983a073a341a490a940984080a984a787a38493a983a0738073a3418790a490a940984084a787a38493a983a073a3418790a490974098a3a98380734031a94098a387a343514031a940a073547143517051a3414031a375507375a154a1a47143717031
private theorem box27686_8_gram419_checked : box27686_8_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram417_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram419_run (by decide +kernel)

def box27686_8_gram417 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133884649530103) box27686_8_gram418 box27686_8_gram419
private theorem box27686_8_gram417_checked : box27686_8_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram416_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram417_run box27686_8_gram417_left_eq box27686_8_gram417_right_eq box27686_8_gram418_checked box27686_8_gram419_checked

private def box27686_8_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram416_right.bind (run row27686Orientation.signs 7 0x753171a575a1753171a5753171a5))).map Grid.toRows)
private def box27686_8_gram420_run0 : Option (Grid 12) := box27686_8_gram420_run0Rows.map Grid.ofRows
private theorem box27686_8_gram420_run0_eq : (box27686_8_gram416_right.bind (run row27686Orientation.signs 7 0x753171a575a1753171a5753171a5)) = box27686_8_gram420_run0 := by decide +kernel

private theorem box27686_8_gram420_run : box27686_8_gram416_right.bind (run row27686Orientation.signs 7 0x753171a575a1753171a5753171a5) = box27686_8_gram420_run0 :=
  box27686_8_gram420_run0_eq

def box27686_8_gram420 : Tree 12 := .close 7 0x753171a575a1753171a5753171a5
private theorem box27686_8_gram420_checked : box27686_8_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram416_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram420_run (by decide +kernel)

def box27686_8_gram416 : Tree 12 := .split 2 0x75317031 1 10 (135120817922785) box27686_8_gram417 box27686_8_gram420
private theorem box27686_8_gram416_checked : box27686_8_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram398_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram416_run box27686_8_gram416_left_eq box27686_8_gram416_right_eq box27686_8_gram417_checked box27686_8_gram420_checked

def box27686_8_gram398 : Tree 12 := .split 3 0xa941a4719741 3 7 (36761313329966) box27686_8_gram399 box27686_8_gram416
private theorem box27686_8_gram398_checked : box27686_8_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram396_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram398_run box27686_8_gram398_left_eq box27686_8_gram398_right_eq box27686_8_gram399_checked box27686_8_gram416_checked

def box27686_8_gram396 : Tree 12 := .split 0 0x0 1 7 (-156091656736394) box27686_8_gram397 box27686_8_gram398
private theorem box27686_8_gram396_checked : box27686_8_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram395_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram396_run box27686_8_gram396_left_eq box27686_8_gram396_right_eq box27686_8_gram397_checked box27686_8_gram398_checked

private def box27686_8_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram395_right.bind (run row27686Orientation.signs 4 0x75a39173a351a931))).map Grid.toRows)
private def box27686_8_gram421_run0 : Option (Grid 12) := box27686_8_gram421_run0Rows.map Grid.ofRows
private theorem box27686_8_gram421_run0_eq : (box27686_8_gram395_right.bind (run row27686Orientation.signs 4 0x75a39173a351a931)) = box27686_8_gram421_run0 := by decide +kernel

private theorem box27686_8_gram421_run : box27686_8_gram395_right.bind (run row27686Orientation.signs 4 0x75a39173a351a931) = box27686_8_gram421_run0 :=
  box27686_8_gram421_run0_eq

private def box27686_8_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram421_run0 0 0 1 7 (-140942903361843) false).map Grid.toRows)
private def box27686_8_gram421_left : Option (Grid 12) := box27686_8_gram421_leftRows.map Grid.ofRows
private theorem box27686_8_gram421_left_eq : splitChild? row27686Orientation.signs box27686_8_gram421_run0 0 0 1 7 (-140942903361843) false = box27686_8_gram421_left := by decide +kernel

private def box27686_8_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram421_run0 0 0 1 7 (-140942903361843) true).map Grid.toRows)
private def box27686_8_gram421_right : Option (Grid 12) := box27686_8_gram421_rightRows.map Grid.ofRows
private theorem box27686_8_gram421_right_eq : splitChild? row27686Orientation.signs box27686_8_gram421_run0 0 0 1 7 (-140942903361843) true = box27686_8_gram421_right := by decide +kernel

private def box27686_8_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram421_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_8_gram422_run0 : Option (Grid 12) := box27686_8_gram422_run0Rows.map Grid.ofRows
private theorem box27686_8_gram422_run0_eq : (box27686_8_gram421_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_8_gram422_run0 := by decide +kernel

private theorem box27686_8_gram422_run : box27686_8_gram421_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_8_gram422_run0 :=
  box27686_8_gram422_run0_eq

def box27686_8_gram422 : Tree 12 := .close 1 0x7531
private theorem box27686_8_gram422_checked : box27686_8_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram421_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram422_run (by decide +kernel)

private def box27686_8_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram421_right.bind (run row27686Orientation.signs 2 0x50739741))).map Grid.toRows)
private def box27686_8_gram423_run0 : Option (Grid 12) := box27686_8_gram423_run0Rows.map Grid.ofRows
private theorem box27686_8_gram423_run0_eq : (box27686_8_gram421_right.bind (run row27686Orientation.signs 2 0x50739741)) = box27686_8_gram423_run0 := by decide +kernel

private theorem box27686_8_gram423_run : box27686_8_gram421_right.bind (run row27686Orientation.signs 2 0x50739741) = box27686_8_gram423_run0 :=
  box27686_8_gram423_run0_eq

private def box27686_8_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram423_run0 0 0 1 10 (182007169120735) false).map Grid.toRows)
private def box27686_8_gram423_left : Option (Grid 12) := box27686_8_gram423_leftRows.map Grid.ofRows
private theorem box27686_8_gram423_left_eq : splitChild? row27686Orientation.signs box27686_8_gram423_run0 0 0 1 10 (182007169120735) false = box27686_8_gram423_left := by decide +kernel

private def box27686_8_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram423_run0 0 0 1 10 (182007169120735) true).map Grid.toRows)
private def box27686_8_gram423_right : Option (Grid 12) := box27686_8_gram423_rightRows.map Grid.ofRows
private theorem box27686_8_gram423_right_eq : splitChild? row27686Orientation.signs box27686_8_gram423_run0 0 0 1 10 (182007169120735) true = box27686_8_gram423_right := by decide +kernel

private def box27686_8_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram423_left.bind (run row27686Orientation.signs 18 0x75a3a351a0515031537175a3a351537175a3a3517351537175a3a3517351a47153719230))).map Grid.toRows)
private def box27686_8_gram424_run0 : Option (Grid 12) := box27686_8_gram424_run0Rows.map Grid.ofRows
private theorem box27686_8_gram424_run0_eq : (box27686_8_gram423_left.bind (run row27686Orientation.signs 18 0x75a3a351a0515031537175a3a351537175a3a3517351537175a3a3517351a47153719230)) = box27686_8_gram424_run0 := by decide +kernel

private theorem box27686_8_gram424_run : box27686_8_gram423_left.bind (run row27686Orientation.signs 18 0x75a3a351a0515031537175a3a351537175a3a3517351537175a3a3517351a47153719230) = box27686_8_gram424_run0 :=
  box27686_8_gram424_run0_eq

private def box27686_8_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram424_run0 0 0 3 7 (28491937809124) false).map Grid.toRows)
private def box27686_8_gram424_left : Option (Grid 12) := box27686_8_gram424_leftRows.map Grid.ofRows
private theorem box27686_8_gram424_left_eq : splitChild? row27686Orientation.signs box27686_8_gram424_run0 0 0 3 7 (28491937809124) false = box27686_8_gram424_left := by decide +kernel

private def box27686_8_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram424_run0 0 0 3 7 (28491937809124) true).map Grid.toRows)
private def box27686_8_gram424_right : Option (Grid 12) := box27686_8_gram424_rightRows.map Grid.ofRows
private theorem box27686_8_gram424_right_eq : splitChild? row27686Orientation.signs box27686_8_gram424_run0 0 0 3 7 (28491937809124) true = box27686_8_gram424_right := by decide +kernel

private def box27686_8_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram424_left.bind (run row27686Orientation.signs 23 0x974084a770a387938493984084a7879384939840974084a787938493807340319740437598a387a354717031a940))).map Grid.toRows)
private def box27686_8_gram425_run0 : Option (Grid 12) := box27686_8_gram425_run0Rows.map Grid.ofRows
private theorem box27686_8_gram425_run0_eq : (box27686_8_gram424_left.bind (run row27686Orientation.signs 23 0x974084a770a387938493984084a7879384939840974084a787938493807340319740437598a387a354717031a940)) = box27686_8_gram425_run0 := by decide +kernel

private theorem box27686_8_gram425_run : box27686_8_gram424_left.bind (run row27686Orientation.signs 23 0x974084a770a387938493984084a7879384939840974084a787938493807340319740437598a387a354717031a940) = box27686_8_gram425_run0 :=
  box27686_8_gram425_run0_eq

private def box27686_8_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram425_run0 0 0 1 7 (-126310272842827) false).map Grid.toRows)
private def box27686_8_gram425_left : Option (Grid 12) := box27686_8_gram425_leftRows.map Grid.ofRows
private theorem box27686_8_gram425_left_eq : splitChild? row27686Orientation.signs box27686_8_gram425_run0 0 0 1 7 (-126310272842827) false = box27686_8_gram425_left := by decide +kernel

private def box27686_8_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram425_run0 0 0 1 7 (-126310272842827) true).map Grid.toRows)
private def box27686_8_gram425_right : Option (Grid 12) := box27686_8_gram425_rightRows.map Grid.ofRows
private theorem box27686_8_gram425_right_eq : splitChild? row27686Orientation.signs box27686_8_gram425_run0 0 0 1 7 (-126310272842827) true = box27686_8_gram425_right := by decide +kernel

private def box27686_8_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram425_left.bind (run row27686Orientation.signs 8 0x73a8a37575a387935371735175319840))).map Grid.toRows)
private def box27686_8_gram426_run0 : Option (Grid 12) := box27686_8_gram426_run0Rows.map Grid.ofRows
private theorem box27686_8_gram426_run0_eq : (box27686_8_gram425_left.bind (run row27686Orientation.signs 8 0x73a8a37575a387935371735175319840)) = box27686_8_gram426_run0 := by decide +kernel

private theorem box27686_8_gram426_run : box27686_8_gram425_left.bind (run row27686Orientation.signs 8 0x73a8a37575a387935371735175319840) = box27686_8_gram426_run0 :=
  box27686_8_gram426_run0_eq

def box27686_8_gram426 : Tree 12 := .close 8 0x73a8a37575a387935371735175319840
private theorem box27686_8_gram426_checked : box27686_8_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram425_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram426_run (by decide +kernel)

private def box27686_8_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram425_right.bind (run row27686Orientation.signs 32 0xb7a8b39875a3b7839873a273537132a0b39887a375a39873a273a351537132a087a375a38793a273a35132a09740a2739073537132a0974075a3a2739073a3514031327098409740a4718471537143717031))).map Grid.toRows)
private def box27686_8_gram427_run0 : Option (Grid 12) := box27686_8_gram427_run0Rows.map Grid.ofRows
private theorem box27686_8_gram427_run0_eq : (box27686_8_gram425_right.bind (run row27686Orientation.signs 32 0xb7a8b39875a3b7839873a273537132a0b39887a375a39873a273a351537132a087a375a38793a273a35132a09740a2739073537132a0974075a3a2739073a3514031327098409740a4718471537143717031)) = box27686_8_gram427_run0 := by decide +kernel

private def box27686_8_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram427_run0.bind (run row27686Orientation.signs 9 0xb7a8b39875a3b7839873a273537132a0b398))).map Grid.toRows)
private def box27686_8_gram427_run32 : Option (Grid 12) := box27686_8_gram427_run32Rows.map Grid.ofRows
private theorem box27686_8_gram427_run32_eq : (box27686_8_gram427_run0.bind (run row27686Orientation.signs 9 0xb7a8b39875a3b7839873a273537132a0b398)) = box27686_8_gram427_run32 := by decide +kernel

private theorem box27686_8_gram427_run : box27686_8_gram425_right.bind (run row27686Orientation.signs 41 0xb7a8b39875a3b7839873a273537132a0b39887a375a39873a273a351537132a087a375a38793a273a35132a09740a2739073537132a0974075a3a2739073a3514031327098409740a4718471537143717031) = box27686_8_gram427_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb7a8b39875a3b7839873a273537132a0b39887a375a39873a273a351537132a087a375a38793a273a35132a09740a2739073537132a0974075a3a2739073a3514031327098409740a4718471537143717031 box27686_8_gram427_run0_eq (box27686_8_gram427_run32_eq)

private def box27686_8_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram427_run32 0 0 1 10 (170285581321247) false).map Grid.toRows)
private def box27686_8_gram427_left : Option (Grid 12) := box27686_8_gram427_leftRows.map Grid.ofRows
private theorem box27686_8_gram427_left_eq : splitChild? row27686Orientation.signs box27686_8_gram427_run32 0 0 1 10 (170285581321247) false = box27686_8_gram427_left := by decide +kernel

private def box27686_8_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram427_run32 0 0 1 10 (170285581321247) true).map Grid.toRows)
private def box27686_8_gram427_right : Option (Grid 12) := box27686_8_gram427_rightRows.map Grid.ofRows
private theorem box27686_8_gram427_right_eq : splitChild? row27686Orientation.signs box27686_8_gram427_run32 0 0 1 10 (170285581321247) true = box27686_8_gram427_right := by decide +kernel

private def box27686_8_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram427_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b792ba32537192a032a0a940b7a8b398b26587a375a3b2a3a9839873b573a2735273ba325371a051a341503132a0b7a8b26587a375a3b783b573a2735273a471a051a34132a0))).map Grid.toRows)
private def box27686_8_gram428_run0 : Option (Grid 12) := box27686_8_gram428_run0Rows.map Grid.ofRows
private theorem box27686_8_gram428_run0_eq : (box27686_8_gram427_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b792ba32537192a032a0a940b7a8b398b26587a375a3b2a3a9839873b573a2735273ba325371a051a341503132a0b7a8b26587a375a3b783b573a2735273a471a051a34132a0)) = box27686_8_gram428_run0 := by decide +kernel

private def box27686_8_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram428_run0.bind (run row27686Orientation.signs 8 0x52b6b2a3b573a2735273b792ba325371))).map Grid.toRows)
private def box27686_8_gram428_run32 : Option (Grid 12) := box27686_8_gram428_run32Rows.map Grid.ofRows
private theorem box27686_8_gram428_run32_eq : (box27686_8_gram428_run0.bind (run row27686Orientation.signs 8 0x52b6b2a3b573a2735273b792ba325371)) = box27686_8_gram428_run32 := by decide +kernel

private theorem box27686_8_gram428_run : box27686_8_gram427_left.bind (run row27686Orientation.signs 40 0x52b6b2a3b573a2735273b792ba32537192a032a0a940b7a8b398b26587a375a3b2a3a9839873b573a2735273ba325371a051a341503132a0b7a8b26587a375a3b783b573a2735273a471a051a34132a0) = box27686_8_gram428_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b2a3b573a2735273b792ba32537192a032a0a940b7a8b398b26587a375a3b2a3a9839873b573a2735273ba325371a051a341503132a0b7a8b26587a375a3b783b573a2735273a471a051a34132a0 box27686_8_gram428_run0_eq (box27686_8_gram428_run32_eq)

def box27686_8_gram428 : Tree 12 := .close 40 0x52b6b2a3b573a2735273b792ba32537192a032a0a940b7a8b398b26587a375a3b2a3a9839873b573a2735273ba325371a051a341503132a0b7a8b26587a375a3b783b573a2735273a471a051a34132a0
private theorem box27686_8_gram428_checked : box27686_8_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram427_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram428_run (by decide +kernel)

private def box27686_8_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram427_right.bind (run row27686Orientation.signs 10 0x52b6b2a3b573a273527332a0b7a8ba83a351a051))).map Grid.toRows)
private def box27686_8_gram429_run0 : Option (Grid 12) := box27686_8_gram429_run0Rows.map Grid.ofRows
private theorem box27686_8_gram429_run0_eq : (box27686_8_gram427_right.bind (run row27686Orientation.signs 10 0x52b6b2a3b573a273527332a0b7a8ba83a351a051)) = box27686_8_gram429_run0 := by decide +kernel

private theorem box27686_8_gram429_run : box27686_8_gram427_right.bind (run row27686Orientation.signs 10 0x52b6b2a3b573a273527332a0b7a8ba83a351a051) = box27686_8_gram429_run0 :=
  box27686_8_gram429_run0_eq

def box27686_8_gram429 : Tree 12 := .close 10 0x52b6b2a3b573a273527332a0b7a8ba83a351a051
private theorem box27686_8_gram429_checked : box27686_8_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram427_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram429_run (by decide +kernel)

def box27686_8_gram427 : Tree 12 := .split 41 0xb7a8b39875a3b7839873a273537132a0b39887a375a39873a273a351537132a087a375a38793a273a35132a09740a2739073537132a0974075a3a2739073a3514031327098409740a4718471537143717031 1 10 (170285581321247) box27686_8_gram428 box27686_8_gram429
private theorem box27686_8_gram427_checked : box27686_8_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram425_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram427_run box27686_8_gram427_left_eq box27686_8_gram427_right_eq box27686_8_gram428_checked box27686_8_gram429_checked

def box27686_8_gram425 : Tree 12 := .split 23 0x974084a770a387938493984084a7879384939840974084a787938493807340319740437598a387a354717031a940 1 7 (-126310272842827) box27686_8_gram426 box27686_8_gram427
private theorem box27686_8_gram425_checked : box27686_8_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram424_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram425_run box27686_8_gram425_left_eq box27686_8_gram425_right_eq box27686_8_gram426_checked box27686_8_gram427_checked

private def box27686_8_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram424_right.bind (run row27686Orientation.signs 6 0xa031a37575a3537173517531))).map Grid.toRows)
private def box27686_8_gram430_run0 : Option (Grid 12) := box27686_8_gram430_run0Rows.map Grid.ofRows
private theorem box27686_8_gram430_run0_eq : (box27686_8_gram424_right.bind (run row27686Orientation.signs 6 0xa031a37575a3537173517531)) = box27686_8_gram430_run0 := by decide +kernel

private theorem box27686_8_gram430_run : box27686_8_gram424_right.bind (run row27686Orientation.signs 6 0xa031a37575a3537173517531) = box27686_8_gram430_run0 :=
  box27686_8_gram430_run0_eq

def box27686_8_gram430 : Tree 12 := .close 6 0xa031a37575a3537173517531
private theorem box27686_8_gram430_checked : box27686_8_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram424_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram430_run (by decide +kernel)

def box27686_8_gram424 : Tree 12 := .split 18 0x75a3a351a0515031537175a3a351537175a3a3517351537175a3a3517351a47153719230 3 7 (28491937809124) box27686_8_gram425 box27686_8_gram430
private theorem box27686_8_gram424_checked : box27686_8_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram423_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram424_run box27686_8_gram424_left_eq box27686_8_gram424_right_eq box27686_8_gram425_checked box27686_8_gram430_checked

private def box27686_8_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram423_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_8_gram431_run0 : Option (Grid 12) := box27686_8_gram431_run0Rows.map Grid.ofRows
private theorem box27686_8_gram431_run0_eq : (box27686_8_gram423_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_8_gram431_run0 := by decide +kernel

private theorem box27686_8_gram431_run : box27686_8_gram423_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_8_gram431_run0 :=
  box27686_8_gram431_run0_eq

def box27686_8_gram431 : Tree 12 := .close 1 0xa031
private theorem box27686_8_gram431_checked : box27686_8_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram423_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram431_run (by decide +kernel)

def box27686_8_gram423 : Tree 12 := .split 2 0x50739741 1 10 (182007169120735) box27686_8_gram424 box27686_8_gram431
private theorem box27686_8_gram423_checked : box27686_8_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram421_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram423_run box27686_8_gram423_left_eq box27686_8_gram423_right_eq box27686_8_gram424_checked box27686_8_gram431_checked

def box27686_8_gram421 : Tree 12 := .split 4 0x75a39173a351a931 1 7 (-140942903361843) box27686_8_gram422 box27686_8_gram423
private theorem box27686_8_gram421_checked : box27686_8_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram395_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram421_run box27686_8_gram421_left_eq box27686_8_gram421_right_eq box27686_8_gram422_checked box27686_8_gram423_checked

def box27686_8_gram395 : Tree 12 := .split 2 0x71307031 1 10 (158563993521760) box27686_8_gram396 box27686_8_gram421
private theorem box27686_8_gram395_checked : box27686_8_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram394_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram395_run box27686_8_gram395_left_eq box27686_8_gram395_right_eq box27686_8_gram396_checked box27686_8_gram421_checked

private def box27686_8_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram394_right.bind (run row27686Orientation.signs 5 0x3271321071a521737531))).map Grid.toRows)
private def box27686_8_gram432_run0 : Option (Grid 12) := box27686_8_gram432_run0Rows.map Grid.ofRows
private theorem box27686_8_gram432_run0_eq : (box27686_8_gram394_right.bind (run row27686Orientation.signs 5 0x3271321071a521737531)) = box27686_8_gram432_run0 := by decide +kernel

private theorem box27686_8_gram432_run : box27686_8_gram394_right.bind (run row27686Orientation.signs 5 0x3271321071a521737531) = box27686_8_gram432_run0 :=
  box27686_8_gram432_run0_eq

def box27686_8_gram432 : Tree 12 := .close 5 0x3271321071a521737531
private theorem box27686_8_gram432_checked : box27686_8_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram394_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram432_run (by decide +kernel)

def box27686_8_gram394 : Tree 12 := .split 0 0x0 3 7 (60859746385644) box27686_8_gram395 box27686_8_gram432
theorem box27686_8_gram394_checked : box27686_8_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram346_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram394_run box27686_8_gram394_left_eq box27686_8_gram394_right_eq box27686_8_gram395_checked box27686_8_gram432_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
