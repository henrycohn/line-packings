module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_7_gram396_run : box27686_7_gram348_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram348_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram348_right

private def box27686_7_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram348_right 0 0 3 7 (60510983868484) false).map Grid.toRows)
private def box27686_7_gram396_left : Option (Grid 12) := box27686_7_gram396_leftRows.map Grid.ofRows
private theorem box27686_7_gram396_left_eq : splitChild? row27686Orientation.signs box27686_7_gram348_right 0 0 3 7 (60510983868484) false = box27686_7_gram396_left := by decide +kernel

private def box27686_7_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram348_right 0 0 3 7 (60510983868484) true).map Grid.toRows)
private def box27686_7_gram396_right : Option (Grid 12) := box27686_7_gram396_rightRows.map Grid.ofRows
private theorem box27686_7_gram396_right_eq : splitChild? row27686Orientation.signs box27686_7_gram348_right 0 0 3 7 (60510983868484) true = box27686_7_gram396_right := by decide +kernel

private theorem box27686_7_gram397_run : box27686_7_gram396_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram396_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram396_left

private def box27686_7_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram396_left 0 0 1 10 (158290810099673) false).map Grid.toRows)
private def box27686_7_gram397_left : Option (Grid 12) := box27686_7_gram397_leftRows.map Grid.ofRows
private theorem box27686_7_gram397_left_eq : splitChild? row27686Orientation.signs box27686_7_gram396_left 0 0 1 10 (158290810099673) false = box27686_7_gram397_left := by decide +kernel

private def box27686_7_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram396_left 0 0 1 10 (158290810099673) true).map Grid.toRows)
private def box27686_7_gram397_right : Option (Grid 12) := box27686_7_gram397_rightRows.map Grid.ofRows
private theorem box27686_7_gram397_right_eq : splitChild? row27686Orientation.signs box27686_7_gram396_left 0 0 1 10 (158290810099673) true = box27686_7_gram397_right := by decide +kernel

private theorem box27686_7_gram398_run : box27686_7_gram397_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram397_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram397_left

private def box27686_7_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram397_left 0 0 1 7 (-156457392069958) false).map Grid.toRows)
private def box27686_7_gram398_left : Option (Grid 12) := box27686_7_gram398_leftRows.map Grid.ofRows
private theorem box27686_7_gram398_left_eq : splitChild? row27686Orientation.signs box27686_7_gram397_left 0 0 1 7 (-156457392069958) false = box27686_7_gram398_left := by decide +kernel

private def box27686_7_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram397_left 0 0 1 7 (-156457392069958) true).map Grid.toRows)
private def box27686_7_gram398_right : Option (Grid 12) := box27686_7_gram398_rightRows.map Grid.ofRows
private theorem box27686_7_gram398_right_eq : splitChild? row27686Orientation.signs box27686_7_gram397_left 0 0 1 7 (-156457392069958) true = box27686_7_gram398_right := by decide +kernel

private def box27686_7_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram398_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_7_gram399_run0 : Option (Grid 12) := box27686_7_gram399_run0Rows.map Grid.ofRows
private theorem box27686_7_gram399_run0_eq : (box27686_7_gram398_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_7_gram399_run0 := by decide +kernel

private theorem box27686_7_gram399_run : box27686_7_gram398_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_7_gram399_run0 :=
  box27686_7_gram399_run0_eq

def box27686_7_gram399 : Tree 12 := .close 2 0x31203271
private theorem box27686_7_gram399_checked : box27686_7_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram398_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram399_run (by decide +kernel)

private def box27686_7_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram398_right.bind (run row27686Orientation.signs 3 0xa941a4719741))).map Grid.toRows)
private def box27686_7_gram400_run0 : Option (Grid 12) := box27686_7_gram400_run0Rows.map Grid.ofRows
private theorem box27686_7_gram400_run0_eq : (box27686_7_gram398_right.bind (run row27686Orientation.signs 3 0xa941a4719741)) = box27686_7_gram400_run0 := by decide +kernel

private theorem box27686_7_gram400_run : box27686_7_gram398_right.bind (run row27686Orientation.signs 3 0xa941a4719741) = box27686_7_gram400_run0 :=
  box27686_7_gram400_run0_eq

private def box27686_7_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram400_run0 0 0 3 7 (36385210052191) false).map Grid.toRows)
private def box27686_7_gram400_left : Option (Grid 12) := box27686_7_gram400_leftRows.map Grid.ofRows
private theorem box27686_7_gram400_left_eq : splitChild? row27686Orientation.signs box27686_7_gram400_run0 0 0 3 7 (36385210052191) false = box27686_7_gram400_left := by decide +kernel

private def box27686_7_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram400_run0 0 0 3 7 (36385210052191) true).map Grid.toRows)
private def box27686_7_gram400_right : Option (Grid 12) := box27686_7_gram400_rightRows.map Grid.ofRows
private theorem box27686_7_gram400_right_eq : splitChild? row27686Orientation.signs box27686_7_gram400_run0 0 0 3 7 (36385210052191) true = box27686_7_gram400_right := by decide +kernel

private theorem box27686_7_gram401_run : box27686_7_gram400_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram400_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram400_left

private def box27686_7_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram400_left 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram401_left : Option (Grid 12) := box27686_7_gram401_leftRows.map Grid.ofRows
private theorem box27686_7_gram401_left_eq : splitChild? row27686Orientation.signs box27686_7_gram400_left 0 0 1 10 (134803401766387) false = box27686_7_gram401_left := by decide +kernel

private def box27686_7_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram400_left 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram401_right : Option (Grid 12) := box27686_7_gram401_rightRows.map Grid.ofRows
private theorem box27686_7_gram401_right_eq : splitChild? row27686Orientation.signs box27686_7_gram400_left 0 0 1 10 (134803401766387) true = box27686_7_gram401_right := by decide +kernel

private def box27686_7_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram401_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_7_gram402_run0 : Option (Grid 12) := box27686_7_gram402_run0Rows.map Grid.ofRows
private theorem box27686_7_gram402_run0_eq : (box27686_7_gram401_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_7_gram402_run0 := by decide +kernel

private theorem box27686_7_gram402_run : box27686_7_gram401_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_7_gram402_run0 :=
  box27686_7_gram402_run0_eq

private def box27686_7_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram402_run0 0 0 1 7 (-133886692751531) false).map Grid.toRows)
private def box27686_7_gram402_left : Option (Grid 12) := box27686_7_gram402_leftRows.map Grid.ofRows
private theorem box27686_7_gram402_left_eq : splitChild? row27686Orientation.signs box27686_7_gram402_run0 0 0 1 7 (-133886692751531) false = box27686_7_gram402_left := by decide +kernel

private def box27686_7_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram402_run0 0 0 1 7 (-133886692751531) true).map Grid.toRows)
private def box27686_7_gram402_right : Option (Grid 12) := box27686_7_gram402_rightRows.map Grid.ofRows
private theorem box27686_7_gram402_right_eq : splitChild? row27686Orientation.signs box27686_7_gram402_run0 0 0 1 7 (-133886692751531) true = box27686_7_gram402_right := by decide +kernel

private def box27686_7_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram402_left.bind (run row27686Orientation.signs 32 0xa983a341a490a940984080a984a7a09787a387938493a983a341a4909870a9409740a9839073807340319870a370974087a380a3a07390734351a051a34140319740a375507375a1a4715471437175317031))).map Grid.toRows)
private def box27686_7_gram403_run0 : Option (Grid 12) := box27686_7_gram403_run0Rows.map Grid.ofRows
private theorem box27686_7_gram403_run0_eq : (box27686_7_gram402_left.bind (run row27686Orientation.signs 32 0xa983a341a490a940984080a984a7a09787a387938493a983a341a4909870a9409740a9839073807340319870a370974087a380a3a07390734351a051a34140319740a375507375a1a4715471437175317031)) = box27686_7_gram403_run0 := by decide +kernel

private def box27686_7_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram403_run0.bind (run row27686Orientation.signs 9 0xa983a341a490a940984080a984a7a09787a3))).map Grid.toRows)
private def box27686_7_gram403_run32 : Option (Grid 12) := box27686_7_gram403_run32Rows.map Grid.ofRows
private theorem box27686_7_gram403_run32_eq : (box27686_7_gram403_run0.bind (run row27686Orientation.signs 9 0xa983a341a490a940984080a984a7a09787a3)) = box27686_7_gram403_run32 := by decide +kernel

private theorem box27686_7_gram403_run : box27686_7_gram402_left.bind (run row27686Orientation.signs 41 0xa983a341a490a940984080a984a7a09787a387938493a983a341a4909870a9409740a9839073807340319870a370974087a380a3a07390734351a051a34140319740a375507375a1a4715471437175317031) = box27686_7_gram403_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa983a341a490a940984080a984a7a09787a387938493a983a341a4909870a9409740a9839073807340319870a370974087a380a3a07390734351a051a34140319740a375507375a1a4715471437175317031 box27686_7_gram403_run0_eq (box27686_7_gram403_run32_eq)

def box27686_7_gram403 : Tree 12 := .close 41 0xa983a341a490a940984080a984a7a09787a387938493a983a341a4909870a9409740a9839073807340319870a370974087a380a3a07390734351a051a34140319740a375507375a1a4715471437175317031
private theorem box27686_7_gram403_checked : box27686_7_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram402_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram403_run (by decide +kernel)

private def box27686_7_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram402_right.bind (run row27686Orientation.signs 9 0x87a3a051a34140315073a471437197417031))).map Grid.toRows)
private def box27686_7_gram404_run0 : Option (Grid 12) := box27686_7_gram404_run0Rows.map Grid.ofRows
private theorem box27686_7_gram404_run0_eq : (box27686_7_gram402_right.bind (run row27686Orientation.signs 9 0x87a3a051a34140315073a471437197417031)) = box27686_7_gram404_run0 := by decide +kernel

private theorem box27686_7_gram404_run : box27686_7_gram402_right.bind (run row27686Orientation.signs 9 0x87a3a051a34140315073a471437197417031) = box27686_7_gram404_run0 :=
  box27686_7_gram404_run0_eq

private def box27686_7_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram404_run0 0 0 3 7 (24322323144044) false).map Grid.toRows)
private def box27686_7_gram404_left : Option (Grid 12) := box27686_7_gram404_leftRows.map Grid.ofRows
private theorem box27686_7_gram404_left_eq : splitChild? row27686Orientation.signs box27686_7_gram404_run0 0 0 3 7 (24322323144044) false = box27686_7_gram404_left := by decide +kernel

private def box27686_7_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram404_run0 0 0 3 7 (24322323144044) true).map Grid.toRows)
private def box27686_7_gram404_right : Option (Grid 12) := box27686_7_gram404_rightRows.map Grid.ofRows
private theorem box27686_7_gram404_right_eq : splitChild? row27686Orientation.signs box27686_7_gram404_run0 0 0 3 7 (24322323144044) true = box27686_7_gram404_right := by decide +kernel

private def box27686_7_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram404_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a490984080a984a78493a983a341a490a940984084a787a387938493a983907380739871a34197409173a07390734031974087a3a37143717031))).map Grid.toRows)
private def box27686_7_gram405_run0 : Option (Grid 12) := box27686_7_gram405_run0Rows.map Grid.ofRows
private theorem box27686_7_gram405_run0_eq : (box27686_7_gram404_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a490984080a984a78493a983a341a490a940984084a787a387938493a983907380739871a34197409173a07390734031974087a3a37143717031)) = box27686_7_gram405_run0 := by decide +kernel

private def box27686_7_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram405_run0.bind (run row27686Orientation.signs 1 0xa094))).map Grid.toRows)
private def box27686_7_gram405_run32 : Option (Grid 12) := box27686_7_gram405_run32Rows.map Grid.ofRows
private theorem box27686_7_gram405_run32_eq : (box27686_7_gram405_run0.bind (run row27686Orientation.signs 1 0xa094)) = box27686_7_gram405_run32 := by decide +kernel

private theorem box27686_7_gram405_run : box27686_7_gram404_left.bind (run row27686Orientation.signs 33 0xa094a983a073a341a490984080a984a78493a983a341a490a940984084a787a387938493a983907380739871a34197409173a07390734031974087a3a37143717031) = box27686_7_gram405_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa094a983a073a341a490984080a984a78493a983a341a490a940984084a787a387938493a983907380739871a34197409173a07390734031974087a3a37143717031 box27686_7_gram405_run0_eq (box27686_7_gram405_run32_eq)

def box27686_7_gram405 : Tree 12 := .close 33 0xa094a983a073a341a490984080a984a78493a983a341a490a940984084a787a387938493a983907380739871a34197409173a07390734031974087a3a37143717031
private theorem box27686_7_gram405_checked : box27686_7_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram404_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram405_run (by decide +kernel)

private def box27686_7_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram404_right.bind (run row27686Orientation.signs 18 0xa094a983a341a4909870974087a3a983a0739073a34140319870a9409740807343717031))).map Grid.toRows)
private def box27686_7_gram406_run0 : Option (Grid 12) := box27686_7_gram406_run0Rows.map Grid.ofRows
private theorem box27686_7_gram406_run0_eq : (box27686_7_gram404_right.bind (run row27686Orientation.signs 18 0xa094a983a341a4909870974087a3a983a0739073a34140319870a9409740807343717031)) = box27686_7_gram406_run0 := by decide +kernel

private theorem box27686_7_gram406_run : box27686_7_gram404_right.bind (run row27686Orientation.signs 18 0xa094a983a341a4909870974087a3a983a0739073a34140319870a9409740807343717031) = box27686_7_gram406_run0 :=
  box27686_7_gram406_run0_eq

def box27686_7_gram406 : Tree 12 := .close 18 0xa094a983a341a4909870974087a3a983a0739073a34140319870a9409740807343717031
private theorem box27686_7_gram406_checked : box27686_7_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram404_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram406_run (by decide +kernel)

def box27686_7_gram404 : Tree 12 := .split 9 0x87a3a051a34140315073a471437197417031 3 7 (24322323144044) box27686_7_gram405 box27686_7_gram406
private theorem box27686_7_gram404_checked : box27686_7_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram402_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram404_run box27686_7_gram404_left_eq box27686_7_gram404_right_eq box27686_7_gram405_checked box27686_7_gram406_checked

def box27686_7_gram402 : Tree 12 := .split 3 0x437575a154a1 1 7 (-133886692751531) box27686_7_gram403 box27686_7_gram404
private theorem box27686_7_gram402_checked : box27686_7_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram401_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram402_run box27686_7_gram402_left_eq box27686_7_gram402_right_eq box27686_7_gram403_checked box27686_7_gram404_checked

private def box27686_7_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram401_right.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_7_gram407_run0 : Option (Grid 12) := box27686_7_gram407_run0Rows.map Grid.ofRows
private theorem box27686_7_gram407_run0_eq : (box27686_7_gram401_right.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_7_gram407_run0 := by decide +kernel

private theorem box27686_7_gram407_run : box27686_7_gram401_right.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_7_gram407_run0 :=
  box27686_7_gram407_run0_eq

private def box27686_7_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram407_run0 0 0 1 7 (-133886692751531) false).map Grid.toRows)
private def box27686_7_gram407_left : Option (Grid 12) := box27686_7_gram407_leftRows.map Grid.ofRows
private theorem box27686_7_gram407_left_eq : splitChild? row27686Orientation.signs box27686_7_gram407_run0 0 0 1 7 (-133886692751531) false = box27686_7_gram407_left := by decide +kernel

private def box27686_7_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram407_run0 0 0 1 7 (-133886692751531) true).map Grid.toRows)
private def box27686_7_gram407_right : Option (Grid 12) := box27686_7_gram407_rightRows.map Grid.ofRows
private theorem box27686_7_gram407_right_eq : splitChild? row27686Orientation.signs box27686_7_gram407_run0 0 0 1 7 (-133886692751531) true = box27686_7_gram407_right := by decide +kernel

private def box27686_7_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram407_left.bind (run row27686Orientation.signs 20 0xa983a97373519870a940974071a5a37587a380a3a07375a1a34175317031403171a5a37543717531))).map Grid.toRows)
private def box27686_7_gram408_run0 : Option (Grid 12) := box27686_7_gram408_run0Rows.map Grid.ofRows
private theorem box27686_7_gram408_run0_eq : (box27686_7_gram407_left.bind (run row27686Orientation.signs 20 0xa983a97373519870a940974071a5a37587a380a3a07375a1a34175317031403171a5a37543717531)) = box27686_7_gram408_run0 := by decide +kernel

private theorem box27686_7_gram408_run : box27686_7_gram407_left.bind (run row27686Orientation.signs 20 0xa983a97373519870a940974071a5a37587a380a3a07375a1a34175317031403171a5a37543717531) = box27686_7_gram408_run0 :=
  box27686_7_gram408_run0_eq

def box27686_7_gram408 : Tree 12 := .close 20 0xa983a97373519870a940974071a5a37587a380a3a07375a1a34175317031403171a5a37543717531
private theorem box27686_7_gram408_checked : box27686_7_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram407_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram408_run (by decide +kernel)

private def box27686_7_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram407_right.bind (run row27686Orientation.signs 3 0xa341a4719741))).map Grid.toRows)
private def box27686_7_gram409_run0 : Option (Grid 12) := box27686_7_gram409_run0Rows.map Grid.ofRows
private theorem box27686_7_gram409_run0_eq : (box27686_7_gram407_right.bind (run row27686Orientation.signs 3 0xa341a4719741)) = box27686_7_gram409_run0 := by decide +kernel

private theorem box27686_7_gram409_run : box27686_7_gram407_right.bind (run row27686Orientation.signs 3 0xa341a4719741) = box27686_7_gram409_run0 :=
  box27686_7_gram409_run0_eq

private def box27686_7_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram409_run0 0 0 3 7 (24322323144044) false).map Grid.toRows)
private def box27686_7_gram409_left : Option (Grid 12) := box27686_7_gram409_leftRows.map Grid.ofRows
private theorem box27686_7_gram409_left_eq : splitChild? row27686Orientation.signs box27686_7_gram409_run0 0 0 3 7 (24322323144044) false = box27686_7_gram409_left := by decide +kernel

private def box27686_7_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram409_run0 0 0 3 7 (24322323144044) true).map Grid.toRows)
private def box27686_7_gram409_right : Option (Grid 12) := box27686_7_gram409_rightRows.map Grid.ofRows
private theorem box27686_7_gram409_right_eq : splitChild? row27686Orientation.signs box27686_7_gram409_run0 0 0 3 7 (24322323144044) true = box27686_7_gram409_right := by decide +kernel

private def box27686_7_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram409_left.bind (run row27686Orientation.signs 7 0x9740917340315073914343717031))).map Grid.toRows)
private def box27686_7_gram410_run0 : Option (Grid 12) := box27686_7_gram410_run0Rows.map Grid.ofRows
private theorem box27686_7_gram410_run0_eq : (box27686_7_gram409_left.bind (run row27686Orientation.signs 7 0x9740917340315073914343717031)) = box27686_7_gram410_run0 := by decide +kernel

private theorem box27686_7_gram410_run : box27686_7_gram409_left.bind (run row27686Orientation.signs 7 0x9740917340315073914343717031) = box27686_7_gram410_run0 :=
  box27686_7_gram410_run0_eq

private def box27686_7_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram410_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram410_left : Option (Grid 12) := box27686_7_gram410_leftRows.map Grid.ofRows
private theorem box27686_7_gram410_left_eq : splitChild? row27686Orientation.signs box27686_7_gram410_run0 0 0 1 10 (146547105933030) false = box27686_7_gram410_left := by decide +kernel

private def box27686_7_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram410_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram410_right : Option (Grid 12) := box27686_7_gram410_rightRows.map Grid.ofRows
private theorem box27686_7_gram410_right_eq : splitChild? row27686Orientation.signs box27686_7_gram410_run0 0 0 1 10 (146547105933030) true = box27686_7_gram410_right := by decide +kernel

private def box27686_7_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram410_left.bind (run row27686Orientation.signs 20 0xa094a983a073a34198a0a490a940984084a787938493a983a07380739871a34187a3a471a051a341))).map Grid.toRows)
private def box27686_7_gram411_run0 : Option (Grid 12) := box27686_7_gram411_run0Rows.map Grid.ofRows
private theorem box27686_7_gram411_run0_eq : (box27686_7_gram410_left.bind (run row27686Orientation.signs 20 0xa094a983a073a34198a0a490a940984084a787938493a983a07380739871a34187a3a471a051a341)) = box27686_7_gram411_run0 := by decide +kernel

private theorem box27686_7_gram411_run : box27686_7_gram410_left.bind (run row27686Orientation.signs 20 0xa094a983a073a34198a0a490a940984084a787938493a983a07380739871a34187a3a471a051a341) = box27686_7_gram411_run0 :=
  box27686_7_gram411_run0_eq

def box27686_7_gram411 : Tree 12 := .close 20 0xa094a983a073a34198a0a490a940984084a787938493a983a07380739871a34187a3a471a051a341
private theorem box27686_7_gram411_checked : box27686_7_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram410_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram411_run (by decide +kernel)

private def box27686_7_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram410_right.bind (run row27686Orientation.signs 9 0x984084a7879384938073987187a3a051a341))).map Grid.toRows)
private def box27686_7_gram412_run0 : Option (Grid 12) := box27686_7_gram412_run0Rows.map Grid.ofRows
private theorem box27686_7_gram412_run0_eq : (box27686_7_gram410_right.bind (run row27686Orientation.signs 9 0x984084a7879384938073987187a3a051a341)) = box27686_7_gram412_run0 := by decide +kernel

private theorem box27686_7_gram412_run : box27686_7_gram410_right.bind (run row27686Orientation.signs 9 0x984084a7879384938073987187a3a051a341) = box27686_7_gram412_run0 :=
  box27686_7_gram412_run0_eq

private def box27686_7_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram412_run0 0 0 1 7 (-122601343092317) false).map Grid.toRows)
private def box27686_7_gram412_left : Option (Grid 12) := box27686_7_gram412_leftRows.map Grid.ofRows
private theorem box27686_7_gram412_left_eq : splitChild? row27686Orientation.signs box27686_7_gram412_run0 0 0 1 7 (-122601343092317) false = box27686_7_gram412_left := by decide +kernel

private def box27686_7_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram412_run0 0 0 1 7 (-122601343092317) true).map Grid.toRows)
private def box27686_7_gram412_right : Option (Grid 12) := box27686_7_gram412_rightRows.map Grid.ofRows
private theorem box27686_7_gram412_right_eq : splitChild? row27686Orientation.signs box27686_7_gram412_run0 0 0 1 7 (-122601343092317) true = box27686_7_gram412_right := by decide +kernel

private def box27686_7_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram412_left.bind (run row27686Orientation.signs 15 0xa983a940984084a5a3758573a0739073807375a1a4715471a37175317031))).map Grid.toRows)
private def box27686_7_gram413_run0 : Option (Grid 12) := box27686_7_gram413_run0Rows.map Grid.ofRows
private theorem box27686_7_gram413_run0_eq : (box27686_7_gram412_left.bind (run row27686Orientation.signs 15 0xa983a940984084a5a3758573a0739073807375a1a4715471a37175317031)) = box27686_7_gram413_run0 := by decide +kernel

private theorem box27686_7_gram413_run : box27686_7_gram412_left.bind (run row27686Orientation.signs 15 0xa983a940984084a5a3758573a0739073807375a1a4715471a37175317031) = box27686_7_gram413_run0 :=
  box27686_7_gram413_run0_eq

def box27686_7_gram413 : Tree 12 := .close 15 0xa983a940984084a5a3758573a0739073807375a1a4715471a37175317031
private theorem box27686_7_gram413_checked : box27686_7_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram413_run (by decide +kernel)

private def box27686_7_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram412_right.bind (run row27686Orientation.signs 8 0xa094a983a341a04140319073a4714371))).map Grid.toRows)
private def box27686_7_gram414_run0 : Option (Grid 12) := box27686_7_gram414_run0Rows.map Grid.ofRows
private theorem box27686_7_gram414_run0_eq : (box27686_7_gram412_right.bind (run row27686Orientation.signs 8 0xa094a983a341a04140319073a4714371)) = box27686_7_gram414_run0 := by decide +kernel

private theorem box27686_7_gram414_run : box27686_7_gram412_right.bind (run row27686Orientation.signs 8 0xa094a983a341a04140319073a4714371) = box27686_7_gram414_run0 :=
  box27686_7_gram414_run0_eq

def box27686_7_gram414 : Tree 12 := .close 8 0xa094a983a341a04140319073a4714371
private theorem box27686_7_gram414_checked : box27686_7_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram412_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram414_run (by decide +kernel)

def box27686_7_gram412 : Tree 12 := .split 9 0x984084a7879384938073987187a3a051a341 1 7 (-122601343092317) box27686_7_gram413 box27686_7_gram414
private theorem box27686_7_gram412_checked : box27686_7_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram412_run box27686_7_gram412_left_eq box27686_7_gram412_right_eq box27686_7_gram413_checked box27686_7_gram414_checked

def box27686_7_gram410 : Tree 12 := .split 7 0x9740917340315073914343717031 1 10 (146547105933030) box27686_7_gram411 box27686_7_gram412
private theorem box27686_7_gram410_checked : box27686_7_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram409_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram410_run box27686_7_gram410_left_eq box27686_7_gram410_right_eq box27686_7_gram411_checked box27686_7_gram412_checked

private def box27686_7_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram409_right.bind (run row27686Orientation.signs 15 0x984084a7879384939870974087a38073a341403187a35073437175317031))).map Grid.toRows)
private def box27686_7_gram415_run0 : Option (Grid 12) := box27686_7_gram415_run0Rows.map Grid.ofRows
private theorem box27686_7_gram415_run0_eq : (box27686_7_gram409_right.bind (run row27686Orientation.signs 15 0x984084a7879384939870974087a38073a341403187a35073437175317031)) = box27686_7_gram415_run0 := by decide +kernel

private theorem box27686_7_gram415_run : box27686_7_gram409_right.bind (run row27686Orientation.signs 15 0x984084a7879384939870974087a38073a341403187a35073437175317031) = box27686_7_gram415_run0 :=
  box27686_7_gram415_run0_eq

private def box27686_7_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram415_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram415_left : Option (Grid 12) := box27686_7_gram415_leftRows.map Grid.ofRows
private theorem box27686_7_gram415_left_eq : splitChild? row27686Orientation.signs box27686_7_gram415_run0 0 0 1 10 (146547105933030) false = box27686_7_gram415_left := by decide +kernel

private def box27686_7_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram415_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram415_right : Option (Grid 12) := box27686_7_gram415_rightRows.map Grid.ofRows
private theorem box27686_7_gram415_right_eq : splitChild? row27686Orientation.signs box27686_7_gram415_run0 0 0 1 10 (146547105933030) true = box27686_7_gram415_right := by decide +kernel

private def box27686_7_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram415_left.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_7_gram416_run0 : Option (Grid 12) := box27686_7_gram416_run0Rows.map Grid.ofRows
private theorem box27686_7_gram416_run0_eq : (box27686_7_gram415_left.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a051a341)) = box27686_7_gram416_run0 := by decide +kernel

private theorem box27686_7_gram416_run : box27686_7_gram415_left.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a051a341) = box27686_7_gram416_run0 :=
  box27686_7_gram416_run0_eq

def box27686_7_gram416 : Tree 12 := .close 9 0xa983a341a490a940a983a073a471a051a341
private theorem box27686_7_gram416_checked : box27686_7_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram415_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram416_run (by decide +kernel)

private def box27686_7_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram415_right.bind (run row27686Orientation.signs 25 0xa09490a3a9839873a073a3414031a490a940437587a375a38793a983a07390735371a3414031a375437575a154a1a471a051))).map Grid.toRows)
private def box27686_7_gram417_run0 : Option (Grid 12) := box27686_7_gram417_run0Rows.map Grid.ofRows
private theorem box27686_7_gram417_run0_eq : (box27686_7_gram415_right.bind (run row27686Orientation.signs 25 0xa09490a3a9839873a073a3414031a490a940437587a375a38793a983a07390735371a3414031a375437575a154a1a471a051)) = box27686_7_gram417_run0 := by decide +kernel

private theorem box27686_7_gram417_run : box27686_7_gram415_right.bind (run row27686Orientation.signs 25 0xa09490a3a9839873a073a3414031a490a940437587a375a38793a983a07390735371a3414031a375437575a154a1a471a051) = box27686_7_gram417_run0 :=
  box27686_7_gram417_run0_eq

def box27686_7_gram417 : Tree 12 := .close 25 0xa09490a3a9839873a073a3414031a490a940437587a375a38793a983a07390735371a3414031a375437575a154a1a471a051
private theorem box27686_7_gram417_checked : box27686_7_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram415_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram417_run (by decide +kernel)

def box27686_7_gram415 : Tree 12 := .split 15 0x984084a7879384939870974087a38073a341403187a35073437175317031 1 10 (146547105933030) box27686_7_gram416 box27686_7_gram417
private theorem box27686_7_gram415_checked : box27686_7_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram409_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram415_run box27686_7_gram415_left_eq box27686_7_gram415_right_eq box27686_7_gram416_checked box27686_7_gram417_checked

def box27686_7_gram409 : Tree 12 := .split 3 0xa341a4719741 3 7 (24322323144044) box27686_7_gram410 box27686_7_gram415
private theorem box27686_7_gram409_checked : box27686_7_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram407_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram409_run box27686_7_gram409_left_eq box27686_7_gram409_right_eq box27686_7_gram410_checked box27686_7_gram415_checked

def box27686_7_gram407 : Tree 12 := .split 3 0x437575a154a1 1 7 (-133886692751531) box27686_7_gram408 box27686_7_gram409
private theorem box27686_7_gram407_checked : box27686_7_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram401_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram407_run box27686_7_gram407_left_eq box27686_7_gram407_right_eq box27686_7_gram408_checked box27686_7_gram409_checked

def box27686_7_gram401 : Tree 12 := .split 0 0x0 1 10 (134803401766387) box27686_7_gram402 box27686_7_gram407
private theorem box27686_7_gram401_checked : box27686_7_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram400_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram401_run box27686_7_gram401_left_eq box27686_7_gram401_right_eq box27686_7_gram402_checked box27686_7_gram407_checked

private def box27686_7_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram400_right.bind (run row27686Orientation.signs 2 0x75317031))).map Grid.toRows)
private def box27686_7_gram418_run0 : Option (Grid 12) := box27686_7_gram418_run0Rows.map Grid.ofRows
private theorem box27686_7_gram418_run0_eq : (box27686_7_gram400_right.bind (run row27686Orientation.signs 2 0x75317031)) = box27686_7_gram418_run0 := by decide +kernel

private theorem box27686_7_gram418_run : box27686_7_gram400_right.bind (run row27686Orientation.signs 2 0x75317031) = box27686_7_gram418_run0 :=
  box27686_7_gram418_run0_eq

private def box27686_7_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram418_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram418_left : Option (Grid 12) := box27686_7_gram418_leftRows.map Grid.ofRows
private theorem box27686_7_gram418_left_eq : splitChild? row27686Orientation.signs box27686_7_gram418_run0 0 0 1 10 (134803401766387) false = box27686_7_gram418_left := by decide +kernel

private def box27686_7_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram418_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram418_right : Option (Grid 12) := box27686_7_gram418_rightRows.map Grid.ofRows
private theorem box27686_7_gram418_right_eq : splitChild? row27686Orientation.signs box27686_7_gram418_run0 0 0 1 10 (134803401766387) true = box27686_7_gram418_right := by decide +kernel

private def box27686_7_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram418_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_7_gram419_run0 : Option (Grid 12) := box27686_7_gram419_run0Rows.map Grid.ofRows
private theorem box27686_7_gram419_run0_eq : (box27686_7_gram418_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_7_gram419_run0 := by decide +kernel

private theorem box27686_7_gram419_run : box27686_7_gram418_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_7_gram419_run0 :=
  box27686_7_gram419_run0_eq

private def box27686_7_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram419_run0 0 0 1 7 (-133886692751531) false).map Grid.toRows)
private def box27686_7_gram419_left : Option (Grid 12) := box27686_7_gram419_leftRows.map Grid.ofRows
private theorem box27686_7_gram419_left_eq : splitChild? row27686Orientation.signs box27686_7_gram419_run0 0 0 1 7 (-133886692751531) false = box27686_7_gram419_left := by decide +kernel

private def box27686_7_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram419_run0 0 0 1 7 (-133886692751531) true).map Grid.toRows)
private def box27686_7_gram419_right : Option (Grid 12) := box27686_7_gram419_rightRows.map Grid.ofRows
private theorem box27686_7_gram419_right_eq : splitChild? row27686Orientation.signs box27686_7_gram419_run0 0 0 1 7 (-133886692751531) true = box27686_7_gram419_right := by decide +kernel

private def box27686_7_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram419_left.bind (run row27686Orientation.signs 7 0x73212130321021a771a532717531))).map Grid.toRows)
private def box27686_7_gram420_run0 : Option (Grid 12) := box27686_7_gram420_run0Rows.map Grid.ofRows
private theorem box27686_7_gram420_run0_eq : (box27686_7_gram419_left.bind (run row27686Orientation.signs 7 0x73212130321021a771a532717531)) = box27686_7_gram420_run0 := by decide +kernel

private theorem box27686_7_gram420_run : box27686_7_gram419_left.bind (run row27686Orientation.signs 7 0x73212130321021a771a532717531) = box27686_7_gram420_run0 :=
  box27686_7_gram420_run0_eq

def box27686_7_gram420 : Tree 12 := .close 7 0x73212130321021a771a532717531
private theorem box27686_7_gram420_checked : box27686_7_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram419_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram420_run (by decide +kernel)

private def box27686_7_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram419_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a490984080a984a787a380a38493a983a073a3418790a490984080a984a787a38493a983a0738073a3418790a49098a387a3a9838073a341a490a94098a387a3a983a073a341a490a940974098a3a9834031a94098a3a07343514031a940a375a0735471537143517051a3414031507375a154a1a47143717031))).map Grid.toRows)
private def box27686_7_gram421_run0 : Option (Grid 12) := box27686_7_gram421_run0Rows.map Grid.ofRows
private theorem box27686_7_gram421_run0_eq : (box27686_7_gram419_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a490984080a984a787a380a38493a983a073a3418790a490984080a984a787a38493a983a0738073a3418790a49098a387a3a9838073a341a490a94098a387a3a983a073a341a490a940974098a3a9834031a94098a3a07343514031a940a375a0735471537143517051a3414031507375a154a1a47143717031)) = box27686_7_gram421_run0 := by decide +kernel

private def box27686_7_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram421_run0.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a490984080a984a787a380a38493a983a073a3418790a490984080a984a787a38493a983a0738073a3418790a49098a387a3a9838073a341a490))).map Grid.toRows)
private def box27686_7_gram421_run32 : Option (Grid 12) := box27686_7_gram421_run32Rows.map Grid.ofRows
private theorem box27686_7_gram421_run32_eq : (box27686_7_gram421_run0.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a490984080a984a787a380a38493a983a073a3418790a490984080a984a787a38493a983a0738073a3418790a49098a387a3a9838073a341a490)) = box27686_7_gram421_run32 := by decide +kernel

private def box27686_7_gram421_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram421_run32.bind (run row27686Orientation.signs 1 0xa094))).map Grid.toRows)
private def box27686_7_gram421_run64 : Option (Grid 12) := box27686_7_gram421_run64Rows.map Grid.ofRows
private theorem box27686_7_gram421_run64_eq : (box27686_7_gram421_run32.bind (run row27686Orientation.signs 1 0xa094)) = box27686_7_gram421_run64 := by decide +kernel

private theorem box27686_7_gram421_run : box27686_7_gram419_right.bind (run row27686Orientation.signs 65 0xa094a983a34198a0a490984080a984a787a380a38493a983a073a3418790a490984080a984a787a38493a983a0738073a3418790a49098a387a3a9838073a341a490a94098a387a3a983a073a341a490a940974098a3a9834031a94098a3a07343514031a940a375a0735471537143517051a3414031507375a154a1a47143717031) = box27686_7_gram421_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xa094a983a34198a0a490984080a984a787a380a38493a983a073a3418790a490984080a984a787a38493a983a0738073a3418790a49098a387a3a9838073a341a490a94098a387a3a983a073a341a490a940974098a3a9834031a94098a3a07343514031a940a375a0735471537143517051a3414031507375a154a1a47143717031 box27686_7_gram421_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xa094a983a34198a0a490984080a984a787a380a38493a983a073a3418790a490984080a984a787a38493a983a0738073a3418790a49098a387a3a9838073a341a490 box27686_7_gram421_run32_eq (box27686_7_gram421_run64_eq))

def box27686_7_gram421 : Tree 12 := .close 65 0xa094a983a34198a0a490984080a984a787a380a38493a983a073a3418790a490984080a984a787a38493a983a0738073a3418790a49098a387a3a9838073a341a490a94098a387a3a983a073a341a490a940974098a3a9834031a94098a3a07343514031a940a375a0735471537143517051a3414031507375a154a1a47143717031
private theorem box27686_7_gram421_checked : box27686_7_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram419_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram421_run (by decide +kernel)

def box27686_7_gram419 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133886692751531) box27686_7_gram420 box27686_7_gram421
private theorem box27686_7_gram419_checked : box27686_7_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram418_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram419_run box27686_7_gram419_left_eq box27686_7_gram419_right_eq box27686_7_gram420_checked box27686_7_gram421_checked

private def box27686_7_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram418_right.bind (run row27686Orientation.signs 9 0x753171a575a1753171a5753171a5753171a5))).map Grid.toRows)
private def box27686_7_gram422_run0 : Option (Grid 12) := box27686_7_gram422_run0Rows.map Grid.ofRows
private theorem box27686_7_gram422_run0_eq : (box27686_7_gram418_right.bind (run row27686Orientation.signs 9 0x753171a575a1753171a5753171a5753171a5)) = box27686_7_gram422_run0 := by decide +kernel

private theorem box27686_7_gram422_run : box27686_7_gram418_right.bind (run row27686Orientation.signs 9 0x753171a575a1753171a5753171a5753171a5) = box27686_7_gram422_run0 :=
  box27686_7_gram422_run0_eq

def box27686_7_gram422 : Tree 12 := .close 9 0x753171a575a1753171a5753171a5753171a5
private theorem box27686_7_gram422_checked : box27686_7_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram418_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram422_run (by decide +kernel)

def box27686_7_gram418 : Tree 12 := .split 2 0x75317031 1 10 (134803401766387) box27686_7_gram419 box27686_7_gram422
private theorem box27686_7_gram418_checked : box27686_7_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram400_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram418_run box27686_7_gram418_left_eq box27686_7_gram418_right_eq box27686_7_gram419_checked box27686_7_gram422_checked

def box27686_7_gram400 : Tree 12 := .split 3 0xa941a4719741 3 7 (36385210052191) box27686_7_gram401 box27686_7_gram418
private theorem box27686_7_gram400_checked : box27686_7_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram398_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram400_run box27686_7_gram400_left_eq box27686_7_gram400_right_eq box27686_7_gram401_checked box27686_7_gram418_checked

def box27686_7_gram398 : Tree 12 := .split 0 0x0 1 7 (-156457392069958) box27686_7_gram399 box27686_7_gram400
private theorem box27686_7_gram398_checked : box27686_7_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram397_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram398_run box27686_7_gram398_left_eq box27686_7_gram398_right_eq box27686_7_gram399_checked box27686_7_gram400_checked

private def box27686_7_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram397_right.bind (run row27686Orientation.signs 3 0x75a39173a351))).map Grid.toRows)
private def box27686_7_gram423_run0 : Option (Grid 12) := box27686_7_gram423_run0Rows.map Grid.ofRows
private theorem box27686_7_gram423_run0_eq : (box27686_7_gram397_right.bind (run row27686Orientation.signs 3 0x75a39173a351)) = box27686_7_gram423_run0 := by decide +kernel

private theorem box27686_7_gram423_run : box27686_7_gram397_right.bind (run row27686Orientation.signs 3 0x75a39173a351) = box27686_7_gram423_run0 :=
  box27686_7_gram423_run0_eq

private def box27686_7_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram423_run0 0 0 1 7 (-140895815340548) false).map Grid.toRows)
private def box27686_7_gram423_left : Option (Grid 12) := box27686_7_gram423_leftRows.map Grid.ofRows
private theorem box27686_7_gram423_left_eq : splitChild? row27686Orientation.signs box27686_7_gram423_run0 0 0 1 7 (-140895815340548) false = box27686_7_gram423_left := by decide +kernel

private def box27686_7_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram423_run0 0 0 1 7 (-140895815340548) true).map Grid.toRows)
private def box27686_7_gram423_right : Option (Grid 12) := box27686_7_gram423_rightRows.map Grid.ofRows
private theorem box27686_7_gram423_right_eq : splitChild? row27686Orientation.signs box27686_7_gram423_run0 0 0 1 7 (-140895815340548) true = box27686_7_gram423_right := by decide +kernel

private def box27686_7_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram423_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_7_gram424_run0 : Option (Grid 12) := box27686_7_gram424_run0Rows.map Grid.ofRows
private theorem box27686_7_gram424_run0_eq : (box27686_7_gram423_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_7_gram424_run0 := by decide +kernel

private theorem box27686_7_gram424_run : box27686_7_gram423_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_7_gram424_run0 :=
  box27686_7_gram424_run0_eq

def box27686_7_gram424 : Tree 12 := .close 1 0x7531
private theorem box27686_7_gram424_checked : box27686_7_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram423_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram424_run (by decide +kernel)

private def box27686_7_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram423_right.bind (run row27686Orientation.signs 4 0xa974507397417031))).map Grid.toRows)
private def box27686_7_gram425_run0 : Option (Grid 12) := box27686_7_gram425_run0Rows.map Grid.ofRows
private theorem box27686_7_gram425_run0_eq : (box27686_7_gram423_right.bind (run row27686Orientation.signs 4 0xa974507397417031)) = box27686_7_gram425_run0 := by decide +kernel

private theorem box27686_7_gram425_run : box27686_7_gram423_right.bind (run row27686Orientation.signs 4 0xa974507397417031) = box27686_7_gram425_run0 :=
  box27686_7_gram425_run0_eq

private def box27686_7_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram425_run0 0 0 1 10 (181778218432959) false).map Grid.toRows)
private def box27686_7_gram425_left : Option (Grid 12) := box27686_7_gram425_leftRows.map Grid.ofRows
private theorem box27686_7_gram425_left_eq : splitChild? row27686Orientation.signs box27686_7_gram425_run0 0 0 1 10 (181778218432959) false = box27686_7_gram425_left := by decide +kernel

private def box27686_7_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram425_run0 0 0 1 10 (181778218432959) true).map Grid.toRows)
private def box27686_7_gram425_right : Option (Grid 12) := box27686_7_gram425_rightRows.map Grid.ofRows
private theorem box27686_7_gram425_right_eq : splitChild? row27686Orientation.signs box27686_7_gram425_run0 0 0 1 10 (181778218432959) true = box27686_7_gram425_right := by decide +kernel

private def box27686_7_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram425_left.bind (run row27686Orientation.signs 10 0x5371a051503175a3a3517351a4715371a4519230))).map Grid.toRows)
private def box27686_7_gram426_run0 : Option (Grid 12) := box27686_7_gram426_run0Rows.map Grid.ofRows
private theorem box27686_7_gram426_run0_eq : (box27686_7_gram425_left.bind (run row27686Orientation.signs 10 0x5371a051503175a3a3517351a4715371a4519230)) = box27686_7_gram426_run0 := by decide +kernel

private theorem box27686_7_gram426_run : box27686_7_gram425_left.bind (run row27686Orientation.signs 10 0x5371a051503175a3a3517351a4715371a4519230) = box27686_7_gram426_run0 :=
  box27686_7_gram426_run0_eq

private def box27686_7_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram426_run0 0 0 3 7 (28875326840376) false).map Grid.toRows)
private def box27686_7_gram426_left : Option (Grid 12) := box27686_7_gram426_leftRows.map Grid.ofRows
private theorem box27686_7_gram426_left_eq : splitChild? row27686Orientation.signs box27686_7_gram426_run0 0 0 3 7 (28875326840376) false = box27686_7_gram426_left := by decide +kernel

private def box27686_7_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram426_run0 0 0 3 7 (28875326840376) true).map Grid.toRows)
private def box27686_7_gram426_right : Option (Grid 12) := box27686_7_gram426_rightRows.map Grid.ofRows
private theorem box27686_7_gram426_right_eq : splitChild? row27686Orientation.signs box27686_7_gram426_run0 0 0 3 7 (28875326840376) true = box27686_7_gram426_right := by decide +kernel

private def box27686_7_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram426_left.bind (run row27686Orientation.signs 32 0x84a7879384938073984084a787938493984084a78793849340319840974084a7437575a370a387938493a351984084938073547153714031974084a7437598a387a375a35471a3517031a940))).map Grid.toRows)
private def box27686_7_gram427_run0 : Option (Grid 12) := box27686_7_gram427_run0Rows.map Grid.ofRows
private theorem box27686_7_gram427_run0_eq : (box27686_7_gram426_left.bind (run row27686Orientation.signs 32 0x84a7879384938073984084a787938493984084a78793849340319840974084a7437575a370a387938493a351984084938073547153714031974084a7437598a387a375a35471a3517031a940)) = box27686_7_gram427_run0 := by decide +kernel

private def box27686_7_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram427_run0.bind (run row27686Orientation.signs 6 0x84a7879384938073984084a7))).map Grid.toRows)
private def box27686_7_gram427_run32 : Option (Grid 12) := box27686_7_gram427_run32Rows.map Grid.ofRows
private theorem box27686_7_gram427_run32_eq : (box27686_7_gram427_run0.bind (run row27686Orientation.signs 6 0x84a7879384938073984084a7)) = box27686_7_gram427_run32 := by decide +kernel

private theorem box27686_7_gram427_run : box27686_7_gram426_left.bind (run row27686Orientation.signs 38 0x84a7879384938073984084a787938493984084a78793849340319840974084a7437575a370a387938493a351984084938073547153714031974084a7437598a387a375a35471a3517031a940) = box27686_7_gram427_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x84a7879384938073984084a787938493984084a78793849340319840974084a7437575a370a387938493a351984084938073547153714031974084a7437598a387a375a35471a3517031a940 box27686_7_gram427_run0_eq (box27686_7_gram427_run32_eq)

private def box27686_7_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram427_run32 0 0 1 7 (-126105904386826) false).map Grid.toRows)
private def box27686_7_gram427_left : Option (Grid 12) := box27686_7_gram427_leftRows.map Grid.ofRows
private theorem box27686_7_gram427_left_eq : splitChild? row27686Orientation.signs box27686_7_gram427_run32 0 0 1 7 (-126105904386826) false = box27686_7_gram427_left := by decide +kernel

private def box27686_7_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram427_run32 0 0 1 7 (-126105904386826) true).map Grid.toRows)
private def box27686_7_gram427_right : Option (Grid 12) := box27686_7_gram427_rightRows.map Grid.ofRows
private theorem box27686_7_gram427_right_eq : splitChild? row27686Orientation.signs box27686_7_gram427_run32 0 0 1 7 (-126105904386826) true = box27686_7_gram427_right := by decide +kernel

private def box27686_7_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram427_left.bind (run row27686Orientation.signs 8 0x73a8a37575a387935371735175319840))).map Grid.toRows)
private def box27686_7_gram428_run0 : Option (Grid 12) := box27686_7_gram428_run0Rows.map Grid.ofRows
private theorem box27686_7_gram428_run0_eq : (box27686_7_gram427_left.bind (run row27686Orientation.signs 8 0x73a8a37575a387935371735175319840)) = box27686_7_gram428_run0 := by decide +kernel

private theorem box27686_7_gram428_run : box27686_7_gram427_left.bind (run row27686Orientation.signs 8 0x73a8a37575a387935371735175319840) = box27686_7_gram428_run0 :=
  box27686_7_gram428_run0_eq

def box27686_7_gram428 : Tree 12 := .close 8 0x73a8a37575a387935371735175319840
private theorem box27686_7_gram428_checked : box27686_7_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram427_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram428_run (by decide +kernel)

private def box27686_7_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram427_right.bind (run row27686Orientation.signs 21 0xb39887a387939873a2739073a351974090735371974075a387935371a34140313270a471437170319840))).map Grid.toRows)
private def box27686_7_gram429_run0 : Option (Grid 12) := box27686_7_gram429_run0Rows.map Grid.ofRows
private theorem box27686_7_gram429_run0_eq : (box27686_7_gram427_right.bind (run row27686Orientation.signs 21 0xb39887a387939873a2739073a351974090735371974075a387935371a34140313270a471437170319840)) = box27686_7_gram429_run0 := by decide +kernel

private theorem box27686_7_gram429_run : box27686_7_gram427_right.bind (run row27686Orientation.signs 21 0xb39887a387939873a2739073a351974090735371974075a387935371a34140313270a471437170319840) = box27686_7_gram429_run0 :=
  box27686_7_gram429_run0_eq

private def box27686_7_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram429_run0 0 0 1 10 (170034514266316) false).map Grid.toRows)
private def box27686_7_gram429_left : Option (Grid 12) := box27686_7_gram429_leftRows.map Grid.ofRows
private theorem box27686_7_gram429_left_eq : splitChild? row27686Orientation.signs box27686_7_gram429_run0 0 0 1 10 (170034514266316) false = box27686_7_gram429_left := by decide +kernel

private def box27686_7_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram429_run0 0 0 1 10 (170034514266316) true).map Grid.toRows)
private def box27686_7_gram429_right : Option (Grid 12) := box27686_7_gram429_rightRows.map Grid.ofRows
private theorem box27686_7_gram429_right_eq : splitChild? row27686Orientation.signs box27686_7_gram429_run0 0 0 1 10 (170034514266316) true = box27686_7_gram429_right := by decide +kernel

private def box27686_7_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram429_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a273b792ba3292a032a0a940b7a8b398b265b2a39873b573a27352732173ba325371a051503132a0b7a8b398b26587a375a3a983b7839873b573a27352735371a34132a0b7a8b39887a375a3b7839873a273a471a051a34132a0))).map Grid.toRows)
private def box27686_7_gram430_run0 : Option (Grid 12) := box27686_7_gram430_run0Rows.map Grid.ofRows
private theorem box27686_7_gram430_run0_eq : (box27686_7_gram429_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a273b792ba3292a032a0a940b7a8b398b265b2a39873b573a27352732173ba325371a051503132a0b7a8b398b26587a375a3a983b7839873b573a27352735371a34132a0b7a8b39887a375a3b7839873a273a471a051a34132a0)) = box27686_7_gram430_run0 := by decide +kernel

private def box27686_7_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram430_run0.bind (run row27686Orientation.signs 17 0xa15252b6b2a3b573a273b792ba3292a032a0a940b7a8b398b265b2a39873b573a273))).map Grid.toRows)
private def box27686_7_gram430_run32 : Option (Grid 12) := box27686_7_gram430_run32Rows.map Grid.ofRows
private theorem box27686_7_gram430_run32_eq : (box27686_7_gram430_run0.bind (run row27686Orientation.signs 17 0xa15252b6b2a3b573a273b792ba3292a032a0a940b7a8b398b265b2a39873b573a273)) = box27686_7_gram430_run32 := by decide +kernel

private theorem box27686_7_gram430_run : box27686_7_gram429_left.bind (run row27686Orientation.signs 49 0xa15252b6b2a3b573a273b792ba3292a032a0a940b7a8b398b265b2a39873b573a27352732173ba325371a051503132a0b7a8b398b26587a375a3a983b7839873b573a27352735371a34132a0b7a8b39887a375a3b7839873a273a471a051a34132a0) = box27686_7_gram430_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa15252b6b2a3b573a273b792ba3292a032a0a940b7a8b398b265b2a39873b573a27352732173ba325371a051503132a0b7a8b398b26587a375a3a983b7839873b573a27352735371a34132a0b7a8b39887a375a3b7839873a273a471a051a34132a0 box27686_7_gram430_run0_eq (box27686_7_gram430_run32_eq)

def box27686_7_gram430 : Tree 12 := .close 49 0xa15252b6b2a3b573a273b792ba3292a032a0a940b7a8b398b265b2a39873b573a27352732173ba325371a051503132a0b7a8b398b26587a375a3a983b7839873b573a27352735371a34132a0b7a8b39887a375a3b7839873a273a471a051a34132a0
private theorem box27686_7_gram430_checked : box27686_7_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram429_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram430_run (by decide +kernel)

private def box27686_7_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram429_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a273527332a0b7a8b39875a3ba83b7839873a273a351a051))).map Grid.toRows)
private def box27686_7_gram431_run0 : Option (Grid 12) := box27686_7_gram431_run0Rows.map Grid.ofRows
private theorem box27686_7_gram431_run0_eq : (box27686_7_gram429_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a273527332a0b7a8b39875a3ba83b7839873a273a351a051)) = box27686_7_gram431_run0 := by decide +kernel

private theorem box27686_7_gram431_run : box27686_7_gram429_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a273527332a0b7a8b39875a3ba83b7839873a273a351a051) = box27686_7_gram431_run0 :=
  box27686_7_gram431_run0_eq

def box27686_7_gram431 : Tree 12 := .close 15 0x52b6b2a3b573a273527332a0b7a8b39875a3ba83b7839873a273a351a051
private theorem box27686_7_gram431_checked : box27686_7_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram429_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram431_run (by decide +kernel)

def box27686_7_gram429 : Tree 12 := .split 21 0xb39887a387939873a2739073a351974090735371974075a387935371a34140313270a471437170319840 1 10 (170034514266316) box27686_7_gram430 box27686_7_gram431
private theorem box27686_7_gram429_checked : box27686_7_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram427_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram429_run box27686_7_gram429_left_eq box27686_7_gram429_right_eq box27686_7_gram430_checked box27686_7_gram431_checked

def box27686_7_gram427 : Tree 12 := .split 38 0x84a7879384938073984084a787938493984084a78793849340319840974084a7437575a370a387938493a351984084938073547153714031974084a7437598a387a375a35471a3517031a940 1 7 (-126105904386826) box27686_7_gram428 box27686_7_gram429
private theorem box27686_7_gram427_checked : box27686_7_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram426_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram427_run box27686_7_gram427_left_eq box27686_7_gram427_right_eq box27686_7_gram428_checked box27686_7_gram429_checked

private def box27686_7_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram426_right.bind (run row27686Orientation.signs 8 0x753171a5a17575a35371a35173517531))).map Grid.toRows)
private def box27686_7_gram432_run0 : Option (Grid 12) := box27686_7_gram432_run0Rows.map Grid.ofRows
private theorem box27686_7_gram432_run0_eq : (box27686_7_gram426_right.bind (run row27686Orientation.signs 8 0x753171a5a17575a35371a35173517531)) = box27686_7_gram432_run0 := by decide +kernel

private theorem box27686_7_gram432_run : box27686_7_gram426_right.bind (run row27686Orientation.signs 8 0x753171a5a17575a35371a35173517531) = box27686_7_gram432_run0 :=
  box27686_7_gram432_run0_eq

def box27686_7_gram432 : Tree 12 := .close 8 0x753171a5a17575a35371a35173517531
private theorem box27686_7_gram432_checked : box27686_7_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram426_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram432_run (by decide +kernel)

def box27686_7_gram426 : Tree 12 := .split 10 0x5371a051503175a3a3517351a4715371a4519230 3 7 (28875326840376) box27686_7_gram427 box27686_7_gram432
private theorem box27686_7_gram426_checked : box27686_7_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram425_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram426_run box27686_7_gram426_left_eq box27686_7_gram426_right_eq box27686_7_gram427_checked box27686_7_gram432_checked

private def box27686_7_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram425_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_7_gram433_run0 : Option (Grid 12) := box27686_7_gram433_run0Rows.map Grid.ofRows
private theorem box27686_7_gram433_run0_eq : (box27686_7_gram425_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_7_gram433_run0 := by decide +kernel

private theorem box27686_7_gram433_run : box27686_7_gram425_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_7_gram433_run0 :=
  box27686_7_gram433_run0_eq

def box27686_7_gram433 : Tree 12 := .close 1 0xa031
private theorem box27686_7_gram433_checked : box27686_7_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram425_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram433_run (by decide +kernel)

def box27686_7_gram425 : Tree 12 := .split 4 0xa974507397417031 1 10 (181778218432959) box27686_7_gram426 box27686_7_gram433
private theorem box27686_7_gram425_checked : box27686_7_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram423_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram425_run box27686_7_gram425_left_eq box27686_7_gram425_right_eq box27686_7_gram426_checked box27686_7_gram433_checked

def box27686_7_gram423 : Tree 12 := .split 3 0x75a39173a351 1 7 (-140895815340548) box27686_7_gram424 box27686_7_gram425
private theorem box27686_7_gram423_checked : box27686_7_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram397_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram423_run box27686_7_gram423_left_eq box27686_7_gram423_right_eq box27686_7_gram424_checked box27686_7_gram425_checked

def box27686_7_gram397 : Tree 12 := .split 0 0x0 1 10 (158290810099673) box27686_7_gram398 box27686_7_gram423
private theorem box27686_7_gram397_checked : box27686_7_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram396_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram397_run box27686_7_gram397_left_eq box27686_7_gram397_right_eq box27686_7_gram398_checked box27686_7_gram423_checked

private def box27686_7_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram396_right.bind (run row27686Orientation.signs 9 0xa1757532713232717531321071a521737531))).map Grid.toRows)
private def box27686_7_gram434_run0 : Option (Grid 12) := box27686_7_gram434_run0Rows.map Grid.ofRows
private theorem box27686_7_gram434_run0_eq : (box27686_7_gram396_right.bind (run row27686Orientation.signs 9 0xa1757532713232717531321071a521737531)) = box27686_7_gram434_run0 := by decide +kernel

private theorem box27686_7_gram434_run : box27686_7_gram396_right.bind (run row27686Orientation.signs 9 0xa1757532713232717531321071a521737531) = box27686_7_gram434_run0 :=
  box27686_7_gram434_run0_eq

def box27686_7_gram434 : Tree 12 := .close 9 0xa1757532713232717531321071a521737531
private theorem box27686_7_gram434_checked : box27686_7_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram396_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram434_run (by decide +kernel)

def box27686_7_gram396 : Tree 12 := .split 0 0x0 3 7 (60510983868484) box27686_7_gram397 box27686_7_gram434
theorem box27686_7_gram396_checked : box27686_7_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram348_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram396_run box27686_7_gram396_left_eq box27686_7_gram396_right_eq box27686_7_gram397_checked box27686_7_gram434_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
