module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_10_gram395_run : box27686_10_gram394_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram394_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram394_left

private def box27686_10_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram394_left 0 0 3 7 (61559657458800) false).map Grid.toRows)
private def box27686_10_gram395_left : Option (Grid 12) := box27686_10_gram395_leftRows.map Grid.ofRows
private theorem box27686_10_gram395_left_eq : splitChild? row27686Orientation.signs box27686_10_gram394_left 0 0 3 7 (61559657458800) false = box27686_10_gram395_left := by decide +kernel

private def box27686_10_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram394_left 0 0 3 7 (61559657458800) true).map Grid.toRows)
private def box27686_10_gram395_right : Option (Grid 12) := box27686_10_gram395_rightRows.map Grid.ofRows
private theorem box27686_10_gram395_right_eq : splitChild? row27686Orientation.signs box27686_10_gram394_left 0 0 3 7 (61559657458800) true = box27686_10_gram395_right := by decide +kernel

private def box27686_10_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram395_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_10_gram396_run0 : Option (Grid 12) := box27686_10_gram396_run0Rows.map Grid.ofRows
private theorem box27686_10_gram396_run0_eq : (box27686_10_gram395_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_10_gram396_run0 := by decide +kernel

private theorem box27686_10_gram396_run : box27686_10_gram395_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_10_gram396_run0 :=
  box27686_10_gram396_run0_eq

private def box27686_10_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram396_run0 0 0 1 10 (65692610834925) false).map Grid.toRows)
private def box27686_10_gram396_left : Option (Grid 12) := box27686_10_gram396_leftRows.map Grid.ofRows
private theorem box27686_10_gram396_left_eq : splitChild? row27686Orientation.signs box27686_10_gram396_run0 0 0 1 10 (65692610834925) false = box27686_10_gram396_left := by decide +kernel

private def box27686_10_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram396_run0 0 0 1 10 (65692610834925) true).map Grid.toRows)
private def box27686_10_gram396_right : Option (Grid 12) := box27686_10_gram396_rightRows.map Grid.ofRows
private theorem box27686_10_gram396_right_eq : splitChild? row27686Orientation.signs box27686_10_gram396_run0 0 0 1 10 (65692610834925) true = box27686_10_gram396_right := by decide +kernel

private theorem box27686_10_gram397_run : box27686_10_gram396_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram396_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram396_left

private def box27686_10_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram396_left 0 0 1 7 (-155349711318126) false).map Grid.toRows)
private def box27686_10_gram397_left : Option (Grid 12) := box27686_10_gram397_leftRows.map Grid.ofRows
private theorem box27686_10_gram397_left_eq : splitChild? row27686Orientation.signs box27686_10_gram396_left 0 0 1 7 (-155349711318126) false = box27686_10_gram397_left := by decide +kernel

private def box27686_10_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram396_left 0 0 1 7 (-155349711318126) true).map Grid.toRows)
private def box27686_10_gram397_right : Option (Grid 12) := box27686_10_gram397_rightRows.map Grid.ofRows
private theorem box27686_10_gram397_right_eq : splitChild? row27686Orientation.signs box27686_10_gram396_left 0 0 1 7 (-155349711318126) true = box27686_10_gram397_right := by decide +kernel

private def box27686_10_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram397_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_10_gram398_run0 : Option (Grid 12) := box27686_10_gram398_run0Rows.map Grid.ofRows
private theorem box27686_10_gram398_run0_eq : (box27686_10_gram397_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_10_gram398_run0 := by decide +kernel

private theorem box27686_10_gram398_run : box27686_10_gram397_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_10_gram398_run0 :=
  box27686_10_gram398_run0_eq

def box27686_10_gram398 : Tree 12 := .close 2 0x31203271
private theorem box27686_10_gram398_checked : box27686_10_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram397_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram398_run (by decide +kernel)

private def box27686_10_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram397_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_10_gram399_run0 : Option (Grid 12) := box27686_10_gram399_run0Rows.map Grid.ofRows
private theorem box27686_10_gram399_run0_eq : (box27686_10_gram397_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_10_gram399_run0 := by decide +kernel

private theorem box27686_10_gram399_run : box27686_10_gram397_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_10_gram399_run0 :=
  box27686_10_gram399_run0_eq

private def box27686_10_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram399_run0 0 0 3 7 (37516303597493) false).map Grid.toRows)
private def box27686_10_gram399_left : Option (Grid 12) := box27686_10_gram399_leftRows.map Grid.ofRows
private theorem box27686_10_gram399_left_eq : splitChild? row27686Orientation.signs box27686_10_gram399_run0 0 0 3 7 (37516303597493) false = box27686_10_gram399_left := by decide +kernel

private def box27686_10_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram399_run0 0 0 3 7 (37516303597493) true).map Grid.toRows)
private def box27686_10_gram399_right : Option (Grid 12) := box27686_10_gram399_rightRows.map Grid.ofRows
private theorem box27686_10_gram399_right_eq : splitChild? row27686Orientation.signs box27686_10_gram399_run0 0 0 3 7 (37516303597493) true = box27686_10_gram399_right := by decide +kernel

private theorem box27686_10_gram400_run : box27686_10_gram399_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram399_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram399_left

private def box27686_10_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram399_left 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram400_left : Option (Grid 12) := box27686_10_gram400_leftRows.map Grid.ofRows
private theorem box27686_10_gram400_left_eq : splitChild? row27686Orientation.signs box27686_10_gram399_left 0 0 1 10 (42338082536305) false = box27686_10_gram400_left := by decide +kernel

private def box27686_10_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram399_left 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram400_right : Option (Grid 12) := box27686_10_gram400_rightRows.map Grid.ofRows
private theorem box27686_10_gram400_right_eq : splitChild? row27686Orientation.signs box27686_10_gram399_left 0 0 1 10 (42338082536305) true = box27686_10_gram400_right := by decide +kernel

private def box27686_10_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram400_left.bind (run row27686Orientation.signs 2 0x85a154a1))).map Grid.toRows)
private def box27686_10_gram401_run0 : Option (Grid 12) := box27686_10_gram401_run0Rows.map Grid.ofRows
private theorem box27686_10_gram401_run0_eq : (box27686_10_gram400_left.bind (run row27686Orientation.signs 2 0x85a154a1)) = box27686_10_gram401_run0 := by decide +kernel

private theorem box27686_10_gram401_run : box27686_10_gram400_left.bind (run row27686Orientation.signs 2 0x85a154a1) = box27686_10_gram401_run0 :=
  box27686_10_gram401_run0_eq

private def box27686_10_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram401_run0 0 0 1 7 (-133875689375146) false).map Grid.toRows)
private def box27686_10_gram401_left : Option (Grid 12) := box27686_10_gram401_leftRows.map Grid.ofRows
private theorem box27686_10_gram401_left_eq : splitChild? row27686Orientation.signs box27686_10_gram401_run0 0 0 1 7 (-133875689375146) false = box27686_10_gram401_left := by decide +kernel

private def box27686_10_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram401_run0 0 0 1 7 (-133875689375146) true).map Grid.toRows)
private def box27686_10_gram401_right : Option (Grid 12) := box27686_10_gram401_rightRows.map Grid.ofRows
private theorem box27686_10_gram401_right_eq : splitChild? row27686Orientation.signs box27686_10_gram401_run0 0 0 1 7 (-133875689375146) true = box27686_10_gram401_right := by decide +kernel

private def box27686_10_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram401_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031))).map Grid.toRows)
private def box27686_10_gram402_run0 : Option (Grid 12) := box27686_10_gram402_run0Rows.map Grid.ofRows
private theorem box27686_10_gram402_run0_eq : (box27686_10_gram401_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031)) = box27686_10_gram402_run0 := by decide +kernel

private theorem box27686_10_gram402_run : box27686_10_gram401_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031) = box27686_10_gram402_run0 :=
  box27686_10_gram402_run0_eq

def box27686_10_gram402 : Tree 12 := .close 11 0x987387a198718741974084a184a59174a47154717031
private theorem box27686_10_gram402_checked : box27686_10_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram401_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram402_run (by decide +kernel)

private def box27686_10_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram401_right.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
private def box27686_10_gram403_run0 : Option (Grid 12) := box27686_10_gram403_run0Rows.map Grid.ofRows
private theorem box27686_10_gram403_run0_eq : (box27686_10_gram401_right.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_10_gram403_run0 := by decide +kernel

private theorem box27686_10_gram403_run : box27686_10_gram401_right.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_10_gram403_run0 :=
  box27686_10_gram403_run0_eq

private def box27686_10_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram403_run0 0 0 3 7 (25494626666839) false).map Grid.toRows)
private def box27686_10_gram403_left : Option (Grid 12) := box27686_10_gram403_leftRows.map Grid.ofRows
private theorem box27686_10_gram403_left_eq : splitChild? row27686Orientation.signs box27686_10_gram403_run0 0 0 3 7 (25494626666839) false = box27686_10_gram403_left := by decide +kernel

private def box27686_10_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram403_run0 0 0 3 7 (25494626666839) true).map Grid.toRows)
private def box27686_10_gram403_right : Option (Grid 12) := box27686_10_gram403_rightRows.map Grid.ofRows
private theorem box27686_10_gram403_right_eq : splitChild? row27686Orientation.signs box27686_10_gram403_run0 0 0 3 7 (25494626666839) true = box27686_10_gram403_right := by decide +kernel

private def box27686_10_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram403_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031))).map Grid.toRows)
private def box27686_10_gram404_run0 : Option (Grid 12) := box27686_10_gram404_run0Rows.map Grid.ofRows
private theorem box27686_10_gram404_run0_eq : (box27686_10_gram403_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031)) = box27686_10_gram404_run0 := by decide +kernel

private theorem box27686_10_gram404_run : box27686_10_gram403_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031) = box27686_10_gram404_run0 :=
  box27686_10_gram404_run0_eq

def box27686_10_gram404 : Tree 12 := .close 9 0x987387a19871974087a3a341437143707031
private theorem box27686_10_gram404_checked : box27686_10_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram403_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram404_run (by decide +kernel)

private def box27686_10_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram403_right.bind (run row27686Orientation.signs 16 0xa84184a084909870974084a787a380a3a083a073a34140318493437170314370))).map Grid.toRows)
private def box27686_10_gram405_run0 : Option (Grid 12) := box27686_10_gram405_run0Rows.map Grid.ofRows
private theorem box27686_10_gram405_run0_eq : (box27686_10_gram403_right.bind (run row27686Orientation.signs 16 0xa84184a084909870974084a787a380a3a083a073a34140318493437170314370)) = box27686_10_gram405_run0 := by decide +kernel

private theorem box27686_10_gram405_run : box27686_10_gram403_right.bind (run row27686Orientation.signs 16 0xa84184a084909870974084a787a380a3a083a073a34140318493437170314370) = box27686_10_gram405_run0 :=
  box27686_10_gram405_run0_eq

def box27686_10_gram405 : Tree 12 := .close 16 0xa84184a084909870974084a787a380a3a083a073a34140318493437170314370
private theorem box27686_10_gram405_checked : box27686_10_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram403_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram405_run (by decide +kernel)

def box27686_10_gram403 : Tree 12 := .split 2 0xa4717031 3 7 (25494626666839) box27686_10_gram404 box27686_10_gram405
private theorem box27686_10_gram403_checked : box27686_10_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram401_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram403_run box27686_10_gram403_left_eq box27686_10_gram403_right_eq box27686_10_gram404_checked box27686_10_gram405_checked

def box27686_10_gram401 : Tree 12 := .split 2 0x85a154a1 1 7 (-133875689375146) box27686_10_gram402 box27686_10_gram403
private theorem box27686_10_gram401_checked : box27686_10_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram400_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram401_run box27686_10_gram401_left_eq box27686_10_gram401_right_eq box27686_10_gram402_checked box27686_10_gram403_checked

private theorem box27686_10_gram406_run : box27686_10_gram400_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram400_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram400_right

private def box27686_10_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram400_right 0 0 1 7 (-133875689375146) false).map Grid.toRows)
private def box27686_10_gram406_left : Option (Grid 12) := box27686_10_gram406_leftRows.map Grid.ofRows
private theorem box27686_10_gram406_left_eq : splitChild? row27686Orientation.signs box27686_10_gram400_right 0 0 1 7 (-133875689375146) false = box27686_10_gram406_left := by decide +kernel

private def box27686_10_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram400_right 0 0 1 7 (-133875689375146) true).map Grid.toRows)
private def box27686_10_gram406_right : Option (Grid 12) := box27686_10_gram406_rightRows.map Grid.ofRows
private theorem box27686_10_gram406_right_eq : splitChild? row27686Orientation.signs box27686_10_gram400_right 0 0 1 7 (-133875689375146) true = box27686_10_gram406_right := by decide +kernel

private def box27686_10_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram406_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031))).map Grid.toRows)
private def box27686_10_gram407_run0 : Option (Grid 12) := box27686_10_gram407_run0Rows.map Grid.ofRows
private theorem box27686_10_gram407_run0_eq : (box27686_10_gram406_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031)) = box27686_10_gram407_run0 := by decide +kernel

private theorem box27686_10_gram407_run : box27686_10_gram406_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031) = box27686_10_gram407_run0 :=
  box27686_10_gram407_run0_eq

def box27686_10_gram407 : Tree 12 := .close 10 0x90839873807387a1974087a3a3414370a4717031
private theorem box27686_10_gram407_checked : box27686_10_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram406_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram407_run (by decide +kernel)

private def box27686_10_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram406_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_10_gram408_run0 : Option (Grid 12) := box27686_10_gram408_run0Rows.map Grid.ofRows
private theorem box27686_10_gram408_run0_eq : (box27686_10_gram406_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a3414371435154a1a4717031)) = box27686_10_gram408_run0 := by decide +kernel

private theorem box27686_10_gram408_run : box27686_10_gram406_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a3414371435154a1a4717031) = box27686_10_gram408_run0 :=
  box27686_10_gram408_run0_eq

def box27686_10_gram408 : Tree 12 := .close 11 0x987387a19871974087a3a3414371435154a1a4717031
private theorem box27686_10_gram408_checked : box27686_10_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram406_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram408_run (by decide +kernel)

def box27686_10_gram406 : Tree 12 := .split 0 0x0 1 7 (-133875689375146) box27686_10_gram407 box27686_10_gram408
private theorem box27686_10_gram406_checked : box27686_10_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram400_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram406_run box27686_10_gram406_left_eq box27686_10_gram406_right_eq box27686_10_gram407_checked box27686_10_gram408_checked

def box27686_10_gram400 : Tree 12 := .split 0 0x0 1 10 (42338082536305) box27686_10_gram401 box27686_10_gram406
private theorem box27686_10_gram400_checked : box27686_10_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram399_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram400_run box27686_10_gram400_left_eq box27686_10_gram400_right_eq box27686_10_gram401_checked box27686_10_gram406_checked

private def box27686_10_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram399_right.bind (run row27686Orientation.signs 8 0x21308273321021303210923021303271))).map Grid.toRows)
private def box27686_10_gram409_run0 : Option (Grid 12) := box27686_10_gram409_run0Rows.map Grid.ofRows
private theorem box27686_10_gram409_run0_eq : (box27686_10_gram399_right.bind (run row27686Orientation.signs 8 0x21308273321021303210923021303271)) = box27686_10_gram409_run0 := by decide +kernel

private theorem box27686_10_gram409_run : box27686_10_gram399_right.bind (run row27686Orientation.signs 8 0x21308273321021303210923021303271) = box27686_10_gram409_run0 :=
  box27686_10_gram409_run0_eq

private def box27686_10_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram409_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram409_left : Option (Grid 12) := box27686_10_gram409_leftRows.map Grid.ofRows
private theorem box27686_10_gram409_left_eq : splitChild? row27686Orientation.signs box27686_10_gram409_run0 0 0 1 10 (42338082536305) false = box27686_10_gram409_left := by decide +kernel

private def box27686_10_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram409_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram409_right : Option (Grid 12) := box27686_10_gram409_rightRows.map Grid.ofRows
private theorem box27686_10_gram409_right_eq : splitChild? row27686Orientation.signs box27686_10_gram409_run0 0 0 1 10 (42338082536305) true = box27686_10_gram409_right := by decide +kernel

private def box27686_10_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram409_left.bind (run row27686Orientation.signs 4 0xa32185a154a1a251))).map Grid.toRows)
private def box27686_10_gram410_run0 : Option (Grid 12) := box27686_10_gram410_run0Rows.map Grid.ofRows
private theorem box27686_10_gram410_run0_eq : (box27686_10_gram409_left.bind (run row27686Orientation.signs 4 0xa32185a154a1a251)) = box27686_10_gram410_run0 := by decide +kernel

private theorem box27686_10_gram410_run : box27686_10_gram409_left.bind (run row27686Orientation.signs 4 0xa32185a154a1a251) = box27686_10_gram410_run0 :=
  box27686_10_gram410_run0_eq

private def box27686_10_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram410_run0 0 0 1 7 (-133875689375146) false).map Grid.toRows)
private def box27686_10_gram410_left : Option (Grid 12) := box27686_10_gram410_leftRows.map Grid.ofRows
private theorem box27686_10_gram410_left_eq : splitChild? row27686Orientation.signs box27686_10_gram410_run0 0 0 1 7 (-133875689375146) false = box27686_10_gram410_left := by decide +kernel

private def box27686_10_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram410_run0 0 0 1 7 (-133875689375146) true).map Grid.toRows)
private def box27686_10_gram410_right : Option (Grid 12) := box27686_10_gram410_rightRows.map Grid.ofRows
private theorem box27686_10_gram410_right_eq : splitChild? row27686Orientation.signs box27686_10_gram410_run0 0 0 1 7 (-133875689375146) true = box27686_10_gram410_right := by decide +kernel

private def box27686_10_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram410_left.bind (run row27686Orientation.signs 6 0x21a882a7217382a1a2718731))).map Grid.toRows)
private def box27686_10_gram411_run0 : Option (Grid 12) := box27686_10_gram411_run0Rows.map Grid.ofRows
private theorem box27686_10_gram411_run0_eq : (box27686_10_gram410_left.bind (run row27686Orientation.signs 6 0x21a882a7217382a1a2718731)) = box27686_10_gram411_run0 := by decide +kernel

private theorem box27686_10_gram411_run : box27686_10_gram410_left.bind (run row27686Orientation.signs 6 0x21a882a7217382a1a2718731) = box27686_10_gram411_run0 :=
  box27686_10_gram411_run0_eq

def box27686_10_gram411 : Tree 12 := .close 6 0x21a882a7217382a1a2718731
private theorem box27686_10_gram411_checked : box27686_10_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram410_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram411_run (by decide +kernel)

private def box27686_10_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram410_right.bind (run row27686Orientation.signs 4 0x75a1a4715471a271))).map Grid.toRows)
private def box27686_10_gram412_run0 : Option (Grid 12) := box27686_10_gram412_run0Rows.map Grid.ofRows
private theorem box27686_10_gram412_run0_eq : (box27686_10_gram410_right.bind (run row27686Orientation.signs 4 0x75a1a4715471a271)) = box27686_10_gram412_run0 := by decide +kernel

private theorem box27686_10_gram412_run : box27686_10_gram410_right.bind (run row27686Orientation.signs 4 0x75a1a4715471a271) = box27686_10_gram412_run0 :=
  box27686_10_gram412_run0_eq

private def box27686_10_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram412_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram412_left : Option (Grid 12) := box27686_10_gram412_leftRows.map Grid.ofRows
private theorem box27686_10_gram412_left_eq : splitChild? row27686Orientation.signs box27686_10_gram412_run0 0 0 3 7 (49537980528146) false = box27686_10_gram412_left := by decide +kernel

private def box27686_10_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram412_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram412_right : Option (Grid 12) := box27686_10_gram412_rightRows.map Grid.ofRows
private theorem box27686_10_gram412_right_eq : splitChild? row27686Orientation.signs box27686_10_gram412_run0 0 0 3 7 (49537980528146) true = box27686_10_gram412_right := by decide +kernel

private def box27686_10_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram412_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_10_gram413_run0 : Option (Grid 12) := box27686_10_gram413_run0Rows.map Grid.ofRows
private theorem box27686_10_gram413_run0_eq : (box27686_10_gram412_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_10_gram413_run0 := by decide +kernel

private theorem box27686_10_gram413_run : box27686_10_gram412_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_10_gram413_run0 :=
  box27686_10_gram413_run0_eq

def box27686_10_gram413 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_10_gram413_checked : box27686_10_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram413_run (by decide +kernel)

private def box27686_10_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram412_right.bind (run row27686Orientation.signs 19 0xa194a983985282a152a1a281a371a25195419231a3212130321082a795738273917332718731))).map Grid.toRows)
private def box27686_10_gram414_run0 : Option (Grid 12) := box27686_10_gram414_run0Rows.map Grid.ofRows
private theorem box27686_10_gram414_run0_eq : (box27686_10_gram412_right.bind (run row27686Orientation.signs 19 0xa194a983985282a152a1a281a371a25195419231a3212130321082a795738273917332718731)) = box27686_10_gram414_run0 := by decide +kernel

private theorem box27686_10_gram414_run : box27686_10_gram412_right.bind (run row27686Orientation.signs 19 0xa194a983985282a152a1a281a371a25195419231a3212130321082a795738273917332718731) = box27686_10_gram414_run0 :=
  box27686_10_gram414_run0_eq

def box27686_10_gram414 : Tree 12 := .close 19 0xa194a983985282a152a1a281a371a25195419231a3212130321082a795738273917332718731
private theorem box27686_10_gram414_checked : box27686_10_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram412_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram414_run (by decide +kernel)

def box27686_10_gram412 : Tree 12 := .split 4 0x75a1a4715471a271 3 7 (49537980528146) box27686_10_gram413 box27686_10_gram414
private theorem box27686_10_gram412_checked : box27686_10_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram412_run box27686_10_gram412_left_eq box27686_10_gram412_right_eq box27686_10_gram413_checked box27686_10_gram414_checked

def box27686_10_gram410 : Tree 12 := .split 4 0xa32185a154a1a251 1 7 (-133875689375146) box27686_10_gram411 box27686_10_gram412
private theorem box27686_10_gram410_checked : box27686_10_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram409_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram410_run box27686_10_gram410_left_eq box27686_10_gram410_right_eq box27686_10_gram411_checked box27686_10_gram412_checked

private theorem box27686_10_gram415_run : box27686_10_gram409_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram409_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram409_right

private def box27686_10_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram409_right 0 0 1 7 (-133875689375146) false).map Grid.toRows)
private def box27686_10_gram415_left : Option (Grid 12) := box27686_10_gram415_leftRows.map Grid.ofRows
private theorem box27686_10_gram415_left_eq : splitChild? row27686Orientation.signs box27686_10_gram409_right 0 0 1 7 (-133875689375146) false = box27686_10_gram415_left := by decide +kernel

private def box27686_10_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram409_right 0 0 1 7 (-133875689375146) true).map Grid.toRows)
private def box27686_10_gram415_right : Option (Grid 12) := box27686_10_gram415_rightRows.map Grid.ofRows
private theorem box27686_10_gram415_right_eq : splitChild? row27686Orientation.signs box27686_10_gram409_right 0 0 1 7 (-133875689375146) true = box27686_10_gram415_right := by decide +kernel

private def box27686_10_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram415_left.bind (run row27686Orientation.signs 19 0xa983a372983282a1a281a251a941a34192312130321082a7827391732173a471a27132718731))).map Grid.toRows)
private def box27686_10_gram416_run0 : Option (Grid 12) := box27686_10_gram416_run0Rows.map Grid.ofRows
private theorem box27686_10_gram416_run0_eq : (box27686_10_gram415_left.bind (run row27686Orientation.signs 19 0xa983a372983282a1a281a251a941a34192312130321082a7827391732173a471a27132718731)) = box27686_10_gram416_run0 := by decide +kernel

private theorem box27686_10_gram416_run : box27686_10_gram415_left.bind (run row27686Orientation.signs 19 0xa983a372983282a1a281a251a941a34192312130321082a7827391732173a471a27132718731) = box27686_10_gram416_run0 :=
  box27686_10_gram416_run0_eq

def box27686_10_gram416 : Tree 12 := .close 19 0xa983a372983282a1a281a251a941a34192312130321082a7827391732173a471a27132718731
private theorem box27686_10_gram416_checked : box27686_10_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram415_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram416_run (by decide +kernel)

private def box27686_10_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram415_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_10_gram417_run0 : Option (Grid 12) := box27686_10_gram417_run0Rows.map Grid.ofRows
private theorem box27686_10_gram417_run0_eq : (box27686_10_gram415_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_10_gram417_run0 := by decide +kernel

private theorem box27686_10_gram417_run : box27686_10_gram415_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_10_gram417_run0 :=
  box27686_10_gram417_run0_eq

private def box27686_10_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram417_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram417_left : Option (Grid 12) := box27686_10_gram417_leftRows.map Grid.ofRows
private theorem box27686_10_gram417_left_eq : splitChild? row27686Orientation.signs box27686_10_gram417_run0 0 0 3 7 (49537980528146) false = box27686_10_gram417_left := by decide +kernel

private def box27686_10_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram417_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram417_right : Option (Grid 12) := box27686_10_gram417_rightRows.map Grid.ofRows
private theorem box27686_10_gram417_right_eq : splitChild? row27686Orientation.signs box27686_10_gram417_run0 0 0 3 7 (49537980528146) true = box27686_10_gram417_right := by decide +kernel

private def box27686_10_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram417_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_10_gram418_run0 : Option (Grid 12) := box27686_10_gram418_run0Rows.map Grid.ofRows
private theorem box27686_10_gram418_run0_eq : (box27686_10_gram417_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_10_gram418_run0 := by decide +kernel

private theorem box27686_10_gram418_run : box27686_10_gram417_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_10_gram418_run0 :=
  box27686_10_gram418_run0_eq

def box27686_10_gram418 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_10_gram418_checked : box27686_10_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram417_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram418_run (by decide +kernel)

private def box27686_10_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram417_right.bind (run row27686Orientation.signs 26 0x913090a8a983a083a07380739832873282a1a271a3212130321092738273a271923121303210a94197402130a273917332717031))).map Grid.toRows)
private def box27686_10_gram419_run0 : Option (Grid 12) := box27686_10_gram419_run0Rows.map Grid.ofRows
private theorem box27686_10_gram419_run0_eq : (box27686_10_gram417_right.bind (run row27686Orientation.signs 26 0x913090a8a983a083a07380739832873282a1a271a3212130321092738273a271923121303210a94197402130a273917332717031)) = box27686_10_gram419_run0 := by decide +kernel

private theorem box27686_10_gram419_run : box27686_10_gram417_right.bind (run row27686Orientation.signs 26 0x913090a8a983a083a07380739832873282a1a271a3212130321092738273a271923121303210a94197402130a273917332717031) = box27686_10_gram419_run0 :=
  box27686_10_gram419_run0_eq

def box27686_10_gram419 : Tree 12 := .close 26 0x913090a8a983a083a07380739832873282a1a271a3212130321092738273a271923121303210a94197402130a273917332717031
private theorem box27686_10_gram419_checked : box27686_10_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram417_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram419_run (by decide +kernel)

def box27686_10_gram417 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (49537980528146) box27686_10_gram418 box27686_10_gram419
private theorem box27686_10_gram417_checked : box27686_10_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram415_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram417_run box27686_10_gram417_left_eq box27686_10_gram417_right_eq box27686_10_gram418_checked box27686_10_gram419_checked

def box27686_10_gram415 : Tree 12 := .split 0 0x0 1 7 (-133875689375146) box27686_10_gram416 box27686_10_gram417
private theorem box27686_10_gram415_checked : box27686_10_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram409_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram415_run box27686_10_gram415_left_eq box27686_10_gram415_right_eq box27686_10_gram416_checked box27686_10_gram417_checked

def box27686_10_gram409 : Tree 12 := .split 8 0x21308273321021303210923021303271 1 10 (42338082536305) box27686_10_gram410 box27686_10_gram415
private theorem box27686_10_gram409_checked : box27686_10_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram399_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram409_run box27686_10_gram409_left_eq box27686_10_gram409_right_eq box27686_10_gram410_checked box27686_10_gram415_checked

def box27686_10_gram399 : Tree 12 := .split 1 0x9741 3 7 (37516303597493) box27686_10_gram400 box27686_10_gram409
private theorem box27686_10_gram399_checked : box27686_10_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram397_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram399_run box27686_10_gram399_left_eq box27686_10_gram399_right_eq box27686_10_gram400_checked box27686_10_gram409_checked

def box27686_10_gram397 : Tree 12 := .split 0 0x0 1 7 (-155349711318126) box27686_10_gram398 box27686_10_gram399
private theorem box27686_10_gram397_checked : box27686_10_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram396_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram397_run box27686_10_gram397_left_eq box27686_10_gram397_right_eq box27686_10_gram398_checked box27686_10_gram399_checked

private theorem box27686_10_gram420_run : box27686_10_gram396_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram396_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram396_right

private def box27686_10_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram396_right 0 0 1 7 (-155349711318126) false).map Grid.toRows)
private def box27686_10_gram420_left : Option (Grid 12) := box27686_10_gram420_leftRows.map Grid.ofRows
private theorem box27686_10_gram420_left_eq : splitChild? row27686Orientation.signs box27686_10_gram396_right 0 0 1 7 (-155349711318126) false = box27686_10_gram420_left := by decide +kernel

private def box27686_10_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram396_right 0 0 1 7 (-155349711318126) true).map Grid.toRows)
private def box27686_10_gram420_right : Option (Grid 12) := box27686_10_gram420_rightRows.map Grid.ofRows
private theorem box27686_10_gram420_right_eq : splitChild? row27686Orientation.signs box27686_10_gram396_right 0 0 1 7 (-155349711318126) true = box27686_10_gram420_right := by decide +kernel

private def box27686_10_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram420_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_10_gram421_run0 : Option (Grid 12) := box27686_10_gram421_run0Rows.map Grid.ofRows
private theorem box27686_10_gram421_run0_eq : (box27686_10_gram420_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_10_gram421_run0 := by decide +kernel

private theorem box27686_10_gram421_run : box27686_10_gram420_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_10_gram421_run0 :=
  box27686_10_gram421_run0_eq

def box27686_10_gram421 : Tree 12 := .close 2 0x31203271
private theorem box27686_10_gram421_checked : box27686_10_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram420_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram421_run (by decide +kernel)

private def box27686_10_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram420_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_10_gram422_run0 : Option (Grid 12) := box27686_10_gram422_run0Rows.map Grid.ofRows
private theorem box27686_10_gram422_run0_eq : (box27686_10_gram420_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_10_gram422_run0 := by decide +kernel

private theorem box27686_10_gram422_run : box27686_10_gram420_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_10_gram422_run0 :=
  box27686_10_gram422_run0_eq

private def box27686_10_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram422_run0 0 0 3 7 (37516303597493) false).map Grid.toRows)
private def box27686_10_gram422_left : Option (Grid 12) := box27686_10_gram422_leftRows.map Grid.ofRows
private theorem box27686_10_gram422_left_eq : splitChild? row27686Orientation.signs box27686_10_gram422_run0 0 0 3 7 (37516303597493) false = box27686_10_gram422_left := by decide +kernel

private def box27686_10_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram422_run0 0 0 3 7 (37516303597493) true).map Grid.toRows)
private def box27686_10_gram422_right : Option (Grid 12) := box27686_10_gram422_rightRows.map Grid.ofRows
private theorem box27686_10_gram422_right_eq : splitChild? row27686Orientation.signs box27686_10_gram422_run0 0 0 3 7 (37516303597493) true = box27686_10_gram422_right := by decide +kernel

private theorem box27686_10_gram423_run : box27686_10_gram422_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram422_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram422_left

private def box27686_10_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram422_left 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram423_left : Option (Grid 12) := box27686_10_gram423_leftRows.map Grid.ofRows
private theorem box27686_10_gram423_left_eq : splitChild? row27686Orientation.signs box27686_10_gram422_left 0 0 1 10 (89047139133544) false = box27686_10_gram423_left := by decide +kernel

private def box27686_10_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram422_left 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram423_right : Option (Grid 12) := box27686_10_gram423_rightRows.map Grid.ofRows
private theorem box27686_10_gram423_right_eq : splitChild? row27686Orientation.signs box27686_10_gram422_left 0 0 1 10 (89047139133544) true = box27686_10_gram423_right := by decide +kernel

private def box27686_10_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram423_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_10_gram424_run0 : Option (Grid 12) := box27686_10_gram424_run0Rows.map Grid.ofRows
private theorem box27686_10_gram424_run0_eq : (box27686_10_gram423_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_10_gram424_run0 := by decide +kernel

private theorem box27686_10_gram424_run : box27686_10_gram423_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_10_gram424_run0 :=
  box27686_10_gram424_run0_eq

private def box27686_10_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram424_run0 0 0 1 7 (-133875689375146) false).map Grid.toRows)
private def box27686_10_gram424_left : Option (Grid 12) := box27686_10_gram424_leftRows.map Grid.ofRows
private theorem box27686_10_gram424_left_eq : splitChild? row27686Orientation.signs box27686_10_gram424_run0 0 0 1 7 (-133875689375146) false = box27686_10_gram424_left := by decide +kernel

private def box27686_10_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram424_run0 0 0 1 7 (-133875689375146) true).map Grid.toRows)
private def box27686_10_gram424_right : Option (Grid 12) := box27686_10_gram424_rightRows.map Grid.ofRows
private theorem box27686_10_gram424_right_eq : splitChild? row27686Orientation.signs box27686_10_gram424_run0 0 0 1 7 (-133875689375146) true = box27686_10_gram424_right := by decide +kernel

private def box27686_10_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram424_left.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a34143714370a4717031))).map Grid.toRows)
private def box27686_10_gram425_run0 : Option (Grid 12) := box27686_10_gram425_run0Rows.map Grid.ofRows
private theorem box27686_10_gram425_run0_eq : (box27686_10_gram424_left.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a34143714370a4717031)) = box27686_10_gram425_run0 := by decide +kernel

private theorem box27686_10_gram425_run : box27686_10_gram424_left.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a34143714370a4717031) = box27686_10_gram425_run0 :=
  box27686_10_gram425_run0_eq

def box27686_10_gram425 : Tree 12 := .close 10 0x987387a19870974087a3a34143714370a4717031
private theorem box27686_10_gram425_checked : box27686_10_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram424_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram425_run (by decide +kernel)

private def box27686_10_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram424_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_10_gram426_run0 : Option (Grid 12) := box27686_10_gram426_run0Rows.map Grid.ofRows
private theorem box27686_10_gram426_run0_eq : (box27686_10_gram424_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031)) = box27686_10_gram426_run0 := by decide +kernel

private theorem box27686_10_gram426_run : box27686_10_gram424_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031) = box27686_10_gram426_run0 :=
  box27686_10_gram426_run0_eq

def box27686_10_gram426 : Tree 12 := .close 10 0x987387a19871974087a3a3414031a47143717031
private theorem box27686_10_gram426_checked : box27686_10_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram424_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram426_run (by decide +kernel)

def box27686_10_gram424 : Tree 12 := .split 2 0x435154a1 1 7 (-133875689375146) box27686_10_gram425 box27686_10_gram426
private theorem box27686_10_gram424_checked : box27686_10_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram423_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram424_run box27686_10_gram424_left_eq box27686_10_gram424_right_eq box27686_10_gram425_checked box27686_10_gram426_checked

private def box27686_10_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram423_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_10_gram427_run0 : Option (Grid 12) := box27686_10_gram427_run0Rows.map Grid.ofRows
private theorem box27686_10_gram427_run0_eq : (box27686_10_gram423_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_10_gram427_run0 := by decide +kernel

private theorem box27686_10_gram427_run : box27686_10_gram423_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_10_gram427_run0 :=
  box27686_10_gram427_run0_eq

private def box27686_10_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram427_run0 0 0 1 7 (-133875689375146) false).map Grid.toRows)
private def box27686_10_gram427_left : Option (Grid 12) := box27686_10_gram427_leftRows.map Grid.ofRows
private theorem box27686_10_gram427_left_eq : splitChild? row27686Orientation.signs box27686_10_gram427_run0 0 0 1 7 (-133875689375146) false = box27686_10_gram427_left := by decide +kernel

private def box27686_10_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram427_run0 0 0 1 7 (-133875689375146) true).map Grid.toRows)
private def box27686_10_gram427_right : Option (Grid 12) := box27686_10_gram427_rightRows.map Grid.ofRows
private theorem box27686_10_gram427_right_eq : splitChild? row27686Orientation.signs box27686_10_gram427_run0 0 0 1 7 (-133875689375146) true = box27686_10_gram427_right := by decide +kernel

private def box27686_10_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram427_left.bind (run row27686Orientation.signs 28 0xa094a983a073a341a490987080a9a9839870a940974090738073a3414031974087a3a0734351a051a3414031507375a154a1a47143717031))).map Grid.toRows)
private def box27686_10_gram428_run0 : Option (Grid 12) := box27686_10_gram428_run0Rows.map Grid.ofRows
private theorem box27686_10_gram428_run0_eq : (box27686_10_gram427_left.bind (run row27686Orientation.signs 28 0xa094a983a073a341a490987080a9a9839870a940974090738073a3414031974087a3a0734351a051a3414031507375a154a1a47143717031)) = box27686_10_gram428_run0 := by decide +kernel

private theorem box27686_10_gram428_run : box27686_10_gram427_left.bind (run row27686Orientation.signs 28 0xa094a983a073a341a490987080a9a9839870a940974090738073a3414031974087a3a0734351a051a3414031507375a154a1a47143717031) = box27686_10_gram428_run0 :=
  box27686_10_gram428_run0_eq

def box27686_10_gram428 : Tree 12 := .close 28 0xa094a983a073a341a490987080a9a9839870a940974090738073a3414031974087a3a0734351a051a3414031507375a154a1a47143717031
private theorem box27686_10_gram428_checked : box27686_10_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram427_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram428_run (by decide +kernel)

private def box27686_10_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram427_right.bind (run row27686Orientation.signs 20 0xa087a09470948793a9839783807387a19871974087a3a051a341a0414031507375a1a47143717031))).map Grid.toRows)
private def box27686_10_gram429_run0 : Option (Grid 12) := box27686_10_gram429_run0Rows.map Grid.ofRows
private theorem box27686_10_gram429_run0_eq : (box27686_10_gram427_right.bind (run row27686Orientation.signs 20 0xa087a09470948793a9839783807387a19871974087a3a051a341a0414031507375a1a47143717031)) = box27686_10_gram429_run0 := by decide +kernel

private theorem box27686_10_gram429_run : box27686_10_gram427_right.bind (run row27686Orientation.signs 20 0xa087a09470948793a9839783807387a19871974087a3a051a341a0414031507375a1a47143717031) = box27686_10_gram429_run0 :=
  box27686_10_gram429_run0_eq

def box27686_10_gram429 : Tree 12 := .close 20 0xa087a09470948793a9839783807387a19871974087a3a051a341a0414031507375a1a47143717031
private theorem box27686_10_gram429_checked : box27686_10_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram427_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram429_run (by decide +kernel)

def box27686_10_gram427 : Tree 12 := .split 3 0x435154a1a941 1 7 (-133875689375146) box27686_10_gram428 box27686_10_gram429
private theorem box27686_10_gram427_checked : box27686_10_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram423_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram427_run box27686_10_gram427_left_eq box27686_10_gram427_right_eq box27686_10_gram428_checked box27686_10_gram429_checked

def box27686_10_gram423 : Tree 12 := .split 0 0x0 1 10 (89047139133544) box27686_10_gram424 box27686_10_gram427
private theorem box27686_10_gram423_checked : box27686_10_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram422_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram423_run box27686_10_gram423_left_eq box27686_10_gram423_right_eq box27686_10_gram424_checked box27686_10_gram427_checked

private def box27686_10_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram422_right.bind (run row27686Orientation.signs 3 0x321021737031))).map Grid.toRows)
private def box27686_10_gram430_run0 : Option (Grid 12) := box27686_10_gram430_run0Rows.map Grid.ofRows
private theorem box27686_10_gram430_run0_eq : (box27686_10_gram422_right.bind (run row27686Orientation.signs 3 0x321021737031)) = box27686_10_gram430_run0 := by decide +kernel

private theorem box27686_10_gram430_run : box27686_10_gram422_right.bind (run row27686Orientation.signs 3 0x321021737031) = box27686_10_gram430_run0 :=
  box27686_10_gram430_run0_eq

private def box27686_10_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram430_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram430_left : Option (Grid 12) := box27686_10_gram430_leftRows.map Grid.ofRows
private theorem box27686_10_gram430_left_eq : splitChild? row27686Orientation.signs box27686_10_gram430_run0 0 0 1 10 (89047139133544) false = box27686_10_gram430_left := by decide +kernel

private def box27686_10_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram430_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram430_right : Option (Grid 12) := box27686_10_gram430_rightRows.map Grid.ofRows
private theorem box27686_10_gram430_right_eq : splitChild? row27686Orientation.signs box27686_10_gram430_run0 0 0 1 10 (89047139133544) true = box27686_10_gram430_right := by decide +kernel

private def box27686_10_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram430_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_10_gram431_run0 : Option (Grid 12) := box27686_10_gram431_run0Rows.map Grid.ofRows
private theorem box27686_10_gram431_run0_eq : (box27686_10_gram430_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_10_gram431_run0 := by decide +kernel

private theorem box27686_10_gram431_run : box27686_10_gram430_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_10_gram431_run0 :=
  box27686_10_gram431_run0_eq

private def box27686_10_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram431_run0 0 0 1 7 (-133875689375146) false).map Grid.toRows)
private def box27686_10_gram431_left : Option (Grid 12) := box27686_10_gram431_leftRows.map Grid.ofRows
private theorem box27686_10_gram431_left_eq : splitChild? row27686Orientation.signs box27686_10_gram431_run0 0 0 1 7 (-133875689375146) false = box27686_10_gram431_left := by decide +kernel

private def box27686_10_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram431_run0 0 0 1 7 (-133875689375146) true).map Grid.toRows)
private def box27686_10_gram431_right : Option (Grid 12) := box27686_10_gram431_rightRows.map Grid.ofRows
private theorem box27686_10_gram431_right_eq : splitChild? row27686Orientation.signs box27686_10_gram431_run0 0 0 1 7 (-133875689375146) true = box27686_10_gram431_right := by decide +kernel

private def box27686_10_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram431_left.bind (run row27686Orientation.signs 21 0xa094a983a073a051a941a341a32150219870974021303210a27321738073a4714371a271327187317031))).map Grid.toRows)
private def box27686_10_gram432_run0 : Option (Grid 12) := box27686_10_gram432_run0Rows.map Grid.ofRows
private theorem box27686_10_gram432_run0_eq : (box27686_10_gram431_left.bind (run row27686Orientation.signs 21 0xa094a983a073a051a941a341a32150219870974021303210a27321738073a4714371a271327187317031)) = box27686_10_gram432_run0 := by decide +kernel

private theorem box27686_10_gram432_run : box27686_10_gram431_left.bind (run row27686Orientation.signs 21 0xa094a983a073a051a941a341a32150219870974021303210a27321738073a4714371a271327187317031) = box27686_10_gram432_run0 :=
  box27686_10_gram432_run0_eq

def box27686_10_gram432 : Tree 12 := .close 21 0xa094a983a073a051a941a341a32150219870974021303210a27321738073a4714371a271327187317031
private theorem box27686_10_gram432_checked : box27686_10_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram431_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram432_run (by decide +kernel)

private def box27686_10_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram431_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371))).map Grid.toRows)
private def box27686_10_gram433_run0 : Option (Grid 12) := box27686_10_gram433_run0Rows.map Grid.ofRows
private theorem box27686_10_gram433_run0_eq : (box27686_10_gram431_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371)) = box27686_10_gram433_run0 := by decide +kernel

private theorem box27686_10_gram433_run : box27686_10_gram431_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371) = box27686_10_gram433_run0 :=
  box27686_10_gram433_run0_eq

def box27686_10_gram433 : Tree 12 := .close 10 0x90839873807387a1974087a3a3414031a4714371
private theorem box27686_10_gram433_checked : box27686_10_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram431_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram433_run (by decide +kernel)

def box27686_10_gram431 : Tree 12 := .split 4 0xa341435154a1a471 1 7 (-133875689375146) box27686_10_gram432 box27686_10_gram433
private theorem box27686_10_gram431_checked : box27686_10_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram430_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram431_run box27686_10_gram431_left_eq box27686_10_gram431_right_eq box27686_10_gram432_checked box27686_10_gram433_checked

private def box27686_10_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram430_right.bind (run row27686Orientation.signs 5 0xa051507375a1a941a341))).map Grid.toRows)
private def box27686_10_gram434_run0 : Option (Grid 12) := box27686_10_gram434_run0Rows.map Grid.ofRows
private theorem box27686_10_gram434_run0_eq : (box27686_10_gram430_right.bind (run row27686Orientation.signs 5 0xa051507375a1a941a341)) = box27686_10_gram434_run0 := by decide +kernel

private theorem box27686_10_gram434_run : box27686_10_gram430_right.bind (run row27686Orientation.signs 5 0xa051507375a1a941a341) = box27686_10_gram434_run0 :=
  box27686_10_gram434_run0_eq

private def box27686_10_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram434_run0 0 0 1 7 (-133875689375146) false).map Grid.toRows)
private def box27686_10_gram434_left : Option (Grid 12) := box27686_10_gram434_leftRows.map Grid.ofRows
private theorem box27686_10_gram434_left_eq : splitChild? row27686Orientation.signs box27686_10_gram434_run0 0 0 1 7 (-133875689375146) false = box27686_10_gram434_left := by decide +kernel

private def box27686_10_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram434_run0 0 0 1 7 (-133875689375146) true).map Grid.toRows)
private def box27686_10_gram434_right : Option (Grid 12) := box27686_10_gram434_rightRows.map Grid.ofRows
private theorem box27686_10_gram434_right_eq : splitChild? row27686Orientation.signs box27686_10_gram434_run0 0 0 1 7 (-133875689375146) true = box27686_10_gram434_right := by decide +kernel

private def box27686_10_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram434_left.bind (run row27686Orientation.signs 15 0xa98398739871a34187a08790a370a940974091749173a0738073a4717031))).map Grid.toRows)
private def box27686_10_gram435_run0 : Option (Grid 12) := box27686_10_gram435_run0Rows.map Grid.ofRows
private theorem box27686_10_gram435_run0_eq : (box27686_10_gram434_left.bind (run row27686Orientation.signs 15 0xa98398739871a34187a08790a370a940974091749173a0738073a4717031)) = box27686_10_gram435_run0 := by decide +kernel

private theorem box27686_10_gram435_run : box27686_10_gram434_left.bind (run row27686Orientation.signs 15 0xa98398739871a34187a08790a370a940974091749173a0738073a4717031) = box27686_10_gram435_run0 :=
  box27686_10_gram435_run0_eq

def box27686_10_gram435 : Tree 12 := .close 15 0xa98398739871a34187a08790a370a940974091749173a0738073a4717031
private theorem box27686_10_gram435_checked : box27686_10_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram434_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram435_run (by decide +kernel)

private def box27686_10_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram434_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371))).map Grid.toRows)
private def box27686_10_gram436_run0 : Option (Grid 12) := box27686_10_gram436_run0Rows.map Grid.ofRows
private theorem box27686_10_gram436_run0_eq : (box27686_10_gram434_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371)) = box27686_10_gram436_run0 := by decide +kernel

private theorem box27686_10_gram436_run : box27686_10_gram434_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371) = box27686_10_gram436_run0 :=
  box27686_10_gram436_run0_eq

private def box27686_10_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram436_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram436_left : Option (Grid 12) := box27686_10_gram436_leftRows.map Grid.ofRows
private theorem box27686_10_gram436_left_eq : splitChild? row27686Orientation.signs box27686_10_gram436_run0 0 0 3 7 (49537980528146) false = box27686_10_gram436_left := by decide +kernel

private def box27686_10_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram436_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram436_right : Option (Grid 12) := box27686_10_gram436_rightRows.map Grid.ofRows
private theorem box27686_10_gram436_right_eq : splitChild? row27686Orientation.signs box27686_10_gram436_run0 0 0 3 7 (49537980528146) true = box27686_10_gram436_right := by decide +kernel

private def box27686_10_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram436_left.bind (run row27686Orientation.signs 11 0xa983a3419870a940974087a380a3a073a37143717031))).map Grid.toRows)
private def box27686_10_gram437_run0 : Option (Grid 12) := box27686_10_gram437_run0Rows.map Grid.ofRows
private theorem box27686_10_gram437_run0_eq : (box27686_10_gram436_left.bind (run row27686Orientation.signs 11 0xa983a3419870a940974087a380a3a073a37143717031)) = box27686_10_gram437_run0 := by decide +kernel

private theorem box27686_10_gram437_run : box27686_10_gram436_left.bind (run row27686Orientation.signs 11 0xa983a3419870a940974087a380a3a073a37143717031) = box27686_10_gram437_run0 :=
  box27686_10_gram437_run0_eq

def box27686_10_gram437 : Tree 12 := .close 11 0xa983a3419870a940974087a380a3a073a37143717031
private theorem box27686_10_gram437_checked : box27686_10_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram436_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram437_run (by decide +kernel)

private def box27686_10_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram436_right.bind (run row27686Orientation.signs 8 0x987387a1987187a09740a07380737031))).map Grid.toRows)
private def box27686_10_gram438_run0 : Option (Grid 12) := box27686_10_gram438_run0Rows.map Grid.ofRows
private theorem box27686_10_gram438_run0_eq : (box27686_10_gram436_right.bind (run row27686Orientation.signs 8 0x987387a1987187a09740a07380737031)) = box27686_10_gram438_run0 := by decide +kernel

private theorem box27686_10_gram438_run : box27686_10_gram436_right.bind (run row27686Orientation.signs 8 0x987387a1987187a09740a07380737031) = box27686_10_gram438_run0 :=
  box27686_10_gram438_run0_eq

def box27686_10_gram438 : Tree 12 := .close 8 0x987387a1987187a09740a07380737031
private theorem box27686_10_gram438_checked : box27686_10_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram436_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram438_run (by decide +kernel)

def box27686_10_gram436 : Tree 12 := .split 7 0x87a3a3414031435154a1a4714371 3 7 (49537980528146) box27686_10_gram437 box27686_10_gram438
private theorem box27686_10_gram436_checked : box27686_10_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram434_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram436_run box27686_10_gram436_left_eq box27686_10_gram436_right_eq box27686_10_gram437_checked box27686_10_gram438_checked

def box27686_10_gram434 : Tree 12 := .split 5 0xa051507375a1a941a341 1 7 (-133875689375146) box27686_10_gram435 box27686_10_gram436
private theorem box27686_10_gram434_checked : box27686_10_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram430_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram434_run box27686_10_gram434_left_eq box27686_10_gram434_right_eq box27686_10_gram435_checked box27686_10_gram436_checked

def box27686_10_gram430 : Tree 12 := .split 3 0x321021737031 1 10 (89047139133544) box27686_10_gram431 box27686_10_gram434
private theorem box27686_10_gram430_checked : box27686_10_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram422_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram430_run box27686_10_gram430_left_eq box27686_10_gram430_right_eq box27686_10_gram431_checked box27686_10_gram434_checked

def box27686_10_gram422 : Tree 12 := .split 2 0xa4719741 3 7 (37516303597493) box27686_10_gram423 box27686_10_gram430
private theorem box27686_10_gram422_checked : box27686_10_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram420_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram422_run box27686_10_gram422_left_eq box27686_10_gram422_right_eq box27686_10_gram423_checked box27686_10_gram430_checked

def box27686_10_gram420 : Tree 12 := .split 0 0x0 1 7 (-155349711318126) box27686_10_gram421 box27686_10_gram422
private theorem box27686_10_gram420_checked : box27686_10_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram396_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram420_run box27686_10_gram420_left_eq box27686_10_gram420_right_eq box27686_10_gram421_checked box27686_10_gram422_checked

def box27686_10_gram396 : Tree 12 := .split 1 0x9173 1 10 (65692610834925) box27686_10_gram397 box27686_10_gram420
private theorem box27686_10_gram396_checked : box27686_10_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram395_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram396_run box27686_10_gram396_left_eq box27686_10_gram396_right_eq box27686_10_gram397_checked box27686_10_gram420_checked

private def box27686_10_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram395_right.bind (run row27686Orientation.signs 32 0x73217130213073a8879370323271a321732198709740321073a8879390737032a2717031a3217321987097402130321087938073a271703140317321987097402130321080734372713270324371427187317031403173212130321043727132437142714231732121303210a273713243712130321071322130321021733271))).map Grid.toRows)
private def box27686_10_gram439_run0 : Option (Grid 12) := box27686_10_gram439_run0Rows.map Grid.ofRows
private theorem box27686_10_gram439_run0_eq : (box27686_10_gram395_right.bind (run row27686Orientation.signs 32 0x73217130213073a8879370323271a321732198709740321073a8879390737032a2717031a3217321987097402130321087938073a271703140317321987097402130321080734372713270324371427187317031403173212130321043727132437142714231732121303210a273713243712130321071322130321021733271)) = box27686_10_gram439_run0 := by decide +kernel

private def box27686_10_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram439_run0.bind (run row27686Orientation.signs 32 0x73217130213073a8879370323271a321732198709740321073a8879390737032a2717031a3217321987097402130321087938073a27170314031732198709740))).map Grid.toRows)
private def box27686_10_gram439_run32 : Option (Grid 12) := box27686_10_gram439_run32Rows.map Grid.ofRows
private theorem box27686_10_gram439_run32_eq : (box27686_10_gram439_run0.bind (run row27686Orientation.signs 32 0x73217130213073a8879370323271a321732198709740321073a8879390737032a2717031a3217321987097402130321087938073a27170314031732198709740)) = box27686_10_gram439_run32 := by decide +kernel

private theorem box27686_10_gram439_run : box27686_10_gram395_right.bind (run row27686Orientation.signs 64 0x73217130213073a8879370323271a321732198709740321073a8879390737032a2717031a3217321987097402130321087938073a271703140317321987097402130321080734372713270324371427187317031403173212130321043727132437142714231732121303210a273713243712130321071322130321021733271) = box27686_10_gram439_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x73217130213073a8879370323271a321732198709740321073a8879390737032a2717031a3217321987097402130321087938073a271703140317321987097402130321080734372713270324371427187317031403173212130321043727132437142714231732121303210a273713243712130321071322130321021733271 box27686_10_gram439_run0_eq (box27686_10_gram439_run32_eq)

def box27686_10_gram439 : Tree 12 := .close 64 0x73217130213073a8879370323271a321732198709740321073a8879390737032a2717031a3217321987097402130321087938073a271703140317321987097402130321080734372713270324371427187317031403173212130321043727132437142714231732121303210a273713243712130321071322130321021733271
private theorem box27686_10_gram439_checked : box27686_10_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram395_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram439_run (by decide +kernel)

def box27686_10_gram395 : Tree 12 := .split 0 0x0 3 7 (61559657458800) box27686_10_gram396 box27686_10_gram439
theorem box27686_10_gram395_checked : box27686_10_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram394_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram395_run box27686_10_gram395_left_eq box27686_10_gram395_right_eq box27686_10_gram396_checked box27686_10_gram439_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
