module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram391_run : box27686_17_gram390_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram390_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram390_left

private def box27686_17_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram390_left 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram391_left : Option (Grid 12) := box27686_17_gram391_leftRows.map Grid.ofRows
private theorem box27686_17_gram391_left_eq : splitChild? row27686Orientation.signs box27686_17_gram390_left 0 0 3 7 (4418503317507) false = box27686_17_gram391_left := by decide +kernel

private def box27686_17_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram390_left 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram391_right : Option (Grid 12) := box27686_17_gram391_rightRows.map Grid.ofRows
private theorem box27686_17_gram391_right_eq : splitChild? row27686Orientation.signs box27686_17_gram390_left 0 0 3 7 (4418503317507) true = box27686_17_gram391_right := by decide +kernel

private def box27686_17_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram391_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_17_gram392_run0 : Option (Grid 12) := box27686_17_gram392_run0Rows.map Grid.ofRows
private theorem box27686_17_gram392_run0_eq : (box27686_17_gram391_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_17_gram392_run0 := by decide +kernel

private theorem box27686_17_gram392_run : box27686_17_gram391_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_17_gram392_run0 :=
  box27686_17_gram392_run0_eq

private def box27686_17_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram392_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram392_left : Option (Grid 12) := box27686_17_gram392_leftRows.map Grid.ofRows
private theorem box27686_17_gram392_left_eq : splitChild? row27686Orientation.signs box27686_17_gram392_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram392_left := by decide +kernel

private def box27686_17_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram392_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram392_right : Option (Grid 12) := box27686_17_gram392_rightRows.map Grid.ofRows
private theorem box27686_17_gram392_right_eq : splitChild? row27686Orientation.signs box27686_17_gram392_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram392_right := by decide +kernel

private def box27686_17_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram392_left.bind (run row27686Orientation.signs 19 0xa490a94090738493a9839783987398714031974087a3a07380739143a471a371437197417031))).map Grid.toRows)
private def box27686_17_gram393_run0 : Option (Grid 12) := box27686_17_gram393_run0Rows.map Grid.ofRows
private theorem box27686_17_gram393_run0_eq : (box27686_17_gram392_left.bind (run row27686Orientation.signs 19 0xa490a94090738493a9839783987398714031974087a3a07380739143a471a371437197417031)) = box27686_17_gram393_run0 := by decide +kernel

private theorem box27686_17_gram393_run : box27686_17_gram392_left.bind (run row27686Orientation.signs 19 0xa490a94090738493a9839783987398714031974087a3a07380739143a471a371437197417031) = box27686_17_gram393_run0 :=
  box27686_17_gram393_run0_eq

private def box27686_17_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram393_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram393_left : Option (Grid 12) := box27686_17_gram393_leftRows.map Grid.ofRows
private theorem box27686_17_gram393_left_eq : splitChild? row27686Orientation.signs box27686_17_gram393_run0 0 0 1 10 (126464569001375) false = box27686_17_gram393_left := by decide +kernel

private def box27686_17_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram393_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram393_right : Option (Grid 12) := box27686_17_gram393_rightRows.map Grid.ofRows
private theorem box27686_17_gram393_right_eq : splitChild? row27686Orientation.signs box27686_17_gram393_run0 0 0 1 10 (126464569001375) true = box27686_17_gram393_right := by decide +kernel

private def box27686_17_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram393_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_17_gram394_run0 : Option (Grid 12) := box27686_17_gram394_run0Rows.map Grid.ofRows
private theorem box27686_17_gram394_run0_eq : (box27686_17_gram393_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_17_gram394_run0 := by decide +kernel

private theorem box27686_17_gram394_run : box27686_17_gram393_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_17_gram394_run0 :=
  box27686_17_gram394_run0_eq

def box27686_17_gram394 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_17_gram394_checked : box27686_17_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram393_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram394_run (by decide +kernel)

private def box27686_17_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram393_right.bind (run row27686Orientation.signs 16 0xa094a084a9838073a34184a0a49090a480a4a09487a380a3a983a471a341a041))).map Grid.toRows)
private def box27686_17_gram395_run0 : Option (Grid 12) := box27686_17_gram395_run0Rows.map Grid.ofRows
private theorem box27686_17_gram395_run0_eq : (box27686_17_gram393_right.bind (run row27686Orientation.signs 16 0xa094a084a9838073a34184a0a49090a480a4a09487a380a3a983a471a341a041)) = box27686_17_gram395_run0 := by decide +kernel

private theorem box27686_17_gram395_run : box27686_17_gram393_right.bind (run row27686Orientation.signs 16 0xa094a084a9838073a34184a0a49090a480a4a09487a380a3a983a471a341a041) = box27686_17_gram395_run0 :=
  box27686_17_gram395_run0_eq

def box27686_17_gram395 : Tree 12 := .close 16 0xa094a084a9838073a34184a0a49090a480a4a09487a380a3a983a471a341a041
private theorem box27686_17_gram395_checked : box27686_17_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram393_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram395_run (by decide +kernel)

def box27686_17_gram393 : Tree 12 := .split 19 0xa490a94090738493a9839783987398714031974087a3a07380739143a471a371437197417031 1 10 (126464569001375) box27686_17_gram394 box27686_17_gram395
private theorem box27686_17_gram393_checked : box27686_17_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram392_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram393_run box27686_17_gram393_left_eq box27686_17_gram393_right_eq box27686_17_gram394_checked box27686_17_gram395_checked

private def box27686_17_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram392_right.bind (run row27686Orientation.signs 24 0xb783b39887938493987398408493987184719740847321738073973140313270a94087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram396_run0 : Option (Grid 12) := box27686_17_gram396_run0Rows.map Grid.ofRows
private theorem box27686_17_gram396_run0_eq : (box27686_17_gram392_right.bind (run row27686Orientation.signs 24 0xb783b39887938493987398408493987184719740847321738073973140313270a94087a3a0739143a471a37143717031)) = box27686_17_gram396_run0 := by decide +kernel

private theorem box27686_17_gram396_run : box27686_17_gram392_right.bind (run row27686Orientation.signs 24 0xb783b39887938493987398408493987184719740847321738073973140313270a94087a3a0739143a471a37143717031) = box27686_17_gram396_run0 :=
  box27686_17_gram396_run0_eq

private def box27686_17_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram396_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram396_left : Option (Grid 12) := box27686_17_gram396_leftRows.map Grid.ofRows
private theorem box27686_17_gram396_left_eq : splitChild? row27686Orientation.signs box27686_17_gram396_run0 0 0 1 10 (126464569001375) false = box27686_17_gram396_left := by decide +kernel

private def box27686_17_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram396_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram396_right : Option (Grid 12) := box27686_17_gram396_rightRows.map Grid.ofRows
private theorem box27686_17_gram396_right_eq : splitChild? row27686Orientation.signs box27686_17_gram396_run0 0 0 1 10 (126464569001375) true = box27686_17_gram396_right := by decide +kernel

private def box27686_17_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram396_left.bind (run row27686Orientation.signs 17 0x917497a3a983917397a1a341a490a370a940914091a490a4a094a983a471a371a341))).map Grid.toRows)
private def box27686_17_gram397_run0 : Option (Grid 12) := box27686_17_gram397_run0Rows.map Grid.ofRows
private theorem box27686_17_gram397_run0_eq : (box27686_17_gram396_left.bind (run row27686Orientation.signs 17 0x917497a3a983917397a1a341a490a370a940914091a490a4a094a983a471a371a341)) = box27686_17_gram397_run0 := by decide +kernel

private theorem box27686_17_gram397_run : box27686_17_gram396_left.bind (run row27686Orientation.signs 17 0x917497a3a983917397a1a341a490a370a940914091a490a4a094a983a471a371a341) = box27686_17_gram397_run0 :=
  box27686_17_gram397_run0_eq

def box27686_17_gram397 : Tree 12 := .close 17 0x917497a3a983917397a1a341a490a370a940914091a490a4a094a983a471a371a341
private theorem box27686_17_gram397_checked : box27686_17_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram396_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram397_run (by decide +kernel)

private def box27686_17_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram396_right.bind (run row27686Orientation.signs 32 0xb562b532b281b3a952b6b1a5b265b2a3b57382738173ba32b7818741a940b3a9b198b2659174b19397839873b57381738471a05187415031a940b3a9b398b79487a390a3a98397839873a27352738173507384715371a341a041a94087a390a3a98375a1a471a371a041))).map Grid.toRows)
private def box27686_17_gram398_run0 : Option (Grid 12) := box27686_17_gram398_run0Rows.map Grid.ofRows
private theorem box27686_17_gram398_run0_eq : (box27686_17_gram396_right.bind (run row27686Orientation.signs 32 0xb562b532b281b3a952b6b1a5b265b2a3b57382738173ba32b7818741a940b3a9b198b2659174b19397839873b57381738471a05187415031a940b3a9b398b79487a390a3a98397839873a27352738173507384715371a341a041a94087a390a3a98375a1a471a371a041)) = box27686_17_gram398_run0 := by decide +kernel

private def box27686_17_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram398_run0.bind (run row27686Orientation.signs 21 0xb562b532b281b3a952b6b1a5b265b2a3b57382738173ba32b7818741a940b3a9b198b2659174b1939783))).map Grid.toRows)
private def box27686_17_gram398_run32 : Option (Grid 12) := box27686_17_gram398_run32Rows.map Grid.ofRows
private theorem box27686_17_gram398_run32_eq : (box27686_17_gram398_run0.bind (run row27686Orientation.signs 21 0xb562b532b281b3a952b6b1a5b265b2a3b57382738173ba32b7818741a940b3a9b198b2659174b1939783)) = box27686_17_gram398_run32 := by decide +kernel

private theorem box27686_17_gram398_run : box27686_17_gram396_right.bind (run row27686Orientation.signs 53 0xb562b532b281b3a952b6b1a5b265b2a3b57382738173ba32b7818741a940b3a9b198b2659174b19397839873b57381738471a05187415031a940b3a9b398b79487a390a3a98397839873a27352738173507384715371a341a041a94087a390a3a98375a1a471a371a041) = box27686_17_gram398_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb562b532b281b3a952b6b1a5b265b2a3b57382738173ba32b7818741a940b3a9b198b2659174b19397839873b57381738471a05187415031a940b3a9b398b79487a390a3a98397839873a27352738173507384715371a341a041a94087a390a3a98375a1a471a371a041 box27686_17_gram398_run0_eq (box27686_17_gram398_run32_eq)

def box27686_17_gram398 : Tree 12 := .close 53 0xb562b532b281b3a952b6b1a5b265b2a3b57382738173ba32b7818741a940b3a9b198b2659174b19397839873b57381738471a05187415031a940b3a9b398b79487a390a3a98397839873a27352738173507384715371a341a041a94087a390a3a98375a1a471a371a041
private theorem box27686_17_gram398_checked : box27686_17_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram396_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram398_run (by decide +kernel)

def box27686_17_gram396 : Tree 12 := .split 24 0xb783b39887938493987398408493987184719740847321738073973140313270a94087a3a0739143a471a37143717031 1 10 (126464569001375) box27686_17_gram397 box27686_17_gram398
private theorem box27686_17_gram396_checked : box27686_17_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram392_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram396_run box27686_17_gram396_left_eq box27686_17_gram396_right_eq box27686_17_gram397_checked box27686_17_gram398_checked

def box27686_17_gram392 : Tree 12 := .split 2 0x91434371 1 7 (-103422215487223) box27686_17_gram393 box27686_17_gram396
private theorem box27686_17_gram392_checked : box27686_17_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram391_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram392_run box27686_17_gram392_left_eq box27686_17_gram392_right_eq box27686_17_gram393_checked box27686_17_gram396_checked

private theorem box27686_17_gram399_run : box27686_17_gram391_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram391_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram391_right

private def box27686_17_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram391_right 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram399_left : Option (Grid 12) := box27686_17_gram399_leftRows.map Grid.ofRows
private theorem box27686_17_gram399_left_eq : splitChild? row27686Orientation.signs box27686_17_gram391_right 0 0 1 7 (-103422215487223) false = box27686_17_gram399_left := by decide +kernel

private def box27686_17_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram391_right 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram399_right : Option (Grid 12) := box27686_17_gram399_rightRows.map Grid.ofRows
private theorem box27686_17_gram399_right_eq : splitChild? row27686Orientation.signs box27686_17_gram391_right 0 0 1 7 (-103422215487223) true = box27686_17_gram399_right := by decide +kernel

private def box27686_17_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram399_left.bind (run row27686Orientation.signs 24 0xa094a0848493a98398738073a37173a8a38787a38793a073974098108073a341403187a39143a471a371437197417031))).map Grid.toRows)
private def box27686_17_gram400_run0 : Option (Grid 12) := box27686_17_gram400_run0Rows.map Grid.ofRows
private theorem box27686_17_gram400_run0_eq : (box27686_17_gram399_left.bind (run row27686Orientation.signs 24 0xa094a0848493a98398738073a37173a8a38787a38793a073974098108073a341403187a39143a471a371437197417031)) = box27686_17_gram400_run0 := by decide +kernel

private theorem box27686_17_gram400_run : box27686_17_gram399_left.bind (run row27686Orientation.signs 24 0xa094a0848493a98398738073a37173a8a38787a38793a073974098108073a341403187a39143a471a371437197417031) = box27686_17_gram400_run0 :=
  box27686_17_gram400_run0_eq

def box27686_17_gram400 : Tree 12 := .close 24 0xa094a0848493a98398738073a37173a8a38787a38793a073974098108073a341403187a39143a471a371437197417031
private theorem box27686_17_gram400_checked : box27686_17_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram399_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram400_run (by decide +kernel)

private def box27686_17_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram399_right.bind (run row27686Orientation.signs 15 0xb3988793987398719740914097314031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram401_run0 : Option (Grid 12) := box27686_17_gram401_run0Rows.map Grid.ofRows
private theorem box27686_17_gram401_run0_eq : (box27686_17_gram399_right.bind (run row27686Orientation.signs 15 0xb3988793987398719740914097314031327087a39143a471a37143717031)) = box27686_17_gram401_run0 := by decide +kernel

private theorem box27686_17_gram401_run : box27686_17_gram399_right.bind (run row27686Orientation.signs 15 0xb3988793987398719740914097314031327087a39143a471a37143717031) = box27686_17_gram401_run0 :=
  box27686_17_gram401_run0_eq

private def box27686_17_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram401_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram401_left : Option (Grid 12) := box27686_17_gram401_leftRows.map Grid.ofRows
private theorem box27686_17_gram401_left_eq : splitChild? row27686Orientation.signs box27686_17_gram401_run0 0 0 1 10 (126464569001375) false = box27686_17_gram401_left := by decide +kernel

private def box27686_17_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram401_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram401_right : Option (Grid 12) := box27686_17_gram401_rightRows.map Grid.ofRows
private theorem box27686_17_gram401_right_eq : splitChild? row27686Orientation.signs box27686_17_gram401_run0 0 0 1 10 (126464569001375) true = box27686_17_gram401_right := by decide +kernel

private def box27686_17_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram401_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341))).map Grid.toRows)
private def box27686_17_gram402_run0 : Option (Grid 12) := box27686_17_gram402_run0Rows.map Grid.ofRows
private theorem box27686_17_gram402_run0_eq : (box27686_17_gram401_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341)) = box27686_17_gram402_run0 := by decide +kernel

private theorem box27686_17_gram402_run : box27686_17_gram401_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341) = box27686_17_gram402_run0 :=
  box27686_17_gram402_run0_eq

def box27686_17_gram402 : Tree 12 := .close 6 0xa094a983a073a471a371a341
private theorem box27686_17_gram402_checked : box27686_17_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram401_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram402_run (by decide +kernel)

private def box27686_17_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram401_right.bind (run row27686Orientation.signs 24 0x52b6b265b2a3b573a2735273b781b398b198b794917498a3b193a983978398738173a341a94087a3a07375a1a471a341))).map Grid.toRows)
private def box27686_17_gram403_run0 : Option (Grid 12) := box27686_17_gram403_run0Rows.map Grid.ofRows
private theorem box27686_17_gram403_run0_eq : (box27686_17_gram401_right.bind (run row27686Orientation.signs 24 0x52b6b265b2a3b573a2735273b781b398b198b794917498a3b193a983978398738173a341a94087a3a07375a1a471a341)) = box27686_17_gram403_run0 := by decide +kernel

private theorem box27686_17_gram403_run : box27686_17_gram401_right.bind (run row27686Orientation.signs 24 0x52b6b265b2a3b573a2735273b781b398b198b794917498a3b193a983978398738173a341a94087a3a07375a1a471a341) = box27686_17_gram403_run0 :=
  box27686_17_gram403_run0_eq

def box27686_17_gram403 : Tree 12 := .close 24 0x52b6b265b2a3b573a2735273b781b398b198b794917498a3b193a983978398738173a341a94087a3a07375a1a471a341
private theorem box27686_17_gram403_checked : box27686_17_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram401_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram403_run (by decide +kernel)

def box27686_17_gram401 : Tree 12 := .split 15 0xb3988793987398719740914097314031327087a39143a471a37143717031 1 10 (126464569001375) box27686_17_gram402 box27686_17_gram403
private theorem box27686_17_gram401_checked : box27686_17_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram399_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram401_run box27686_17_gram401_left_eq box27686_17_gram401_right_eq box27686_17_gram402_checked box27686_17_gram403_checked

def box27686_17_gram399 : Tree 12 := .split 0 0x0 1 7 (-103422215487223) box27686_17_gram400 box27686_17_gram401
private theorem box27686_17_gram399_checked : box27686_17_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram391_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram399_run box27686_17_gram399_left_eq box27686_17_gram399_right_eq box27686_17_gram400_checked box27686_17_gram401_checked

def box27686_17_gram391 : Tree 12 := .split 0 0x0 3 7 (4418503317507) box27686_17_gram392 box27686_17_gram399
theorem box27686_17_gram391_checked : box27686_17_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram390_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram391_run box27686_17_gram391_left_eq box27686_17_gram391_right_eq box27686_17_gram392_checked box27686_17_gram399_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
