module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram402_run : box27686_6_gram401_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram401_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram401_left

private def box27686_6_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram401_left 0 0 1 10 (63891426070676) false).map Grid.toRows)
private def box27686_6_gram402_left : Option (Grid 12) := box27686_6_gram402_leftRows.map Grid.ofRows
private theorem box27686_6_gram402_left_eq : splitChild? row27686Orientation.signs box27686_6_gram401_left 0 0 1 10 (63891426070676) false = box27686_6_gram402_left := by decide +kernel

private def box27686_6_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram401_left 0 0 1 10 (63891426070676) true).map Grid.toRows)
private def box27686_6_gram402_right : Option (Grid 12) := box27686_6_gram402_rightRows.map Grid.ofRows
private theorem box27686_6_gram402_right_eq : splitChild? row27686Orientation.signs box27686_6_gram401_left 0 0 1 10 (63891426070676) true = box27686_6_gram402_right := by decide +kernel

private theorem box27686_6_gram403_run : box27686_6_gram402_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram402_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram402_left

private def box27686_6_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram402_left 0 0 3 7 (36010033564924) false).map Grid.toRows)
private def box27686_6_gram403_left : Option (Grid 12) := box27686_6_gram403_leftRows.map Grid.ofRows
private theorem box27686_6_gram403_left_eq : splitChild? row27686Orientation.signs box27686_6_gram402_left 0 0 3 7 (36010033564924) false = box27686_6_gram403_left := by decide +kernel

private def box27686_6_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram402_left 0 0 3 7 (36010033564924) true).map Grid.toRows)
private def box27686_6_gram403_right : Option (Grid 12) := box27686_6_gram403_rightRows.map Grid.ofRows
private theorem box27686_6_gram403_right_eq : splitChild? row27686Orientation.signs box27686_6_gram402_left 0 0 3 7 (36010033564924) true = box27686_6_gram403_right := by decide +kernel

private theorem box27686_6_gram404_run : box27686_6_gram403_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram403_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram403_left

private def box27686_6_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram403_left 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram404_left : Option (Grid 12) := box27686_6_gram404_leftRows.map Grid.ofRows
private theorem box27686_6_gram404_left_eq : splitChild? row27686Orientation.signs box27686_6_gram403_left 0 0 1 7 (-87423006527693) false = box27686_6_gram404_left := by decide +kernel

private def box27686_6_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram403_left 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram404_right : Option (Grid 12) := box27686_6_gram404_rightRows.map Grid.ofRows
private theorem box27686_6_gram404_right_eq : splitChild? row27686Orientation.signs box27686_6_gram403_left 0 0 1 7 (-87423006527693) true = box27686_6_gram404_right := by decide +kernel

private def box27686_6_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram404_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_6_gram405_run0 : Option (Grid 12) := box27686_6_gram405_run0Rows.map Grid.ofRows
private theorem box27686_6_gram405_run0_eq : (box27686_6_gram404_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_6_gram405_run0 := by decide +kernel

private theorem box27686_6_gram405_run : box27686_6_gram404_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_6_gram405_run0 :=
  box27686_6_gram405_run0_eq

private def box27686_6_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram405_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram405_left : Option (Grid 12) := box27686_6_gram405_leftRows.map Grid.ofRows
private theorem box27686_6_gram405_left_eq : splitChild? row27686Orientation.signs box27686_6_gram405_run0 0 0 1 10 (40359845613659) false = box27686_6_gram405_left := by decide +kernel

private def box27686_6_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram405_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram405_right : Option (Grid 12) := box27686_6_gram405_rightRows.map Grid.ofRows
private theorem box27686_6_gram405_right_eq : splitChild? row27686Orientation.signs box27686_6_gram405_run0 0 0 1 10 (40359845613659) true = box27686_6_gram405_right := by decide +kernel

private def box27686_6_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram405_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_6_gram406_run0 : Option (Grid 12) := box27686_6_gram406_run0Rows.map Grid.ofRows
private theorem box27686_6_gram406_run0_eq : (box27686_6_gram405_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_6_gram406_run0 := by decide +kernel

private theorem box27686_6_gram406_run : box27686_6_gram405_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_6_gram406_run0 :=
  box27686_6_gram406_run0_eq

def box27686_6_gram406 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_6_gram406_checked : box27686_6_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram405_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram406_run (by decide +kernel)

private def box27686_6_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram405_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_6_gram407_run0 : Option (Grid 12) := box27686_6_gram407_run0Rows.map Grid.ofRows
private theorem box27686_6_gram407_run0_eq : (box27686_6_gram405_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371)) = box27686_6_gram407_run0 := by decide +kernel

private theorem box27686_6_gram407_run : box27686_6_gram405_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371) = box27686_6_gram407_run0 :=
  box27686_6_gram407_run0_eq

def box27686_6_gram407 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a471a371
private theorem box27686_6_gram407_checked : box27686_6_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram405_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram407_run (by decide +kernel)

def box27686_6_gram405 : Tree 12 := .split 2 0x84717031 1 10 (40359845613659) box27686_6_gram406 box27686_6_gram407
private theorem box27686_6_gram405_checked : box27686_6_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram404_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram405_run box27686_6_gram405_left_eq box27686_6_gram405_right_eq box27686_6_gram406_checked box27686_6_gram407_checked

private def box27686_6_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram404_right.bind (run row27686Orientation.signs 11 0x9174978397419180984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_6_gram408_run0 : Option (Grid 12) := box27686_6_gram408_run0Rows.map Grid.ofRows
private theorem box27686_6_gram408_run0_eq : (box27686_6_gram404_right.bind (run row27686Orientation.signs 11 0x9174978397419180984084a7807387a1a47184717031)) = box27686_6_gram408_run0 := by decide +kernel

private theorem box27686_6_gram408_run : box27686_6_gram404_right.bind (run row27686Orientation.signs 11 0x9174978397419180984084a7807387a1a47184717031) = box27686_6_gram408_run0 :=
  box27686_6_gram408_run0_eq

def box27686_6_gram408 : Tree 12 := .close 11 0x9174978397419180984084a7807387a1a47184717031
private theorem box27686_6_gram408_checked : box27686_6_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram404_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram408_run (by decide +kernel)

def box27686_6_gram404 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram405 box27686_6_gram408
private theorem box27686_6_gram404_checked : box27686_6_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram403_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram404_run box27686_6_gram404_left_eq box27686_6_gram404_right_eq box27686_6_gram405_checked box27686_6_gram408_checked

private theorem box27686_6_gram409_run : box27686_6_gram403_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram403_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram403_right

private def box27686_6_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram403_right 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram409_left : Option (Grid 12) := box27686_6_gram409_leftRows.map Grid.ofRows
private theorem box27686_6_gram409_left_eq : splitChild? row27686Orientation.signs box27686_6_gram403_right 0 0 1 7 (-87423006527693) false = box27686_6_gram409_left := by decide +kernel

private def box27686_6_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram403_right 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram409_right : Option (Grid 12) := box27686_6_gram409_rightRows.map Grid.ofRows
private theorem box27686_6_gram409_right_eq : splitChild? row27686Orientation.signs box27686_6_gram403_right 0 0 1 7 (-87423006527693) true = box27686_6_gram409_right := by decide +kernel

private def box27686_6_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram409_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_6_gram410_run0 : Option (Grid 12) := box27686_6_gram410_run0Rows.map Grid.ofRows
private theorem box27686_6_gram410_run0_eq : (box27686_6_gram409_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_6_gram410_run0 := by decide +kernel

private theorem box27686_6_gram410_run : box27686_6_gram409_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_6_gram410_run0 :=
  box27686_6_gram410_run0_eq

private def box27686_6_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram410_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram410_left : Option (Grid 12) := box27686_6_gram410_leftRows.map Grid.ofRows
private theorem box27686_6_gram410_left_eq : splitChild? row27686Orientation.signs box27686_6_gram410_run0 0 0 1 10 (40359845613659) false = box27686_6_gram410_left := by decide +kernel

private def box27686_6_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram410_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram410_right : Option (Grid 12) := box27686_6_gram410_rightRows.map Grid.ofRows
private theorem box27686_6_gram410_right_eq : splitChild? row27686Orientation.signs box27686_6_gram410_run0 0 0 1 10 (40359845613659) true = box27686_6_gram410_right := by decide +kernel

private def box27686_6_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram410_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_6_gram411_run0 : Option (Grid 12) := box27686_6_gram411_run0Rows.map Grid.ofRows
private theorem box27686_6_gram411_run0_eq : (box27686_6_gram410_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_6_gram411_run0 := by decide +kernel

private theorem box27686_6_gram411_run : box27686_6_gram410_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_6_gram411_run0 :=
  box27686_6_gram411_run0_eq

def box27686_6_gram411 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_6_gram411_checked : box27686_6_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram410_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram411_run (by decide +kernel)

private def box27686_6_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram410_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_6_gram412_run0 : Option (Grid 12) := box27686_6_gram412_run0Rows.map Grid.ofRows
private theorem box27686_6_gram412_run0_eq : (box27686_6_gram410_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_6_gram412_run0 := by decide +kernel

private theorem box27686_6_gram412_run : box27686_6_gram410_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_6_gram412_run0 :=
  box27686_6_gram412_run0_eq

private def box27686_6_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram412_run0 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram412_left : Option (Grid 12) := box27686_6_gram412_leftRows.map Grid.ofRows
private theorem box27686_6_gram412_left_eq : splitChild? row27686Orientation.signs box27686_6_gram412_run0 0 0 3 7 (48086524654056) false = box27686_6_gram412_left := by decide +kernel

private def box27686_6_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram412_run0 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram412_right : Option (Grid 12) := box27686_6_gram412_rightRows.map Grid.ofRows
private theorem box27686_6_gram412_right_eq : splitChild? row27686Orientation.signs box27686_6_gram412_run0 0 0 3 7 (48086524654056) true = box27686_6_gram412_right := by decide +kernel

private def box27686_6_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram412_left.bind (run row27686Orientation.signs 14 0x84a084909840a073807387a1a341403184a787a38493a37143717031))).map Grid.toRows)
private def box27686_6_gram413_run0 : Option (Grid 12) := box27686_6_gram413_run0Rows.map Grid.ofRows
private theorem box27686_6_gram413_run0_eq : (box27686_6_gram412_left.bind (run row27686Orientation.signs 14 0x84a084909840a073807387a1a341403184a787a38493a37143717031)) = box27686_6_gram413_run0 := by decide +kernel

private theorem box27686_6_gram413_run : box27686_6_gram412_left.bind (run row27686Orientation.signs 14 0x84a084909840a073807387a1a341403184a787a38493a37143717031) = box27686_6_gram413_run0 :=
  box27686_6_gram413_run0_eq

def box27686_6_gram413 : Tree 12 := .close 14 0x84a084909840a073807387a1a341403184a787a38493a37143717031
private theorem box27686_6_gram413_checked : box27686_6_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram413_run (by decide +kernel)

private def box27686_6_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram412_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031))).map Grid.toRows)
private def box27686_6_gram414_run0 : Option (Grid 12) := box27686_6_gram414_run0Rows.map Grid.ofRows
private theorem box27686_6_gram414_run0_eq : (box27686_6_gram412_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031)) = box27686_6_gram414_run0 := by decide +kernel

private theorem box27686_6_gram414_run : box27686_6_gram412_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031) = box27686_6_gram414_run0 :=
  box27686_6_gram414_run0_eq

def box27686_6_gram414 : Tree 12 := .close 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031
private theorem box27686_6_gram414_checked : box27686_6_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram412_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram414_run (by decide +kernel)

def box27686_6_gram412 : Tree 12 := .split 3 0x435154a1a471 3 7 (48086524654056) box27686_6_gram413 box27686_6_gram414
private theorem box27686_6_gram412_checked : box27686_6_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram412_run box27686_6_gram412_left_eq box27686_6_gram412_right_eq box27686_6_gram413_checked box27686_6_gram414_checked

def box27686_6_gram410 : Tree 12 := .split 1 0x7031 1 10 (40359845613659) box27686_6_gram411 box27686_6_gram412
private theorem box27686_6_gram410_checked : box27686_6_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram409_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram410_run box27686_6_gram410_left_eq box27686_6_gram410_right_eq box27686_6_gram411_checked box27686_6_gram412_checked

private def box27686_6_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram409_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_6_gram415_run0 : Option (Grid 12) := box27686_6_gram415_run0Rows.map Grid.ofRows
private theorem box27686_6_gram415_run0_eq : (box27686_6_gram409_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_6_gram415_run0 := by decide +kernel

private theorem box27686_6_gram415_run : box27686_6_gram409_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_6_gram415_run0 :=
  box27686_6_gram415_run0_eq

def box27686_6_gram415 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_6_gram415_checked : box27686_6_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram409_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram415_run (by decide +kernel)

def box27686_6_gram409 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram410 box27686_6_gram415
private theorem box27686_6_gram409_checked : box27686_6_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram403_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram409_run box27686_6_gram409_left_eq box27686_6_gram409_right_eq box27686_6_gram410_checked box27686_6_gram415_checked

def box27686_6_gram403 : Tree 12 := .split 0 0x0 3 7 (36010033564924) box27686_6_gram404 box27686_6_gram409
private theorem box27686_6_gram403_checked : box27686_6_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram402_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram403_run box27686_6_gram403_left_eq box27686_6_gram403_right_eq box27686_6_gram404_checked box27686_6_gram409_checked

private def box27686_6_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram402_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_6_gram416_run0 : Option (Grid 12) := box27686_6_gram416_run0Rows.map Grid.ofRows
private theorem box27686_6_gram416_run0_eq : (box27686_6_gram402_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_6_gram416_run0 := by decide +kernel

private theorem box27686_6_gram416_run : box27686_6_gram402_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_6_gram416_run0 :=
  box27686_6_gram416_run0_eq

private def box27686_6_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram416_run0 0 0 3 7 (36010033564924) false).map Grid.toRows)
private def box27686_6_gram416_left : Option (Grid 12) := box27686_6_gram416_leftRows.map Grid.ofRows
private theorem box27686_6_gram416_left_eq : splitChild? row27686Orientation.signs box27686_6_gram416_run0 0 0 3 7 (36010033564924) false = box27686_6_gram416_left := by decide +kernel

private def box27686_6_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram416_run0 0 0 3 7 (36010033564924) true).map Grid.toRows)
private def box27686_6_gram416_right : Option (Grid 12) := box27686_6_gram416_rightRows.map Grid.ofRows
private theorem box27686_6_gram416_right_eq : splitChild? row27686Orientation.signs box27686_6_gram416_run0 0 0 3 7 (36010033564924) true = box27686_6_gram416_right := by decide +kernel

private theorem box27686_6_gram417_run : box27686_6_gram416_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram416_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram416_left

private def box27686_6_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram416_left 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram417_left : Option (Grid 12) := box27686_6_gram417_leftRows.map Grid.ofRows
private theorem box27686_6_gram417_left_eq : splitChild? row27686Orientation.signs box27686_6_gram416_left 0 0 1 7 (-87423006527693) false = box27686_6_gram417_left := by decide +kernel

private def box27686_6_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram416_left 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram417_right : Option (Grid 12) := box27686_6_gram417_rightRows.map Grid.ofRows
private theorem box27686_6_gram417_right_eq : splitChild? row27686Orientation.signs box27686_6_gram416_left 0 0 1 7 (-87423006527693) true = box27686_6_gram417_right := by decide +kernel

private def box27686_6_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram417_left.bind (run row27686Orientation.signs 7 0x849343714351a4715471a3717031))).map Grid.toRows)
private def box27686_6_gram418_run0 : Option (Grid 12) := box27686_6_gram418_run0Rows.map Grid.ofRows
private theorem box27686_6_gram418_run0_eq : (box27686_6_gram417_left.bind (run row27686Orientation.signs 7 0x849343714351a4715471a3717031)) = box27686_6_gram418_run0 := by decide +kernel

private theorem box27686_6_gram418_run : box27686_6_gram417_left.bind (run row27686Orientation.signs 7 0x849343714351a4715471a3717031) = box27686_6_gram418_run0 :=
  box27686_6_gram418_run0_eq

private def box27686_6_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram418_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram418_left : Option (Grid 12) := box27686_6_gram418_leftRows.map Grid.ofRows
private theorem box27686_6_gram418_left_eq : splitChild? row27686Orientation.signs box27686_6_gram418_run0 0 0 1 10 (87423006527693) false = box27686_6_gram418_left := by decide +kernel

private def box27686_6_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram418_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram418_right : Option (Grid 12) := box27686_6_gram418_rightRows.map Grid.ofRows
private theorem box27686_6_gram418_right_eq : splitChild? row27686Orientation.signs box27686_6_gram418_run0 0 0 1 10 (87423006527693) true = box27686_6_gram418_right := by decide +kernel

private def box27686_6_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram418_left.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371))).map Grid.toRows)
private def box27686_6_gram419_run0 : Option (Grid 12) := box27686_6_gram419_run0Rows.map Grid.ofRows
private theorem box27686_6_gram419_run0_eq : (box27686_6_gram418_left.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371)) = box27686_6_gram419_run0 := by decide +kernel

private theorem box27686_6_gram419_run : box27686_6_gram418_left.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371) = box27686_6_gram419_run0 :=
  box27686_6_gram419_run0_eq

def box27686_6_gram419 : Tree 12 := .close 8 0x87418490984084a7807387a187a3a371
private theorem box27686_6_gram419_checked : box27686_6_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram418_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram419_run (by decide +kernel)

private def box27686_6_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram418_right.bind (run row27686Orientation.signs 13 0x917497839180984084a58573807387a187a375a154a1a471a341))).map Grid.toRows)
private def box27686_6_gram420_run0 : Option (Grid 12) := box27686_6_gram420_run0Rows.map Grid.ofRows
private theorem box27686_6_gram420_run0_eq : (box27686_6_gram418_right.bind (run row27686Orientation.signs 13 0x917497839180984084a58573807387a187a375a154a1a471a341)) = box27686_6_gram420_run0 := by decide +kernel

private theorem box27686_6_gram420_run : box27686_6_gram418_right.bind (run row27686Orientation.signs 13 0x917497839180984084a58573807387a187a375a154a1a471a341) = box27686_6_gram420_run0 :=
  box27686_6_gram420_run0_eq

def box27686_6_gram420 : Tree 12 := .close 13 0x917497839180984084a58573807387a187a375a154a1a471a341
private theorem box27686_6_gram420_checked : box27686_6_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram418_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram420_run (by decide +kernel)

def box27686_6_gram418 : Tree 12 := .split 7 0x849343714351a4715471a3717031 1 10 (87423006527693) box27686_6_gram419 box27686_6_gram420
private theorem box27686_6_gram418_checked : box27686_6_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram417_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram418_run box27686_6_gram418_left_eq box27686_6_gram418_right_eq box27686_6_gram419_checked box27686_6_gram420_checked

private def box27686_6_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram417_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_6_gram421_run0 : Option (Grid 12) := box27686_6_gram421_run0Rows.map Grid.ofRows
private theorem box27686_6_gram421_run0_eq : (box27686_6_gram417_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_6_gram421_run0 := by decide +kernel

private theorem box27686_6_gram421_run : box27686_6_gram417_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_6_gram421_run0 :=
  box27686_6_gram421_run0_eq

private def box27686_6_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram421_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram421_left : Option (Grid 12) := box27686_6_gram421_leftRows.map Grid.ofRows
private theorem box27686_6_gram421_left_eq : splitChild? row27686Orientation.signs box27686_6_gram421_run0 0 0 1 10 (87423006527693) false = box27686_6_gram421_left := by decide +kernel

private def box27686_6_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram421_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram421_right : Option (Grid 12) := box27686_6_gram421_rightRows.map Grid.ofRows
private theorem box27686_6_gram421_right_eq : splitChild? row27686Orientation.signs box27686_6_gram421_run0 0 0 1 10 (87423006527693) true = box27686_6_gram421_right := by decide +kernel

private def box27686_6_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram421_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_6_gram422_run0 : Option (Grid 12) := box27686_6_gram422_run0Rows.map Grid.ofRows
private theorem box27686_6_gram422_run0_eq : (box27686_6_gram421_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471)) = box27686_6_gram422_run0 := by decide +kernel

private theorem box27686_6_gram422_run : box27686_6_gram421_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471) = box27686_6_gram422_run0 :=
  box27686_6_gram422_run0_eq

def box27686_6_gram422 : Tree 12 := .close 14 0x9810809491749783807387a184719840983084a78173807387a1a471
private theorem box27686_6_gram422_checked : box27686_6_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram421_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram422_run (by decide +kernel)

private def box27686_6_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram421_right.bind (run row27686Orientation.signs 32 0xa9719731a980a098a0877194a97491749783908370839873807387a1a0918091a981a481a971874184908130908398739173807387a180918471874197319174849397839173817387a1981084a5917497838573817387a140319840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_6_gram423_run0 : Option (Grid 12) := box27686_6_gram423_run0Rows.map Grid.ofRows
private theorem box27686_6_gram423_run0_eq : (box27686_6_gram421_right.bind (run row27686Orientation.signs 32 0xa9719731a980a098a0877194a97491749783908370839873807387a1a0918091a981a481a971874184908130908398739173807387a180918471874197319174849397839173817387a1981084a5917497838573817387a140319840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371)) = box27686_6_gram423_run0 := by decide +kernel

private def box27686_6_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram423_run0.bind (run row27686Orientation.signs 31 0xa9719731a980a098a0877194a97491749783908370839873807387a1a0918091a981a481a971874184908130908398739173807387a18091847187419731))).map Grid.toRows)
private def box27686_6_gram423_run32 : Option (Grid 12) := box27686_6_gram423_run32Rows.map Grid.ofRows
private theorem box27686_6_gram423_run32_eq : (box27686_6_gram423_run0.bind (run row27686Orientation.signs 31 0xa9719731a980a098a0877194a97491749783908370839873807387a1a0918091a981a481a971874184908130908398739173807387a18091847187419731)) = box27686_6_gram423_run32 := by decide +kernel

private theorem box27686_6_gram423_run : box27686_6_gram421_right.bind (run row27686Orientation.signs 63 0xa9719731a980a098a0877194a97491749783908370839873807387a1a0918091a981a481a971874184908130908398739173807387a180918471874197319174849397839173817387a1981084a5917497838573817387a140319840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371) = box27686_6_gram423_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xa9719731a980a098a0877194a97491749783908370839873807387a1a0918091a981a481a971874184908130908398739173807387a180918471874197319174849397839173817387a1981084a5917497838573817387a140319840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371 box27686_6_gram423_run0_eq (box27686_6_gram423_run32_eq)

def box27686_6_gram423 : Tree 12 := .close 63 0xa9719731a980a098a0877194a97491749783908370839873807387a1a0918091a981a481a971874184908130908398739173807387a180918471874197319174849397839173817387a1981084a5917497838573817387a140319840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371
private theorem box27686_6_gram423_checked : box27686_6_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram421_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram423_run (by decide +kernel)

def box27686_6_gram421 : Tree 12 := .split 2 0x84717031 1 10 (87423006527693) box27686_6_gram422 box27686_6_gram423
private theorem box27686_6_gram421_checked : box27686_6_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram417_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram421_run box27686_6_gram421_left_eq box27686_6_gram421_right_eq box27686_6_gram422_checked box27686_6_gram423_checked

def box27686_6_gram417 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram418 box27686_6_gram421
private theorem box27686_6_gram417_checked : box27686_6_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram416_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram417_run box27686_6_gram417_left_eq box27686_6_gram417_right_eq box27686_6_gram418_checked box27686_6_gram421_checked

private theorem box27686_6_gram424_run : box27686_6_gram416_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram416_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram416_right

private def box27686_6_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram416_right 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram424_left : Option (Grid 12) := box27686_6_gram424_leftRows.map Grid.ofRows
private theorem box27686_6_gram424_left_eq : splitChild? row27686Orientation.signs box27686_6_gram416_right 0 0 1 7 (-87423006527693) false = box27686_6_gram424_left := by decide +kernel

private def box27686_6_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram416_right 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram424_right : Option (Grid 12) := box27686_6_gram424_rightRows.map Grid.ofRows
private theorem box27686_6_gram424_right_eq : splitChild? row27686Orientation.signs box27686_6_gram416_right 0 0 1 7 (-87423006527693) true = box27686_6_gram424_right := by decide +kernel

private def box27686_6_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram424_left.bind (run row27686Orientation.signs 12 0x91739740974191405041403143714351a941a47154717031))).map Grid.toRows)
private def box27686_6_gram425_run0 : Option (Grid 12) := box27686_6_gram425_run0Rows.map Grid.ofRows
private theorem box27686_6_gram425_run0_eq : (box27686_6_gram424_left.bind (run row27686Orientation.signs 12 0x91739740974191405041403143714351a941a47154717031)) = box27686_6_gram425_run0 := by decide +kernel

private theorem box27686_6_gram425_run : box27686_6_gram424_left.bind (run row27686Orientation.signs 12 0x91739740974191405041403143714351a941a47154717031) = box27686_6_gram425_run0 :=
  box27686_6_gram425_run0_eq

private def box27686_6_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram425_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram425_left : Option (Grid 12) := box27686_6_gram425_leftRows.map Grid.ofRows
private theorem box27686_6_gram425_left_eq : splitChild? row27686Orientation.signs box27686_6_gram425_run0 0 0 1 10 (87423006527693) false = box27686_6_gram425_left := by decide +kernel

private def box27686_6_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram425_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram425_right : Option (Grid 12) := box27686_6_gram425_rightRows.map Grid.ofRows
private theorem box27686_6_gram425_right_eq : splitChild? row27686Orientation.signs box27686_6_gram425_run0 0 0 1 10 (87423006527693) true = box27686_6_gram425_right := by decide +kernel

private def box27686_6_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram425_left.bind (run row27686Orientation.signs 20 0x931090a8918791a490a4a0949174a9839783a073807387a19871a341a94087a3a073a471a051a341))).map Grid.toRows)
private def box27686_6_gram426_run0 : Option (Grid 12) := box27686_6_gram426_run0Rows.map Grid.ofRows
private theorem box27686_6_gram426_run0_eq : (box27686_6_gram425_left.bind (run row27686Orientation.signs 20 0x931090a8918791a490a4a0949174a9839783a073807387a19871a341a94087a3a073a471a051a341)) = box27686_6_gram426_run0 := by decide +kernel

private theorem box27686_6_gram426_run : box27686_6_gram425_left.bind (run row27686Orientation.signs 20 0x931090a8918791a490a4a0949174a9839783a073807387a19871a341a94087a3a073a471a051a341) = box27686_6_gram426_run0 :=
  box27686_6_gram426_run0_eq

def box27686_6_gram426 : Tree 12 := .close 20 0x931090a8918791a490a4a0949174a9839783a073807387a19871a341a94087a3a073a471a051a341
private theorem box27686_6_gram426_checked : box27686_6_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram425_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram426_run (by decide +kernel)

private def box27686_6_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram425_right.bind (run row27686Orientation.signs 17 0x874184a0a4908490819084a591748493a98397838573a073807387a1987187a3a341))).map Grid.toRows)
private def box27686_6_gram427_run0 : Option (Grid 12) := box27686_6_gram427_run0Rows.map Grid.ofRows
private theorem box27686_6_gram427_run0_eq : (box27686_6_gram425_right.bind (run row27686Orientation.signs 17 0x874184a0a4908490819084a591748493a98397838573a073807387a1987187a3a341)) = box27686_6_gram427_run0 := by decide +kernel

private theorem box27686_6_gram427_run : box27686_6_gram425_right.bind (run row27686Orientation.signs 17 0x874184a0a4908490819084a591748493a98397838573a073807387a1987187a3a341) = box27686_6_gram427_run0 :=
  box27686_6_gram427_run0_eq

def box27686_6_gram427 : Tree 12 := .close 17 0x874184a0a4908490819084a591748493a98397838573a073807387a1987187a3a341
private theorem box27686_6_gram427_checked : box27686_6_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram425_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram427_run (by decide +kernel)

def box27686_6_gram425 : Tree 12 := .split 12 0x91739740974191405041403143714351a941a47154717031 1 10 (87423006527693) box27686_6_gram426 box27686_6_gram427
private theorem box27686_6_gram425_checked : box27686_6_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram424_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram425_run box27686_6_gram425_left_eq box27686_6_gram425_right_eq box27686_6_gram426_checked box27686_6_gram427_checked

private def box27686_6_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram424_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_6_gram428_run0 : Option (Grid 12) := box27686_6_gram428_run0Rows.map Grid.ofRows
private theorem box27686_6_gram428_run0_eq : (box27686_6_gram424_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_6_gram428_run0 := by decide +kernel

private theorem box27686_6_gram428_run : box27686_6_gram424_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_6_gram428_run0 :=
  box27686_6_gram428_run0_eq

private def box27686_6_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram428_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram428_left : Option (Grid 12) := box27686_6_gram428_leftRows.map Grid.ofRows
private theorem box27686_6_gram428_left_eq : splitChild? row27686Orientation.signs box27686_6_gram428_run0 0 0 1 10 (87423006527693) false = box27686_6_gram428_left := by decide +kernel

private def box27686_6_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram428_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram428_right : Option (Grid 12) := box27686_6_gram428_rightRows.map Grid.ofRows
private theorem box27686_6_gram428_right_eq : splitChild? row27686Orientation.signs box27686_6_gram428_run0 0 0 1 10 (87423006527693) true = box27686_6_gram428_right := by decide +kernel

private def box27686_6_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram428_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_6_gram429_run0 : Option (Grid 12) := box27686_6_gram429_run0Rows.map Grid.ofRows
private theorem box27686_6_gram429_run0_eq : (box27686_6_gram428_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_6_gram429_run0 := by decide +kernel

private theorem box27686_6_gram429_run : box27686_6_gram428_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_6_gram429_run0 :=
  box27686_6_gram429_run0_eq

def box27686_6_gram429 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_6_gram429_checked : box27686_6_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram428_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram429_run (by decide +kernel)

private def box27686_6_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram428_right.bind (run row27686Orientation.signs 32 0x987197318190918091a8a1847184a97491748174a983978387a18091a4818471874197319031849081909180981091749783984084a58573807387a187a3a3414031849354714371437575a154a1a471a371))).map Grid.toRows)
private def box27686_6_gram430_run0 : Option (Grid 12) := box27686_6_gram430_run0Rows.map Grid.ofRows
private theorem box27686_6_gram430_run0_eq : (box27686_6_gram428_right.bind (run row27686Orientation.signs 32 0x987197318190918091a8a1847184a97491748174a983978387a18091a4818471874197319031849081909180981091749783984084a58573807387a187a3a3414031849354714371437575a154a1a471a371)) = box27686_6_gram430_run0 := by decide +kernel

private def box27686_6_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram430_run0.bind (run row27686Orientation.signs 9 0x987197318190918091a8a1847184a9749174))).map Grid.toRows)
private def box27686_6_gram430_run32 : Option (Grid 12) := box27686_6_gram430_run32Rows.map Grid.ofRows
private theorem box27686_6_gram430_run32_eq : (box27686_6_gram430_run0.bind (run row27686Orientation.signs 9 0x987197318190918091a8a1847184a9749174)) = box27686_6_gram430_run32 := by decide +kernel

private theorem box27686_6_gram430_run : box27686_6_gram428_right.bind (run row27686Orientation.signs 41 0x987197318190918091a8a1847184a97491748174a983978387a18091a4818471874197319031849081909180981091749783984084a58573807387a187a3a3414031849354714371437575a154a1a471a371) = box27686_6_gram430_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x987197318190918091a8a1847184a97491748174a983978387a18091a4818471874197319031849081909180981091749783984084a58573807387a187a3a3414031849354714371437575a154a1a471a371 box27686_6_gram430_run0_eq (box27686_6_gram430_run32_eq)

def box27686_6_gram430 : Tree 12 := .close 41 0x987197318190918091a8a1847184a97491748174a983978387a18091a4818471874197319031849081909180981091749783984084a58573807387a187a3a3414031849354714371437575a154a1a471a371
private theorem box27686_6_gram430_checked : box27686_6_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram428_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram430_run (by decide +kernel)

def box27686_6_gram428 : Tree 12 := .split 2 0x84717031 1 10 (87423006527693) box27686_6_gram429 box27686_6_gram430
private theorem box27686_6_gram428_checked : box27686_6_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram424_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram428_run box27686_6_gram428_left_eq box27686_6_gram428_right_eq box27686_6_gram429_checked box27686_6_gram430_checked

def box27686_6_gram424 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram425 box27686_6_gram428
private theorem box27686_6_gram424_checked : box27686_6_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram416_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram424_run box27686_6_gram424_left_eq box27686_6_gram424_right_eq box27686_6_gram425_checked box27686_6_gram428_checked

def box27686_6_gram416 : Tree 12 := .split 1 0x75a1 3 7 (36010033564924) box27686_6_gram417 box27686_6_gram424
private theorem box27686_6_gram416_checked : box27686_6_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram402_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram416_run box27686_6_gram416_left_eq box27686_6_gram416_right_eq box27686_6_gram417_checked box27686_6_gram424_checked

def box27686_6_gram402 : Tree 12 := .split 0 0x0 1 10 (63891426070676) box27686_6_gram403 box27686_6_gram416
theorem box27686_6_gram402_checked : box27686_6_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram401_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram402_run box27686_6_gram402_left_eq box27686_6_gram402_right_eq box27686_6_gram403_checked box27686_6_gram416_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
