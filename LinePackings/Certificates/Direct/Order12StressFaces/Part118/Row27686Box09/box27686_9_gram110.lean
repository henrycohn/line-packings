module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram109_left.bind (run row27686Orientation.signs 6 0xa941a341321021a7a4717041))).map Grid.toRows)
private def box27686_9_gram110_run0 : Option (Grid 12) := box27686_9_gram110_run0Rows.map Grid.ofRows
private theorem box27686_9_gram110_run0_eq : (box27686_9_gram109_left.bind (run row27686Orientation.signs 6 0xa941a341321021a7a4717041)) = box27686_9_gram110_run0 := by decide +kernel

private theorem box27686_9_gram110_run : box27686_9_gram109_left.bind (run row27686Orientation.signs 6 0xa941a341321021a7a4717041) = box27686_9_gram110_run0 :=
  box27686_9_gram110_run0_eq

private def box27686_9_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram110_run0 0 0 3 7 (-11003575320874) false).map Grid.toRows)
private def box27686_9_gram110_left : Option (Grid 12) := box27686_9_gram110_leftRows.map Grid.ofRows
private theorem box27686_9_gram110_left_eq : splitChild? row27686Orientation.signs box27686_9_gram110_run0 0 0 3 7 (-11003575320874) false = box27686_9_gram110_left := by decide +kernel

private def box27686_9_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram110_run0 0 0 3 7 (-11003575320874) true).map Grid.toRows)
private def box27686_9_gram110_right : Option (Grid 12) := box27686_9_gram110_rightRows.map Grid.ofRows
private theorem box27686_9_gram110_right_eq : splitChild? row27686Orientation.signs box27686_9_gram110_run0 0 0 3 7 (-11003575320874) true = box27686_9_gram110_right := by decide +kernel

private def box27686_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram110_left.bind (run row27686Orientation.signs 3 0x437097407130))).map Grid.toRows)
private def box27686_9_gram111_run0 : Option (Grid 12) := box27686_9_gram111_run0Rows.map Grid.ofRows
private theorem box27686_9_gram111_run0_eq : (box27686_9_gram110_left.bind (run row27686Orientation.signs 3 0x437097407130)) = box27686_9_gram111_run0 := by decide +kernel

private theorem box27686_9_gram111_run : box27686_9_gram110_left.bind (run row27686Orientation.signs 3 0x437097407130) = box27686_9_gram111_run0 :=
  box27686_9_gram111_run0_eq

private def box27686_9_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram111_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram111_left : Option (Grid 12) := box27686_9_gram111_leftRows.map Grid.ofRows
private theorem box27686_9_gram111_left_eq : splitChild? row27686Orientation.signs box27686_9_gram111_run0 0 0 1 10 (135438415910916) false = box27686_9_gram111_left := by decide +kernel

private def box27686_9_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram111_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram111_right : Option (Grid 12) := box27686_9_gram111_rightRows.map Grid.ofRows
private theorem box27686_9_gram111_right_eq : splitChild? row27686Orientation.signs box27686_9_gram111_run0 0 0 1 10 (135438415910916) true = box27686_9_gram111_right := by decide +kernel

private def box27686_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram111_left.bind (run row27686Orientation.signs 6 0xa051a041504154a1a471a341))).map Grid.toRows)
private def box27686_9_gram112_run0 : Option (Grid 12) := box27686_9_gram112_run0Rows.map Grid.ofRows
private theorem box27686_9_gram112_run0_eq : (box27686_9_gram111_left.bind (run row27686Orientation.signs 6 0xa051a041504154a1a471a341)) = box27686_9_gram112_run0 := by decide +kernel

private theorem box27686_9_gram112_run : box27686_9_gram111_left.bind (run row27686Orientation.signs 6 0xa051a041504154a1a471a341) = box27686_9_gram112_run0 :=
  box27686_9_gram112_run0_eq

private def box27686_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram112_run0 0 0 1 7 (-176631449807921) false).map Grid.toRows)
private def box27686_9_gram112_left : Option (Grid 12) := box27686_9_gram112_leftRows.map Grid.ofRows
private theorem box27686_9_gram112_left_eq : splitChild? row27686Orientation.signs box27686_9_gram112_run0 0 0 1 7 (-176631449807921) false = box27686_9_gram112_left := by decide +kernel

private def box27686_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram112_run0 0 0 1 7 (-176631449807921) true).map Grid.toRows)
private def box27686_9_gram112_right : Option (Grid 12) := box27686_9_gram112_rightRows.map Grid.ofRows
private theorem box27686_9_gram112_right_eq : splitChild? row27686Orientation.signs box27686_9_gram112_run0 0 0 1 7 (-176631449807921) true = box27686_9_gram112_right := by decide +kernel

private def box27686_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram112_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_9_gram113_run0 : Option (Grid 12) := box27686_9_gram113_run0Rows.map Grid.ofRows
private theorem box27686_9_gram113_run0_eq : (box27686_9_gram112_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_9_gram113_run0 := by decide +kernel

private theorem box27686_9_gram113_run : box27686_9_gram112_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_9_gram113_run0 :=
  box27686_9_gram113_run0_eq

def box27686_9_gram113 : Tree 12 := .close 1 0x3071
private theorem box27686_9_gram113_checked : box27686_9_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram112_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram113_run (by decide +kernel)

private def box27686_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram112_right.bind (run row27686Orientation.signs 19 0xa983a341a490987087a380a3a983a341a0419870a940974087a380a39073a471a37143717031))).map Grid.toRows)
private def box27686_9_gram114_run0 : Option (Grid 12) := box27686_9_gram114_run0Rows.map Grid.ofRows
private theorem box27686_9_gram114_run0_eq : (box27686_9_gram112_right.bind (run row27686Orientation.signs 19 0xa983a341a490987087a380a3a983a341a0419870a940974087a380a39073a471a37143717031)) = box27686_9_gram114_run0 := by decide +kernel

private theorem box27686_9_gram114_run : box27686_9_gram112_right.bind (run row27686Orientation.signs 19 0xa983a341a490987087a380a3a983a341a0419870a940974087a380a39073a471a37143717031) = box27686_9_gram114_run0 :=
  box27686_9_gram114_run0_eq

def box27686_9_gram114 : Tree 12 := .close 19 0xa983a341a490987087a380a3a983a341a0419870a940974087a380a39073a471a37143717031
private theorem box27686_9_gram114_checked : box27686_9_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram112_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram114_run (by decide +kernel)

def box27686_9_gram112 : Tree 12 := .split 6 0xa051a041504154a1a471a341 1 7 (-176631449807921) box27686_9_gram113 box27686_9_gram114
private theorem box27686_9_gram112_checked : box27686_9_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram111_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram112_run box27686_9_gram112_left_eq box27686_9_gram112_right_eq box27686_9_gram113_checked box27686_9_gram114_checked

private def box27686_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram111_right.bind (run row27686Orientation.signs 9 0x87a380a3a341a041a051507375a1a471a451))).map Grid.toRows)
private def box27686_9_gram115_run0 : Option (Grid 12) := box27686_9_gram115_run0Rows.map Grid.ofRows
private theorem box27686_9_gram115_run0_eq : (box27686_9_gram111_right.bind (run row27686Orientation.signs 9 0x87a380a3a341a041a051507375a1a471a451)) = box27686_9_gram115_run0 := by decide +kernel

private theorem box27686_9_gram115_run : box27686_9_gram111_right.bind (run row27686Orientation.signs 9 0x87a380a3a341a041a051507375a1a471a451) = box27686_9_gram115_run0 :=
  box27686_9_gram115_run0_eq

private def box27686_9_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram115_run0 0 0 1 7 (-176631449807921) false).map Grid.toRows)
private def box27686_9_gram115_left : Option (Grid 12) := box27686_9_gram115_leftRows.map Grid.ofRows
private theorem box27686_9_gram115_left_eq : splitChild? row27686Orientation.signs box27686_9_gram115_run0 0 0 1 7 (-176631449807921) false = box27686_9_gram115_left := by decide +kernel

private def box27686_9_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram115_run0 0 0 1 7 (-176631449807921) true).map Grid.toRows)
private def box27686_9_gram115_right : Option (Grid 12) := box27686_9_gram115_rightRows.map Grid.ofRows
private theorem box27686_9_gram115_right_eq : splitChild? row27686Orientation.signs box27686_9_gram115_run0 0 0 1 7 (-176631449807921) true = box27686_9_gram115_right := by decide +kernel

private def box27686_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram115_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_9_gram116_run0 : Option (Grid 12) := box27686_9_gram116_run0Rows.map Grid.ofRows
private theorem box27686_9_gram116_run0_eq : (box27686_9_gram115_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_9_gram116_run0 := by decide +kernel

private theorem box27686_9_gram116_run : box27686_9_gram115_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_9_gram116_run0 :=
  box27686_9_gram116_run0_eq

def box27686_9_gram116 : Tree 12 := .close 1 0x3071
private theorem box27686_9_gram116_checked : box27686_9_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram115_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram116_run (by decide +kernel)

private def box27686_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram115_right.bind (run row27686Orientation.signs 27 0xa097a983a0839073a370974073a88793a35170319870974073a880a7879353717031974073a88793403198709740907375a143717031))).map Grid.toRows)
private def box27686_9_gram117_run0 : Option (Grid 12) := box27686_9_gram117_run0Rows.map Grid.ofRows
private theorem box27686_9_gram117_run0_eq : (box27686_9_gram115_right.bind (run row27686Orientation.signs 27 0xa097a983a0839073a370974073a88793a35170319870974073a880a7879353717031974073a88793403198709740907375a143717031)) = box27686_9_gram117_run0 := by decide +kernel

private theorem box27686_9_gram117_run : box27686_9_gram115_right.bind (run row27686Orientation.signs 27 0xa097a983a0839073a370974073a88793a35170319870974073a880a7879353717031974073a88793403198709740907375a143717031) = box27686_9_gram117_run0 :=
  box27686_9_gram117_run0_eq

def box27686_9_gram117 : Tree 12 := .close 27 0xa097a983a0839073a370974073a88793a35170319870974073a880a7879353717031974073a88793403198709740907375a143717031
private theorem box27686_9_gram117_checked : box27686_9_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram115_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram117_run (by decide +kernel)

def box27686_9_gram115 : Tree 12 := .split 9 0x87a380a3a341a041a051507375a1a471a451 1 7 (-176631449807921) box27686_9_gram116 box27686_9_gram117
private theorem box27686_9_gram115_checked : box27686_9_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram111_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram115_run box27686_9_gram115_left_eq box27686_9_gram115_right_eq box27686_9_gram116_checked box27686_9_gram117_checked

def box27686_9_gram111 : Tree 12 := .split 3 0x437097407130 1 10 (135438415910916) box27686_9_gram112 box27686_9_gram115
private theorem box27686_9_gram111_checked : box27686_9_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram110_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram111_run box27686_9_gram111_left_eq box27686_9_gram111_right_eq box27686_9_gram112_checked box27686_9_gram115_checked

private def box27686_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram110_right.bind (run row27686Orientation.signs 32 0x327173a8879373219870a3709740321080a787a380a38793a07390737031a32173219870a370974071302130321087a380a38093a273a07390737031a3217321a3709740713021303210a273907370317321a3709740713021303210a05170317130213032102173507375a1327170317130))).map Grid.toRows)
private def box27686_9_gram118_run0 : Option (Grid 12) := box27686_9_gram118_run0Rows.map Grid.ofRows
private theorem box27686_9_gram118_run0_eq : (box27686_9_gram110_right.bind (run row27686Orientation.signs 32 0x327173a8879373219870a3709740321080a787a380a38793a07390737031a32173219870a370974071302130321087a380a38093a273a07390737031a3217321a3709740713021303210a273907370317321a3709740713021303210a05170317130213032102173507375a1327170317130)) = box27686_9_gram118_run0 := by decide +kernel

private def box27686_9_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram118_run0.bind (run row27686Orientation.signs 25 0x327173a8879373219870a3709740321080a787a380a38793a07390737031a32173219870a370974071302130321087a380a3))).map Grid.toRows)
private def box27686_9_gram118_run32 : Option (Grid 12) := box27686_9_gram118_run32Rows.map Grid.ofRows
private theorem box27686_9_gram118_run32_eq : (box27686_9_gram118_run0.bind (run row27686Orientation.signs 25 0x327173a8879373219870a3709740321080a787a380a38793a07390737031a32173219870a370974071302130321087a380a3)) = box27686_9_gram118_run32 := by decide +kernel

private theorem box27686_9_gram118_run : box27686_9_gram110_right.bind (run row27686Orientation.signs 57 0x327173a8879373219870a3709740321080a787a380a38793a07390737031a32173219870a370974071302130321087a380a38093a273a07390737031a3217321a3709740713021303210a273907370317321a3709740713021303210a05170317130213032102173507375a1327170317130) = box27686_9_gram118_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x327173a8879373219870a3709740321080a787a380a38793a07390737031a32173219870a370974071302130321087a380a38093a273a07390737031a3217321a3709740713021303210a273907370317321a3709740713021303210a05170317130213032102173507375a1327170317130 box27686_9_gram118_run0_eq (box27686_9_gram118_run32_eq)

def box27686_9_gram118 : Tree 12 := .close 57 0x327173a8879373219870a3709740321080a787a380a38793a07390737031a32173219870a370974071302130321087a380a38093a273a07390737031a3217321a3709740713021303210a273907370317321a3709740713021303210a05170317130213032102173507375a1327170317130
private theorem box27686_9_gram118_checked : box27686_9_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram118_run (by decide +kernel)

def box27686_9_gram110 : Tree 12 := .split 6 0xa941a341321021a7a4717041 3 7 (-11003575320874) box27686_9_gram111 box27686_9_gram118
theorem box27686_9_gram110_checked : box27686_9_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram109_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram110_run box27686_9_gram110_left_eq box27686_9_gram110_right_eq box27686_9_gram111_checked box27686_9_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
