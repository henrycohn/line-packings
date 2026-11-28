module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram2_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7))).map Grid.toRows)
private def box30328_18_gram52_run0 : Option (Grid 12) := box30328_18_gram52_run0Rows.map Grid.ofRows
private theorem box30328_18_gram52_run0_eq : (box30328_18_gram2_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7)) = box30328_18_gram52_run0 := by decide +kernel

private theorem box30328_18_gram52_run : box30328_18_gram2_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7) = box30328_18_gram52_run0 :=
  box30328_18_gram52_run0_eq

private def box30328_18_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram52_run0 0 0 0 5 (69312436210029) false).map Grid.toRows)
private def box30328_18_gram52_left : Option (Grid 12) := box30328_18_gram52_leftRows.map Grid.ofRows
private theorem box30328_18_gram52_left_eq : splitChild? row30328Orientation.signs box30328_18_gram52_run0 0 0 0 5 (69312436210029) false = box30328_18_gram52_left := by decide +kernel

private def box30328_18_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram52_run0 0 0 0 5 (69312436210029) true).map Grid.toRows)
private def box30328_18_gram52_right : Option (Grid 12) := box30328_18_gram52_rightRows.map Grid.ofRows
private theorem box30328_18_gram52_right_eq : splitChild? row30328Orientation.signs box30328_18_gram52_run0 0 0 0 5 (69312436210029) true = box30328_18_gram52_right := by decide +kernel

private def box30328_18_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram52_left.bind (run row30328Orientation.signs 7 0x6570765065206075605250212150))).map Grid.toRows)
private def box30328_18_gram53_run0 : Option (Grid 12) := box30328_18_gram53_run0Rows.map Grid.ofRows
private theorem box30328_18_gram53_run0_eq : (box30328_18_gram52_left.bind (run row30328Orientation.signs 7 0x6570765065206075605250212150)) = box30328_18_gram53_run0 := by decide +kernel

private theorem box30328_18_gram53_run : box30328_18_gram52_left.bind (run row30328Orientation.signs 7 0x6570765065206075605250212150) = box30328_18_gram53_run0 :=
  box30328_18_gram53_run0_eq

def box30328_18_gram53 : Tree 12 := .close 7 0x6570765065206075605250212150
private theorem box30328_18_gram53_checked : box30328_18_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram52_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram53_run (by decide +kernel)

private def box30328_18_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram52_right.bind (run row30328Orientation.signs 21 0xb65265707560765065205076607570656052652065b76075756076506520607565206075652060756052))).map Grid.toRows)
private def box30328_18_gram54_run0 : Option (Grid 12) := box30328_18_gram54_run0Rows.map Grid.ofRows
private theorem box30328_18_gram54_run0_eq : (box30328_18_gram52_right.bind (run row30328Orientation.signs 21 0xb65265707560765065205076607570656052652065b76075756076506520607565206075652060756052)) = box30328_18_gram54_run0 := by decide +kernel

private theorem box30328_18_gram54_run : box30328_18_gram52_right.bind (run row30328Orientation.signs 21 0xb65265707560765065205076607570656052652065b76075756076506520607565206075652060756052) = box30328_18_gram54_run0 :=
  box30328_18_gram54_run0_eq

def box30328_18_gram54 : Tree 12 := .close 21 0xb65265707560765065205076607570656052652065b76075756076506520607565206075652060756052
private theorem box30328_18_gram54_checked : box30328_18_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram52_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram54_run (by decide +kernel)

def box30328_18_gram52 : Tree 12 := .split 4 0x65b775a665b765a7 0 5 (69312436210029) box30328_18_gram53 box30328_18_gram54
theorem box30328_18_gram52_checked : box30328_18_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram52_run box30328_18_gram52_left_eq box30328_18_gram52_right_eq box30328_18_gram53_checked box30328_18_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
