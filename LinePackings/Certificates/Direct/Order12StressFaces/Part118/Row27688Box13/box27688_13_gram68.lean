module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

/-! # Gram checks for row 27688 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram16_right.bind (run row27688Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27688_13_gram68_run0 : Option (Grid 12) := box27688_13_gram68_run0Rows.map Grid.ofRows
private theorem box27688_13_gram68_run0_eq : (box27688_13_gram16_right.bind (run row27688Orientation.signs 1 0xa387)) = box27688_13_gram68_run0 := by decide +kernel

private theorem box27688_13_gram68_run : box27688_13_gram16_right.bind (run row27688Orientation.signs 1 0xa387) = box27688_13_gram68_run0 :=
  box27688_13_gram68_run0_eq

private def box27688_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram68_run0 0 0 1 7 (-93328210768595) false).map Grid.toRows)
private def box27688_13_gram68_left : Option (Grid 12) := box27688_13_gram68_leftRows.map Grid.ofRows
private theorem box27688_13_gram68_left_eq : splitChild? row27688Orientation.signs box27688_13_gram68_run0 0 0 1 7 (-93328210768595) false = box27688_13_gram68_left := by decide +kernel

private def box27688_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram68_run0 0 0 1 7 (-93328210768595) true).map Grid.toRows)
private def box27688_13_gram68_right : Option (Grid 12) := box27688_13_gram68_rightRows.map Grid.ofRows
private theorem box27688_13_gram68_right_eq : splitChild? row27688Orientation.signs box27688_13_gram68_run0 0 0 1 7 (-93328210768595) true = box27688_13_gram68_right := by decide +kernel

private def box27688_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram68_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531))).map Grid.toRows)
private def box27688_13_gram69_run0 : Option (Grid 12) := box27688_13_gram69_run0Rows.map Grid.ofRows
private theorem box27688_13_gram69_run0_eq : (box27688_13_gram68_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531)) = box27688_13_gram69_run0 := by decide +kernel

private theorem box27688_13_gram69_run : box27688_13_gram68_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531) = box27688_13_gram69_run0 :=
  box27688_13_gram69_run0_eq

def box27688_13_gram69 : Tree 12 := .close 9 0x73a575a375212130321052a3217332717531
private theorem box27688_13_gram69_checked : box27688_13_gram69.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram69_run (by decide +kernel)

private def box27688_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram68_right.bind (run row27688Orientation.signs 23 0xa387738575a385735371a387738575a385735371a3877385857373857583b5a753877385508475a3807375417031))).map Grid.toRows)
private def box27688_13_gram70_run0 : Option (Grid 12) := box27688_13_gram70_run0Rows.map Grid.ofRows
private theorem box27688_13_gram70_run0_eq : (box27688_13_gram68_right.bind (run row27688Orientation.signs 23 0xa387738575a385735371a387738575a385735371a3877385857373857583b5a753877385508475a3807375417031)) = box27688_13_gram70_run0 := by decide +kernel

private theorem box27688_13_gram70_run : box27688_13_gram68_right.bind (run row27688Orientation.signs 23 0xa387738575a385735371a387738575a385735371a3877385857373857583b5a753877385508475a3807375417031) = box27688_13_gram70_run0 :=
  box27688_13_gram70_run0_eq

private def box27688_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram70_run0 0 0 1 7 (-82387224324217) false).map Grid.toRows)
private def box27688_13_gram70_left : Option (Grid 12) := box27688_13_gram70_leftRows.map Grid.ofRows
private theorem box27688_13_gram70_left_eq : splitChild? row27688Orientation.signs box27688_13_gram70_run0 0 0 1 7 (-82387224324217) false = box27688_13_gram70_left := by decide +kernel

private def box27688_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram70_run0 0 0 1 7 (-82387224324217) true).map Grid.toRows)
private def box27688_13_gram70_right : Option (Grid 12) := box27688_13_gram70_rightRows.map Grid.ofRows
private theorem box27688_13_gram70_right_eq : splitChild? row27688Orientation.signs box27688_13_gram70_run0 0 0 1 7 (-82387224324217) true = box27688_13_gram70_right := by decide +kernel

private def box27688_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram70_left.bind (run row27688Orientation.signs 22 0x52b6b265b5a3b2735273537173513270b3a7a387b3a57385a37575a385735371327173517051753170315031))).map Grid.toRows)
private def box27688_13_gram71_run0 : Option (Grid 12) := box27688_13_gram71_run0Rows.map Grid.ofRows
private theorem box27688_13_gram71_run0_eq : (box27688_13_gram70_left.bind (run row27688Orientation.signs 22 0x52b6b265b5a3b2735273537173513270b3a7a387b3a57385a37575a385735371327173517051753170315031)) = box27688_13_gram71_run0 := by decide +kernel

private theorem box27688_13_gram71_run : box27688_13_gram70_left.bind (run row27688Orientation.signs 22 0x52b6b265b5a3b2735273537173513270b3a7a387b3a57385a37575a385735371327173517051753170315031) = box27688_13_gram71_run0 :=
  box27688_13_gram71_run0_eq

def box27688_13_gram71 : Tree 12 := .close 22 0x52b6b265b5a3b2735273537173513270b3a7a387b3a57385a37575a385735371327173517051753170315031
private theorem box27688_13_gram71_checked : box27688_13_gram71.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram70_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram71_run (by decide +kernel)

private def box27688_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram70_right.bind (run row27688Orientation.signs 32 0xb3a7a387b3a57385b7a375a385735371705170315031a387b3a57385b5a375a385735371b3a7a387b3a5738575a385735371a387738575a385735371a387738575a385735371a387738575a385735371a387738575a38573537175a3))).map Grid.toRows)
private def box27688_13_gram72_run0 : Option (Grid 12) := box27688_13_gram72_run0Rows.map Grid.ofRows
private theorem box27688_13_gram72_run0_eq : (box27688_13_gram70_right.bind (run row27688Orientation.signs 32 0xb3a7a387b3a57385b7a375a385735371705170315031a387b3a57385b5a375a385735371b3a7a387b3a5738575a385735371a387738575a385735371a387738575a385735371a387738575a385735371a387738575a38573537175a3)) = box27688_13_gram72_run0 := by decide +kernel

private def box27688_13_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram72_run0.bind (run row27688Orientation.signs 14 0xb3a7a387b3a57385b7a375a385735371705170315031a387b3a57385))).map Grid.toRows)
private def box27688_13_gram72_run32 : Option (Grid 12) := box27688_13_gram72_run32Rows.map Grid.ofRows
private theorem box27688_13_gram72_run32_eq : (box27688_13_gram72_run0.bind (run row27688Orientation.signs 14 0xb3a7a387b3a57385b7a375a385735371705170315031a387b3a57385)) = box27688_13_gram72_run32 := by decide +kernel

private theorem box27688_13_gram72_run : box27688_13_gram70_right.bind (run row27688Orientation.signs 46 0xb3a7a387b3a57385b7a375a385735371705170315031a387b3a57385b5a375a385735371b3a7a387b3a5738575a385735371a387738575a385735371a387738575a385735371a387738575a385735371a387738575a38573537175a3) = box27688_13_gram72_run32 :=
  run_from_eq row27688Orientation.signs 32 14 0xb3a7a387b3a57385b7a375a385735371705170315031a387b3a57385b5a375a385735371b3a7a387b3a5738575a385735371a387738575a385735371a387738575a385735371a387738575a385735371a387738575a38573537175a3 box27688_13_gram72_run0_eq (box27688_13_gram72_run32_eq)

private def box27688_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram72_run32 0 0 3 7 (75492603034084) false).map Grid.toRows)
private def box27688_13_gram72_left : Option (Grid 12) := box27688_13_gram72_leftRows.map Grid.ofRows
private theorem box27688_13_gram72_left_eq : splitChild? row27688Orientation.signs box27688_13_gram72_run32 0 0 3 7 (75492603034084) false = box27688_13_gram72_left := by decide +kernel

private def box27688_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram72_run32 0 0 3 7 (75492603034084) true).map Grid.toRows)
private def box27688_13_gram72_right : Option (Grid 12) := box27688_13_gram72_rightRows.map Grid.ofRows
private theorem box27688_13_gram72_right_eq : splitChild? row27688Orientation.signs box27688_13_gram72_run32 0 0 3 7 (75492603034084) true = box27688_13_gram72_right := by decide +kernel

private def box27688_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram72_left.bind (run row27688Orientation.signs 17 0x758385727532537182513270215052b6b5a375a3b273827352738173537170313270))).map Grid.toRows)
private def box27688_13_gram73_run0 : Option (Grid 12) := box27688_13_gram73_run0Rows.map Grid.ofRows
private theorem box27688_13_gram73_run0_eq : (box27688_13_gram72_left.bind (run row27688Orientation.signs 17 0x758385727532537182513270215052b6b5a375a3b273827352738173537170313270)) = box27688_13_gram73_run0 := by decide +kernel

private theorem box27688_13_gram73_run : box27688_13_gram72_left.bind (run row27688Orientation.signs 17 0x758385727532537182513270215052b6b5a375a3b273827352738173537170313270) = box27688_13_gram73_run0 :=
  box27688_13_gram73_run0_eq

def box27688_13_gram73 : Tree 12 := .close 17 0x758385727532537182513270215052b6b5a375a3b273827352738173537170313270
private theorem box27688_13_gram73_checked : box27688_13_gram73.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram73_run (by decide +kernel)

private def box27688_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram72_right.bind (run row27688Orientation.signs 17 0x75323251218032705387528752b67385b5a375838573b27382738073537170313270))).map Grid.toRows)
private def box27688_13_gram74_run0 : Option (Grid 12) := box27688_13_gram74_run0Rows.map Grid.ofRows
private theorem box27688_13_gram74_run0_eq : (box27688_13_gram72_right.bind (run row27688Orientation.signs 17 0x75323251218032705387528752b67385b5a375838573b27382738073537170313270)) = box27688_13_gram74_run0 := by decide +kernel

private theorem box27688_13_gram74_run : box27688_13_gram72_right.bind (run row27688Orientation.signs 17 0x75323251218032705387528752b67385b5a375838573b27382738073537170313270) = box27688_13_gram74_run0 :=
  box27688_13_gram74_run0_eq

def box27688_13_gram74 : Tree 12 := .close 17 0x75323251218032705387528752b67385b5a375838573b27382738073537170313270
private theorem box27688_13_gram74_checked : box27688_13_gram74.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram74_run (by decide +kernel)

def box27688_13_gram72 : Tree 12 := .split 46 0xb3a7a387b3a57385b7a375a385735371705170315031a387b3a57385b5a375a385735371b3a7a387b3a5738575a385735371a387738575a385735371a387738575a385735371a387738575a385735371a387738575a38573537175a3 3 7 (75492603034084) box27688_13_gram73 box27688_13_gram74
private theorem box27688_13_gram72_checked : box27688_13_gram72.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram72_run box27688_13_gram72_left_eq box27688_13_gram72_right_eq box27688_13_gram73_checked box27688_13_gram74_checked

def box27688_13_gram70 : Tree 12 := .split 23 0xa387738575a385735371a387738575a385735371a3877385857373857583b5a753877385508475a3807375417031 1 7 (-82387224324217) box27688_13_gram71 box27688_13_gram72
private theorem box27688_13_gram70_checked : box27688_13_gram70.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram68_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram70_run box27688_13_gram70_left_eq box27688_13_gram70_right_eq box27688_13_gram71_checked box27688_13_gram72_checked

def box27688_13_gram68 : Tree 12 := .split 1 0xa387 1 7 (-93328210768595) box27688_13_gram69 box27688_13_gram70
theorem box27688_13_gram68_checked : box27688_13_gram68.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram68_run box27688_13_gram68_left_eq box27688_13_gram68_right_eq box27688_13_gram69_checked box27688_13_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
