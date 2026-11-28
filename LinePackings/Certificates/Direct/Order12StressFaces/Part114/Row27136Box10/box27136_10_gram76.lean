module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.Bounds

/-! # Gram checks for row 27136 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram22_right.bind (run row27136Orientation.signs 19 0x9276769221809271827121308073904380439781327073407140743071303287937484737043))).map Grid.toRows)
private def box27136_10_gram76_run0 : Option (Grid 12) := box27136_10_gram76_run0Rows.map Grid.ofRows
private theorem box27136_10_gram76_run0_eq : (box27136_10_gram22_right.bind (run row27136Orientation.signs 19 0x9276769221809271827121308073904380439781327073407140743071303287937484737043)) = box27136_10_gram76_run0 := by decide +kernel

private theorem box27136_10_gram76_run : box27136_10_gram22_right.bind (run row27136Orientation.signs 19 0x9276769221809271827121308073904380439781327073407140743071303287937484737043) = box27136_10_gram76_run0 :=
  box27136_10_gram76_run0_eq

private def box27136_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram76_run0 0 0 4 7 (-44534524471341) false).map Grid.toRows)
private def box27136_10_gram76_left : Option (Grid 12) := box27136_10_gram76_leftRows.map Grid.ofRows
private theorem box27136_10_gram76_left_eq : splitChild? row27136Orientation.signs box27136_10_gram76_run0 0 0 4 7 (-44534524471341) false = box27136_10_gram76_left := by decide +kernel

private def box27136_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram76_run0 0 0 4 7 (-44534524471341) true).map Grid.toRows)
private def box27136_10_gram76_right : Option (Grid 12) := box27136_10_gram76_rightRows.map Grid.ofRows
private theorem box27136_10_gram76_right_eq : splitChild? row27136Orientation.signs box27136_10_gram76_run0 0 0 4 7 (-44534524471341) true = box27136_10_gram76_right := by decide +kernel

private def box27136_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram76_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_10_gram77_run0 : Option (Grid 12) := box27136_10_gram77_run0Rows.map Grid.ofRows
private theorem box27136_10_gram77_run0_eq : (box27136_10_gram76_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_10_gram77_run0 := by decide +kernel

private theorem box27136_10_gram77_run : box27136_10_gram76_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_10_gram77_run0 :=
  box27136_10_gram77_run0_eq

def box27136_10_gram77 : Tree 12 := .close 1 0x7043
private theorem box27136_10_gram77_checked : box27136_10_gram77.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram77_run (by decide +kernel)

private def box27136_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram76_right.bind (run row27136Orientation.signs 32 0x60747064607270626490764060746072906264907640649792766074607290627640649792766074607276406497607476926072978192716497927691747692978192717140))).map Grid.toRows)
private def box27136_10_gram78_run0 : Option (Grid 12) := box27136_10_gram78_run0Rows.map Grid.ofRows
private theorem box27136_10_gram78_run0_eq : (box27136_10_gram76_right.bind (run row27136Orientation.signs 32 0x60747064607270626490764060746072906264907640649792766074607290627640649792766074607276406497607476926072978192716497927691747692978192717140)) = box27136_10_gram78_run0 := by decide +kernel

private def box27136_10_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram78_run0.bind (run row27136Orientation.signs 3 0x607470646072))).map Grid.toRows)
private def box27136_10_gram78_run32 : Option (Grid 12) := box27136_10_gram78_run32Rows.map Grid.ofRows
private theorem box27136_10_gram78_run32_eq : (box27136_10_gram78_run0.bind (run row27136Orientation.signs 3 0x607470646072)) = box27136_10_gram78_run32 := by decide +kernel

private theorem box27136_10_gram78_run : box27136_10_gram76_right.bind (run row27136Orientation.signs 35 0x60747064607270626490764060746072906264907640649792766074607290627640649792766074607276406497607476926072978192716497927691747692978192717140) = box27136_10_gram78_run32 :=
  run_from_eq row27136Orientation.signs 32 3 0x60747064607270626490764060746072906264907640649792766074607290627640649792766074607276406497607476926072978192716497927691747692978192717140 box27136_10_gram78_run0_eq (box27136_10_gram78_run32_eq)

def box27136_10_gram78 : Tree 12 := .close 35 0x60747064607270626490764060746072906264907640649792766074607290627640649792766074607276406497607476926072978192716497927691747692978192717140
private theorem box27136_10_gram78_checked : box27136_10_gram78.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram78_run (by decide +kernel)

def box27136_10_gram76 : Tree 12 := .split 19 0x9276769221809271827121308073904380439781327073407140743071303287937484737043 4 7 (-44534524471341) box27136_10_gram77 box27136_10_gram78
theorem box27136_10_gram76_checked : box27136_10_gram76.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram76_run box27136_10_gram76_left_eq box27136_10_gram76_right_eq box27136_10_gram77_checked box27136_10_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
