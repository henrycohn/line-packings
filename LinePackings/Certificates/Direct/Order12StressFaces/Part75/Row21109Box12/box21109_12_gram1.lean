module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12.Bounds

/-! # Gram checks for row 21109 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram0_left.bind (run row21109Orientation.signs 12 0x2153904191302130321070b990b7b08770542153b0729072))).map Grid.toRows)
private def box21109_12_gram1_run0 : Option (Grid 12) := box21109_12_gram1_run0Rows.map Grid.ofRows
private theorem box21109_12_gram1_run0_eq : (box21109_12_gram0_left.bind (run row21109Orientation.signs 12 0x2153904191302130321070b990b7b08770542153b0729072)) = box21109_12_gram1_run0 := by decide +kernel

private theorem box21109_12_gram1_run : box21109_12_gram0_left.bind (run row21109Orientation.signs 12 0x2153904191302130321070b990b7b08770542153b0729072) = box21109_12_gram1_run0 :=
  box21109_12_gram1_run0_eq

private def box21109_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram1_run0 0 0 1 2 (88202709898219) false).map Grid.toRows)
private def box21109_12_gram1_left : Option (Grid 12) := box21109_12_gram1_leftRows.map Grid.ofRows
private theorem box21109_12_gram1_left_eq : splitChild? row21109Orientation.signs box21109_12_gram1_run0 0 0 1 2 (88202709898219) false = box21109_12_gram1_left := by decide +kernel

private def box21109_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram1_run0 0 0 1 2 (88202709898219) true).map Grid.toRows)
private def box21109_12_gram1_right : Option (Grid 12) := box21109_12_gram1_rightRows.map Grid.ofRows
private theorem box21109_12_gram1_right_eq : splitChild? row21109Orientation.signs box21109_12_gram1_run0 0 0 1 2 (88202709898219) true = box21109_12_gram1_right := by decide +kernel

private def box21109_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram1_left.bind (run row21109Orientation.signs 21 0x937073203210738521757094907474537452715253414231547075405410738521537032325153215021))).map Grid.toRows)
private def box21109_12_gram2_run0 : Option (Grid 12) := box21109_12_gram2_run0Rows.map Grid.ofRows
private theorem box21109_12_gram2_run0_eq : (box21109_12_gram1_left.bind (run row21109Orientation.signs 21 0x937073203210738521757094907474537452715253414231547075405410738521537032325153215021)) = box21109_12_gram2_run0 := by decide +kernel

private theorem box21109_12_gram2_run : box21109_12_gram1_left.bind (run row21109Orientation.signs 21 0x937073203210738521757094907474537452715253414231547075405410738521537032325153215021) = box21109_12_gram2_run0 :=
  box21109_12_gram2_run0_eq

def box21109_12_gram2 : Tree 12 := .close 21 0x937073203210738521757094907474537452715253414231547075405410738521537032325153215021
private theorem box21109_12_gram2_checked : box21109_12_gram2.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box21109_12_gram2_run (by decide +kernel)

private def box21109_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram1_right.bind (run row21109Orientation.signs 12 0x754054107485507385715371703150217130213073203210))).map Grid.toRows)
private def box21109_12_gram3_run0 : Option (Grid 12) := box21109_12_gram3_run0Rows.map Grid.ofRows
private theorem box21109_12_gram3_run0_eq : (box21109_12_gram1_right.bind (run row21109Orientation.signs 12 0x754054107485507385715371703150217130213073203210)) = box21109_12_gram3_run0 := by decide +kernel

private theorem box21109_12_gram3_run : box21109_12_gram1_right.bind (run row21109Orientation.signs 12 0x754054107485507385715371703150217130213073203210) = box21109_12_gram3_run0 :=
  box21109_12_gram3_run0_eq

def box21109_12_gram3 : Tree 12 := .close 12 0x754054107485507385715371703150217130213073203210
private theorem box21109_12_gram3_checked : box21109_12_gram3.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box21109_12_gram3_run (by decide +kernel)

def box21109_12_gram1 : Tree 12 := .split 12 0x2153904191302130321070b990b7b08770542153b0729072 1 2 (88202709898219) box21109_12_gram2 box21109_12_gram3
theorem box21109_12_gram1_checked : box21109_12_gram1.checkToFrom row21109Orientation.signs (fun _ => false) box21109_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box21109_12_gram1_run box21109_12_gram1_left_eq box21109_12_gram1_right_eq box21109_12_gram2_checked box21109_12_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
