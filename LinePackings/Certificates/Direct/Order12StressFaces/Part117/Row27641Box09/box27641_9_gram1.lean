module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box09.Bounds

/-! # Gram checks for row 27641 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram0_left.bind (run row27641Orientation.signs 27 0x97a87398a89791a571a5a893a34195ba97a8a897a195a893ba53a34195ba97a8a19595a3a893ba53a34175a9a9b5ba95a3954395a195))).map Grid.toRows)
private def box27641_9_gram1_run0 : Option (Grid 12) := box27641_9_gram1_run0Rows.map Grid.ofRows
private theorem box27641_9_gram1_run0_eq : (box27641_9_gram0_left.bind (run row27641Orientation.signs 27 0x97a87398a89791a571a5a893a34195ba97a8a897a195a893ba53a34195ba97a8a19595a3a893ba53a34175a9a9b5ba95a3954395a195)) = box27641_9_gram1_run0 := by decide +kernel

private theorem box27641_9_gram1_run : box27641_9_gram0_left.bind (run row27641Orientation.signs 27 0x97a87398a89791a571a5a893a34195ba97a8a897a195a893ba53a34195ba97a8a19595a3a893ba53a34175a9a9b5ba95a3954395a195) = box27641_9_gram1_run0 :=
  box27641_9_gram1_run0_eq

private def box27641_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram1_run0 0 0 1 9 (96755094843004) false).map Grid.toRows)
private def box27641_9_gram1_left : Option (Grid 12) := box27641_9_gram1_leftRows.map Grid.ofRows
private theorem box27641_9_gram1_left_eq : splitChild? row27641Orientation.signs box27641_9_gram1_run0 0 0 1 9 (96755094843004) false = box27641_9_gram1_left := by decide +kernel

private def box27641_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram1_run0 0 0 1 9 (96755094843004) true).map Grid.toRows)
private def box27641_9_gram1_right : Option (Grid 12) := box27641_9_gram1_rightRows.map Grid.ofRows
private theorem box27641_9_gram1_right_eq : splitChild? row27641Orientation.signs box27641_9_gram1_run0 0 0 1 9 (96755094843004) true = box27641_9_gram1_right := by decide +kernel

private def box27641_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram1_left.bind (run row27641Orientation.signs 2 0x81939641))).map Grid.toRows)
private def box27641_9_gram2_run0 : Option (Grid 12) := box27641_9_gram2_run0Rows.map Grid.ofRows
private theorem box27641_9_gram2_run0_eq : (box27641_9_gram1_left.bind (run row27641Orientation.signs 2 0x81939641)) = box27641_9_gram2_run0 := by decide +kernel

private theorem box27641_9_gram2_run : box27641_9_gram1_left.bind (run row27641Orientation.signs 2 0x81939641) = box27641_9_gram2_run0 :=
  box27641_9_gram2_run0_eq

private def box27641_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram2_run0 0 0 5 9 (-127803084391985) false).map Grid.toRows)
private def box27641_9_gram2_left : Option (Grid 12) := box27641_9_gram2_leftRows.map Grid.ofRows
private theorem box27641_9_gram2_left_eq : splitChild? row27641Orientation.signs box27641_9_gram2_run0 0 0 5 9 (-127803084391985) false = box27641_9_gram2_left := by decide +kernel

private def box27641_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram2_run0 0 0 5 9 (-127803084391985) true).map Grid.toRows)
private def box27641_9_gram2_right : Option (Grid 12) := box27641_9_gram2_rightRows.map Grid.ofRows
private theorem box27641_9_gram2_right_eq : splitChild? row27641Orientation.signs box27641_9_gram2_run0 0 0 5 9 (-127803084391985) true = box27641_9_gram2_right := by decide +kernel

private def box27641_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5))).map Grid.toRows)
private def box27641_9_gram3_run0 : Option (Grid 12) := box27641_9_gram3_run0Rows.map Grid.ofRows
private theorem box27641_9_gram3_run0_eq : (box27641_9_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5)) = box27641_9_gram3_run0 := by decide +kernel

private theorem box27641_9_gram3_run : box27641_9_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5) = box27641_9_gram3_run0 :=
  box27641_9_gram3_run0_eq

def box27641_9_gram3 : Tree 12 := .close 1 0xa9b5
private theorem box27641_9_gram3_checked : box27641_9_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram3_run (by decide +kernel)

private def box27641_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram2_right.bind (run row27641Orientation.signs 4 0x97a8a84186b9b8a9))).map Grid.toRows)
private def box27641_9_gram4_run0 : Option (Grid 12) := box27641_9_gram4_run0Rows.map Grid.ofRows
private theorem box27641_9_gram4_run0_eq : (box27641_9_gram2_right.bind (run row27641Orientation.signs 4 0x97a8a84186b9b8a9)) = box27641_9_gram4_run0 := by decide +kernel

private theorem box27641_9_gram4_run : box27641_9_gram2_right.bind (run row27641Orientation.signs 4 0x97a8a84186b9b8a9) = box27641_9_gram4_run0 :=
  box27641_9_gram4_run0_eq

private def box27641_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram4_run0 0 0 1 9 (74639632099640) false).map Grid.toRows)
private def box27641_9_gram4_left : Option (Grid 12) := box27641_9_gram4_leftRows.map Grid.ofRows
private theorem box27641_9_gram4_left_eq : splitChild? row27641Orientation.signs box27641_9_gram4_run0 0 0 1 9 (74639632099640) false = box27641_9_gram4_left := by decide +kernel

private def box27641_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram4_run0 0 0 1 9 (74639632099640) true).map Grid.toRows)
private def box27641_9_gram4_right : Option (Grid 12) := box27641_9_gram4_rightRows.map Grid.ofRows
private theorem box27641_9_gram4_right_eq : splitChild? row27641Orientation.signs box27641_9_gram4_run0 0 0 1 9 (74639632099640) true = box27641_9_gram4_right := by decide +kernel

private def box27641_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram4_left.bind (run row27641Orientation.signs 18 0x9064607276819641864140317190612071a970a981946094869184914391a09196419041))).map Grid.toRows)
private def box27641_9_gram5_run0 : Option (Grid 12) := box27641_9_gram5_run0Rows.map Grid.ofRows
private theorem box27641_9_gram5_run0_eq : (box27641_9_gram4_left.bind (run row27641Orientation.signs 18 0x9064607276819641864140317190612071a970a981946094869184914391a09196419041)) = box27641_9_gram5_run0 := by decide +kernel

private theorem box27641_9_gram5_run : box27641_9_gram4_left.bind (run row27641Orientation.signs 18 0x9064607276819641864140317190612071a970a981946094869184914391a09196419041) = box27641_9_gram5_run0 :=
  box27641_9_gram5_run0_eq

def box27641_9_gram5 : Tree 12 := .close 18 0x9064607276819641864140317190612071a970a981946094869184914391a09196419041
private theorem box27641_9_gram5_checked : box27641_9_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram5_run (by decide +kernel)

private def box27641_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram4_right.bind (run row27641Orientation.signs 17 0xa0877062768171a970a997a86094719371838691a0918091a841a195819396419031))).map Grid.toRows)
private def box27641_9_gram6_run0 : Option (Grid 12) := box27641_9_gram6_run0Rows.map Grid.ofRows
private theorem box27641_9_gram6_run0_eq : (box27641_9_gram4_right.bind (run row27641Orientation.signs 17 0xa0877062768171a970a997a86094719371838691a0918091a841a195819396419031)) = box27641_9_gram6_run0 := by decide +kernel

private theorem box27641_9_gram6_run : box27641_9_gram4_right.bind (run row27641Orientation.signs 17 0xa0877062768171a970a997a86094719371838691a0918091a841a195819396419031) = box27641_9_gram6_run0 :=
  box27641_9_gram6_run0_eq

def box27641_9_gram6 : Tree 12 := .close 17 0xa0877062768171a970a997a86094719371838691a0918091a841a195819396419031
private theorem box27641_9_gram6_checked : box27641_9_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram6_run (by decide +kernel)

def box27641_9_gram4 : Tree 12 := .split 4 0x97a8a84186b9b8a9 1 9 (74639632099640) box27641_9_gram5 box27641_9_gram6
private theorem box27641_9_gram4_checked : box27641_9_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27641_9_gram4_run box27641_9_gram4_left_eq box27641_9_gram4_right_eq box27641_9_gram5_checked box27641_9_gram6_checked

def box27641_9_gram2 : Tree 12 := .split 2 0x81939641 5 9 (-127803084391985) box27641_9_gram3 box27641_9_gram4
private theorem box27641_9_gram2_checked : box27641_9_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram2_run box27641_9_gram2_left_eq box27641_9_gram2_right_eq box27641_9_gram3_checked box27641_9_gram4_checked

private def box27641_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram1_right.bind (run row27641Orientation.signs 32 0x7062768186717620612086b9b8a971a970a997a8a897a987ba9560949654915490a38193719395a154a19781a051a941a841a341403171a991a5a195819343915091))).map Grid.toRows)
private def box27641_9_gram7_run0 : Option (Grid 12) := box27641_9_gram7_run0Rows.map Grid.ofRows
private theorem box27641_9_gram7_run0_eq : (box27641_9_gram1_right.bind (run row27641Orientation.signs 32 0x7062768186717620612086b9b8a971a970a997a8a897a987ba9560949654915490a38193719395a154a19781a051a941a841a341403171a991a5a195819343915091)) = box27641_9_gram7_run0 := by decide +kernel

private def box27641_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram7_run0.bind (run row27641Orientation.signs 1 0x7062))).map Grid.toRows)
private def box27641_9_gram7_run32 : Option (Grid 12) := box27641_9_gram7_run32Rows.map Grid.ofRows
private theorem box27641_9_gram7_run32_eq : (box27641_9_gram7_run0.bind (run row27641Orientation.signs 1 0x7062)) = box27641_9_gram7_run32 := by decide +kernel

private theorem box27641_9_gram7_run : box27641_9_gram1_right.bind (run row27641Orientation.signs 33 0x7062768186717620612086b9b8a971a970a997a8a897a987ba9560949654915490a38193719395a154a19781a051a941a841a341403171a991a5a195819343915091) = box27641_9_gram7_run32 :=
  run_from_eq row27641Orientation.signs 32 1 0x7062768186717620612086b9b8a971a970a997a8a897a987ba9560949654915490a38193719395a154a19781a051a941a841a341403171a991a5a195819343915091 box27641_9_gram7_run0_eq (box27641_9_gram7_run32_eq)

def box27641_9_gram7 : Tree 12 := .close 33 0x7062768186717620612086b9b8a971a970a997a8a897a987ba9560949654915490a38193719395a154a19781a051a941a841a341403171a991a5a195819343915091
private theorem box27641_9_gram7_checked : box27641_9_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram7_run (by decide +kernel)

def box27641_9_gram1 : Tree 12 := .split 27 0x97a87398a89791a571a5a893a34195ba97a8a897a195a893ba53a34195ba97a8a19595a3a893ba53a34175a9a9b5ba95a3954395a195 1 9 (96755094843004) box27641_9_gram2 box27641_9_gram7
theorem box27641_9_gram1_checked : box27641_9_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram1_run box27641_9_gram1_left_eq box27641_9_gram1_right_eq box27641_9_gram2_checked box27641_9_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
