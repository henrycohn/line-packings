module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27641 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27641_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27641Pattern row27641Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27641_5_start : Option (Grid 12) := box27641_5_startRows.map Grid.ofRows
private theorem box27641_5_start_eq : (some (angleStart row27641Pattern row27641Cuts (205635062673177, 206004498580110))) = box27641_5_start := by decide +kernel

private def box27641_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_start.bind (run row27641Orientation.signs 2 0x91848531))).map Grid.toRows)
private def box27641_5_gram0_run0 : Option (Grid 12) := box27641_5_gram0_run0Rows.map Grid.ofRows
private theorem box27641_5_gram0_run0_eq : (box27641_5_start.bind (run row27641Orientation.signs 2 0x91848531)) = box27641_5_gram0_run0 := by decide +kernel

private theorem box27641_5_gram0_run : box27641_5_start.bind (run row27641Orientation.signs 2 0x91848531) = box27641_5_gram0_run0 :=
  box27641_5_gram0_run0_eq

private def box27641_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram0_run0 0 0 5 9 (-103716661825298) false).map Grid.toRows)
private def box27641_5_gram0_left : Option (Grid 12) := box27641_5_gram0_leftRows.map Grid.ofRows
private theorem box27641_5_gram0_left_eq : splitChild? row27641Orientation.signs box27641_5_gram0_run0 0 0 5 9 (-103716661825298) false = box27641_5_gram0_left := by decide +kernel

private def box27641_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram0_run0 0 0 5 9 (-103716661825298) true).map Grid.toRows)
private def box27641_5_gram0_right : Option (Grid 12) := box27641_5_gram0_rightRows.map Grid.ofRows
private theorem box27641_5_gram0_right_eq : splitChild? row27641Orientation.signs box27641_5_gram0_run0 0 0 5 9 (-103716661825298) true = box27641_5_gram0_right := by decide +kernel

private def box27641_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram0_left.bind (run row27641Orientation.signs 17 0x7398a89771a5a19595ba97a8a897ba53a841a34175a9a9b5ba95a3954395a1959153))).map Grid.toRows)
private def box27641_5_gram1_run0 : Option (Grid 12) := box27641_5_gram1_run0Rows.map Grid.ofRows
private theorem box27641_5_gram1_run0_eq : (box27641_5_gram0_left.bind (run row27641Orientation.signs 17 0x7398a89771a5a19595ba97a8a897ba53a841a34175a9a9b5ba95a3954395a1959153)) = box27641_5_gram1_run0 := by decide +kernel

private theorem box27641_5_gram1_run : box27641_5_gram0_left.bind (run row27641Orientation.signs 17 0x7398a89771a5a19595ba97a8a897ba53a841a34175a9a9b5ba95a3954395a1959153) = box27641_5_gram1_run0 :=
  box27641_5_gram1_run0_eq

private def box27641_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram1_run0 0 0 1 9 (96794104974307) false).map Grid.toRows)
private def box27641_5_gram1_left : Option (Grid 12) := box27641_5_gram1_leftRows.map Grid.ofRows
private theorem box27641_5_gram1_left_eq : splitChild? row27641Orientation.signs box27641_5_gram1_run0 0 0 1 9 (96794104974307) false = box27641_5_gram1_left := by decide +kernel

private def box27641_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram1_run0 0 0 1 9 (96794104974307) true).map Grid.toRows)
private def box27641_5_gram1_right : Option (Grid 12) := box27641_5_gram1_rightRows.map Grid.ofRows
private theorem box27641_5_gram1_right_eq : splitChild? row27641Orientation.signs box27641_5_gram1_run0 0 0 1 9 (96794104974307) true = box27641_5_gram1_right := by decide +kernel

private def box27641_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram1_left.bind (run row27641Orientation.signs 8 0x86b9b8a97398a89797a8a84181939641))).map Grid.toRows)
private def box27641_5_gram2_run0 : Option (Grid 12) := box27641_5_gram2_run0Rows.map Grid.ofRows
private theorem box27641_5_gram2_run0_eq : (box27641_5_gram1_left.bind (run row27641Orientation.signs 8 0x86b9b8a97398a89797a8a84181939641)) = box27641_5_gram2_run0 := by decide +kernel

private theorem box27641_5_gram2_run : box27641_5_gram1_left.bind (run row27641Orientation.signs 8 0x86b9b8a97398a89797a8a84181939641) = box27641_5_gram2_run0 :=
  box27641_5_gram2_run0_eq

private def box27641_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram2_run0 0 0 1 9 (72854364494899) false).map Grid.toRows)
private def box27641_5_gram2_left : Option (Grid 12) := box27641_5_gram2_leftRows.map Grid.ofRows
private theorem box27641_5_gram2_left_eq : splitChild? row27641Orientation.signs box27641_5_gram2_run0 0 0 1 9 (72854364494899) false = box27641_5_gram2_left := by decide +kernel

private def box27641_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram2_run0 0 0 1 9 (72854364494899) true).map Grid.toRows)
private def box27641_5_gram2_right : Option (Grid 12) := box27641_5_gram2_rightRows.map Grid.ofRows
private theorem box27641_5_gram2_right_eq : splitChild? row27641Orientation.signs box27641_5_gram2_run0 0 0 1 9 (72854364494899) true = box27641_5_gram2_right := by decide +kernel

private def box27641_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram2_left.bind (run row27641Orientation.signs 12 0x7062709197817681719071a9a19481946094869196419041))).map Grid.toRows)
private def box27641_5_gram3_run0 : Option (Grid 12) := box27641_5_gram3_run0Rows.map Grid.ofRows
private theorem box27641_5_gram3_run0_eq : (box27641_5_gram2_left.bind (run row27641Orientation.signs 12 0x7062709197817681719071a9a19481946094869196419041)) = box27641_5_gram3_run0 := by decide +kernel

private theorem box27641_5_gram3_run : box27641_5_gram2_left.bind (run row27641Orientation.signs 12 0x7062709197817681719071a9a19481946094869196419041) = box27641_5_gram3_run0 :=
  box27641_5_gram3_run0_eq

def box27641_5_gram3 : Tree 12 := .close 12 0x7062709197817681719071a9a19481946094869196419041
private theorem box27641_5_gram3_checked : box27641_5_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_5_gram3_run (by decide +kernel)

private def box27641_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram2_right.bind (run row27641Orientation.signs 15 0x7062768171a970a997a86094719371838691a091a841a195819396419031))).map Grid.toRows)
private def box27641_5_gram4_run0 : Option (Grid 12) := box27641_5_gram4_run0Rows.map Grid.ofRows
private theorem box27641_5_gram4_run0_eq : (box27641_5_gram2_right.bind (run row27641Orientation.signs 15 0x7062768171a970a997a86094719371838691a091a841a195819396419031)) = box27641_5_gram4_run0 := by decide +kernel

private theorem box27641_5_gram4_run : box27641_5_gram2_right.bind (run row27641Orientation.signs 15 0x7062768171a970a997a86094719371838691a091a841a195819396419031) = box27641_5_gram4_run0 :=
  box27641_5_gram4_run0_eq

def box27641_5_gram4 : Tree 12 := .close 15 0x7062768171a970a997a86094719371838691a091a841a195819396419031
private theorem box27641_5_gram4_checked : box27641_5_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27641_5_gram4_run (by decide +kernel)

def box27641_5_gram2 : Tree 12 := .split 8 0x86b9b8a97398a89797a8a84181939641 1 9 (72854364494899) box27641_5_gram3 box27641_5_gram4
private theorem box27641_5_gram2_checked : box27641_5_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_5_gram2_run box27641_5_gram2_left_eq box27641_5_gram2_right_eq box27641_5_gram3_checked box27641_5_gram4_checked

private def box27641_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram1_right.bind (run row27641Orientation.signs 32 0x906490a3607276819671a3414031762086b9b8a970a997a871a8a398a897a98791a590a381937193ba536072706286b176914391a841b8a9b3a971a970a997a8a398a98791a54395b1956094965481937193ba5354a1a051a841a3419031951091a571a5a195819350919031))).map Grid.toRows)
private def box27641_5_gram5_run0 : Option (Grid 12) := box27641_5_gram5_run0Rows.map Grid.ofRows
private theorem box27641_5_gram5_run0_eq : (box27641_5_gram1_right.bind (run row27641Orientation.signs 32 0x906490a3607276819671a3414031762086b9b8a970a997a871a8a398a897a98791a590a381937193ba536072706286b176914391a841b8a9b3a971a970a997a8a398a98791a54395b1956094965481937193ba5354a1a051a841a3419031951091a571a5a195819350919031)) = box27641_5_gram5_run0 := by decide +kernel

private def box27641_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram5_run0.bind (run row27641Orientation.signs 22 0x906490a3607276819671a3414031762086b9b8a970a997a871a8a398a897a98791a590a381937193ba536072))).map Grid.toRows)
private def box27641_5_gram5_run32 : Option (Grid 12) := box27641_5_gram5_run32Rows.map Grid.ofRows
private theorem box27641_5_gram5_run32_eq : (box27641_5_gram5_run0.bind (run row27641Orientation.signs 22 0x906490a3607276819671a3414031762086b9b8a970a997a871a8a398a897a98791a590a381937193ba536072)) = box27641_5_gram5_run32 := by decide +kernel

private theorem box27641_5_gram5_run : box27641_5_gram1_right.bind (run row27641Orientation.signs 54 0x906490a3607276819671a3414031762086b9b8a970a997a871a8a398a897a98791a590a381937193ba536072706286b176914391a841b8a9b3a971a970a997a8a398a98791a54395b1956094965481937193ba5354a1a051a841a3419031951091a571a5a195819350919031) = box27641_5_gram5_run32 :=
  run_from_eq row27641Orientation.signs 32 22 0x906490a3607276819671a3414031762086b9b8a970a997a871a8a398a897a98791a590a381937193ba536072706286b176914391a841b8a9b3a971a970a997a8a398a98791a54395b1956094965481937193ba5354a1a051a841a3419031951091a571a5a195819350919031 box27641_5_gram5_run0_eq (box27641_5_gram5_run32_eq)

def box27641_5_gram5 : Tree 12 := .close 54 0x906490a3607276819671a3414031762086b9b8a970a997a871a8a398a897a98791a590a381937193ba536072706286b176914391a841b8a9b3a971a970a997a8a398a98791a54395b1956094965481937193ba5354a1a051a841a3419031951091a571a5a195819350919031
private theorem box27641_5_gram5_checked : box27641_5_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_5_gram5_run (by decide +kernel)

def box27641_5_gram1 : Tree 12 := .split 17 0x7398a89771a5a19595ba97a8a897ba53a841a34175a9a9b5ba95a3954395a1959153 1 9 (96794104974307) box27641_5_gram2 box27641_5_gram5
private theorem box27641_5_gram1_checked : box27641_5_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_5_gram1_run box27641_5_gram1_left_eq box27641_5_gram1_right_eq box27641_5_gram2_checked box27641_5_gram5_checked

private theorem box27641_5_gram6_run : box27641_5_gram0_right.bind (run row27641Orientation.signs 0 0x0) = box27641_5_gram0_right :=
  run_from_zero row27641Orientation.signs 0 box27641_5_gram0_right

private def box27641_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram0_right 0 0 1 9 (127459561297800) false).map Grid.toRows)
private def box27641_5_gram6_left : Option (Grid 12) := box27641_5_gram6_leftRows.map Grid.ofRows
private theorem box27641_5_gram6_left_eq : splitChild? row27641Orientation.signs box27641_5_gram0_right 0 0 1 9 (127459561297800) false = box27641_5_gram6_left := by decide +kernel

private def box27641_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram0_right 0 0 1 9 (127459561297800) true).map Grid.toRows)
private def box27641_5_gram6_right : Option (Grid 12) := box27641_5_gram6_rightRows.map Grid.ofRows
private theorem box27641_5_gram6_right_eq : splitChild? row27641Orientation.signs box27641_5_gram0_right 0 0 1 9 (127459561297800) true = box27641_5_gram6_right := by decide +kernel

private def box27641_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram6_left.bind (run row27641Orientation.signs 2 0xa897a194))).map Grid.toRows)
private def box27641_5_gram7_run0 : Option (Grid 12) := box27641_5_gram7_run0Rows.map Grid.ofRows
private theorem box27641_5_gram7_run0_eq : (box27641_5_gram6_left.bind (run row27641Orientation.signs 2 0xa897a194)) = box27641_5_gram7_run0 := by decide +kernel

private theorem box27641_5_gram7_run : box27641_5_gram6_left.bind (run row27641Orientation.signs 2 0xa897a194) = box27641_5_gram7_run0 :=
  box27641_5_gram7_run0_eq

private def box27641_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram7_run0 0 0 5 9 (-61350108031492) false).map Grid.toRows)
private def box27641_5_gram7_left : Option (Grid 12) := box27641_5_gram7_leftRows.map Grid.ofRows
private theorem box27641_5_gram7_left_eq : splitChild? row27641Orientation.signs box27641_5_gram7_run0 0 0 5 9 (-61350108031492) false = box27641_5_gram7_left := by decide +kernel

private def box27641_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram7_run0 0 0 5 9 (-61350108031492) true).map Grid.toRows)
private def box27641_5_gram7_right : Option (Grid 12) := box27641_5_gram7_rightRows.map Grid.ofRows
private theorem box27641_5_gram7_right_eq : splitChild? row27641Orientation.signs box27641_5_gram7_run0 0 0 5 9 (-61350108031492) true = box27641_5_gram7_right := by decide +kernel

private theorem box27641_5_gram8_run : box27641_5_gram7_left.bind (run row27641Orientation.signs 0 0x0) = box27641_5_gram7_left :=
  run_from_zero row27641Orientation.signs 0 box27641_5_gram7_left

private def box27641_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram7_left 0 0 1 9 (88187092656645) false).map Grid.toRows)
private def box27641_5_gram8_left : Option (Grid 12) := box27641_5_gram8_leftRows.map Grid.ofRows
private theorem box27641_5_gram8_left_eq : splitChild? row27641Orientation.signs box27641_5_gram7_left 0 0 1 9 (88187092656645) false = box27641_5_gram8_left := by decide +kernel

private def box27641_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram7_left 0 0 1 9 (88187092656645) true).map Grid.toRows)
private def box27641_5_gram8_right : Option (Grid 12) := box27641_5_gram8_rightRows.map Grid.ofRows
private theorem box27641_5_gram8_right_eq : splitChild? row27641Orientation.signs box27641_5_gram7_left 0 0 1 9 (88187092656645) true = box27641_5_gram8_right := by decide +kernel

private def box27641_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram8_left.bind (run row27641Orientation.signs 16 0x809197a87398a89763949184849186b9b8a997a84391a051a8419641a1948193))).map Grid.toRows)
private def box27641_5_gram9_run0 : Option (Grid 12) := box27641_5_gram9_run0Rows.map Grid.ofRows
private theorem box27641_5_gram9_run0_eq : (box27641_5_gram8_left.bind (run row27641Orientation.signs 16 0x809197a87398a89763949184849186b9b8a997a84391a051a8419641a1948193)) = box27641_5_gram9_run0 := by decide +kernel

private theorem box27641_5_gram9_run : box27641_5_gram8_left.bind (run row27641Orientation.signs 16 0x809197a87398a89763949184849186b9b8a997a84391a051a8419641a1948193) = box27641_5_gram9_run0 :=
  box27641_5_gram9_run0_eq

private def box27641_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram9_run0 0 0 5 9 (-82533384928395) false).map Grid.toRows)
private def box27641_5_gram9_left : Option (Grid 12) := box27641_5_gram9_leftRows.map Grid.ofRows
private theorem box27641_5_gram9_left_eq : splitChild? row27641Orientation.signs box27641_5_gram9_run0 0 0 5 9 (-82533384928395) false = box27641_5_gram9_left := by decide +kernel

private def box27641_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram9_run0 0 0 5 9 (-82533384928395) true).map Grid.toRows)
private def box27641_5_gram9_right : Option (Grid 12) := box27641_5_gram9_rightRows.map Grid.ofRows
private theorem box27641_5_gram9_right_eq : splitChild? row27641Orientation.signs box27641_5_gram9_run0 0 0 5 9 (-82533384928395) true = box27641_5_gram9_right := by decide +kernel

private def box27641_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram9_left.bind (run row27641Orientation.signs 3 0x75a997a8a897))).map Grid.toRows)
private def box27641_5_gram10_run0 : Option (Grid 12) := box27641_5_gram10_run0Rows.map Grid.ofRows
private theorem box27641_5_gram10_run0_eq : (box27641_5_gram9_left.bind (run row27641Orientation.signs 3 0x75a997a8a897)) = box27641_5_gram10_run0 := by decide +kernel

private theorem box27641_5_gram10_run : box27641_5_gram9_left.bind (run row27641Orientation.signs 3 0x75a997a8a897) = box27641_5_gram10_run0 :=
  box27641_5_gram10_run0_eq

private def box27641_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram10_run0 0 0 1 9 (69045828353561) false).map Grid.toRows)
private def box27641_5_gram10_left : Option (Grid 12) := box27641_5_gram10_leftRows.map Grid.ofRows
private theorem box27641_5_gram10_left_eq : splitChild? row27641Orientation.signs box27641_5_gram10_run0 0 0 1 9 (69045828353561) false = box27641_5_gram10_left := by decide +kernel

private def box27641_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram10_run0 0 0 1 9 (69045828353561) true).map Grid.toRows)
private def box27641_5_gram10_right : Option (Grid 12) := box27641_5_gram10_rightRows.map Grid.ofRows
private theorem box27641_5_gram10_right_eq : splitChild? row27641Orientation.signs box27641_5_gram10_run0 0 0 1 9 (69045828353561) true = box27641_5_gram10_right := by decide +kernel

private def box27641_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram10_left.bind (run row27641Orientation.signs 29 0x9064607276819651864140317190612070a9a08771a5a195a0958694a1948194609465b3849380938691639153914391a0918091509196419041))).map Grid.toRows)
private def box27641_5_gram11_run0 : Option (Grid 12) := box27641_5_gram11_run0Rows.map Grid.ofRows
private theorem box27641_5_gram11_run0_eq : (box27641_5_gram10_left.bind (run row27641Orientation.signs 29 0x9064607276819651864140317190612070a9a08771a5a195a0958694a1948194609465b3849380938691639153914391a0918091509196419041)) = box27641_5_gram11_run0 := by decide +kernel

private theorem box27641_5_gram11_run : box27641_5_gram10_left.bind (run row27641Orientation.signs 29 0x9064607276819651864140317190612070a9a08771a5a195a0958694a1948194609465b3849380938691639153914391a0918091509196419041) = box27641_5_gram11_run0 :=
  box27641_5_gram11_run0_eq

def box27641_5_gram11 : Tree 12 := .close 29 0x9064607276819651864140317190612070a9a08771a5a195a0958694a1948194609465b3849380938691639153914391a0918091509196419041
private theorem box27641_5_gram11_checked : box27641_5_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27641_5_gram11_run (by decide +kernel)

private def box27641_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram10_right.bind (run row27641Orientation.signs 25 0xa087706276818641612071a5609496545491549075987183869185918491a09180915091a841503140318593819353919031))).map Grid.toRows)
private def box27641_5_gram12_run0 : Option (Grid 12) := box27641_5_gram12_run0Rows.map Grid.ofRows
private theorem box27641_5_gram12_run0_eq : (box27641_5_gram10_right.bind (run row27641Orientation.signs 25 0xa087706276818641612071a5609496545491549075987183869185918491a09180915091a841503140318593819353919031)) = box27641_5_gram12_run0 := by decide +kernel

private theorem box27641_5_gram12_run : box27641_5_gram10_right.bind (run row27641Orientation.signs 25 0xa087706276818641612071a5609496545491549075987183869185918491a09180915091a841503140318593819353919031) = box27641_5_gram12_run0 :=
  box27641_5_gram12_run0_eq

def box27641_5_gram12 : Tree 12 := .close 25 0xa087706276818641612071a5609496545491549075987183869185918491a09180915091a841503140318593819353919031
private theorem box27641_5_gram12_checked : box27641_5_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27641_5_gram12_run (by decide +kernel)

def box27641_5_gram10 : Tree 12 := .split 3 0x75a997a8a897 1 9 (69045828353561) box27641_5_gram11 box27641_5_gram12
private theorem box27641_5_gram10_checked : box27641_5_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_5_gram10_run box27641_5_gram10_left_eq box27641_5_gram10_right_eq box27641_5_gram11_checked box27641_5_gram12_checked

private def box27641_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram9_right.bind (run row27641Orientation.signs 18 0xa08770627091768171a997a871a561a46094a6918691a091a8417598a897a19585937183))).map Grid.toRows)
private def box27641_5_gram13_run0 : Option (Grid 12) := box27641_5_gram13_run0Rows.map Grid.ofRows
private theorem box27641_5_gram13_run0_eq : (box27641_5_gram9_right.bind (run row27641Orientation.signs 18 0xa08770627091768171a997a871a561a46094a6918691a091a8417598a897a19585937183)) = box27641_5_gram13_run0 := by decide +kernel

private theorem box27641_5_gram13_run : box27641_5_gram9_right.bind (run row27641Orientation.signs 18 0xa08770627091768171a997a871a561a46094a6918691a091a8417598a897a19585937183) = box27641_5_gram13_run0 :=
  box27641_5_gram13_run0_eq

def box27641_5_gram13 : Tree 12 := .close 18 0xa08770627091768171a997a871a561a46094a6918691a091a8417598a897a19585937183
private theorem box27641_5_gram13_checked : box27641_5_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box27641_5_gram13_run (by decide +kernel)

def box27641_5_gram9 : Tree 12 := .split 16 0x809197a87398a89763949184849186b9b8a997a84391a051a8419641a1948193 5 9 (-82533384928395) box27641_5_gram10 box27641_5_gram13
private theorem box27641_5_gram9_checked : box27641_5_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_5_gram9_run box27641_5_gram9_left_eq box27641_5_gram9_right_eq box27641_5_gram10_checked box27641_5_gram13_checked

private def box27641_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram8_right.bind (run row27641Orientation.signs 15 0x97a8a8977183739897a8a051a8414031a1956094819396b1439150919031))).map Grid.toRows)
private def box27641_5_gram14_run0 : Option (Grid 12) := box27641_5_gram14_run0Rows.map Grid.ofRows
private theorem box27641_5_gram14_run0_eq : (box27641_5_gram8_right.bind (run row27641Orientation.signs 15 0x97a8a8977183739897a8a051a8414031a1956094819396b1439150919031)) = box27641_5_gram14_run0 := by decide +kernel

private theorem box27641_5_gram14_run : box27641_5_gram8_right.bind (run row27641Orientation.signs 15 0x97a8a8977183739897a8a051a8414031a1956094819396b1439150919031) = box27641_5_gram14_run0 :=
  box27641_5_gram14_run0_eq

private def box27641_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram14_run0 0 0 5 9 (-82533384928395) false).map Grid.toRows)
private def box27641_5_gram14_left : Option (Grid 12) := box27641_5_gram14_leftRows.map Grid.ofRows
private theorem box27641_5_gram14_left_eq : splitChild? row27641Orientation.signs box27641_5_gram14_run0 0 0 5 9 (-82533384928395) false = box27641_5_gram14_left := by decide +kernel

private def box27641_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram14_run0 0 0 5 9 (-82533384928395) true).map Grid.toRows)
private def box27641_5_gram14_right : Option (Grid 12) := box27641_5_gram14_rightRows.map Grid.ofRows
private theorem box27641_5_gram14_right_eq : splitChild? row27641Orientation.signs box27641_5_gram14_run0 0 0 5 9 (-82533384928395) true = box27641_5_gram14_right := by decide +kernel

private def box27641_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram14_left.bind (run row27641Orientation.signs 5 0x97a8a89797a8a841a195))).map Grid.toRows)
private def box27641_5_gram15_run0 : Option (Grid 12) := box27641_5_gram15_run0Rows.map Grid.ofRows
private theorem box27641_5_gram15_run0_eq : (box27641_5_gram14_left.bind (run row27641Orientation.signs 5 0x97a8a89797a8a841a195)) = box27641_5_gram15_run0 := by decide +kernel

private theorem box27641_5_gram15_run : box27641_5_gram14_left.bind (run row27641Orientation.signs 5 0x97a8a89797a8a841a195) = box27641_5_gram15_run0 :=
  box27641_5_gram15_run0_eq

private def box27641_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram15_run0 0 0 1 9 (107823326977222) false).map Grid.toRows)
private def box27641_5_gram15_left : Option (Grid 12) := box27641_5_gram15_leftRows.map Grid.ofRows
private theorem box27641_5_gram15_left_eq : splitChild? row27641Orientation.signs box27641_5_gram15_run0 0 0 1 9 (107823326977222) false = box27641_5_gram15_left := by decide +kernel

private def box27641_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram15_run0 0 0 1 9 (107823326977222) true).map Grid.toRows)
private def box27641_5_gram15_right : Option (Grid 12) := box27641_5_gram15_rightRows.map Grid.ofRows
private theorem box27641_5_gram15_right_eq : splitChild? row27641Orientation.signs box27641_5_gram15_run0 0 0 1 9 (107823326977222) true = box27641_5_gram15_right := by decide +kernel

private def box27641_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram15_left.bind (run row27641Orientation.signs 32 0x70627691978171a970a9a187a087719370919781719070a97398a087719370919781719070a997a87398a897a987a0877193a84170a997a87398a897a987609484918091a841403181934391a09196419031))).map Grid.toRows)
private def box27641_5_gram16_run0 : Option (Grid 12) := box27641_5_gram16_run0Rows.map Grid.ofRows
private theorem box27641_5_gram16_run0_eq : (box27641_5_gram15_left.bind (run row27641Orientation.signs 32 0x70627691978171a970a9a187a087719370919781719070a97398a087719370919781719070a997a87398a897a987a0877193a84170a997a87398a897a987609484918091a841403181934391a09196419031)) = box27641_5_gram16_run0 := by decide +kernel

private def box27641_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram16_run0.bind (run row27641Orientation.signs 9 0x70627691978171a970a9a187a08771937091))).map Grid.toRows)
private def box27641_5_gram16_run32 : Option (Grid 12) := box27641_5_gram16_run32Rows.map Grid.ofRows
private theorem box27641_5_gram16_run32_eq : (box27641_5_gram16_run0.bind (run row27641Orientation.signs 9 0x70627691978171a970a9a187a08771937091)) = box27641_5_gram16_run32 := by decide +kernel

private theorem box27641_5_gram16_run : box27641_5_gram15_left.bind (run row27641Orientation.signs 41 0x70627691978171a970a9a187a087719370919781719070a97398a087719370919781719070a997a87398a897a987a0877193a84170a997a87398a897a987609484918091a841403181934391a09196419031) = box27641_5_gram16_run32 :=
  run_from_eq row27641Orientation.signs 32 9 0x70627691978171a970a9a187a087719370919781719070a97398a087719370919781719070a997a87398a897a987a0877193a84170a997a87398a897a987609484918091a841403181934391a09196419031 box27641_5_gram16_run0_eq (box27641_5_gram16_run32_eq)

def box27641_5_gram16 : Tree 12 := .close 41 0x70627691978171a970a9a187a087719370919781719070a97398a087719370919781719070a997a87398a897a987a0877193a84170a997a87398a897a987609484918091a841403181934391a09196419031
private theorem box27641_5_gram16_checked : box27641_5_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_5_gram16_run (by decide +kernel)

private def box27641_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram15_right.bind (run row27641Orientation.signs 8 0xa398a987a841a341a184849381934391))).map Grid.toRows)
private def box27641_5_gram17_run0 : Option (Grid 12) := box27641_5_gram17_run0Rows.map Grid.ofRows
private theorem box27641_5_gram17_run0_eq : (box27641_5_gram15_right.bind (run row27641Orientation.signs 8 0xa398a987a841a341a184849381934391)) = box27641_5_gram17_run0 := by decide +kernel

private theorem box27641_5_gram17_run : box27641_5_gram15_right.bind (run row27641Orientation.signs 8 0xa398a987a841a341a184849381934391) = box27641_5_gram17_run0 :=
  box27641_5_gram17_run0_eq

def box27641_5_gram17 : Tree 12 := .close 8 0xa398a987a841a341a184849381934391
private theorem box27641_5_gram17_checked : box27641_5_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_5_gram17_run (by decide +kernel)

def box27641_5_gram15 : Tree 12 := .split 5 0x97a8a89797a8a841a195 1 9 (107823326977222) box27641_5_gram16 box27641_5_gram17
private theorem box27641_5_gram15_checked : box27641_5_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_5_gram15_run box27641_5_gram15_left_eq box27641_5_gram15_right_eq box27641_5_gram16_checked box27641_5_gram17_checked

private def box27641_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram14_right.bind (run row27641Orientation.signs 32 0x906490a36072769197819671a341a940762070a971a8a897a097a987a387a18773956094719360727062769197819671a84175a971a87398a897a18471939781a84171a970a97398a897a18771a571939781a84175a971a97398a897a18771a57193a0919781a84175a97398a18771a57193978175a97398a18771939781739871a57193a84175a997a875987398a897a1958593))).map Grid.toRows)
private def box27641_5_gram18_run0 : Option (Grid 12) := box27641_5_gram18_run0Rows.map Grid.ofRows
private theorem box27641_5_gram18_run0_eq : (box27641_5_gram14_right.bind (run row27641Orientation.signs 32 0x906490a36072769197819671a341a940762070a971a8a897a097a987a387a18773956094719360727062769197819671a84175a971a87398a897a18471939781a84171a970a97398a897a18771a571939781a84175a971a97398a897a18771a57193a0919781a84175a97398a18771a57193978175a97398a18771939781739871a57193a84175a997a875987398a897a1958593)) = box27641_5_gram18_run0 := by decide +kernel

private def box27641_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram18_run0.bind (run row27641Orientation.signs 32 0x906490a36072769197819671a341a940762070a971a8a897a097a987a387a18773956094719360727062769197819671a84175a971a87398a897a18471939781a84171a970a97398a897a18771a571939781a841))).map Grid.toRows)
private def box27641_5_gram18_run32 : Option (Grid 12) := box27641_5_gram18_run32Rows.map Grid.ofRows
private theorem box27641_5_gram18_run32_eq : (box27641_5_gram18_run0.bind (run row27641Orientation.signs 32 0x906490a36072769197819671a341a940762070a971a8a897a097a987a387a18773956094719360727062769197819671a84175a971a87398a897a18471939781a84171a970a97398a897a18771a571939781a841)) = box27641_5_gram18_run32 := by decide +kernel

private def box27641_5_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram18_run32.bind (run row27641Orientation.signs 10 0x906490a36072769197819671a341a940762070a9))).map Grid.toRows)
private def box27641_5_gram18_run64 : Option (Grid 12) := box27641_5_gram18_run64Rows.map Grid.ofRows
private theorem box27641_5_gram18_run64_eq : (box27641_5_gram18_run32.bind (run row27641Orientation.signs 10 0x906490a36072769197819671a341a940762070a9)) = box27641_5_gram18_run64 := by decide +kernel

private theorem box27641_5_gram18_run : box27641_5_gram14_right.bind (run row27641Orientation.signs 74 0x906490a36072769197819671a341a940762070a971a8a897a097a987a387a18773956094719360727062769197819671a84175a971a87398a897a18471939781a84171a970a97398a897a18771a571939781a84175a971a97398a897a18771a57193a0919781a84175a97398a18771a57193978175a97398a18771939781739871a57193a84175a997a875987398a897a1958593) = box27641_5_gram18_run64 :=
  run_from_eq row27641Orientation.signs 32 42 0x906490a36072769197819671a341a940762070a971a8a897a097a987a387a18773956094719360727062769197819671a84175a971a87398a897a18471939781a84171a970a97398a897a18771a571939781a84175a971a97398a897a18771a57193a0919781a84175a97398a18771a57193978175a97398a18771939781739871a57193a84175a997a875987398a897a1958593 box27641_5_gram18_run0_eq (run_from_eq row27641Orientation.signs 32 10 0x906490a36072769197819671a341a940762070a971a8a897a097a987a387a18773956094719360727062769197819671a84175a971a87398a897a18471939781a84171a970a97398a897a18771a571939781a841 box27641_5_gram18_run32_eq (box27641_5_gram18_run64_eq))

def box27641_5_gram18 : Tree 12 := .close 74 0x906490a36072769197819671a341a940762070a971a8a897a097a987a387a18773956094719360727062769197819671a84175a971a87398a897a18471939781a84171a970a97398a897a18771a571939781a84175a971a97398a897a18771a57193a0919781a84175a97398a18771a57193978175a97398a18771939781739871a57193a84175a997a875987398a897a1958593
private theorem box27641_5_gram18_checked : box27641_5_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_5_gram18_run (by decide +kernel)

def box27641_5_gram14 : Tree 12 := .split 15 0x97a8a8977183739897a8a051a8414031a1956094819396b1439150919031 5 9 (-82533384928395) box27641_5_gram15 box27641_5_gram18
private theorem box27641_5_gram14_checked : box27641_5_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_5_gram14_run box27641_5_gram14_left_eq box27641_5_gram14_right_eq box27641_5_gram15_checked box27641_5_gram18_checked

def box27641_5_gram8 : Tree 12 := .split 0 0x0 1 9 (88187092656645) box27641_5_gram9 box27641_5_gram14
private theorem box27641_5_gram8_checked : box27641_5_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box27641_5_gram8_run box27641_5_gram8_left_eq box27641_5_gram8_right_eq box27641_5_gram9_checked box27641_5_gram14_checked

private def box27641_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram7_right.bind (run row27641Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27641_5_gram19_run0 : Option (Grid 12) := box27641_5_gram19_run0Rows.map Grid.ofRows
private theorem box27641_5_gram19_run0_eq : (box27641_5_gram7_right.bind (run row27641Orientation.signs 1 0x8593)) = box27641_5_gram19_run0 := by decide +kernel

private theorem box27641_5_gram19_run : box27641_5_gram7_right.bind (run row27641Orientation.signs 1 0x8593) = box27641_5_gram19_run0 :=
  box27641_5_gram19_run0_eq

private def box27641_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram19_run0 0 0 1 9 (88187092656645) false).map Grid.toRows)
private def box27641_5_gram19_left : Option (Grid 12) := box27641_5_gram19_leftRows.map Grid.ofRows
private theorem box27641_5_gram19_left_eq : splitChild? row27641Orientation.signs box27641_5_gram19_run0 0 0 1 9 (88187092656645) false = box27641_5_gram19_left := by decide +kernel

private def box27641_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram19_run0 0 0 1 9 (88187092656645) true).map Grid.toRows)
private def box27641_5_gram19_right : Option (Grid 12) := box27641_5_gram19_rightRows.map Grid.ofRows
private theorem box27641_5_gram19_right_eq : splitChild? row27641Orientation.signs box27641_5_gram19_run0 0 0 1 9 (88187092656645) true = box27641_5_gram19_right := by decide +kernel

private def box27641_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram19_left.bind (run row27641Orientation.signs 8 0xa194a96496a1a691a651a19565919641))).map Grid.toRows)
private def box27641_5_gram20_run0 : Option (Grid 12) := box27641_5_gram20_run0Rows.map Grid.ofRows
private theorem box27641_5_gram20_run0_eq : (box27641_5_gram19_left.bind (run row27641Orientation.signs 8 0xa194a96496a1a691a651a19565919641)) = box27641_5_gram20_run0 := by decide +kernel

private theorem box27641_5_gram20_run : box27641_5_gram19_left.bind (run row27641Orientation.signs 8 0xa194a96496a1a691a651a19565919641) = box27641_5_gram20_run0 :=
  box27641_5_gram20_run0_eq

def box27641_5_gram20 : Tree 12 := .close 8 0xa194a96496a1a691a651a19565919641
private theorem box27641_5_gram20_checked : box27641_5_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box27641_5_gram20_run (by decide +kernel)

private def box27641_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram19_right.bind (run row27641Orientation.signs 10 0x718375987398a89775a997a8a841a34181934391))).map Grid.toRows)
private def box27641_5_gram21_run0 : Option (Grid 12) := box27641_5_gram21_run0Rows.map Grid.ofRows
private theorem box27641_5_gram21_run0_eq : (box27641_5_gram19_right.bind (run row27641Orientation.signs 10 0x718375987398a89775a997a8a841a34181934391)) = box27641_5_gram21_run0 := by decide +kernel

private theorem box27641_5_gram21_run : box27641_5_gram19_right.bind (run row27641Orientation.signs 10 0x718375987398a89775a997a8a841a34181934391) = box27641_5_gram21_run0 :=
  box27641_5_gram21_run0_eq

private def box27641_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram21_run0 0 0 5 9 (-40166831134589) false).map Grid.toRows)
private def box27641_5_gram21_left : Option (Grid 12) := box27641_5_gram21_leftRows.map Grid.ofRows
private theorem box27641_5_gram21_left_eq : splitChild? row27641Orientation.signs box27641_5_gram21_run0 0 0 5 9 (-40166831134589) false = box27641_5_gram21_left := by decide +kernel

private def box27641_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram21_run0 0 0 5 9 (-40166831134589) true).map Grid.toRows)
private def box27641_5_gram21_right : Option (Grid 12) := box27641_5_gram21_rightRows.map Grid.ofRows
private theorem box27641_5_gram21_right_eq : splitChild? row27641Orientation.signs box27641_5_gram21_run0 0 0 5 9 (-40166831134589) true = box27641_5_gram21_right := by decide +kernel

private def box27641_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram21_left.bind (run row27641Orientation.signs 30 0xa17575a375937193a34175a97398a387a18771a5739571939781a84175a9a18771a571937183978175a97598739871a59781a841759871a5a1958593))).map Grid.toRows)
private def box27641_5_gram22_run0 : Option (Grid 12) := box27641_5_gram22_run0Rows.map Grid.ofRows
private theorem box27641_5_gram22_run0_eq : (box27641_5_gram21_left.bind (run row27641Orientation.signs 30 0xa17575a375937193a34175a97398a387a18771a5739571939781a84175a9a18771a571937183978175a97598739871a59781a841759871a5a1958593)) = box27641_5_gram22_run0 := by decide +kernel

private theorem box27641_5_gram22_run : box27641_5_gram21_left.bind (run row27641Orientation.signs 30 0xa17575a375937193a34175a97398a387a18771a5739571939781a84175a9a18771a571937183978175a97598739871a59781a841759871a5a1958593) = box27641_5_gram22_run0 :=
  box27641_5_gram22_run0_eq

def box27641_5_gram22 : Tree 12 := .close 30 0xa17575a375937193a34175a97398a387a18771a5739571939781a84175a9a18771a571937183978175a97598739871a59781a841759871a5a1958593
private theorem box27641_5_gram22_checked : box27641_5_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box27641_5_gram22_run (by decide +kernel)

private def box27641_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram21_right.bind (run row27641Orientation.signs 11 0x75a375935341549075a97398a38797a5a39573955091))).map Grid.toRows)
private def box27641_5_gram23_run0 : Option (Grid 12) := box27641_5_gram23_run0Rows.map Grid.ofRows
private theorem box27641_5_gram23_run0_eq : (box27641_5_gram21_right.bind (run row27641Orientation.signs 11 0x75a375935341549075a97398a38797a5a39573955091)) = box27641_5_gram23_run0 := by decide +kernel

private theorem box27641_5_gram23_run : box27641_5_gram21_right.bind (run row27641Orientation.signs 11 0x75a375935341549075a97398a38797a5a39573955091) = box27641_5_gram23_run0 :=
  box27641_5_gram23_run0_eq

def box27641_5_gram23 : Tree 12 := .close 11 0x75a375935341549075a97398a38797a5a39573955091
private theorem box27641_5_gram23_checked : box27641_5_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box27641_5_gram23_run (by decide +kernel)

def box27641_5_gram21 : Tree 12 := .split 10 0x718375987398a89775a997a8a841a34181934391 5 9 (-40166831134589) box27641_5_gram22 box27641_5_gram23
private theorem box27641_5_gram21_checked : box27641_5_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box27641_5_gram21_run box27641_5_gram21_left_eq box27641_5_gram21_right_eq box27641_5_gram22_checked box27641_5_gram23_checked

def box27641_5_gram19 : Tree 12 := .split 1 0x8593 1 9 (88187092656645) box27641_5_gram20 box27641_5_gram21
private theorem box27641_5_gram19_checked : box27641_5_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box27641_5_gram19_run box27641_5_gram19_left_eq box27641_5_gram19_right_eq box27641_5_gram20_checked box27641_5_gram21_checked

def box27641_5_gram7 : Tree 12 := .split 2 0xa897a194 5 9 (-61350108031492) box27641_5_gram8 box27641_5_gram19
private theorem box27641_5_gram7_checked : box27641_5_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27641_5_gram7_run box27641_5_gram7_left_eq box27641_5_gram7_right_eq box27641_5_gram8_checked box27641_5_gram19_checked

private def box27641_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram6_right.bind (run row27641Orientation.signs 8 0x321021606021216060212160609496b1))).map Grid.toRows)
private def box27641_5_gram24_run0 : Option (Grid 12) := box27641_5_gram24_run0Rows.map Grid.ofRows
private theorem box27641_5_gram24_run0_eq : (box27641_5_gram6_right.bind (run row27641Orientation.signs 8 0x321021606021216060212160609496b1)) = box27641_5_gram24_run0 := by decide +kernel

private theorem box27641_5_gram24_run : box27641_5_gram6_right.bind (run row27641Orientation.signs 8 0x321021606021216060212160609496b1) = box27641_5_gram24_run0 :=
  box27641_5_gram24_run0_eq

private def box27641_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram24_run0 0 0 5 9 (-61350108031492) false).map Grid.toRows)
private def box27641_5_gram24_left : Option (Grid 12) := box27641_5_gram24_leftRows.map Grid.ofRows
private theorem box27641_5_gram24_left_eq : splitChild? row27641Orientation.signs box27641_5_gram24_run0 0 0 5 9 (-61350108031492) false = box27641_5_gram24_left := by decide +kernel

private def box27641_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram24_run0 0 0 5 9 (-61350108031492) true).map Grid.toRows)
private def box27641_5_gram24_right : Option (Grid 12) := box27641_5_gram24_rightRows.map Grid.ofRows
private theorem box27641_5_gram24_right_eq : splitChild? row27641Orientation.signs box27641_5_gram24_run0 0 0 5 9 (-61350108031492) true = box27641_5_gram24_right := by decide +kernel

private def box27641_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram24_left.bind (run row27641Orientation.signs 2 0x97a8a195))).map Grid.toRows)
private def box27641_5_gram25_run0 : Option (Grid 12) := box27641_5_gram25_run0Rows.map Grid.ofRows
private theorem box27641_5_gram25_run0_eq : (box27641_5_gram24_left.bind (run row27641Orientation.signs 2 0x97a8a195)) = box27641_5_gram25_run0 := by decide +kernel

private theorem box27641_5_gram25_run : box27641_5_gram24_left.bind (run row27641Orientation.signs 2 0x97a8a195) = box27641_5_gram25_run0 :=
  box27641_5_gram25_run0_eq

private def box27641_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram25_run0 0 0 1 9 (153579721492783) false).map Grid.toRows)
private def box27641_5_gram25_left : Option (Grid 12) := box27641_5_gram25_leftRows.map Grid.ofRows
private theorem box27641_5_gram25_left_eq : splitChild? row27641Orientation.signs box27641_5_gram25_run0 0 0 1 9 (153579721492783) false = box27641_5_gram25_left := by decide +kernel

private def box27641_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram25_run0 0 0 1 9 (153579721492783) true).map Grid.toRows)
private def box27641_5_gram25_right : Option (Grid 12) := box27641_5_gram25_rightRows.map Grid.ofRows
private theorem box27641_5_gram25_right_eq : splitChild? row27641Orientation.signs box27641_5_gram25_run0 0 0 1 9 (153579721492783) true = box27641_5_gram25_right := by decide +kernel

private def box27641_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram25_left.bind (run row27641Orientation.signs 15 0x93a8a398a897a987a841a34197a8a987a18484934381a841a89781934391))).map Grid.toRows)
private def box27641_5_gram26_run0 : Option (Grid 12) := box27641_5_gram26_run0Rows.map Grid.ofRows
private theorem box27641_5_gram26_run0_eq : (box27641_5_gram25_left.bind (run row27641Orientation.signs 15 0x93a8a398a897a987a841a34197a8a987a18484934381a841a89781934391)) = box27641_5_gram26_run0 := by decide +kernel

private theorem box27641_5_gram26_run : box27641_5_gram25_left.bind (run row27641Orientation.signs 15 0x93a8a398a897a987a841a34197a8a987a18484934381a841a89781934391) = box27641_5_gram26_run0 :=
  box27641_5_gram26_run0_eq

def box27641_5_gram26 : Tree 12 := .close 15 0x93a8a398a897a987a841a34197a8a987a18484934381a841a89781934391
private theorem box27641_5_gram26_checked : box27641_5_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box27641_5_gram26_run (by decide +kernel)

private def box27641_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram25_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_5_gram27_run0 : Option (Grid 12) := box27641_5_gram27_run0Rows.map Grid.ofRows
private theorem box27641_5_gram27_run0_eq : (box27641_5_gram25_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_5_gram27_run0 := by decide +kernel

private theorem box27641_5_gram27_run : box27641_5_gram25_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_5_gram27_run0 :=
  box27641_5_gram27_run0_eq

def box27641_5_gram27 : Tree 12 := .close 1 0x9051
private theorem box27641_5_gram27_checked : box27641_5_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box27641_5_gram27_run (by decide +kernel)

def box27641_5_gram25 : Tree 12 := .split 2 0x97a8a195 1 9 (153579721492783) box27641_5_gram26 box27641_5_gram27
private theorem box27641_5_gram25_checked : box27641_5_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box27641_5_gram25_run box27641_5_gram25_left_eq box27641_5_gram25_right_eq box27641_5_gram26_checked box27641_5_gram27_checked

private def box27641_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram24_right.bind (run row27641Orientation.signs 9 0x7398a89797a87598a89797a8a841a1958593))).map Grid.toRows)
private def box27641_5_gram28_run0 : Option (Grid 12) := box27641_5_gram28_run0Rows.map Grid.ofRows
private theorem box27641_5_gram28_run0_eq : (box27641_5_gram24_right.bind (run row27641Orientation.signs 9 0x7398a89797a87598a89797a8a841a1958593)) = box27641_5_gram28_run0 := by decide +kernel

private theorem box27641_5_gram28_run : box27641_5_gram24_right.bind (run row27641Orientation.signs 9 0x7398a89797a87598a89797a8a841a1958593) = box27641_5_gram28_run0 :=
  box27641_5_gram28_run0_eq

private def box27641_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram28_run0 0 0 1 9 (166732029938955) false).map Grid.toRows)
private def box27641_5_gram28_left : Option (Grid 12) := box27641_5_gram28_leftRows.map Grid.ofRows
private theorem box27641_5_gram28_left_eq : splitChild? row27641Orientation.signs box27641_5_gram28_run0 0 0 1 9 (166732029938955) false = box27641_5_gram28_left := by decide +kernel

private def box27641_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_5_gram28_run0 0 0 1 9 (166732029938955) true).map Grid.toRows)
private def box27641_5_gram28_right : Option (Grid 12) := box27641_5_gram28_rightRows.map Grid.ofRows
private theorem box27641_5_gram28_right_eq : splitChild? row27641Orientation.signs box27641_5_gram28_run0 0 0 1 9 (166732029938955) true = box27641_5_gram28_right := by decide +kernel

private def box27641_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram28_left.bind (run row27641Orientation.signs 32 0x51a7a18771a575a375937193a841a34175a97398a897a387a18771a5739571939781a84175a997a875987398a897a18771a57193a84175a997a875987398a897a18771a57395a1937193a84175a997a875987398a897a3877395a19375a997a87398a897a387739575a997a871834381a841a34181934391))).map Grid.toRows)
private def box27641_5_gram29_run0 : Option (Grid 12) := box27641_5_gram29_run0Rows.map Grid.ofRows
private theorem box27641_5_gram29_run0_eq : (box27641_5_gram28_left.bind (run row27641Orientation.signs 32 0x51a7a18771a575a375937193a841a34175a97398a897a387a18771a5739571939781a84175a997a875987398a897a18771a57193a84175a997a875987398a897a18771a57395a1937193a84175a997a875987398a897a3877395a19375a997a87398a897a387739575a997a871834381a841a34181934391)) = box27641_5_gram29_run0 := by decide +kernel

private def box27641_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram29_run0.bind (run row27641Orientation.signs 28 0x51a7a18771a575a375937193a841a34175a97398a897a387a18771a5739571939781a84175a997a875987398a897a18771a57193a84175a9))).map Grid.toRows)
private def box27641_5_gram29_run32 : Option (Grid 12) := box27641_5_gram29_run32Rows.map Grid.ofRows
private theorem box27641_5_gram29_run32_eq : (box27641_5_gram29_run0.bind (run row27641Orientation.signs 28 0x51a7a18771a575a375937193a841a34175a97398a897a387a18771a5739571939781a84175a997a875987398a897a18771a57193a84175a9)) = box27641_5_gram29_run32 := by decide +kernel

private theorem box27641_5_gram29_run : box27641_5_gram28_left.bind (run row27641Orientation.signs 60 0x51a7a18771a575a375937193a841a34175a97398a897a387a18771a5739571939781a84175a997a875987398a897a18771a57193a84175a997a875987398a897a18771a57395a1937193a84175a997a875987398a897a3877395a19375a997a87398a897a387739575a997a871834381a841a34181934391) = box27641_5_gram29_run32 :=
  run_from_eq row27641Orientation.signs 32 28 0x51a7a18771a575a375937193a841a34175a97398a897a387a18771a5739571939781a84175a997a875987398a897a18771a57193a84175a997a875987398a897a18771a57395a1937193a84175a997a875987398a897a3877395a19375a997a87398a897a387739575a997a871834381a841a34181934391 box27641_5_gram29_run0_eq (box27641_5_gram29_run32_eq)

def box27641_5_gram29 : Tree 12 := .close 60 0x51a7a18771a575a375937193a841a34175a97398a897a387a18771a5739571939781a84175a997a875987398a897a18771a57193a84175a997a875987398a897a18771a57395a1937193a84175a997a875987398a897a3877395a19375a997a87398a897a387739575a997a871834381a841a34181934391
private theorem box27641_5_gram29_checked : box27641_5_gram29.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27641_5_gram29_run (by decide +kernel)

private def box27641_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_5_gram28_right.bind (run row27641Orientation.signs 25 0x613263b132b1b26121306320612063103210609432b14081b26180316021849021808230b19381938093804396b143919031))).map Grid.toRows)
private def box27641_5_gram30_run0 : Option (Grid 12) := box27641_5_gram30_run0Rows.map Grid.ofRows
private theorem box27641_5_gram30_run0_eq : (box27641_5_gram28_right.bind (run row27641Orientation.signs 25 0x613263b132b1b26121306320612063103210609432b14081b26180316021849021808230b19381938093804396b143919031)) = box27641_5_gram30_run0 := by decide +kernel

private theorem box27641_5_gram30_run : box27641_5_gram28_right.bind (run row27641Orientation.signs 25 0x613263b132b1b26121306320612063103210609432b14081b26180316021849021808230b19381938093804396b143919031) = box27641_5_gram30_run0 :=
  box27641_5_gram30_run0_eq

def box27641_5_gram30 : Tree 12 := .close 25 0x613263b132b1b26121306320612063103210609432b14081b26180316021849021808230b19381938093804396b143919031
private theorem box27641_5_gram30_checked : box27641_5_gram30.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box27641_5_gram30_run (by decide +kernel)

def box27641_5_gram28 : Tree 12 := .split 9 0x7398a89797a87598a89797a8a841a1958593 1 9 (166732029938955) box27641_5_gram29 box27641_5_gram30
private theorem box27641_5_gram28_checked : box27641_5_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box27641_5_gram28_run box27641_5_gram28_left_eq box27641_5_gram28_right_eq box27641_5_gram29_checked box27641_5_gram30_checked

def box27641_5_gram24 : Tree 12 := .split 8 0x321021606021216060212160609496b1 5 9 (-61350108031492) box27641_5_gram25 box27641_5_gram28
private theorem box27641_5_gram24_checked : box27641_5_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27641_5_gram24_run box27641_5_gram24_left_eq box27641_5_gram24_right_eq box27641_5_gram25_checked box27641_5_gram28_checked

def box27641_5_gram6 : Tree 12 := .split 0 0x0 1 9 (127459561297800) box27641_5_gram7 box27641_5_gram24
private theorem box27641_5_gram6_checked : box27641_5_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_5_gram6_run box27641_5_gram6_left_eq box27641_5_gram6_right_eq box27641_5_gram7_checked box27641_5_gram24_checked

def box27641_5_gram0 : Tree 12 := .split 2 0x91848531 5 9 (-103716661825298) box27641_5_gram1 box27641_5_gram6
private theorem box27641_5_gram0_checked : box27641_5_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_5_start = true :=
  Tree.checkToFrom_split_eq box27641_5_gram0_run box27641_5_gram0_left_eq box27641_5_gram0_right_eq box27641_5_gram1_checked box27641_5_gram6_checked

def box27641_5 : CoherenceTree 12 := .box box27641_5_gram0

theorem box27641_5_checked : box27641_5.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27641_5_gram0)
    box27641_5_start_eq box27641_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
