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
private def box27686_6_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram924_left.bind (run row27686Orientation.signs 13 0x21303210a273213032102130321021303210217375a132718731))).map Grid.toRows)
private def box27686_6_gram925_run0 : Option (Grid 12) := box27686_6_gram925_run0Rows.map Grid.ofRows
private theorem box27686_6_gram925_run0_eq : (box27686_6_gram924_left.bind (run row27686Orientation.signs 13 0x21303210a273213032102130321021303210217375a132718731)) = box27686_6_gram925_run0 := by decide +kernel

private theorem box27686_6_gram925_run : box27686_6_gram924_left.bind (run row27686Orientation.signs 13 0x21303210a273213032102130321021303210217375a132718731) = box27686_6_gram925_run0 :=
  box27686_6_gram925_run0_eq

private def box27686_6_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram925_run0 0 0 3 7 (132621962277983) false).map Grid.toRows)
private def box27686_6_gram925_left : Option (Grid 12) := box27686_6_gram925_leftRows.map Grid.ofRows
private theorem box27686_6_gram925_left_eq : splitChild? row27686Orientation.signs box27686_6_gram925_run0 0 0 3 7 (132621962277983) false = box27686_6_gram925_left := by decide +kernel

private def box27686_6_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram925_run0 0 0 3 7 (132621962277983) true).map Grid.toRows)
private def box27686_6_gram925_right : Option (Grid 12) := box27686_6_gram925_rightRows.map Grid.ofRows
private theorem box27686_6_gram925_right_eq : splitChild? row27686Orientation.signs box27686_6_gram925_run0 0 0 3 7 (132621962277983) true = box27686_6_gram925_right := by decide +kernel

private def box27686_6_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram925_left.bind (run row27686Orientation.signs 2 0x82737031))).map Grid.toRows)
private def box27686_6_gram926_run0 : Option (Grid 12) := box27686_6_gram926_run0Rows.map Grid.ofRows
private theorem box27686_6_gram926_run0_eq : (box27686_6_gram925_left.bind (run row27686Orientation.signs 2 0x82737031)) = box27686_6_gram926_run0 := by decide +kernel

private theorem box27686_6_gram926_run : box27686_6_gram925_left.bind (run row27686Orientation.signs 2 0x82737031) = box27686_6_gram926_run0 :=
  box27686_6_gram926_run0_eq

private def box27686_6_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram926_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram926_left : Option (Grid 12) := box27686_6_gram926_leftRows.map Grid.ofRows
private theorem box27686_6_gram926_left_eq : splitChild? row27686Orientation.signs box27686_6_gram926_run0 0 0 1 10 (87423006527693) false = box27686_6_gram926_left := by decide +kernel

private def box27686_6_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram926_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram926_right : Option (Grid 12) := box27686_6_gram926_rightRows.map Grid.ofRows
private theorem box27686_6_gram926_right_eq : splitChild? row27686Orientation.signs box27686_6_gram926_run0 0 0 1 10 (87423006527693) true = box27686_6_gram926_right := by decide +kernel

private def box27686_6_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram926_left.bind (run row27686Orientation.signs 3 0x81a7718387a1))).map Grid.toRows)
private def box27686_6_gram927_run0 : Option (Grid 12) := box27686_6_gram927_run0Rows.map Grid.ofRows
private theorem box27686_6_gram927_run0_eq : (box27686_6_gram926_left.bind (run row27686Orientation.signs 3 0x81a7718387a1)) = box27686_6_gram927_run0 := by decide +kernel

private theorem box27686_6_gram927_run : box27686_6_gram926_left.bind (run row27686Orientation.signs 3 0x81a7718387a1) = box27686_6_gram927_run0 :=
  box27686_6_gram927_run0_eq

def box27686_6_gram927 : Tree 12 := .close 3 0x81a7718387a1
private theorem box27686_6_gram927_checked : box27686_6_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram926_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram927_run (by decide +kernel)

private def box27686_6_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram926_right.bind (run row27686Orientation.signs 19 0x81a77184817487a187418490983084a771838173807387a17051507387a275a182a1a471a271))).map Grid.toRows)
private def box27686_6_gram928_run0 : Option (Grid 12) := box27686_6_gram928_run0Rows.map Grid.ofRows
private theorem box27686_6_gram928_run0_eq : (box27686_6_gram926_right.bind (run row27686Orientation.signs 19 0x81a77184817487a187418490983084a771838173807387a17051507387a275a182a1a471a271)) = box27686_6_gram928_run0 := by decide +kernel

private theorem box27686_6_gram928_run : box27686_6_gram926_right.bind (run row27686Orientation.signs 19 0x81a77184817487a187418490983084a771838173807387a17051507387a275a182a1a471a271) = box27686_6_gram928_run0 :=
  box27686_6_gram928_run0_eq

def box27686_6_gram928 : Tree 12 := .close 19 0x81a77184817487a187418490983084a771838173807387a17051507387a275a182a1a471a271
private theorem box27686_6_gram928_checked : box27686_6_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram926_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram928_run (by decide +kernel)

def box27686_6_gram926 : Tree 12 := .split 2 0x82737031 1 10 (87423006527693) box27686_6_gram927 box27686_6_gram928
private theorem box27686_6_gram926_checked : box27686_6_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram925_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram926_run box27686_6_gram926_left_eq box27686_6_gram926_right_eq box27686_6_gram927_checked box27686_6_gram928_checked

private def box27686_6_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram925_right.bind (run row27686Orientation.signs 11 0x51a7a18787a571a5a1758573713287a1327187317531))).map Grid.toRows)
private def box27686_6_gram929_run0 : Option (Grid 12) := box27686_6_gram929_run0Rows.map Grid.ofRows
private theorem box27686_6_gram929_run0_eq : (box27686_6_gram925_right.bind (run row27686Orientation.signs 11 0x51a7a18787a571a5a1758573713287a1327187317531)) = box27686_6_gram929_run0 := by decide +kernel

private theorem box27686_6_gram929_run : box27686_6_gram925_right.bind (run row27686Orientation.signs 11 0x51a7a18787a571a5a1758573713287a1327187317531) = box27686_6_gram929_run0 :=
  box27686_6_gram929_run0_eq

def box27686_6_gram929 : Tree 12 := .close 11 0x51a7a18787a571a5a1758573713287a1327187317531
private theorem box27686_6_gram929_checked : box27686_6_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram925_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram929_run (by decide +kernel)

def box27686_6_gram925 : Tree 12 := .split 13 0x21303210a273213032102130321021303210217375a132718731 3 7 (132621962277983) box27686_6_gram926 box27686_6_gram929
theorem box27686_6_gram925_checked : box27686_6_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram924_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram925_run box27686_6_gram925_left_eq box27686_6_gram925_right_eq box27686_6_gram926_checked box27686_6_gram929_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
