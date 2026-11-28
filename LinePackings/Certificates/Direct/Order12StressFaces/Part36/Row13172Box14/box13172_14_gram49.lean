module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.Bounds

/-! # Gram checks for row 13172 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram31_right.bind (run row13172Orientation.signs 4 0xb3a4b0a4a0434031))).map Grid.toRows)
private def box13172_14_gram49_run0 : Option (Grid 12) := box13172_14_gram49_run0Rows.map Grid.ofRows
private theorem box13172_14_gram49_run0_eq : (box13172_14_gram31_right.bind (run row13172Orientation.signs 4 0xb3a4b0a4a0434031)) = box13172_14_gram49_run0 := by decide +kernel

private theorem box13172_14_gram49_run : box13172_14_gram31_right.bind (run row13172Orientation.signs 4 0xb3a4b0a4a0434031) = box13172_14_gram49_run0 :=
  box13172_14_gram49_run0_eq

private def box13172_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram49_run0 0 0 3 10 (-117924729310896) false).map Grid.toRows)
private def box13172_14_gram49_left : Option (Grid 12) := box13172_14_gram49_leftRows.map Grid.ofRows
private theorem box13172_14_gram49_left_eq : splitChild? row13172Orientation.signs box13172_14_gram49_run0 0 0 3 10 (-117924729310896) false = box13172_14_gram49_left := by decide +kernel

private def box13172_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram49_run0 0 0 3 10 (-117924729310896) true).map Grid.toRows)
private def box13172_14_gram49_right : Option (Grid 12) := box13172_14_gram49_rightRows.map Grid.ofRows
private theorem box13172_14_gram49_right_eq : splitChild? row13172Orientation.signs box13172_14_gram49_run0 0 0 3 10 (-117924729310896) true = box13172_14_gram49_right := by decide +kernel

private def box13172_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram49_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_14_gram50_run0 : Option (Grid 12) := box13172_14_gram50_run0Rows.map Grid.ofRows
private theorem box13172_14_gram50_run0_eq : (box13172_14_gram49_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_14_gram50_run0 := by decide +kernel

private theorem box13172_14_gram50_run : box13172_14_gram49_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_14_gram50_run0 :=
  box13172_14_gram50_run0_eq

def box13172_14_gram50 : Tree 12 := .close 1 0xa043
private theorem box13172_14_gram50_checked : box13172_14_gram50.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram50_run (by decide +kernel)

private def box13172_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram49_right.bind (run row13172Orientation.signs 7 0xa8b3a873b3a7b740874070a3a043))).map Grid.toRows)
private def box13172_14_gram51_run0 : Option (Grid 12) := box13172_14_gram51_run0Rows.map Grid.ofRows
private theorem box13172_14_gram51_run0_eq : (box13172_14_gram49_right.bind (run row13172Orientation.signs 7 0xa8b3a873b3a7b740874070a3a043)) = box13172_14_gram51_run0 := by decide +kernel

private theorem box13172_14_gram51_run : box13172_14_gram49_right.bind (run row13172Orientation.signs 7 0xa8b3a873b3a7b740874070a3a043) = box13172_14_gram51_run0 :=
  box13172_14_gram51_run0_eq

private def box13172_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram51_run0 0 0 3 4 (98751829114774) false).map Grid.toRows)
private def box13172_14_gram51_left : Option (Grid 12) := box13172_14_gram51_leftRows.map Grid.ofRows
private theorem box13172_14_gram51_left_eq : splitChild? row13172Orientation.signs box13172_14_gram51_run0 0 0 3 4 (98751829114774) false = box13172_14_gram51_left := by decide +kernel

private def box13172_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram51_run0 0 0 3 4 (98751829114774) true).map Grid.toRows)
private def box13172_14_gram51_right : Option (Grid 12) := box13172_14_gram51_rightRows.map Grid.ofRows
private theorem box13172_14_gram51_right_eq : splitChild? row13172Orientation.signs box13172_14_gram51_run0 0 0 3 4 (98751829114774) true = box13172_14_gram51_right := by decide +kernel

private def box13172_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram51_left.bind (run row13172Orientation.signs 32 0x213032a042a6a27676a363a093b863a860a89286a0b4a8b3b0438043b341b14086b9b3a786b384b3b7a3a8738473a943b04363b993b890b8b3a787a3a873b043b7408740b0a8b3a4b0a4a043704390414031))).map Grid.toRows)
private def box13172_14_gram52_run0 : Option (Grid 12) := box13172_14_gram52_run0Rows.map Grid.ofRows
private theorem box13172_14_gram52_run0_eq : (box13172_14_gram51_left.bind (run row13172Orientation.signs 32 0x213032a042a6a27676a363a093b863a860a89286a0b4a8b3b0438043b341b14086b9b3a786b384b3b7a3a8738473a943b04363b993b890b8b3a787a3a873b043b7408740b0a8b3a4b0a4a043704390414031)) = box13172_14_gram52_run0 := by decide +kernel

private def box13172_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram52_run0.bind (run row13172Orientation.signs 9 0x213032a042a6a27676a363a093b863a860a8))).map Grid.toRows)
private def box13172_14_gram52_run32 : Option (Grid 12) := box13172_14_gram52_run32Rows.map Grid.ofRows
private theorem box13172_14_gram52_run32_eq : (box13172_14_gram52_run0.bind (run row13172Orientation.signs 9 0x213032a042a6a27676a363a093b863a860a8)) = box13172_14_gram52_run32 := by decide +kernel

private theorem box13172_14_gram52_run : box13172_14_gram51_left.bind (run row13172Orientation.signs 41 0x213032a042a6a27676a363a093b863a860a89286a0b4a8b3b0438043b341b14086b9b3a786b384b3b7a3a8738473a943b04363b993b890b8b3a787a3a873b043b7408740b0a8b3a4b0a4a043704390414031) = box13172_14_gram52_run32 :=
  run_from_eq row13172Orientation.signs 32 9 0x213032a042a6a27676a363a093b863a860a89286a0b4a8b3b0438043b341b14086b9b3a786b384b3b7a3a8738473a943b04363b993b890b8b3a787a3a873b043b7408740b0a8b3a4b0a4a043704390414031 box13172_14_gram52_run0_eq (box13172_14_gram52_run32_eq)

private def box13172_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram52_run32 0 0 3 10 (-112846690842473) false).map Grid.toRows)
private def box13172_14_gram52_left : Option (Grid 12) := box13172_14_gram52_leftRows.map Grid.ofRows
private theorem box13172_14_gram52_left_eq : splitChild? row13172Orientation.signs box13172_14_gram52_run32 0 0 3 10 (-112846690842473) false = box13172_14_gram52_left := by decide +kernel

private def box13172_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram52_run32 0 0 3 10 (-112846690842473) true).map Grid.toRows)
private def box13172_14_gram52_right : Option (Grid 12) := box13172_14_gram52_rightRows.map Grid.ofRows
private theorem box13172_14_gram52_right_eq : splitChild? row13172Orientation.signs box13172_14_gram52_run32 0 0 3 10 (-112846690842473) true = box13172_14_gram52_right := by decide +kernel

private def box13172_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram52_left.bind (run row13172Orientation.signs 7 0x80948043849090a684a3a943a043))).map Grid.toRows)
private def box13172_14_gram53_run0 : Option (Grid 12) := box13172_14_gram53_run0Rows.map Grid.ofRows
private theorem box13172_14_gram53_run0_eq : (box13172_14_gram52_left.bind (run row13172Orientation.signs 7 0x80948043849090a684a3a943a043)) = box13172_14_gram53_run0 := by decide +kernel

private theorem box13172_14_gram53_run : box13172_14_gram52_left.bind (run row13172Orientation.signs 7 0x80948043849090a684a3a943a043) = box13172_14_gram53_run0 :=
  box13172_14_gram53_run0_eq

def box13172_14_gram53 : Tree 12 := .close 7 0x80948043849090a684a3a943a043
private theorem box13172_14_gram53_checked : box13172_14_gram53.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram53_run (by decide +kernel)

private def box13172_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram52_right.bind (run row13172Orientation.signs 32 0xa296a08670a3804390628490a980a940a08692438043906242318490324021309243804390624231849032402130924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b592438043423132a02130a9b8b296a29642b5a0b4a8b384b39243b0439043423132a02130a9b893b8b3a8b3a742a6b296a27676a3a8739243423163a032a0))).map Grid.toRows)
private def box13172_14_gram54_run0 : Option (Grid 12) := box13172_14_gram54_run0Rows.map Grid.ofRows
private theorem box13172_14_gram54_run0_eq : (box13172_14_gram52_right.bind (run row13172Orientation.signs 32 0xa296a08670a3804390628490a980a940a08692438043906242318490324021309243804390624231849032402130924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b592438043423132a02130a9b8b296a29642b5a0b4a8b384b39243b0439043423132a02130a9b893b8b3a8b3a742a6b296a27676a3a8739243423163a032a0)) = box13172_14_gram54_run0 := by decide +kernel

private def box13172_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram54_run0.bind (run row13172Orientation.signs 32 0xa296a08670a3804390628490a980a940a08692438043906242318490324021309243804390624231849032402130924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a296))).map Grid.toRows)
private def box13172_14_gram54_run32 : Option (Grid 12) := box13172_14_gram54_run32Rows.map Grid.ofRows
private theorem box13172_14_gram54_run32_eq : (box13172_14_gram54_run0.bind (run row13172Orientation.signs 32 0xa296a08670a3804390628490a980a940a08692438043906242318490324021309243804390624231849032402130924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a296)) = box13172_14_gram54_run32 := by decide +kernel

private def box13172_14_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram54_run32.bind (run row13172Orientation.signs 31 0xa296a08670a3804390628490a980a940a08692438043906242318490324021309243804390624231849032402130924380439062423184903240213042b5))).map Grid.toRows)
private def box13172_14_gram54_run64 : Option (Grid 12) := box13172_14_gram54_run64Rows.map Grid.ofRows
private theorem box13172_14_gram54_run64_eq : (box13172_14_gram54_run32.bind (run row13172Orientation.signs 31 0xa296a08670a3804390628490a980a940a08692438043906242318490324021309243804390624231849032402130924380439062423184903240213042b5)) = box13172_14_gram54_run64 := by decide +kernel

private theorem box13172_14_gram54_run : box13172_14_gram52_right.bind (run row13172Orientation.signs 95 0xa296a08670a3804390628490a980a940a08692438043906242318490324021309243804390624231849032402130924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b592438043423132a02130a9b8b296a29642b5a0b4a8b384b39243b0439043423132a02130a9b893b8b3a8b3a742a6b296a27676a3a8739243423163a032a0) = box13172_14_gram54_run64 :=
  run_from_eq row13172Orientation.signs 32 63 0xa296a08670a3804390628490a980a940a08692438043906242318490324021309243804390624231849032402130924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b592438043423132a02130a9b8b296a29642b5a0b4a8b384b39243b0439043423132a02130a9b893b8b3a8b3a742a6b296a27676a3a8739243423163a032a0 box13172_14_gram54_run0_eq (run_from_eq row13172Orientation.signs 32 31 0xa296a08670a3804390628490a980a940a08692438043906242318490324021309243804390624231849032402130924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a296 box13172_14_gram54_run32_eq (box13172_14_gram54_run64_eq))

private def box13172_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram54_run64 0 0 3 4 (93753724339341) false).map Grid.toRows)
private def box13172_14_gram54_left : Option (Grid 12) := box13172_14_gram54_leftRows.map Grid.ofRows
private theorem box13172_14_gram54_left_eq : splitChild? row13172Orientation.signs box13172_14_gram54_run64 0 0 3 4 (93753724339341) false = box13172_14_gram54_left := by decide +kernel

private def box13172_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram54_run64 0 0 3 4 (93753724339341) true).map Grid.toRows)
private def box13172_14_gram54_right : Option (Grid 12) := box13172_14_gram54_rightRows.map Grid.ofRows
private theorem box13172_14_gram54_right_eq : splitChild? row13172Orientation.signs box13172_14_gram54_run64 0 0 3 4 (93753724339341) true = box13172_14_gram54_right := by decide +kernel

private def box13172_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram54_left.bind (run row13172Orientation.signs 20 0x312032a721a7a2967285827582a372a37183a87387439243824381438490a9808170a940a8403240))).map Grid.toRows)
private def box13172_14_gram55_run0 : Option (Grid 12) := box13172_14_gram55_run0Rows.map Grid.ofRows
private theorem box13172_14_gram55_run0_eq : (box13172_14_gram54_left.bind (run row13172Orientation.signs 20 0x312032a721a7a2967285827582a372a37183a87387439243824381438490a9808170a940a8403240)) = box13172_14_gram55_run0 := by decide +kernel

private theorem box13172_14_gram55_run : box13172_14_gram54_left.bind (run row13172Orientation.signs 20 0x312032a721a7a2967285827582a372a37183a87387439243824381438490a9808170a940a8403240) = box13172_14_gram55_run0 :=
  box13172_14_gram55_run0_eq

def box13172_14_gram55 : Tree 12 := .close 20 0x312032a721a7a2967285827582a372a37183a87387439243824381438490a9808170a940a8403240
private theorem box13172_14_gram55_checked : box13172_14_gram55.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram55_run (by decide +kernel)

private def box13172_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram54_right.bind (run row13172Orientation.signs 7 0x409890a684a3a943a04380434031))).map Grid.toRows)
private def box13172_14_gram56_run0 : Option (Grid 12) := box13172_14_gram56_run0Rows.map Grid.ofRows
private theorem box13172_14_gram56_run0_eq : (box13172_14_gram54_right.bind (run row13172Orientation.signs 7 0x409890a684a3a943a04380434031)) = box13172_14_gram56_run0 := by decide +kernel

private theorem box13172_14_gram56_run : box13172_14_gram54_right.bind (run row13172Orientation.signs 7 0x409890a684a3a943a04380434031) = box13172_14_gram56_run0 :=
  box13172_14_gram56_run0_eq

def box13172_14_gram56 : Tree 12 := .close 7 0x409890a684a3a943a04380434031
private theorem box13172_14_gram56_checked : box13172_14_gram56.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box13172_14_gram56_run (by decide +kernel)

def box13172_14_gram54 : Tree 12 := .split 95 0xa296a08670a3804390628490a980a940a08692438043906242318490324021309243804390624231849032402130924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b592438043423132a02130a9b8b296a29642b5a0b4a8b384b39243b0439043423132a02130a9b893b8b3a8b3a742a6b296a27676a3a8739243423163a032a0 3 4 (93753724339341) box13172_14_gram55 box13172_14_gram56
private theorem box13172_14_gram54_checked : box13172_14_gram54.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram52_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram54_run box13172_14_gram54_left_eq box13172_14_gram54_right_eq box13172_14_gram55_checked box13172_14_gram56_checked

def box13172_14_gram52 : Tree 12 := .split 41 0x213032a042a6a27676a363a093b863a860a89286a0b4a8b3b0438043b341b14086b9b3a786b384b3b7a3a8738473a943b04363b993b890b8b3a787a3a873b043b7408740b0a8b3a4b0a4a043704390414031 3 10 (-112846690842473) box13172_14_gram53 box13172_14_gram54
private theorem box13172_14_gram52_checked : box13172_14_gram52.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram52_run box13172_14_gram52_left_eq box13172_14_gram52_right_eq box13172_14_gram53_checked box13172_14_gram54_checked

private def box13172_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram51_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_14_gram57_run0 : Option (Grid 12) := box13172_14_gram57_run0Rows.map Grid.ofRows
private theorem box13172_14_gram57_run0_eq : (box13172_14_gram51_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_14_gram57_run0 := by decide +kernel

private theorem box13172_14_gram57_run : box13172_14_gram51_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_14_gram57_run0 :=
  box13172_14_gram57_run0_eq

def box13172_14_gram57 : Tree 12 := .close 1 0xa043
private theorem box13172_14_gram57_checked : box13172_14_gram57.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box13172_14_gram57_run (by decide +kernel)

def box13172_14_gram51 : Tree 12 := .split 7 0xa8b3a873b3a7b740874070a3a043 3 4 (98751829114774) box13172_14_gram52 box13172_14_gram57
private theorem box13172_14_gram51_checked : box13172_14_gram51.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram51_run box13172_14_gram51_left_eq box13172_14_gram51_right_eq box13172_14_gram52_checked box13172_14_gram57_checked

def box13172_14_gram49 : Tree 12 := .split 4 0xb3a4b0a4a0434031 3 10 (-117924729310896) box13172_14_gram50 box13172_14_gram51
theorem box13172_14_gram49_checked : box13172_14_gram49.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram49_run box13172_14_gram49_left_eq box13172_14_gram49_right_eq box13172_14_gram50_checked box13172_14_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
