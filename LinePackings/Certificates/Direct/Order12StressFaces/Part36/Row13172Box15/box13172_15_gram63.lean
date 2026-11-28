module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

/-! # Gram checks for row 13172 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram33_right.bind (run row13172Orientation.signs 9 0xb0a8a8b3a8738740b3a4b0a4a04370434031))).map Grid.toRows)
private def box13172_15_gram63_run0 : Option (Grid 12) := box13172_15_gram63_run0Rows.map Grid.ofRows
private theorem box13172_15_gram63_run0_eq : (box13172_15_gram33_right.bind (run row13172Orientation.signs 9 0xb0a8a8b3a8738740b3a4b0a4a04370434031)) = box13172_15_gram63_run0 := by decide +kernel

private theorem box13172_15_gram63_run : box13172_15_gram33_right.bind (run row13172Orientation.signs 9 0xb0a8a8b3a8738740b3a4b0a4a04370434031) = box13172_15_gram63_run0 :=
  box13172_15_gram63_run0_eq

private def box13172_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram63_run0 0 0 3 10 (-119519207845626) false).map Grid.toRows)
private def box13172_15_gram63_left : Option (Grid 12) := box13172_15_gram63_leftRows.map Grid.ofRows
private theorem box13172_15_gram63_left_eq : splitChild? row13172Orientation.signs box13172_15_gram63_run0 0 0 3 10 (-119519207845626) false = box13172_15_gram63_left := by decide +kernel

private def box13172_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram63_run0 0 0 3 10 (-119519207845626) true).map Grid.toRows)
private def box13172_15_gram63_right : Option (Grid 12) := box13172_15_gram63_rightRows.map Grid.ofRows
private theorem box13172_15_gram63_right_eq : splitChild? row13172Orientation.signs box13172_15_gram63_run0 0 0 3 10 (-119519207845626) true = box13172_15_gram63_right := by decide +kernel

private def box13172_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram63_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_15_gram64_run0 : Option (Grid 12) := box13172_15_gram64_run0Rows.map Grid.ofRows
private theorem box13172_15_gram64_run0_eq : (box13172_15_gram63_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_15_gram64_run0 := by decide +kernel

private theorem box13172_15_gram64_run : box13172_15_gram63_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_15_gram64_run0 :=
  box13172_15_gram64_run0_eq

def box13172_15_gram64 : Tree 12 := .close 1 0xa043
private theorem box13172_15_gram64_checked : box13172_15_gram64.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram64_run (by decide +kernel)

private def box13172_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram63_right.bind (run row13172Orientation.signs 32 0xb3a742a69286a276b7a376a3b78387a363a032a0a0b4a8b3b04360a8b3a784a3b783a87387a3a873874084a370a3a276a0b4a8b376a360a3a873b043904186b9b3a786b39143b74063b993b863b8b0a8b3a770a3a043b740))).map Grid.toRows)
private def box13172_15_gram65_run0 : Option (Grid 12) := box13172_15_gram65_run0Rows.map Grid.ofRows
private theorem box13172_15_gram65_run0_eq : (box13172_15_gram63_right.bind (run row13172Orientation.signs 32 0xb3a742a69286a276b7a376a3b78387a363a032a0a0b4a8b3b04360a8b3a784a3b783a87387a3a873874084a370a3a276a0b4a8b376a360a3a873b043904186b9b3a786b39143b74063b993b863b8b0a8b3a770a3a043b740)) = box13172_15_gram65_run0 := by decide +kernel

private def box13172_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram65_run0.bind (run row13172Orientation.signs 12 0xb3a742a69286a276b7a376a3b78387a363a032a0a0b4a8b3))).map Grid.toRows)
private def box13172_15_gram65_run32 : Option (Grid 12) := box13172_15_gram65_run32Rows.map Grid.ofRows
private theorem box13172_15_gram65_run32_eq : (box13172_15_gram65_run0.bind (run row13172Orientation.signs 12 0xb3a742a69286a276b7a376a3b78387a363a032a0a0b4a8b3)) = box13172_15_gram65_run32 := by decide +kernel

private theorem box13172_15_gram65_run : box13172_15_gram63_right.bind (run row13172Orientation.signs 44 0xb3a742a69286a276b7a376a3b78387a363a032a0a0b4a8b3b04360a8b3a784a3b783a87387a3a873874084a370a3a276a0b4a8b376a360a3a873b043904186b9b3a786b39143b74063b993b863b8b0a8b3a770a3a043b740) = box13172_15_gram65_run32 :=
  run_from_eq row13172Orientation.signs 32 12 0xb3a742a69286a276b7a376a3b78387a363a032a0a0b4a8b3b04360a8b3a784a3b783a87387a3a873874084a370a3a276a0b4a8b376a360a3a873b043904186b9b3a786b39143b74063b993b863b8b0a8b3a770a3a043b740 box13172_15_gram65_run0_eq (box13172_15_gram65_run32_eq)

private def box13172_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram65_run32 0 0 3 4 (98426773834186) false).map Grid.toRows)
private def box13172_15_gram65_left : Option (Grid 12) := box13172_15_gram65_leftRows.map Grid.ofRows
private theorem box13172_15_gram65_left_eq : splitChild? row13172Orientation.signs box13172_15_gram65_run32 0 0 3 4 (98426773834186) false = box13172_15_gram65_left := by decide +kernel

private def box13172_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram65_run32 0 0 3 4 (98426773834186) true).map Grid.toRows)
private def box13172_15_gram65_right : Option (Grid 12) := box13172_15_gram65_rightRows.map Grid.ofRows
private theorem box13172_15_gram65_right_eq : splitChild? row13172Orientation.signs box13172_15_gram65_run32 0 0 3 4 (98426773834186) true = box13172_15_gram65_right := by decide +kernel

private def box13172_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram65_left.bind (run row13172Orientation.signs 32 0x924380439062423121309243324042b542312130b296924342313240213042b5423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b39243423132a02130b296a29642b39243423132a02130b296a29642b39243423132a0213042a6b296a27684b376a3a94392439043423163a032a063b993b860a8a0b4b3a4b043a04340312130))).map Grid.toRows)
private def box13172_15_gram66_run0 : Option (Grid 12) := box13172_15_gram66_run0Rows.map Grid.ofRows
private theorem box13172_15_gram66_run0_eq : (box13172_15_gram65_left.bind (run row13172Orientation.signs 32 0x924380439062423121309243324042b542312130b296924342313240213042b5423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b39243423132a02130b296a29642b39243423132a02130b296a29642b39243423132a0213042a6b296a27684b376a3a94392439043423163a032a063b993b860a8a0b4b3a4b043a04340312130)) = box13172_15_gram66_run0 := by decide +kernel

private def box13172_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram66_run0.bind (run row13172Orientation.signs 32 0x924380439062423121309243324042b542312130b296924342313240213042b5423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b39243423132a02130b296a296))).map Grid.toRows)
private def box13172_15_gram66_run32 : Option (Grid 12) := box13172_15_gram66_run32Rows.map Grid.ofRows
private theorem box13172_15_gram66_run32_eq : (box13172_15_gram66_run0.bind (run row13172Orientation.signs 32 0x924380439062423121309243324042b542312130b296924342313240213042b5423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b39243423132a02130b296a296)) = box13172_15_gram66_run32 := by decide +kernel

private def box13172_15_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram66_run32.bind (run row13172Orientation.signs 9 0x924380439062423121309243324042b54231))).map Grid.toRows)
private def box13172_15_gram66_run64 : Option (Grid 12) := box13172_15_gram66_run64Rows.map Grid.ofRows
private theorem box13172_15_gram66_run64_eq : (box13172_15_gram66_run32.bind (run row13172Orientation.signs 9 0x924380439062423121309243324042b54231)) = box13172_15_gram66_run64 := by decide +kernel

private theorem box13172_15_gram66_run : box13172_15_gram65_left.bind (run row13172Orientation.signs 73 0x924380439062423121309243324042b542312130b296924342313240213042b5423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b39243423132a02130b296a29642b39243423132a02130b296a29642b39243423132a0213042a6b296a27684b376a3a94392439043423163a032a063b993b860a8a0b4b3a4b043a04340312130) = box13172_15_gram66_run64 :=
  run_from_eq row13172Orientation.signs 32 41 0x924380439062423121309243324042b542312130b296924342313240213042b5423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b39243423132a02130b296a29642b39243423132a02130b296a29642b39243423132a0213042a6b296a27684b376a3a94392439043423163a032a063b993b860a8a0b4b3a4b043a04340312130 box13172_15_gram66_run0_eq (run_from_eq row13172Orientation.signs 32 9 0x924380439062423121309243324042b542312130b296924342313240213042b5423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b39243423132a02130b296a296 box13172_15_gram66_run32_eq (box13172_15_gram66_run64_eq))

private def box13172_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram66_run64 0 0 3 10 (-114509227300970) false).map Grid.toRows)
private def box13172_15_gram66_left : Option (Grid 12) := box13172_15_gram66_leftRows.map Grid.ofRows
private theorem box13172_15_gram66_left_eq : splitChild? row13172Orientation.signs box13172_15_gram66_run64 0 0 3 10 (-114509227300970) false = box13172_15_gram66_left := by decide +kernel

private def box13172_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram66_run64 0 0 3 10 (-114509227300970) true).map Grid.toRows)
private def box13172_15_gram66_right : Option (Grid 12) := box13172_15_gram66_rightRows.map Grid.ofRows
private theorem box13172_15_gram66_right_eq : splitChild? row13172Orientation.signs box13172_15_gram66_run64 0 0 3 10 (-114509227300970) true = box13172_15_gram66_right := by decide +kernel

private def box13172_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram66_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_15_gram67_run0 : Option (Grid 12) := box13172_15_gram67_run0Rows.map Grid.ofRows
private theorem box13172_15_gram67_run0_eq : (box13172_15_gram66_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_15_gram67_run0 := by decide +kernel

private theorem box13172_15_gram67_run : box13172_15_gram66_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_15_gram67_run0 :=
  box13172_15_gram67_run0_eq

def box13172_15_gram67 : Tree 12 := .close 1 0xa043
private theorem box13172_15_gram67_checked : box13172_15_gram67.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram66_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram67_run (by decide +kernel)

private def box13172_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram66_right.bind (run row13172Orientation.signs 32 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a9403240213086b993b8a086b9a442a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a8439243804342318490a980a94032402130a296a08642a3a84380438490a980a9403240a296a086804390628490a980a940a08692438043906242318490213092438043906284903240a8b3924380439062423184902130b3a784a3a87392438043906284903240))).map Grid.toRows)
private def box13172_15_gram68_run0 : Option (Grid 12) := box13172_15_gram68_run0Rows.map Grid.ofRows
private theorem box13172_15_gram68_run0_eq : (box13172_15_gram66_right.bind (run row13172Orientation.signs 32 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a9403240213086b993b8a086b9a442a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a8439243804342318490a980a94032402130a296a08642a3a84380438490a980a9403240a296a086804390628490a980a940a08692438043906242318490213092438043906284903240a8b3924380439062423184902130b3a784a3a87392438043906284903240)) = box13172_15_gram68_run0 := by decide +kernel

private def box13172_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram68_run0.bind (run row13172Orientation.signs 32 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a9403240213086b993b8a086b9a442a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a8439243804342318490a980a94032402130a296a08642a3a84380438490a980a9403240a296a086))).map Grid.toRows)
private def box13172_15_gram68_run32 : Option (Grid 12) := box13172_15_gram68_run32Rows.map Grid.ofRows
private theorem box13172_15_gram68_run32_eq : (box13172_15_gram68_run0.bind (run row13172Orientation.signs 32 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a9403240213086b993b8a086b9a442a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a8439243804342318490a980a94032402130a296a08642a3a84380438490a980a9403240a296a086)) = box13172_15_gram68_run32 := by decide +kernel

private def box13172_15_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram68_run32.bind (run row13172Orientation.signs 32 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a9403240213086b993b8a086b9a442a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a843))).map Grid.toRows)
private def box13172_15_gram68_run64 : Option (Grid 12) := box13172_15_gram68_run64Rows.map Grid.ofRows
private theorem box13172_15_gram68_run64_eq : (box13172_15_gram68_run32.bind (run row13172Orientation.signs 32 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a9403240213086b993b8a086b9a442a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a843)) = box13172_15_gram68_run64 := by decide +kernel

private def box13172_15_gram68_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram68_run64.bind (run row13172Orientation.signs 27 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a94032402130))).map Grid.toRows)
private def box13172_15_gram68_run96 : Option (Grid 12) := box13172_15_gram68_run96Rows.map Grid.ofRows
private theorem box13172_15_gram68_run96_eq : (box13172_15_gram68_run64.bind (run row13172Orientation.signs 27 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a94032402130)) = box13172_15_gram68_run96 := by decide +kernel

private theorem box13172_15_gram68_run : box13172_15_gram66_right.bind (run row13172Orientation.signs 123 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a9403240213086b993b8a086b9a442a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a8439243804342318490a980a94032402130a296a08642a3a84380438490a980a9403240a296a086804390628490a980a940a08692438043906242318490213092438043906284903240a8b3924380439062423184902130b3a784a3a87392438043906284903240) = box13172_15_gram68_run96 :=
  run_from_eq row13172Orientation.signs 32 91 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a9403240213086b993b8a086b9a442a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a8439243804342318490a980a94032402130a296a08642a3a84380438490a980a9403240a296a086804390628490a980a940a08692438043906242318490213092438043906284903240a8b3924380439062423184902130b3a784a3a87392438043906284903240 box13172_15_gram68_run0_eq (run_from_eq row13172Orientation.signs 32 59 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a9403240213086b993b8a086b9a442a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a8439243804342318490a980a94032402130a296a08642a3a84380438490a980a9403240a296a086 box13172_15_gram68_run32_eq (run_from_eq row13172Orientation.signs 32 27 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a9403240213086b993b8a086b9a442a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a843 box13172_15_gram68_run64_eq (box13172_15_gram68_run96_eq)))

private def box13172_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram68_run96 0 0 3 4 (93530316557001) false).map Grid.toRows)
private def box13172_15_gram68_left : Option (Grid 12) := box13172_15_gram68_leftRows.map Grid.ofRows
private theorem box13172_15_gram68_left_eq : splitChild? row13172Orientation.signs box13172_15_gram68_run96 0 0 3 4 (93530316557001) false = box13172_15_gram68_left := by decide +kernel

private def box13172_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram68_run96 0 0 3 4 (93530316557001) true).map Grid.toRows)
private def box13172_15_gram68_right : Option (Grid 12) := box13172_15_gram68_rightRows.map Grid.ofRows
private theorem box13172_15_gram68_right_eq : splitChild? row13172Orientation.signs box13172_15_gram68_run96 0 0 3 4 (93530316557001) true = box13172_15_gram68_right := by decide +kernel

private def box13172_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram68_left.bind (run row13172Orientation.signs 31 0x312032a7a2967285827582a372a3a84387439243824321438490a980a940a840324090a6a296a08642a38473a04390438043423140318490a980a9402130))).map Grid.toRows)
private def box13172_15_gram69_run0 : Option (Grid 12) := box13172_15_gram69_run0Rows.map Grid.ofRows
private theorem box13172_15_gram69_run0_eq : (box13172_15_gram68_left.bind (run row13172Orientation.signs 31 0x312032a7a2967285827582a372a3a84387439243824321438490a980a940a840324090a6a296a08642a38473a04390438043423140318490a980a9402130)) = box13172_15_gram69_run0 := by decide +kernel

private theorem box13172_15_gram69_run : box13172_15_gram68_left.bind (run row13172Orientation.signs 31 0x312032a7a2967285827582a372a3a84387439243824321438490a980a940a840324090a6a296a08642a38473a04390438043423140318490a980a9402130) = box13172_15_gram69_run0 :=
  box13172_15_gram69_run0_eq

def box13172_15_gram69 : Tree 12 := .close 31 0x312032a7a2967285827582a372a3a84387439243824321438490a980a940a840324090a6a296a08642a38473a04390438043423140318490a980a9402130
private theorem box13172_15_gram69_checked : box13172_15_gram69.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram69_run (by decide +kernel)

private def box13172_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram68_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_15_gram70_run0 : Option (Grid 12) := box13172_15_gram70_run0Rows.map Grid.ofRows
private theorem box13172_15_gram70_run0_eq : (box13172_15_gram68_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_15_gram70_run0 := by decide +kernel

private theorem box13172_15_gram70_run : box13172_15_gram68_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_15_gram70_run0 :=
  box13172_15_gram70_run0_eq

def box13172_15_gram70 : Tree 12 := .close 1 0xa043
private theorem box13172_15_gram70_checked : box13172_15_gram70.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram70_run (by decide +kernel)

def box13172_15_gram68 : Tree 12 := .split 123 0x86b993b8a296a086b9a4a8439043804390628490a980a94086b993b8a086b9a4a843924390438043906242318490a980a9403240213086b993b8a086b9a442a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a84392438043906242318490a980a94032402130a296a08642a3a8439243804342318490a980a94032402130a296a08642a3a84380438490a980a9403240a296a086804390628490a980a940a08692438043906242318490213092438043906284903240a8b3924380439062423184902130b3a784a3a87392438043906284903240 3 4 (93530316557001) box13172_15_gram69 box13172_15_gram70
private theorem box13172_15_gram68_checked : box13172_15_gram68.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram68_run box13172_15_gram68_left_eq box13172_15_gram68_right_eq box13172_15_gram69_checked box13172_15_gram70_checked

def box13172_15_gram66 : Tree 12 := .split 73 0x924380439062423121309243324042b542312130b296924342313240213042b5423132402130b29642b59243423132a02130b296a29642b59243423132a02130b296a29642b39243423132a02130b296a29642b39243423132a02130b296a29642b39243423132a0213042a6b296a27684b376a3a94392439043423163a032a063b993b860a8a0b4b3a4b043a04340312130 3 10 (-114509227300970) box13172_15_gram67 box13172_15_gram68
private theorem box13172_15_gram66_checked : box13172_15_gram66.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram66_run box13172_15_gram66_left_eq box13172_15_gram66_right_eq box13172_15_gram67_checked box13172_15_gram68_checked

private def box13172_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram65_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_15_gram71_run0 : Option (Grid 12) := box13172_15_gram71_run0Rows.map Grid.ofRows
private theorem box13172_15_gram71_run0_eq : (box13172_15_gram65_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_15_gram71_run0 := by decide +kernel

private theorem box13172_15_gram71_run : box13172_15_gram65_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_15_gram71_run0 :=
  box13172_15_gram71_run0_eq

def box13172_15_gram71 : Tree 12 := .close 1 0xa043
private theorem box13172_15_gram71_checked : box13172_15_gram71.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram71_run (by decide +kernel)

def box13172_15_gram65 : Tree 12 := .split 44 0xb3a742a69286a276b7a376a3b78387a363a032a0a0b4a8b3b04360a8b3a784a3b783a87387a3a873874084a370a3a276a0b4a8b376a360a3a873b043904186b9b3a786b39143b74063b993b863b8b0a8b3a770a3a043b740 3 4 (98426773834186) box13172_15_gram66 box13172_15_gram71
private theorem box13172_15_gram65_checked : box13172_15_gram65.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram65_run box13172_15_gram65_left_eq box13172_15_gram65_right_eq box13172_15_gram66_checked box13172_15_gram71_checked

def box13172_15_gram63 : Tree 12 := .split 9 0xb0a8a8b3a8738740b3a4b0a4a04370434031 3 10 (-119519207845626) box13172_15_gram64 box13172_15_gram65
theorem box13172_15_gram63_checked : box13172_15_gram63.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram63_run box13172_15_gram63_left_eq box13172_15_gram63_right_eq box13172_15_gram64_checked box13172_15_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
