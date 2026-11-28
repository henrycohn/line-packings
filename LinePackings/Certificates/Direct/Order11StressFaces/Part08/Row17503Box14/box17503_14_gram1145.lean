module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram1145_run : box17503_14_gram1144_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1144_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1144_left

private def box17503_14_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1144_left 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1145_left : Option (Grid 11) := box17503_14_gram1145_leftRows.map Grid.ofRows
private theorem box17503_14_gram1145_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1144_left 0 0 8 10 (-114367572421611) false = box17503_14_gram1145_left := by decide +kernel

private def box17503_14_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1144_left 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1145_right : Option (Grid 11) := box17503_14_gram1145_rightRows.map Grid.ofRows
private theorem box17503_14_gram1145_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1144_left 0 0 8 10 (-114367572421611) true = box17503_14_gram1145_right := by decide +kernel

private def box17503_14_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1145_left.bind (run row17503Orientation.signs 2 0x91a8a285))).map Grid.toRows)
private def box17503_14_gram1146_run0 : Option (Grid 11) := box17503_14_gram1146_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1146_run0_eq : (box17503_14_gram1145_left.bind (run row17503Orientation.signs 2 0x91a8a285)) = box17503_14_gram1146_run0 := by decide +kernel

private theorem box17503_14_gram1146_run : box17503_14_gram1145_left.bind (run row17503Orientation.signs 2 0x91a8a285) = box17503_14_gram1146_run0 :=
  box17503_14_gram1146_run0_eq

private def box17503_14_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1146_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1146_left : Option (Grid 11) := box17503_14_gram1146_leftRows.map Grid.ofRows
private theorem box17503_14_gram1146_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1146_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1146_left := by decide +kernel

private def box17503_14_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1146_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1146_right : Option (Grid 11) := box17503_14_gram1146_rightRows.map Grid.ofRows
private theorem box17503_14_gram1146_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1146_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1146_right := by decide +kernel

private def box17503_14_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1146_left.bind (run row17503Orientation.signs 5 0xa0839083a38193818031))).map Grid.toRows)
private def box17503_14_gram1147_run0 : Option (Grid 11) := box17503_14_gram1147_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1147_run0_eq : (box17503_14_gram1146_left.bind (run row17503Orientation.signs 5 0xa0839083a38193818031)) = box17503_14_gram1147_run0 := by decide +kernel

private theorem box17503_14_gram1147_run : box17503_14_gram1146_left.bind (run row17503Orientation.signs 5 0xa0839083a38193818031) = box17503_14_gram1147_run0 :=
  box17503_14_gram1147_run0_eq

private def box17503_14_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1147_run0 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1147_left : Option (Grid 11) := box17503_14_gram1147_leftRows.map Grid.ofRows
private theorem box17503_14_gram1147_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1147_run0 0 0 1 10 (108203419743134) false = box17503_14_gram1147_left := by decide +kernel

private def box17503_14_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1147_run0 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1147_right : Option (Grid 11) := box17503_14_gram1147_rightRows.map Grid.ofRows
private theorem box17503_14_gram1147_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1147_run0 0 0 1 10 (108203419743134) true = box17503_14_gram1147_right := by decide +kernel

private def box17503_14_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1147_left.bind (run row17503Orientation.signs 8 0x9240421021a94098927690a2905297a192a142a1725121a09276a285718397a187a175a1725182a042a021a0718387a175a1a251a980215051a850a89184908487a384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1148_run0 : Option (Grid 11) := box17503_14_gram1148_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1148_run0_eq : (box17503_14_gram1147_left.bind (run row17503Orientation.signs 8 0x9240421021a94098927690a2905297a192a142a1725121a09276a285718397a187a175a1725182a042a021a0718387a175a1a251a980215051a850a89184908487a384a140a1a381a081)) = box17503_14_gram1148_run0 := by decide +kernel

private def box17503_14_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1148_run0.bind (run row17503Orientation.signs 8 0x9240421021a94098927690a2905297a192a142a1725121a09276a285718397a187a175a1725182a042a021a0718387a175a1a251a980215051a8))).map Grid.toRows)
private def box17503_14_gram1148_run8 : Option (Grid 11) := box17503_14_gram1148_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1148_run8_eq : (box17503_14_gram1148_run0.bind (run row17503Orientation.signs 8 0x9240421021a94098927690a2905297a192a142a1725121a09276a285718397a187a175a1725182a042a021a0718387a175a1a251a980215051a8)) = box17503_14_gram1148_run8 := by decide +kernel

private def box17503_14_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1148_run8.bind (run row17503Orientation.signs 8 0x9240421021a94098927690a2905297a192a142a1725121a09276a285718397a187a175a1725182a042a0))).map Grid.toRows)
private def box17503_14_gram1148_run16 : Option (Grid 11) := box17503_14_gram1148_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1148_run16_eq : (box17503_14_gram1148_run8.bind (run row17503Orientation.signs 8 0x9240421021a94098927690a2905297a192a142a1725121a09276a285718397a187a175a1725182a042a0)) = box17503_14_gram1148_run16 := by decide +kernel

private def box17503_14_gram1148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1148_run16.bind (run row17503Orientation.signs 8 0x9240421021a94098927690a2905297a192a142a1725121a09276))).map Grid.toRows)
private def box17503_14_gram1148_run24 : Option (Grid 11) := box17503_14_gram1148_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1148_run24_eq : (box17503_14_gram1148_run16.bind (run row17503Orientation.signs 8 0x9240421021a94098927690a2905297a192a142a1725121a09276)) = box17503_14_gram1148_run24 := by decide +kernel

private def box17503_14_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1148_run24.bind (run row17503Orientation.signs 5 0x9240421021a940989276))).map Grid.toRows)
private def box17503_14_gram1148_run32 : Option (Grid 11) := box17503_14_gram1148_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1148_run32_eq : (box17503_14_gram1148_run24.bind (run row17503Orientation.signs 5 0x9240421021a940989276)) = box17503_14_gram1148_run32 := by decide +kernel

private theorem box17503_14_gram1148_run : box17503_14_gram1147_left.bind (run row17503Orientation.signs 37 0x9240421021a94098927690a2905297a192a142a1725121a09276a285718397a187a175a1725182a042a021a0718387a175a1a251a980215051a850a89184908487a384a140a1a381a081) = box17503_14_gram1148_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9240421021a94098927690a2905297a192a142a1725121a09276a285718397a187a175a1725182a042a021a0718387a175a1a251a980215051a850a89184908487a384a140a1a381a081 box17503_14_gram1148_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9240421021a94098927690a2905297a192a142a1725121a09276a285718397a187a175a1725182a042a021a0718387a175a1a251a980215051a8 box17503_14_gram1148_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9240421021a94098927690a2905297a192a142a1725121a09276a285718397a187a175a1725182a042a0 box17503_14_gram1148_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9240421021a94098927690a2905297a192a142a1725121a09276 box17503_14_gram1148_run24_eq (box17503_14_gram1148_run32_eq))))

def box17503_14_gram1148 : Tree 11 := .close 37 0x9240421021a94098927690a2905297a192a142a1725121a09276a285718397a187a175a1725182a042a021a0718387a175a1a251a980215051a850a89184908487a384a140a1a381a081
private theorem box17503_14_gram1148_checked : box17503_14_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1147_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1148_run (by decide +kernel)

private def box17503_14_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1147_right.bind (run row17503Orientation.signs 8 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a192a1a2517251425182a021a0718387a175a154a1a251a94121a091a851a850a891a451a487a3718387a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram1149_run0 : Option (Grid 11) := box17503_14_gram1149_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1149_run0_eq : (box17503_14_gram1147_right.bind (run row17503Orientation.signs 8 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a192a1a2517251425182a021a0718387a175a154a1a251a94121a091a851a850a891a451a487a3718387a184a1a381a081)) = box17503_14_gram1149_run0 := by decide +kernel

private def box17503_14_gram1149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1149_run0.bind (run row17503Orientation.signs 8 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a192a1a2517251425182a021a0718387a175a154a1a251a94121a091a851a850a8))).map Grid.toRows)
private def box17503_14_gram1149_run8 : Option (Grid 11) := box17503_14_gram1149_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1149_run8_eq : (box17503_14_gram1149_run0.bind (run row17503Orientation.signs 8 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a192a1a2517251425182a021a0718387a175a154a1a251a94121a091a851a850a8)) = box17503_14_gram1149_run8 := by decide +kernel

private def box17503_14_gram1149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1149_run8.bind (run row17503Orientation.signs 8 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a192a1a2517251425182a021a0718387a1))).map Grid.toRows)
private def box17503_14_gram1149_run16 : Option (Grid 11) := box17503_14_gram1149_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1149_run16_eq : (box17503_14_gram1149_run8.bind (run row17503Orientation.signs 8 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a192a1a2517251425182a021a0718387a1)) = box17503_14_gram1149_run16 := by decide +kernel

private def box17503_14_gram1149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1149_run16.bind (run row17503Orientation.signs 8 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a1))).map Grid.toRows)
private def box17503_14_gram1149_run24 : Option (Grid 11) := box17503_14_gram1149_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1149_run24_eq : (box17503_14_gram1149_run16.bind (run row17503Orientation.signs 8 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a1)) = box17503_14_gram1149_run24 := by decide +kernel

private def box17503_14_gram1149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1149_run24.bind (run row17503Orientation.signs 8 0x4210409821977296927690a29762905297a192a142a1a2517251))).map Grid.toRows)
private def box17503_14_gram1149_run32 : Option (Grid 11) := box17503_14_gram1149_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1149_run32_eq : (box17503_14_gram1149_run24.bind (run row17503Orientation.signs 8 0x4210409821977296927690a29762905297a192a142a1a2517251)) = box17503_14_gram1149_run32 := by decide +kernel

private def box17503_14_gram1149_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1149_run32.bind (run row17503Orientation.signs 5 0x42104098219772969276))).map Grid.toRows)
private def box17503_14_gram1149_run40 : Option (Grid 11) := box17503_14_gram1149_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1149_run40_eq : (box17503_14_gram1149_run32.bind (run row17503Orientation.signs 5 0x42104098219772969276)) = box17503_14_gram1149_run40 := by decide +kernel

private theorem box17503_14_gram1149_run : box17503_14_gram1147_right.bind (run row17503Orientation.signs 45 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a192a1a2517251425182a021a0718387a175a154a1a251a94121a091a851a850a891a451a487a3718387a184a1a381a081) = box17503_14_gram1149_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a192a1a2517251425182a021a0718387a175a154a1a251a94121a091a851a850a891a451a487a3718387a184a1a381a081 box17503_14_gram1149_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a192a1a2517251425182a021a0718387a175a154a1a251a94121a091a851a850a8 box17503_14_gram1149_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a192a1a2517251425182a021a0718387a1 box17503_14_gram1149_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a1 box17503_14_gram1149_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x4210409821977296927690a29762905297a192a142a1a2517251 box17503_14_gram1149_run32_eq (box17503_14_gram1149_run40_eq)))))

def box17503_14_gram1149 : Tree 11 := .close 45 0x4210409821977296927690a29762905297a192a142a1a251725121a072969276a285718397a187a175a192a1a2517251425182a021a0718387a175a154a1a251a94121a091a851a850a891a451a487a3718387a184a1a381a081
private theorem box17503_14_gram1149_checked : box17503_14_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1147_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1149_run (by decide +kernel)

def box17503_14_gram1147 : Tree 11 := .split 5 0xa0839083a38193818031 1 10 (108203419743134) box17503_14_gram1148 box17503_14_gram1149
private theorem box17503_14_gram1147_checked : box17503_14_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1146_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1147_run box17503_14_gram1147_left_eq box17503_14_gram1147_right_eq box17503_14_gram1148_checked box17503_14_gram1149_checked

private def box17503_14_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1146_right.bind (run row17503Orientation.signs 8 0x40317483938143819041403153a891a851a887a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_14_gram1150_run0 : Option (Grid 11) := box17503_14_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1150_run0_eq : (box17503_14_gram1146_right.bind (run row17503Orientation.signs 8 0x40317483938143819041403153a891a851a887a184a140a1a3814381a08184318031)) = box17503_14_gram1150_run0 := by decide +kernel

private def box17503_14_gram1150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1150_run0.bind (run row17503Orientation.signs 8 0x40317483938143819041403153a891a851a8))).map Grid.toRows)
private def box17503_14_gram1150_run8 : Option (Grid 11) := box17503_14_gram1150_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1150_run8_eq : (box17503_14_gram1150_run0.bind (run row17503Orientation.signs 8 0x40317483938143819041403153a891a851a8)) = box17503_14_gram1150_run8 := by decide +kernel

private def box17503_14_gram1150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1150_run8.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_14_gram1150_run16 : Option (Grid 11) := box17503_14_gram1150_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1150_run16_eq : (box17503_14_gram1150_run8.bind (run row17503Orientation.signs 1 0x4031)) = box17503_14_gram1150_run16 := by decide +kernel

private theorem box17503_14_gram1150_run : box17503_14_gram1146_right.bind (run row17503Orientation.signs 17 0x40317483938143819041403153a891a851a887a184a140a1a3814381a08184318031) = box17503_14_gram1150_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x40317483938143819041403153a891a851a887a184a140a1a3814381a08184318031 box17503_14_gram1150_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x40317483938143819041403153a891a851a8 box17503_14_gram1150_run8_eq (box17503_14_gram1150_run16_eq))

private def box17503_14_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1150_run16 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1150_left : Option (Grid 11) := box17503_14_gram1150_leftRows.map Grid.ofRows
private theorem box17503_14_gram1150_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1150_run16 0 0 1 10 (108203419743134) false = box17503_14_gram1150_left := by decide +kernel

private def box17503_14_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1150_run16 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1150_right : Option (Grid 11) := box17503_14_gram1150_rightRows.map Grid.ofRows
private theorem box17503_14_gram1150_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1150_run16 0 0 1 10 (108203419743134) true = box17503_14_gram1150_right := by decide +kernel

private def box17503_14_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1150_left.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a1a25121a051a85198954354a1a081a041))).map Grid.toRows)
private def box17503_14_gram1151_run0 : Option (Grid 11) := box17503_14_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1151_run0_eq : (box17503_14_gram1150_left.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a1a25121a051a85198954354a1a081a041)) = box17503_14_gram1151_run0 := by decide +kernel

private def box17503_14_gram1151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1151_run0.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a1))).map Grid.toRows)
private def box17503_14_gram1151_run8 : Option (Grid 11) := box17503_14_gram1151_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1151_run8_eq : (box17503_14_gram1151_run0.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a1)) = box17503_14_gram1151_run8 := by decide +kernel

private def box17503_14_gram1151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1151_run8.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a5))).map Grid.toRows)
private def box17503_14_gram1151_run16 : Option (Grid 11) := box17503_14_gram1151_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1151_run16_eq : (box17503_14_gram1151_run8.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a5)) = box17503_14_gram1151_run16 := by decide +kernel

private theorem box17503_14_gram1151_run : box17503_14_gram1150_left.bind (run row17503Orientation.signs 24 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a1a25121a051a85198954354a1a081a041) = box17503_14_gram1151_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a1a25121a051a85198954354a1a081a041 box17503_14_gram1151_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a1 box17503_14_gram1151_run8_eq (box17503_14_gram1151_run16_eq))

private def box17503_14_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1151_run16 0 0 8 10 (-120531725100088) false).map Grid.toRows)
private def box17503_14_gram1151_left : Option (Grid 11) := box17503_14_gram1151_leftRows.map Grid.ofRows
private theorem box17503_14_gram1151_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1151_run16 0 0 8 10 (-120531725100088) false = box17503_14_gram1151_left := by decide +kernel

private def box17503_14_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1151_run16 0 0 8 10 (-120531725100088) true).map Grid.toRows)
private def box17503_14_gram1151_right : Option (Grid 11) := box17503_14_gram1151_rightRows.map Grid.ofRows
private theorem box17503_14_gram1151_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1151_run16 0 0 8 10 (-120531725100088) true = box17503_14_gram1151_right := by decide +kernel

private def box17503_14_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1151_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321021a99276504397a154a192a14381a25172513251a94121a053a891a851a8718387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1152_run0 : Option (Grid 11) := box17503_14_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1152_run0_eq : (box17503_14_gram1151_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321021a99276504397a154a192a14381a25172513251a94121a053a891a851a8718387a184a140a1a381a081a25121a0)) = box17503_14_gram1152_run0 := by decide +kernel

private def box17503_14_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1152_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321021a99276504397a154a192a14381a25172513251a94121a053a891a851a8))).map Grid.toRows)
private def box17503_14_gram1152_run8 : Option (Grid 11) := box17503_14_gram1152_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1152_run8_eq : (box17503_14_gram1152_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321021a99276504397a154a192a14381a25172513251a94121a053a891a851a8)) = box17503_14_gram1152_run8 := by decide +kernel

private def box17503_14_gram1152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1152_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321021a99276504397a154a192a14381))).map Grid.toRows)
private def box17503_14_gram1152_run16 : Option (Grid 11) := box17503_14_gram1152_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1152_run16_eq : (box17503_14_gram1152_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321021a99276504397a154a192a14381)) = box17503_14_gram1152_run16 := by decide +kernel

private def box17503_14_gram1152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1152_run16.bind (run row17503Orientation.signs 7 0x92a1a291a251a92121305120a210))).map Grid.toRows)
private def box17503_14_gram1152_run24 : Option (Grid 11) := box17503_14_gram1152_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1152_run24_eq : (box17503_14_gram1152_run16.bind (run row17503Orientation.signs 7 0x92a1a291a251a92121305120a210)) = box17503_14_gram1152_run24 := by decide +kernel

private theorem box17503_14_gram1152_run : box17503_14_gram1151_left.bind (run row17503Orientation.signs 31 0x92a1a291a251a92121305120a210321021a99276504397a154a192a14381a25172513251a94121a053a891a851a8718387a184a140a1a381a081a25121a0) = box17503_14_gram1152_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x92a1a291a251a92121305120a210321021a99276504397a154a192a14381a25172513251a94121a053a891a851a8718387a184a140a1a381a081a25121a0 box17503_14_gram1152_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x92a1a291a251a92121305120a210321021a99276504397a154a192a14381a25172513251a94121a053a891a851a8 box17503_14_gram1152_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x92a1a291a251a92121305120a210321021a99276504397a154a192a14381 box17503_14_gram1152_run16_eq (box17503_14_gram1152_run24_eq)))

def box17503_14_gram1152 : Tree 11 := .close 31 0x92a1a291a251a92121305120a210321021a99276504397a154a192a14381a25172513251a94121a053a891a851a8718387a184a140a1a381a081a25121a0
private theorem box17503_14_gram1152_checked : box17503_14_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1151_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1152_run (by decide +kernel)

private def box17503_14_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1151_right.bind (run row17503Orientation.signs 8 0x217661947183645391a265926372615287a192a1a25172513251213072969276718397a187a175a154a192a1a25172513251a94121a0321095a853a851a887a37183a381a081))).map Grid.toRows)
private def box17503_14_gram1153_run0 : Option (Grid 11) := box17503_14_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1153_run0_eq : (box17503_14_gram1151_right.bind (run row17503Orientation.signs 8 0x217661947183645391a265926372615287a192a1a25172513251213072969276718397a187a175a154a192a1a25172513251a94121a0321095a853a851a887a37183a381a081)) = box17503_14_gram1153_run0 := by decide +kernel

private def box17503_14_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1153_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a265926372615287a192a1a25172513251213072969276718397a187a175a154a192a1a25172513251a94121a0))).map Grid.toRows)
private def box17503_14_gram1153_run8 : Option (Grid 11) := box17503_14_gram1153_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1153_run8_eq : (box17503_14_gram1153_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a265926372615287a192a1a25172513251213072969276718397a187a175a154a192a1a25172513251a94121a0)) = box17503_14_gram1153_run8 := by decide +kernel

private def box17503_14_gram1153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1153_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a265926372615287a192a1a25172513251213072969276718397a187a1))).map Grid.toRows)
private def box17503_14_gram1153_run16 : Option (Grid 11) := box17503_14_gram1153_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1153_run16_eq : (box17503_14_gram1153_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a265926372615287a192a1a25172513251213072969276718397a187a1)) = box17503_14_gram1153_run16 := by decide +kernel

private def box17503_14_gram1153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1153_run16.bind (run row17503Orientation.signs 8 0x217661947183645391a265926372615287a192a1a251))).map Grid.toRows)
private def box17503_14_gram1153_run24 : Option (Grid 11) := box17503_14_gram1153_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1153_run24_eq : (box17503_14_gram1153_run16.bind (run row17503Orientation.signs 8 0x217661947183645391a265926372615287a192a1a251)) = box17503_14_gram1153_run24 := by decide +kernel

private def box17503_14_gram1153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1153_run24.bind (run row17503Orientation.signs 3 0x217661947183))).map Grid.toRows)
private def box17503_14_gram1153_run32 : Option (Grid 11) := box17503_14_gram1153_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1153_run32_eq : (box17503_14_gram1153_run24.bind (run row17503Orientation.signs 3 0x217661947183)) = box17503_14_gram1153_run32 := by decide +kernel

private theorem box17503_14_gram1153_run : box17503_14_gram1151_right.bind (run row17503Orientation.signs 35 0x217661947183645391a265926372615287a192a1a25172513251213072969276718397a187a175a154a192a1a25172513251a94121a0321095a853a851a887a37183a381a081) = box17503_14_gram1153_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x217661947183645391a265926372615287a192a1a25172513251213072969276718397a187a175a154a192a1a25172513251a94121a0321095a853a851a887a37183a381a081 box17503_14_gram1153_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x217661947183645391a265926372615287a192a1a25172513251213072969276718397a187a175a154a192a1a25172513251a94121a0 box17503_14_gram1153_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x217661947183645391a265926372615287a192a1a25172513251213072969276718397a187a1 box17503_14_gram1153_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x217661947183645391a265926372615287a192a1a251 box17503_14_gram1153_run24_eq (box17503_14_gram1153_run32_eq))))

def box17503_14_gram1153 : Tree 11 := .close 35 0x217661947183645391a265926372615287a192a1a25172513251213072969276718397a187a175a154a192a1a25172513251a94121a0321095a853a851a887a37183a381a081
private theorem box17503_14_gram1153_checked : box17503_14_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1151_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1153_run (by decide +kernel)

def box17503_14_gram1151 : Tree 11 := .split 24 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a1a25121a051a85198954354a1a081a041 8 10 (-120531725100088) box17503_14_gram1152 box17503_14_gram1153
private theorem box17503_14_gram1151_checked : box17503_14_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1150_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1151_run box17503_14_gram1151_left_eq box17503_14_gram1151_right_eq box17503_14_gram1152_checked box17503_14_gram1153_checked

private def box17503_14_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1150_right.bind (run row17503Orientation.signs 8 0xa25121a054a15198a041403164a995a843819081a94191a891a47183954387a184a154a1a081))).map Grid.toRows)
private def box17503_14_gram1154_run0 : Option (Grid 11) := box17503_14_gram1154_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1154_run0_eq : (box17503_14_gram1150_right.bind (run row17503Orientation.signs 8 0xa25121a054a15198a041403164a995a843819081a94191a891a47183954387a184a154a1a081)) = box17503_14_gram1154_run0 := by decide +kernel

private def box17503_14_gram1154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1154_run0.bind (run row17503Orientation.signs 8 0xa25121a054a15198a041403164a995a843819081a941))).map Grid.toRows)
private def box17503_14_gram1154_run8 : Option (Grid 11) := box17503_14_gram1154_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1154_run8_eq : (box17503_14_gram1154_run0.bind (run row17503Orientation.signs 8 0xa25121a054a15198a041403164a995a843819081a941)) = box17503_14_gram1154_run8 := by decide +kernel

private def box17503_14_gram1154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1154_run8.bind (run row17503Orientation.signs 3 0xa25121a054a1))).map Grid.toRows)
private def box17503_14_gram1154_run16 : Option (Grid 11) := box17503_14_gram1154_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1154_run16_eq : (box17503_14_gram1154_run8.bind (run row17503Orientation.signs 3 0xa25121a054a1)) = box17503_14_gram1154_run16 := by decide +kernel

private theorem box17503_14_gram1154_run : box17503_14_gram1150_right.bind (run row17503Orientation.signs 19 0xa25121a054a15198a041403164a995a843819081a94191a891a47183954387a184a154a1a081) = box17503_14_gram1154_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa25121a054a15198a041403164a995a843819081a94191a891a47183954387a184a154a1a081 box17503_14_gram1154_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a054a15198a041403164a995a843819081a941 box17503_14_gram1154_run8_eq (box17503_14_gram1154_run16_eq))

private def box17503_14_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1154_run16 0 0 8 10 (-120531725100088) false).map Grid.toRows)
private def box17503_14_gram1154_left : Option (Grid 11) := box17503_14_gram1154_leftRows.map Grid.ofRows
private theorem box17503_14_gram1154_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1154_run16 0 0 8 10 (-120531725100088) false = box17503_14_gram1154_left := by decide +kernel

private def box17503_14_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1154_run16 0 0 8 10 (-120531725100088) true).map Grid.toRows)
private def box17503_14_gram1154_right : Option (Grid 11) := box17503_14_gram1154_rightRows.map Grid.ofRows
private theorem box17503_14_gram1154_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1154_run16 0 0 8 10 (-120531725100088) true = box17503_14_gram1154_right := by decide +kernel

private def box17503_14_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1154_left.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a175a174a154a192a142a193814351a2514251a94121a095a853a891a851a886a7718387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1155_run0 : Option (Grid 11) := box17503_14_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1155_run0_eq : (box17503_14_gram1154_left.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a175a174a154a192a142a193814351a2514251a94121a095a853a891a851a886a7718387a184a140a1a381a081a25121a0)) = box17503_14_gram1155_run0 := by decide +kernel

private def box17503_14_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1155_run0.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a175a174a154a192a142a193814351a2514251a94121a095a853a891a851a886a7))).map Grid.toRows)
private def box17503_14_gram1155_run8 : Option (Grid 11) := box17503_14_gram1155_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1155_run8_eq : (box17503_14_gram1155_run0.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a175a174a154a192a142a193814351a2514251a94121a095a853a891a851a886a7)) = box17503_14_gram1155_run8 := by decide +kernel

private def box17503_14_gram1155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1155_run8.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a175a174a154a192a142a193814351a251))).map Grid.toRows)
private def box17503_14_gram1155_run16 : Option (Grid 11) := box17503_14_gram1155_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1155_run16_eq : (box17503_14_gram1155_run8.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a175a174a154a192a142a193814351a251)) = box17503_14_gram1155_run16 := by decide +kernel

private def box17503_14_gram1155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1155_run16.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a1))).map Grid.toRows)
private def box17503_14_gram1155_run24 : Option (Grid 11) := box17503_14_gram1155_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1155_run24_eq : (box17503_14_gram1155_run16.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a1)) = box17503_14_gram1155_run24 := by decide +kernel

private def box17503_14_gram1155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1155_run24.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a03210))).map Grid.toRows)
private def box17503_14_gram1155_run32 : Option (Grid 11) := box17503_14_gram1155_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1155_run32_eq : (box17503_14_gram1155_run24.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a03210)) = box17503_14_gram1155_run32 := by decide +kernel

private def box17503_14_gram1155_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1155_run32.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a1))).map Grid.toRows)
private def box17503_14_gram1155_run40 : Option (Grid 11) := box17503_14_gram1155_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1155_run40_eq : (box17503_14_gram1155_run32.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a1)) = box17503_14_gram1155_run40 := by decide +kernel

private def box17503_14_gram1155_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1155_run40.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a06480428032104276))).map Grid.toRows)
private def box17503_14_gram1155_run48 : Option (Grid 11) := box17503_14_gram1155_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1155_run48_eq : (box17503_14_gram1155_run40.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a06480428032104276)) = box17503_14_gram1155_run48 := by decide +kernel

private def box17503_14_gram1155_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1155_run48.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a1))).map Grid.toRows)
private def box17503_14_gram1155_run56 : Option (Grid 11) := box17503_14_gram1155_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1155_run56_eq : (box17503_14_gram1155_run48.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a1)) = box17503_14_gram1155_run56 := by decide +kernel

private def box17503_14_gram1155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1155_run56.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a95098))).map Grid.toRows)
private def box17503_14_gram1155_run64 : Option (Grid 11) := box17503_14_gram1155_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1155_run64_eq : (box17503_14_gram1155_run56.bind (run row17503Orientation.signs 8 0x507270625062605275a160816571726172518690213061205120321032a95098)) = box17503_14_gram1155_run64 := by decide +kernel

private def box17503_14_gram1155_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1155_run64.bind (run row17503Orientation.signs 8 0x507270625062605275a1608165717261))).map Grid.toRows)
private def box17503_14_gram1155_run72 : Option (Grid 11) := box17503_14_gram1155_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1155_run72_eq : (box17503_14_gram1155_run64.bind (run row17503Orientation.signs 8 0x507270625062605275a1608165717261)) = box17503_14_gram1155_run72 := by decide +kernel

private theorem box17503_14_gram1155_run : box17503_14_gram1154_left.bind (run row17503Orientation.signs 80 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a175a174a154a192a142a193814351a2514251a94121a095a853a891a851a886a7718387a184a140a1a381a081a25121a0) = box17503_14_gram1155_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a175a174a154a192a142a193814351a2514251a94121a095a853a891a851a886a7718387a184a140a1a381a081a25121a0 box17503_14_gram1155_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a175a174a154a192a142a193814351a2514251a94121a095a853a891a851a886a7 box17503_14_gram1155_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a175a174a154a192a142a193814351a251 box17503_14_gram1155_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a1 box17503_14_gram1155_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a03210 box17503_14_gram1155_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a1 box17503_14_gram1155_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a06480428032104276 box17503_14_gram1155_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a1 box17503_14_gram1155_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x507270625062605275a160816571726172518690213061205120321032a95098 box17503_14_gram1155_run64_eq (box17503_14_gram1155_run72_eq)))))))))

def box17503_14_gram1155 : Tree 11 := .close 80 0x507270625062605275a160816571726172518690213061205120321032a9509892769076a285619471838243605270a165714351725121a0648042803210427687a58295619442535043605275a154a165714351a2517251a041403121a0321064a961a995a8519872966194504397a175a174a154a192a142a193814351a2514251a94121a095a853a891a851a886a7718387a184a140a1a381a081a25121a0
private theorem box17503_14_gram1155_checked : box17503_14_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1154_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1155_run (by decide +kernel)

private def box17503_14_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1154_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a25172512130321075a1325121a053a851a8a381a081))).map Grid.toRows)
private def box17503_14_gram1156_run0 : Option (Grid 11) := box17503_14_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1156_run0_eq : (box17503_14_gram1154_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a25172512130321075a1325121a053a851a8a381a081)) = box17503_14_gram1156_run0 := by decide +kernel

private def box17503_14_gram1156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1156_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a25172512130))).map Grid.toRows)
private def box17503_14_gram1156_run8 : Option (Grid 11) := box17503_14_gram1156_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1156_run8_eq : (box17503_14_gram1156_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a25172512130)) = box17503_14_gram1156_run8 := by decide +kernel

private theorem box17503_14_gram1156_run : box17503_14_gram1154_right.bind (run row17503Orientation.signs 16 0x312032a921a9927697a1a25172512130321075a1325121a053a851a8a381a081) = box17503_14_gram1156_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x312032a921a9927697a1a25172512130321075a1325121a053a851a8a381a081 box17503_14_gram1156_run0_eq (box17503_14_gram1156_run8_eq)

def box17503_14_gram1156 : Tree 11 := .close 16 0x312032a921a9927697a1a25172512130321075a1325121a053a851a8a381a081
private theorem box17503_14_gram1156_checked : box17503_14_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1154_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1156_run (by decide +kernel)

def box17503_14_gram1154 : Tree 11 := .split 19 0xa25121a054a15198a041403164a995a843819081a94191a891a47183954387a184a154a1a081 8 10 (-120531725100088) box17503_14_gram1155 box17503_14_gram1156
private theorem box17503_14_gram1154_checked : box17503_14_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1150_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1154_run box17503_14_gram1154_left_eq box17503_14_gram1154_right_eq box17503_14_gram1155_checked box17503_14_gram1156_checked

def box17503_14_gram1150 : Tree 11 := .split 17 0x40317483938143819041403153a891a851a887a184a140a1a3814381a08184318031 1 10 (108203419743134) box17503_14_gram1151 box17503_14_gram1154
private theorem box17503_14_gram1150_checked : box17503_14_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1146_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1150_run box17503_14_gram1150_left_eq box17503_14_gram1150_right_eq box17503_14_gram1151_checked box17503_14_gram1154_checked

def box17503_14_gram1146 : Tree 11 := .split 2 0x91a8a285 1 8 (164730420639040) box17503_14_gram1147 box17503_14_gram1150
private theorem box17503_14_gram1146_checked : box17503_14_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1145_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1146_run box17503_14_gram1146_left_eq box17503_14_gram1146_right_eq box17503_14_gram1147_checked box17503_14_gram1150_checked

private def box17503_14_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1145_right.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381))).map Grid.toRows)
private def box17503_14_gram1157_run0 : Option (Grid 11) := box17503_14_gram1157_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1157_run0_eq : (box17503_14_gram1145_right.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381)) = box17503_14_gram1157_run0 := by decide +kernel

private theorem box17503_14_gram1157_run : box17503_14_gram1145_right.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381) = box17503_14_gram1157_run0 :=
  box17503_14_gram1157_run0_eq

private def box17503_14_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1157_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1157_left : Option (Grid 11) := box17503_14_gram1157_leftRows.map Grid.ofRows
private theorem box17503_14_gram1157_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1157_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1157_left := by decide +kernel

private def box17503_14_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1157_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1157_right : Option (Grid 11) := box17503_14_gram1157_rightRows.map Grid.ofRows
private theorem box17503_14_gram1157_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1157_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1157_right := by decide +kernel

private def box17503_14_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1157_left.bind (run row17503Orientation.signs 8 0x91a221a0a28582a042a0a28582a0a980a251958051a850a89184908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_14_gram1158_run0 : Option (Grid 11) := box17503_14_gram1158_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1158_run0_eq : (box17503_14_gram1157_left.bind (run row17503Orientation.signs 8 0x91a221a0a28582a042a0a28582a0a980a251958051a850a89184908484a190a140a1a0818031)) = box17503_14_gram1158_run0 := by decide +kernel

private def box17503_14_gram1158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1158_run0.bind (run row17503Orientation.signs 8 0x91a221a0a28582a042a0a28582a0a980a251958051a8))).map Grid.toRows)
private def box17503_14_gram1158_run8 : Option (Grid 11) := box17503_14_gram1158_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1158_run8_eq : (box17503_14_gram1158_run0.bind (run row17503Orientation.signs 8 0x91a221a0a28582a042a0a28582a0a980a251958051a8)) = box17503_14_gram1158_run8 := by decide +kernel

private def box17503_14_gram1158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1158_run8.bind (run row17503Orientation.signs 3 0x91a221a0a285))).map Grid.toRows)
private def box17503_14_gram1158_run16 : Option (Grid 11) := box17503_14_gram1158_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1158_run16_eq : (box17503_14_gram1158_run8.bind (run row17503Orientation.signs 3 0x91a221a0a285)) = box17503_14_gram1158_run16 := by decide +kernel

private theorem box17503_14_gram1158_run : box17503_14_gram1157_left.bind (run row17503Orientation.signs 19 0x91a221a0a28582a042a0a28582a0a980a251958051a850a89184908484a190a140a1a0818031) = box17503_14_gram1158_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a221a0a28582a042a0a28582a0a980a251958051a850a89184908484a190a140a1a0818031 box17503_14_gram1158_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a221a0a28582a042a0a28582a0a980a251958051a8 box17503_14_gram1158_run8_eq (box17503_14_gram1158_run16_eq))

private def box17503_14_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1158_run16 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1158_left : Option (Grid 11) := box17503_14_gram1158_leftRows.map Grid.ofRows
private theorem box17503_14_gram1158_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1158_run16 0 0 1 10 (108203419743134) false = box17503_14_gram1158_left := by decide +kernel

private def box17503_14_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1158_run16 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1158_right : Option (Grid 11) := box17503_14_gram1158_rightRows.map Grid.ofRows
private theorem box17503_14_gram1158_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1158_run16 0 0 1 10 (108203419743134) true = box17503_14_gram1158_right := by decide +kernel

private def box17503_14_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1158_left.bind (run row17503Orientation.signs 6 0x927697a192a172a1918484a1))).map Grid.toRows)
private def box17503_14_gram1159_run0 : Option (Grid 11) := box17503_14_gram1159_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1159_run0_eq : (box17503_14_gram1158_left.bind (run row17503Orientation.signs 6 0x927697a192a172a1918484a1)) = box17503_14_gram1159_run0 := by decide +kernel

private theorem box17503_14_gram1159_run : box17503_14_gram1158_left.bind (run row17503Orientation.signs 6 0x927697a192a172a1918484a1) = box17503_14_gram1159_run0 :=
  box17503_14_gram1159_run0_eq

def box17503_14_gram1159 : Tree 11 := .close 6 0x927697a192a172a1918484a1
private theorem box17503_14_gram1159_checked : box17503_14_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1158_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1159_run (by decide +kernel)

private def box17503_14_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1158_right.bind (run row17503Orientation.signs 8 0x429882a77296927687a3976297a192a172a142a1a94121a09180729691849084905284a192a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1160_run0 : Option (Grid 11) := box17503_14_gram1160_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1160_run0_eq : (box17503_14_gram1158_right.bind (run row17503Orientation.signs 8 0x429882a77296927687a3976297a192a172a142a1a94121a09180729691849084905284a192a1a381a081a941)) = box17503_14_gram1160_run0 := by decide +kernel

private def box17503_14_gram1160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1160_run0.bind (run row17503Orientation.signs 8 0x429882a77296927687a3976297a192a172a142a1a94121a091807296))).map Grid.toRows)
private def box17503_14_gram1160_run8 : Option (Grid 11) := box17503_14_gram1160_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1160_run8_eq : (box17503_14_gram1160_run0.bind (run row17503Orientation.signs 8 0x429882a77296927687a3976297a192a172a142a1a94121a091807296)) = box17503_14_gram1160_run8 := by decide +kernel

private def box17503_14_gram1160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1160_run8.bind (run row17503Orientation.signs 6 0x429882a77296927687a39762))).map Grid.toRows)
private def box17503_14_gram1160_run16 : Option (Grid 11) := box17503_14_gram1160_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1160_run16_eq : (box17503_14_gram1160_run8.bind (run row17503Orientation.signs 6 0x429882a77296927687a39762)) = box17503_14_gram1160_run16 := by decide +kernel

private theorem box17503_14_gram1160_run : box17503_14_gram1158_right.bind (run row17503Orientation.signs 22 0x429882a77296927687a3976297a192a172a142a1a94121a09180729691849084905284a192a1a381a081a941) = box17503_14_gram1160_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x429882a77296927687a3976297a192a172a142a1a94121a09180729691849084905284a192a1a381a081a941 box17503_14_gram1160_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a77296927687a3976297a192a172a142a1a94121a091807296 box17503_14_gram1160_run8_eq (box17503_14_gram1160_run16_eq))

def box17503_14_gram1160 : Tree 11 := .close 22 0x429882a77296927687a3976297a192a172a142a1a94121a09180729691849084905284a192a1a381a081a941
private theorem box17503_14_gram1160_checked : box17503_14_gram1160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1158_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1160_run (by decide +kernel)

def box17503_14_gram1158 : Tree 11 := .split 19 0x91a221a0a28582a042a0a28582a0a980a251958051a850a89184908484a190a140a1a0818031 1 10 (108203419743134) box17503_14_gram1159 box17503_14_gram1160
private theorem box17503_14_gram1158_checked : box17503_14_gram1158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1157_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1158_run box17503_14_gram1158_left_eq box17503_14_gram1158_right_eq box17503_14_gram1159_checked box17503_14_gram1160_checked

private def box17503_14_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1157_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram1161_run0 : Option (Grid 11) := box17503_14_gram1161_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1161_run0_eq : (box17503_14_gram1157_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram1161_run0 := by decide +kernel

private theorem box17503_14_gram1161_run : box17503_14_gram1157_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram1161_run0 :=
  box17503_14_gram1161_run0_eq

private def box17503_14_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1161_run0 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1161_left : Option (Grid 11) := box17503_14_gram1161_leftRows.map Grid.ofRows
private theorem box17503_14_gram1161_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1161_run0 0 0 1 10 (108203419743134) false = box17503_14_gram1161_left := by decide +kernel

private def box17503_14_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1161_run0 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1161_right : Option (Grid 11) := box17503_14_gram1161_rightRows.map Grid.ofRows
private theorem box17503_14_gram1161_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1161_run0 0 0 1 10 (108203419743134) true = box17503_14_gram1161_right := by decide +kernel

private def box17503_14_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1161_left.bind (run row17503Orientation.signs 8 0xa25121a0a25182a021a0a25121a075a1a251a94151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram1162_run0 : Option (Grid 11) := box17503_14_gram1162_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1162_run0_eq : (box17503_14_gram1161_left.bind (run row17503Orientation.signs 8 0xa25121a0a25182a021a0a25121a075a1a251a94151a8918487a384a1a381a081)) = box17503_14_gram1162_run0 := by decide +kernel

private def box17503_14_gram1162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1162_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25182a021a0a25121a075a1))).map Grid.toRows)
private def box17503_14_gram1162_run8 : Option (Grid 11) := box17503_14_gram1162_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1162_run8_eq : (box17503_14_gram1162_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25182a021a0a25121a075a1)) = box17503_14_gram1162_run8 := by decide +kernel

private theorem box17503_14_gram1162_run : box17503_14_gram1161_left.bind (run row17503Orientation.signs 16 0xa25121a0a25182a021a0a25121a075a1a251a94151a8918487a384a1a381a081) = box17503_14_gram1162_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25121a0a25182a021a0a25121a075a1a251a94151a8918487a384a1a381a081 box17503_14_gram1162_run0_eq (box17503_14_gram1162_run8_eq)

private def box17503_14_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1162_run8 0 0 8 10 (-108203419743135) false).map Grid.toRows)
private def box17503_14_gram1162_left : Option (Grid 11) := box17503_14_gram1162_leftRows.map Grid.ofRows
private theorem box17503_14_gram1162_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1162_run8 0 0 8 10 (-108203419743135) false = box17503_14_gram1162_left := by decide +kernel

private def box17503_14_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1162_run8 0 0 8 10 (-108203419743135) true).map Grid.toRows)
private def box17503_14_gram1162_right : Option (Grid 11) := box17503_14_gram1162_rightRows.map Grid.ofRows
private theorem box17503_14_gram1162_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1162_run8 0 0 8 10 (-108203419743135) true = box17503_14_gram1162_right := by decide +kernel

private def box17503_14_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1162_left.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a87296a2859184718387a184a192a1a08121a0))).map Grid.toRows)
private def box17503_14_gram1163_run0 : Option (Grid 11) := box17503_14_gram1163_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1163_run0_eq : (box17503_14_gram1162_left.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a87296a2859184718387a184a192a1a08121a0)) = box17503_14_gram1163_run0 := by decide +kernel

private def box17503_14_gram1163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1163_run0.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a87296))).map Grid.toRows)
private def box17503_14_gram1163_run8 : Option (Grid 11) := box17503_14_gram1163_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1163_run8_eq : (box17503_14_gram1163_run0.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a87296)) = box17503_14_gram1163_run8 := by decide +kernel

private def box17503_14_gram1163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1163_run8.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a1))).map Grid.toRows)
private def box17503_14_gram1163_run16 : Option (Grid 11) := box17503_14_gram1163_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1163_run16_eq : (box17503_14_gram1163_run8.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a1)) = box17503_14_gram1163_run16 := by decide +kernel

private theorem box17503_14_gram1163_run : box17503_14_gram1162_left.bind (run row17503Orientation.signs 24 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a87296a2859184718387a184a192a1a08121a0) = box17503_14_gram1163_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a87296a2859184718387a184a192a1a08121a0 box17503_14_gram1163_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a87296 box17503_14_gram1163_run8_eq (box17503_14_gram1163_run16_eq))

def box17503_14_gram1163 : Tree 11 := .close 24 0x21a72197729692767183976297a187a192a1a2517251a94121a091a851a87296a2859184718387a184a192a1a08121a0
private theorem box17503_14_gram1163_checked : box17503_14_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1162_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1163_run (by decide +kernel)

private def box17503_14_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1162_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8918484a1a081))).map Grid.toRows)
private def box17503_14_gram1164_run0 : Option (Grid 11) := box17503_14_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1164_run0_eq : (box17503_14_gram1162_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8918484a1a081)) = box17503_14_gram1164_run0 := by decide +kernel

private def box17503_14_gram1164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1164_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_14_gram1164_run8 : Option (Grid 11) := box17503_14_gram1164_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1164_run8_eq : (box17503_14_gram1164_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_14_gram1164_run8 := by decide +kernel

private theorem box17503_14_gram1164_run : box17503_14_gram1162_right.bind (run row17503Orientation.signs 11 0x927697a192a17251a94121a091a851a8918484a1a081) = box17503_14_gram1164_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a17251a94121a091a851a8918484a1a081 box17503_14_gram1164_run0_eq (box17503_14_gram1164_run8_eq)

def box17503_14_gram1164 : Tree 11 := .close 11 0x927697a192a17251a94121a091a851a8918484a1a081
private theorem box17503_14_gram1164_checked : box17503_14_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1162_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1164_run (by decide +kernel)

def box17503_14_gram1162 : Tree 11 := .split 16 0xa25121a0a25182a021a0a25121a075a1a251a94151a8918487a384a1a381a081 8 10 (-108203419743135) box17503_14_gram1163 box17503_14_gram1164
private theorem box17503_14_gram1162_checked : box17503_14_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1161_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1162_run box17503_14_gram1162_left_eq box17503_14_gram1162_right_eq box17503_14_gram1163_checked box17503_14_gram1164_checked

private def box17503_14_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1161_right.bind (run row17503Orientation.signs 8 0xa25121a0a25151a891a451a487a387a1a381a081))).map Grid.toRows)
private def box17503_14_gram1165_run0 : Option (Grid 11) := box17503_14_gram1165_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1165_run0_eq : (box17503_14_gram1161_right.bind (run row17503Orientation.signs 8 0xa25121a0a25151a891a451a487a387a1a381a081)) = box17503_14_gram1165_run0 := by decide +kernel

private def box17503_14_gram1165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1165_run0.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_14_gram1165_run8 : Option (Grid 11) := box17503_14_gram1165_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1165_run8_eq : (box17503_14_gram1165_run0.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_14_gram1165_run8 := by decide +kernel

private theorem box17503_14_gram1165_run : box17503_14_gram1161_right.bind (run row17503Orientation.signs 10 0xa25121a0a25151a891a451a487a387a1a381a081) = box17503_14_gram1165_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25151a891a451a487a387a1a381a081 box17503_14_gram1165_run0_eq (box17503_14_gram1165_run8_eq)

private def box17503_14_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1165_run8 0 0 8 10 (-108203419743135) false).map Grid.toRows)
private def box17503_14_gram1165_left : Option (Grid 11) := box17503_14_gram1165_leftRows.map Grid.ofRows
private theorem box17503_14_gram1165_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1165_run8 0 0 8 10 (-108203419743135) false = box17503_14_gram1165_left := by decide +kernel

private def box17503_14_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1165_run8 0 0 8 10 (-108203419743135) true).map Grid.toRows)
private def box17503_14_gram1165_right : Option (Grid 11) := box17503_14_gram1165_rightRows.map Grid.ofRows
private theorem box17503_14_gram1165_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1165_run8 0 0 8 10 (-108203419743135) true = box17503_14_gram1165_right := by decide +kernel

private def box17503_14_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1165_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a251725142512130321072967183954397a187a175a154a192a14381a2513251a94121a053a891a851a887a3718387a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1166_run0 : Option (Grid 11) := box17503_14_gram1166_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1166_run0_eq : (box17503_14_gram1165_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a251725142512130321072967183954397a187a175a154a192a14381a2513251a94121a053a891a851a887a3718387a184a1a381a081a25121a0)) = box17503_14_gram1166_run0 := by decide +kernel

private def box17503_14_gram1166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1166_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a251725142512130321072967183954397a187a175a154a192a14381a2513251a94121a053a891a851a8))).map Grid.toRows)
private def box17503_14_gram1166_run8 : Option (Grid 11) := box17503_14_gram1166_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1166_run8_eq : (box17503_14_gram1166_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a251725142512130321072967183954397a187a175a154a192a14381a2513251a94121a053a891a851a8)) = box17503_14_gram1166_run8 := by decide +kernel

private def box17503_14_gram1166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1166_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a251725142512130321072967183954397a187a175a154a192a1))).map Grid.toRows)
private def box17503_14_gram1166_run16 : Option (Grid 11) := box17503_14_gram1166_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1166_run16_eq : (box17503_14_gram1166_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a251725142512130321072967183954397a187a175a154a192a1)) = box17503_14_gram1166_run16 := by decide +kernel

private def box17503_14_gram1166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1166_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a2517251425121303210))).map Grid.toRows)
private def box17503_14_gram1166_run24 : Option (Grid 11) := box17503_14_gram1166_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1166_run24_eq : (box17503_14_gram1166_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a2517251425121303210)) = box17503_14_gram1166_run24 := by decide +kernel

private def box17503_14_gram1166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1166_run24.bind (run row17503Orientation.signs 5 0x42969276645365926372))).map Grid.toRows)
private def box17503_14_gram1166_run32 : Option (Grid 11) := box17503_14_gram1166_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1166_run32_eq : (box17503_14_gram1166_run24.bind (run row17503Orientation.signs 5 0x42969276645365926372)) = box17503_14_gram1166_run32 := by decide +kernel

private theorem box17503_14_gram1166_run : box17503_14_gram1165_left.bind (run row17503Orientation.signs 37 0x4296927664536592637297a192a142a1a251725142512130321072967183954397a187a175a154a192a14381a2513251a94121a053a891a851a887a3718387a184a1a381a081a25121a0) = box17503_14_gram1166_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x4296927664536592637297a192a142a1a251725142512130321072967183954397a187a175a154a192a14381a2513251a94121a053a891a851a887a3718387a184a1a381a081a25121a0 box17503_14_gram1166_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x4296927664536592637297a192a142a1a251725142512130321072967183954397a187a175a154a192a14381a2513251a94121a053a891a851a8 box17503_14_gram1166_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x4296927664536592637297a192a142a1a251725142512130321072967183954397a187a175a154a192a1 box17503_14_gram1166_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x4296927664536592637297a192a142a1a2517251425121303210 box17503_14_gram1166_run24_eq (box17503_14_gram1166_run32_eq))))

def box17503_14_gram1166 : Tree 11 := .close 37 0x4296927664536592637297a192a142a1a251725142512130321072967183954397a187a175a154a192a14381a2513251a94121a053a891a851a887a3718387a184a1a381a081a25121a0
private theorem box17503_14_gram1166_checked : box17503_14_gram1166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1165_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1166_run (by decide +kernel)

private def box17503_14_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1165_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121a0718375a19381a251a94121a091a851a8918487a384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1167_run0 : Option (Grid 11) := box17503_14_gram1167_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1167_run0_eq : (box17503_14_gram1165_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121a0718375a19381a251a94121a091a851a8918487a384a1a381a081a25121a0)) = box17503_14_gram1167_run0 := by decide +kernel

private def box17503_14_gram1167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1167_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121a0718375a19381a251a94121a091a8))).map Grid.toRows)
private def box17503_14_gram1167_run8 : Option (Grid 11) := box17503_14_gram1167_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1167_run8_eq : (box17503_14_gram1167_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121a0718375a19381a251a94121a091a8)) = box17503_14_gram1167_run8 := by decide +kernel

private def box17503_14_gram1167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1167_run8.bind (run row17503Orientation.signs 7 0x312032a921a9927697a1a2517251))).map Grid.toRows)
private def box17503_14_gram1167_run16 : Option (Grid 11) := box17503_14_gram1167_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1167_run16_eq : (box17503_14_gram1167_run8.bind (run row17503Orientation.signs 7 0x312032a921a9927697a1a2517251)) = box17503_14_gram1167_run16 := by decide +kernel

private theorem box17503_14_gram1167_run : box17503_14_gram1165_right.bind (run row17503Orientation.signs 23 0x312032a921a9927697a1a251725121a0718375a19381a251a94121a091a851a8918487a384a1a381a081a25121a0) = box17503_14_gram1167_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921a9927697a1a251725121a0718375a19381a251a94121a091a851a8918487a384a1a381a081a25121a0 box17503_14_gram1167_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a9927697a1a251725121a0718375a19381a251a94121a091a8 box17503_14_gram1167_run8_eq (box17503_14_gram1167_run16_eq))

def box17503_14_gram1167 : Tree 11 := .close 23 0x312032a921a9927697a1a251725121a0718375a19381a251a94121a091a851a8918487a384a1a381a081a25121a0
private theorem box17503_14_gram1167_checked : box17503_14_gram1167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1165_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1167_run (by decide +kernel)

def box17503_14_gram1165 : Tree 11 := .split 10 0xa25121a0a25151a891a451a487a387a1a381a081 8 10 (-108203419743135) box17503_14_gram1166 box17503_14_gram1167
private theorem box17503_14_gram1165_checked : box17503_14_gram1165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1161_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1165_run box17503_14_gram1165_left_eq box17503_14_gram1165_right_eq box17503_14_gram1166_checked box17503_14_gram1167_checked

def box17503_14_gram1161 : Tree 11 := .split 1 0x8031 1 10 (108203419743134) box17503_14_gram1162 box17503_14_gram1165
private theorem box17503_14_gram1161_checked : box17503_14_gram1161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1157_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1161_run box17503_14_gram1161_left_eq box17503_14_gram1161_right_eq box17503_14_gram1162_checked box17503_14_gram1165_checked

def box17503_14_gram1157 : Tree 11 := .split 6 0x90319381a941a03191a8a381 1 8 (164730420639040) box17503_14_gram1158 box17503_14_gram1161
private theorem box17503_14_gram1157_checked : box17503_14_gram1157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1145_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1157_run box17503_14_gram1157_left_eq box17503_14_gram1157_right_eq box17503_14_gram1158_checked box17503_14_gram1161_checked

def box17503_14_gram1145 : Tree 11 := .split 0 0x0 8 10 (-114367572421611) box17503_14_gram1146 box17503_14_gram1157
theorem box17503_14_gram1145_checked : box17503_14_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1144_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1145_run box17503_14_gram1145_left_eq box17503_14_gram1145_right_eq box17503_14_gram1146_checked box17503_14_gram1157_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
