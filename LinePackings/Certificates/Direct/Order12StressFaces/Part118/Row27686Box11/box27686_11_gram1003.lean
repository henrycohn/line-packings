module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram973_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_11_gram1003_run0 : Option (Grid 12) := box27686_11_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1003_run0_eq : (box27686_11_gram973_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_11_gram1003_run0 := by decide +kernel

private theorem box27686_11_gram1003_run : box27686_11_gram973_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_11_gram1003_run0 :=
  box27686_11_gram1003_run0_eq

private def box27686_11_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1003_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram1003_left : Option (Grid 12) := box27686_11_gram1003_leftRows.map Grid.ofRows
private theorem box27686_11_gram1003_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1003_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram1003_left := by decide +kernel

private def box27686_11_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1003_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram1003_right : Option (Grid 12) := box27686_11_gram1003_rightRows.map Grid.ofRows
private theorem box27686_11_gram1003_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1003_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram1003_right := by decide +kernel

private def box27686_11_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1003_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_11_gram1004_run0 : Option (Grid 12) := box27686_11_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1004_run0_eq : (box27686_11_gram1003_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_11_gram1004_run0 := by decide +kernel

private theorem box27686_11_gram1004_run : box27686_11_gram1003_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_11_gram1004_run0 :=
  box27686_11_gram1004_run0_eq

def box27686_11_gram1004 : Tree 12 := .close 2 0x71a57531
private theorem box27686_11_gram1004_checked : box27686_11_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1003_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1004_run (by decide +kernel)

private def box27686_11_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1003_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_11_gram1005_run0 : Option (Grid 12) := box27686_11_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1005_run0_eq : (box27686_11_gram1003_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_11_gram1005_run0 := by decide +kernel

private theorem box27686_11_gram1005_run : box27686_11_gram1003_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_11_gram1005_run0 :=
  box27686_11_gram1005_run0_eq

private def box27686_11_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1005_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram1005_left : Option (Grid 12) := box27686_11_gram1005_leftRows.map Grid.ofRows
private theorem box27686_11_gram1005_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1005_run0 0 0 1 10 (136074157382387) false = box27686_11_gram1005_left := by decide +kernel

private def box27686_11_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1005_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram1005_right : Option (Grid 12) := box27686_11_gram1005_rightRows.map Grid.ofRows
private theorem box27686_11_gram1005_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1005_run0 0 0 1 10 (136074157382387) true = box27686_11_gram1005_right := by decide +kernel

private def box27686_11_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1005_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471))).map Grid.toRows)
private def box27686_11_gram1006_run0 : Option (Grid 12) := box27686_11_gram1006_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1006_run0_eq : (box27686_11_gram1005_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471)) = box27686_11_gram1006_run0 := by decide +kernel

private theorem box27686_11_gram1006_run : box27686_11_gram1005_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471) = box27686_11_gram1006_run0 :=
  box27686_11_gram1006_run0_eq

private def box27686_11_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1006_run0 0 0 3 7 (97934230229851) false).map Grid.toRows)
private def box27686_11_gram1006_left : Option (Grid 12) := box27686_11_gram1006_leftRows.map Grid.ofRows
private theorem box27686_11_gram1006_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1006_run0 0 0 3 7 (97934230229851) false = box27686_11_gram1006_left := by decide +kernel

private def box27686_11_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1006_run0 0 0 3 7 (97934230229851) true).map Grid.toRows)
private def box27686_11_gram1006_right : Option (Grid 12) := box27686_11_gram1006_rightRows.map Grid.ofRows
private theorem box27686_11_gram1006_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1006_run0 0 0 3 7 (97934230229851) true = box27686_11_gram1006_right := by decide +kernel

private def box27686_11_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1006_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031))).map Grid.toRows)
private def box27686_11_gram1007_run0 : Option (Grid 12) := box27686_11_gram1007_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1007_run0_eq : (box27686_11_gram1006_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031)) = box27686_11_gram1007_run0 := by decide +kernel

private theorem box27686_11_gram1007_run : box27686_11_gram1006_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031) = box27686_11_gram1007_run0 :=
  box27686_11_gram1007_run0_eq

private def box27686_11_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1007_run0 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram1007_left : Option (Grid 12) := box27686_11_gram1007_leftRows.map Grid.ofRows
private theorem box27686_11_gram1007_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1007_run0 0 0 1 7 (-77798873050952) false = box27686_11_gram1007_left := by decide +kernel

private def box27686_11_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1007_run0 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram1007_right : Option (Grid 12) := box27686_11_gram1007_rightRows.map Grid.ofRows
private theorem box27686_11_gram1007_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1007_run0 0 0 1 7 (-77798873050952) true = box27686_11_gram1007_right := by decide +kernel

private def box27686_11_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1007_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_11_gram1008_run0 : Option (Grid 12) := box27686_11_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1008_run0_eq : (box27686_11_gram1007_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_11_gram1008_run0 := by decide +kernel

private theorem box27686_11_gram1008_run : box27686_11_gram1007_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_11_gram1008_run0 :=
  box27686_11_gram1008_run0_eq

def box27686_11_gram1008 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_11_gram1008_checked : box27686_11_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1007_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1008_run (by decide +kernel)

private def box27686_11_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1007_right.bind (run row27686Orientation.signs 32 0xa184817487a184a0a4908490a980984090a880a4a0848193917384a0a4908490a980a94090a8a08491749783807387a187a09840804384a0a9408073403187a384938193a0739143a471a37143717031))).map Grid.toRows)
private def box27686_11_gram1009_run0 : Option (Grid 12) := box27686_11_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1009_run0_eq : (box27686_11_gram1007_right.bind (run row27686Orientation.signs 32 0xa184817487a184a0a4908490a980984090a880a4a0848193917384a0a4908490a980a94090a8a08491749783807387a187a09840804384a0a9408073403187a384938193a0739143a471a37143717031)) = box27686_11_gram1009_run0 := by decide +kernel

private def box27686_11_gram1009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1009_run0.bind (run row27686Orientation.signs 8 0xa184817487a184a0a4908490a9809840))).map Grid.toRows)
private def box27686_11_gram1009_run32 : Option (Grid 12) := box27686_11_gram1009_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1009_run32_eq : (box27686_11_gram1009_run0.bind (run row27686Orientation.signs 8 0xa184817487a184a0a4908490a9809840)) = box27686_11_gram1009_run32 := by decide +kernel

private theorem box27686_11_gram1009_run : box27686_11_gram1007_right.bind (run row27686Orientation.signs 40 0xa184817487a184a0a4908490a980984090a880a4a0848193917384a0a4908490a980a94090a8a08491749783807387a187a09840804384a0a9408073403187a384938193a0739143a471a37143717031) = box27686_11_gram1009_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa184817487a184a0a4908490a980984090a880a4a0848193917384a0a4908490a980a94090a8a08491749783807387a187a09840804384a0a9408073403187a384938193a0739143a471a37143717031 box27686_11_gram1009_run0_eq (box27686_11_gram1009_run32_eq)

def box27686_11_gram1009 : Tree 12 := .close 40 0xa184817487a184a0a4908490a980984090a880a4a0848193917384a0a4908490a980a94090a8a08491749783807387a187a09840804384a0a9408073403187a384938193a0739143a471a37143717031
private theorem box27686_11_gram1009_checked : box27686_11_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1007_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1009_run (by decide +kernel)

def box27686_11_gram1007 : Tree 12 := .split 6 0x984084a0a0738073a3717031 1 7 (-77798873050952) box27686_11_gram1008 box27686_11_gram1009
private theorem box27686_11_gram1007_checked : box27686_11_gram1007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1006_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1007_run box27686_11_gram1007_left_eq box27686_11_gram1007_right_eq box27686_11_gram1008_checked box27686_11_gram1009_checked

private def box27686_11_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1006_right.bind (run row27686Orientation.signs 4 0xa175753171a57531))).map Grid.toRows)
private def box27686_11_gram1010_run0 : Option (Grid 12) := box27686_11_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1010_run0_eq : (box27686_11_gram1006_right.bind (run row27686Orientation.signs 4 0xa175753171a57531)) = box27686_11_gram1010_run0 := by decide +kernel

private theorem box27686_11_gram1010_run : box27686_11_gram1006_right.bind (run row27686Orientation.signs 4 0xa175753171a57531) = box27686_11_gram1010_run0 :=
  box27686_11_gram1010_run0_eq

def box27686_11_gram1010 : Tree 12 := .close 4 0xa175753171a57531
private theorem box27686_11_gram1010_checked : box27686_11_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1006_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1010_run (by decide +kernel)

def box27686_11_gram1006 : Tree 12 := .split 11 0x8493a0514031984084935073435184a775a154a1a471 3 7 (97934230229851) box27686_11_gram1007 box27686_11_gram1010
private theorem box27686_11_gram1006_checked : box27686_11_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1005_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1006_run box27686_11_gram1006_left_eq box27686_11_gram1006_right_eq box27686_11_gram1007_checked box27686_11_gram1010_checked

private def box27686_11_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1005_right.bind (run row27686Orientation.signs 8 0xa451a351a051543161a5507375a1a471))).map Grid.toRows)
private def box27686_11_gram1011_run0 : Option (Grid 12) := box27686_11_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1011_run0_eq : (box27686_11_gram1005_right.bind (run row27686Orientation.signs 8 0xa451a351a051543161a5507375a1a471)) = box27686_11_gram1011_run0 := by decide +kernel

private theorem box27686_11_gram1011_run : box27686_11_gram1005_right.bind (run row27686Orientation.signs 8 0xa451a351a051543161a5507375a1a471) = box27686_11_gram1011_run0 :=
  box27686_11_gram1011_run0_eq

private def box27686_11_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1011_run0 0 0 3 7 (97934230229851) false).map Grid.toRows)
private def box27686_11_gram1011_left : Option (Grid 12) := box27686_11_gram1011_leftRows.map Grid.ofRows
private theorem box27686_11_gram1011_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1011_run0 0 0 3 7 (97934230229851) false = box27686_11_gram1011_left := by decide +kernel

private def box27686_11_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1011_run0 0 0 3 7 (97934230229851) true).map Grid.toRows)
private def box27686_11_gram1011_right : Option (Grid 12) := box27686_11_gram1011_rightRows.map Grid.ofRows
private theorem box27686_11_gram1011_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1011_run0 0 0 3 7 (97934230229851) true = box27686_11_gram1011_right := by decide +kernel

private def box27686_11_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1011_left.bind (run row27686Orientation.signs 28 0xa2737653637232a084938193a27376539143637298a032a0a94043a7a2738073a4515431403143a787a3a451a351543143a7a375a0735371))).map Grid.toRows)
private def box27686_11_gram1012_run0 : Option (Grid 12) := box27686_11_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1012_run0_eq : (box27686_11_gram1011_left.bind (run row27686Orientation.signs 28 0xa2737653637232a084938193a27376539143637298a032a0a94043a7a2738073a4515431403143a787a3a451a351543143a7a375a0735371)) = box27686_11_gram1012_run0 := by decide +kernel

private theorem box27686_11_gram1012_run : box27686_11_gram1011_left.bind (run row27686Orientation.signs 28 0xa2737653637232a084938193a27376539143637298a032a0a94043a7a2738073a4515431403143a787a3a451a351543143a7a375a0735371) = box27686_11_gram1012_run0 :=
  box27686_11_gram1012_run0_eq

private def box27686_11_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1012_run0 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram1012_left : Option (Grid 12) := box27686_11_gram1012_leftRows.map Grid.ofRows
private theorem box27686_11_gram1012_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1012_run0 0 0 1 7 (-77798873050952) false = box27686_11_gram1012_left := by decide +kernel

private def box27686_11_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1012_run0 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram1012_right : Option (Grid 12) := box27686_11_gram1012_rightRows.map Grid.ofRows
private theorem box27686_11_gram1012_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1012_run0 0 0 1 7 (-77798873050952) true = box27686_11_gram1012_right := by decide +kernel

private def box27686_11_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1012_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_11_gram1013_run0 : Option (Grid 12) := box27686_11_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1013_run0_eq : (box27686_11_gram1012_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_11_gram1013_run0 := by decide +kernel

private theorem box27686_11_gram1013_run : box27686_11_gram1012_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_11_gram1013_run0 :=
  box27686_11_gram1013_run0_eq

def box27686_11_gram1013 : Tree 12 := .close 2 0xa7517531
private theorem box27686_11_gram1013_checked : box27686_11_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1012_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1013_run (by decide +kernel)

private def box27686_11_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1012_right.bind (run row27686Orientation.signs 32 0xa083a07380a2a38270828261a05132a086b996b861a5a375a17598a387a396a382a38193a983a2738073a65398439143635275a15371a351a05186213270a940213043a782a732a7a675a375a17587a382a38193a27382735273a07391439043637275a1a4715371a451a351a051705187415431403184a0327043a732a7a375a17587a3a07380737653637275a1a471a371637153717051703132a0))).map Grid.toRows)
private def box27686_11_gram1014_run0 : Option (Grid 12) := box27686_11_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1014_run0_eq : (box27686_11_gram1012_right.bind (run row27686Orientation.signs 32 0xa083a07380a2a38270828261a05132a086b996b861a5a375a17598a387a396a382a38193a983a2738073a65398439143635275a15371a351a05186213270a940213043a782a732a7a675a375a17587a382a38193a27382735273a07391439043637275a1a4715371a451a351a051705187415431403184a0327043a732a7a375a17587a3a07380737653637275a1a471a371637153717051703132a0)) = box27686_11_gram1014_run0 := by decide +kernel

private def box27686_11_gram1014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1014_run0.bind (run row27686Orientation.signs 32 0xa083a07380a2a38270828261a05132a086b996b861a5a375a17598a387a396a382a38193a983a2738073a65398439143635275a15371a351a05186213270a940213043a782a732a7a675a375a17587a382a38193a27382735273a073))).map Grid.toRows)
private def box27686_11_gram1014_run32 : Option (Grid 12) := box27686_11_gram1014_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1014_run32_eq : (box27686_11_gram1014_run0.bind (run row27686Orientation.signs 32 0xa083a07380a2a38270828261a05132a086b996b861a5a375a17598a387a396a382a38193a983a2738073a65398439143635275a15371a351a05186213270a940213043a782a732a7a675a375a17587a382a38193a27382735273a073)) = box27686_11_gram1014_run32 := by decide +kernel

private def box27686_11_gram1014_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1014_run32.bind (run row27686Orientation.signs 14 0xa083a07380a2a38270828261a05132a086b996b861a5a375a17598a3))).map Grid.toRows)
private def box27686_11_gram1014_run64 : Option (Grid 12) := box27686_11_gram1014_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1014_run64_eq : (box27686_11_gram1014_run32.bind (run row27686Orientation.signs 14 0xa083a07380a2a38270828261a05132a086b996b861a5a375a17598a3)) = box27686_11_gram1014_run64 := by decide +kernel

private theorem box27686_11_gram1014_run : box27686_11_gram1012_right.bind (run row27686Orientation.signs 78 0xa083a07380a2a38270828261a05132a086b996b861a5a375a17598a387a396a382a38193a983a2738073a65398439143635275a15371a351a05186213270a940213043a782a732a7a675a375a17587a382a38193a27382735273a07391439043637275a1a4715371a451a351a051705187415431403184a0327043a732a7a375a17587a3a07380737653637275a1a471a371637153717051703132a0) = box27686_11_gram1014_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xa083a07380a2a38270828261a05132a086b996b861a5a375a17598a387a396a382a38193a983a2738073a65398439143635275a15371a351a05186213270a940213043a782a732a7a675a375a17587a382a38193a27382735273a07391439043637275a1a4715371a451a351a051705187415431403184a0327043a732a7a375a17587a3a07380737653637275a1a471a371637153717051703132a0 box27686_11_gram1014_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xa083a07380a2a38270828261a05132a086b996b861a5a375a17598a387a396a382a38193a983a2738073a65398439143635275a15371a351a05186213270a940213043a782a732a7a675a375a17587a382a38193a27382735273a073 box27686_11_gram1014_run32_eq (box27686_11_gram1014_run64_eq))

def box27686_11_gram1014 : Tree 12 := .close 78 0xa083a07380a2a38270828261a05132a086b996b861a5a375a17598a387a396a382a38193a983a2738073a65398439143635275a15371a351a05186213270a940213043a782a732a7a675a375a17587a382a38193a27382735273a07391439043637275a1a4715371a451a351a051705187415431403184a0327043a732a7a375a17587a3a07380737653637275a1a471a371637153717051703132a0
private theorem box27686_11_gram1014_checked : box27686_11_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1012_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1014_run (by decide +kernel)

def box27686_11_gram1012 : Tree 12 := .split 28 0xa2737653637232a084938193a27376539143637298a032a0a94043a7a2738073a4515431403143a787a3a451a351543143a7a375a0735371 1 7 (-77798873050952) box27686_11_gram1013 box27686_11_gram1014
private theorem box27686_11_gram1012_checked : box27686_11_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1011_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1012_run box27686_11_gram1012_left_eq box27686_11_gram1012_right_eq box27686_11_gram1013_checked box27686_11_gram1014_checked

private def box27686_11_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1011_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_11_gram1015_run0 : Option (Grid 12) := box27686_11_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1015_run0_eq : (box27686_11_gram1011_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_11_gram1015_run0 := by decide +kernel

private theorem box27686_11_gram1015_run : box27686_11_gram1011_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_11_gram1015_run0 :=
  box27686_11_gram1015_run0_eq

def box27686_11_gram1015 : Tree 12 := .close 2 0xa1757531
private theorem box27686_11_gram1015_checked : box27686_11_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1011_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1015_run (by decide +kernel)

def box27686_11_gram1011 : Tree 12 := .split 8 0xa451a351a051543161a5507375a1a471 3 7 (97934230229851) box27686_11_gram1012 box27686_11_gram1015
private theorem box27686_11_gram1011_checked : box27686_11_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1005_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1011_run box27686_11_gram1011_left_eq box27686_11_gram1011_right_eq box27686_11_gram1012_checked box27686_11_gram1015_checked

def box27686_11_gram1005 : Tree 12 := .split 4 0x8073437187317031 1 10 (136074157382387) box27686_11_gram1006 box27686_11_gram1011
private theorem box27686_11_gram1005_checked : box27686_11_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1003_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1005_run box27686_11_gram1005_left_eq box27686_11_gram1005_right_eq box27686_11_gram1006_checked box27686_11_gram1011_checked

def box27686_11_gram1003 : Tree 12 := .split 2 0x32717531 1 7 (-89453929917239) box27686_11_gram1004 box27686_11_gram1005
theorem box27686_11_gram1003_checked : box27686_11_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram973_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1003_run box27686_11_gram1003_left_eq box27686_11_gram1003_right_eq box27686_11_gram1004_checked box27686_11_gram1005_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
