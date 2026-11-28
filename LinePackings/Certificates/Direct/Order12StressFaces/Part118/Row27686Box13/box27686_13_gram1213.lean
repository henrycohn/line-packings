module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1105_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_13_gram1213_run0 : Option (Grid 12) := box27686_13_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1213_run0_eq : (box27686_13_gram1105_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_13_gram1213_run0 := by decide +kernel

private theorem box27686_13_gram1213_run : box27686_13_gram1105_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_13_gram1213_run0 :=
  box27686_13_gram1213_run0_eq

private def box27686_13_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1213_run0 0 0 3 7 (86575239000243) false).map Grid.toRows)
private def box27686_13_gram1213_left : Option (Grid 12) := box27686_13_gram1213_leftRows.map Grid.ofRows
private theorem box27686_13_gram1213_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1213_run0 0 0 3 7 (86575239000243) false = box27686_13_gram1213_left := by decide +kernel

private def box27686_13_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1213_run0 0 0 3 7 (86575239000243) true).map Grid.toRows)
private def box27686_13_gram1213_right : Option (Grid 12) := box27686_13_gram1213_rightRows.map Grid.ofRows
private theorem box27686_13_gram1213_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1213_run0 0 0 3 7 (86575239000243) true = box27686_13_gram1213_right := by decide +kernel

private def box27686_13_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1213_left.bind (run row27686Orientation.signs 9 0x2130327070a2a031703171a5a17575a3a273))).map Grid.toRows)
private def box27686_13_gram1214_run0 : Option (Grid 12) := box27686_13_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1214_run0_eq : (box27686_13_gram1213_left.bind (run row27686Orientation.signs 9 0x2130327070a2a031703171a5a17575a3a273)) = box27686_13_gram1214_run0 := by decide +kernel

private theorem box27686_13_gram1214_run : box27686_13_gram1213_left.bind (run row27686Orientation.signs 9 0x2130327070a2a031703171a5a17575a3a273) = box27686_13_gram1214_run0 :=
  box27686_13_gram1214_run0_eq

private def box27686_13_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1214_run0 0 0 1 7 (-46025780414082) false).map Grid.toRows)
private def box27686_13_gram1214_left : Option (Grid 12) := box27686_13_gram1214_leftRows.map Grid.ofRows
private theorem box27686_13_gram1214_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1214_run0 0 0 1 7 (-46025780414082) false = box27686_13_gram1214_left := by decide +kernel

private def box27686_13_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1214_run0 0 0 1 7 (-46025780414082) true).map Grid.toRows)
private def box27686_13_gram1214_right : Option (Grid 12) := box27686_13_gram1214_rightRows.map Grid.ofRows
private theorem box27686_13_gram1214_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1214_run0 0 0 1 7 (-46025780414082) true = box27686_13_gram1214_right := by decide +kernel

private def box27686_13_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1214_left.bind (run row27686Orientation.signs 2 0x32a7a371))).map Grid.toRows)
private def box27686_13_gram1215_run0 : Option (Grid 12) := box27686_13_gram1215_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1215_run0_eq : (box27686_13_gram1214_left.bind (run row27686Orientation.signs 2 0x32a7a371)) = box27686_13_gram1215_run0 := by decide +kernel

private theorem box27686_13_gram1215_run : box27686_13_gram1214_left.bind (run row27686Orientation.signs 2 0x32a7a371) = box27686_13_gram1215_run0 :=
  box27686_13_gram1215_run0_eq

private def box27686_13_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1215_run0 0 0 1 10 (174538578018793) false).map Grid.toRows)
private def box27686_13_gram1215_left : Option (Grid 12) := box27686_13_gram1215_leftRows.map Grid.ofRows
private theorem box27686_13_gram1215_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1215_run0 0 0 1 10 (174538578018793) false = box27686_13_gram1215_left := by decide +kernel

private def box27686_13_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1215_run0 0 0 1 10 (174538578018793) true).map Grid.toRows)
private def box27686_13_gram1215_right : Option (Grid 12) := box27686_13_gram1215_rightRows.map Grid.ofRows
private theorem box27686_13_gram1215_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1215_run0 0 0 1 10 (174538578018793) true = box27686_13_gram1215_right := by decide +kernel

private def box27686_13_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1215_left.bind (run row27686Orientation.signs 12 0xa27370a232a0a27332a0a05170515031a2735073537175a1))).map Grid.toRows)
private def box27686_13_gram1216_run0 : Option (Grid 12) := box27686_13_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1216_run0_eq : (box27686_13_gram1215_left.bind (run row27686Orientation.signs 12 0xa27370a232a0a27332a0a05170515031a2735073537175a1)) = box27686_13_gram1216_run0 := by decide +kernel

private theorem box27686_13_gram1216_run : box27686_13_gram1215_left.bind (run row27686Orientation.signs 12 0xa27370a232a0a27332a0a05170515031a2735073537175a1) = box27686_13_gram1216_run0 :=
  box27686_13_gram1216_run0_eq

private def box27686_13_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1216_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram1216_left : Option (Grid 12) := box27686_13_gram1216_leftRows.map Grid.ofRows
private theorem box27686_13_gram1216_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1216_run0 0 0 3 7 (74595369451563) false = box27686_13_gram1216_left := by decide +kernel

private def box27686_13_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1216_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram1216_right : Option (Grid 12) := box27686_13_gram1216_rightRows.map Grid.ofRows
private theorem box27686_13_gram1216_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1216_run0 0 0 3 7 (74595369451563) true = box27686_13_gram1216_right := by decide +kernel

private def box27686_13_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1216_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a371703132702130))).map Grid.toRows)
private def box27686_13_gram1217_run0 : Option (Grid 12) := box27686_13_gram1217_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1217_run0_eq : (box27686_13_gram1216_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a371703132702130)) = box27686_13_gram1217_run0 := by decide +kernel

private theorem box27686_13_gram1217_run : box27686_13_gram1216_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a371703132702130) = box27686_13_gram1217_run0 :=
  box27686_13_gram1217_run0_eq

def box27686_13_gram1217 : Tree 12 := .close 21 0x321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a371703132702130
private theorem box27686_13_gram1217_checked : box27686_13_gram1217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1216_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1217_run (by decide +kernel)

private def box27686_13_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1216_right.bind (run row27686Orientation.signs 12 0x312021a7a27332712130321032a721a7a273a37132a02130))).map Grid.toRows)
private def box27686_13_gram1218_run0 : Option (Grid 12) := box27686_13_gram1218_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1218_run0_eq : (box27686_13_gram1216_right.bind (run row27686Orientation.signs 12 0x312021a7a27332712130321032a721a7a273a37132a02130)) = box27686_13_gram1218_run0 := by decide +kernel

private theorem box27686_13_gram1218_run : box27686_13_gram1216_right.bind (run row27686Orientation.signs 12 0x312021a7a27332712130321032a721a7a273a37132a02130) = box27686_13_gram1218_run0 :=
  box27686_13_gram1218_run0_eq

def box27686_13_gram1218 : Tree 12 := .close 12 0x312021a7a27332712130321032a721a7a273a37132a02130
private theorem box27686_13_gram1218_checked : box27686_13_gram1218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1216_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1218_run (by decide +kernel)

def box27686_13_gram1216 : Tree 12 := .split 12 0xa27370a232a0a27332a0a05170515031a2735073537175a1 3 7 (74595369451563) box27686_13_gram1217 box27686_13_gram1218
private theorem box27686_13_gram1216_checked : box27686_13_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1215_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1216_run box27686_13_gram1216_left_eq box27686_13_gram1216_right_eq box27686_13_gram1217_checked box27686_13_gram1218_checked

private def box27686_13_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1215_right.bind (run row27686Orientation.signs 6 0x312032a721a7a27373a1a371))).map Grid.toRows)
private def box27686_13_gram1219_run0 : Option (Grid 12) := box27686_13_gram1219_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1219_run0_eq : (box27686_13_gram1215_right.bind (run row27686Orientation.signs 6 0x312032a721a7a27373a1a371)) = box27686_13_gram1219_run0 := by decide +kernel

private theorem box27686_13_gram1219_run : box27686_13_gram1215_right.bind (run row27686Orientation.signs 6 0x312032a721a7a27373a1a371) = box27686_13_gram1219_run0 :=
  box27686_13_gram1219_run0_eq

def box27686_13_gram1219 : Tree 12 := .close 6 0x312032a721a7a27373a1a371
private theorem box27686_13_gram1219_checked : box27686_13_gram1219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1215_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1219_run (by decide +kernel)

def box27686_13_gram1215 : Tree 12 := .split 2 0x32a7a371 1 10 (174538578018793) box27686_13_gram1216 box27686_13_gram1219
private theorem box27686_13_gram1215_checked : box27686_13_gram1215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1214_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1215_run box27686_13_gram1215_left_eq box27686_13_gram1215_right_eq box27686_13_gram1216_checked box27686_13_gram1219_checked

private def box27686_13_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1214_right.bind (run row27686Orientation.signs 10 0x21a7a273a37232712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_13_gram1220_run0 : Option (Grid 12) := box27686_13_gram1220_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1220_run0_eq : (box27686_13_gram1214_right.bind (run row27686Orientation.signs 10 0x21a7a273a37232712130321032a721a7a273a371)) = box27686_13_gram1220_run0 := by decide +kernel

private theorem box27686_13_gram1220_run : box27686_13_gram1214_right.bind (run row27686Orientation.signs 10 0x21a7a273a37232712130321032a721a7a273a371) = box27686_13_gram1220_run0 :=
  box27686_13_gram1220_run0_eq

def box27686_13_gram1220 : Tree 12 := .close 10 0x21a7a273a37232712130321032a721a7a273a371
private theorem box27686_13_gram1220_checked : box27686_13_gram1220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1214_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1220_run (by decide +kernel)

def box27686_13_gram1214 : Tree 12 := .split 9 0x2130327070a2a031703171a5a17575a3a273 1 7 (-46025780414082) box27686_13_gram1215 box27686_13_gram1220
private theorem box27686_13_gram1214_checked : box27686_13_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1213_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1214_run box27686_13_gram1214_left_eq box27686_13_gram1214_right_eq box27686_13_gram1215_checked box27686_13_gram1220_checked

private def box27686_13_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1213_right.bind (run row27686Orientation.signs 16 0x2130321032a7a351435153412130321054a1a471213043a732a7a17575a3a273))).map Grid.toRows)
private def box27686_13_gram1221_run0 : Option (Grid 12) := box27686_13_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1221_run0_eq : (box27686_13_gram1213_right.bind (run row27686Orientation.signs 16 0x2130321032a7a351435153412130321054a1a471213043a732a7a17575a3a273)) = box27686_13_gram1221_run0 := by decide +kernel

private theorem box27686_13_gram1221_run : box27686_13_gram1213_right.bind (run row27686Orientation.signs 16 0x2130321032a7a351435153412130321054a1a471213043a732a7a17575a3a273) = box27686_13_gram1221_run0 :=
  box27686_13_gram1221_run0_eq

private def box27686_13_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1221_run0 0 0 1 7 (-46009911247107) false).map Grid.toRows)
private def box27686_13_gram1221_left : Option (Grid 12) := box27686_13_gram1221_leftRows.map Grid.ofRows
private theorem box27686_13_gram1221_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1221_run0 0 0 1 7 (-46009911247107) false = box27686_13_gram1221_left := by decide +kernel

private def box27686_13_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1221_run0 0 0 1 7 (-46009911247107) true).map Grid.toRows)
private def box27686_13_gram1221_right : Option (Grid 12) := box27686_13_gram1221_rightRows.map Grid.ofRows
private theorem box27686_13_gram1221_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1221_run0 0 0 1 7 (-46009911247107) true = box27686_13_gram1221_right := by decide +kernel

private def box27686_13_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1221_left.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a3212130321032a72174a2734271a3515341423142a7a4714371))).map Grid.toRows)
private def box27686_13_gram1222_run0 : Option (Grid 12) := box27686_13_gram1222_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1222_run0_eq : (box27686_13_gram1221_left.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a3212130321032a72174a2734271a3515341423142a7a4714371)) = box27686_13_gram1222_run0 := by decide +kernel

private theorem box27686_13_gram1222_run : box27686_13_gram1221_left.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a3212130321032a72174a2734271a3515341423142a7a4714371) = box27686_13_gram1222_run0 :=
  box27686_13_gram1222_run0_eq

def box27686_13_gram1222 : Tree 12 := .close 18 0x321032a721a7a273a372a3212130321032a72174a2734271a3515341423142a7a4714371
private theorem box27686_13_gram1222_checked : box27686_13_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1221_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1222_run (by decide +kernel)

private def box27686_13_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1221_right.bind (run row27686Orientation.signs 3 0x21a7a2733271))).map Grid.toRows)
private def box27686_13_gram1223_run0 : Option (Grid 12) := box27686_13_gram1223_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1223_run0_eq : (box27686_13_gram1221_right.bind (run row27686Orientation.signs 3 0x21a7a2733271)) = box27686_13_gram1223_run0 := by decide +kernel

private theorem box27686_13_gram1223_run : box27686_13_gram1221_right.bind (run row27686Orientation.signs 3 0x21a7a2733271) = box27686_13_gram1223_run0 :=
  box27686_13_gram1223_run0_eq

def box27686_13_gram1223 : Tree 12 := .close 3 0x21a7a2733271
private theorem box27686_13_gram1223_checked : box27686_13_gram1223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1221_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1223_run (by decide +kernel)

def box27686_13_gram1221 : Tree 12 := .split 16 0x2130321032a7a351435153412130321054a1a471213043a732a7a17575a3a273 1 7 (-46009911247107) box27686_13_gram1222 box27686_13_gram1223
private theorem box27686_13_gram1221_checked : box27686_13_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1213_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1221_run box27686_13_gram1221_left_eq box27686_13_gram1221_right_eq box27686_13_gram1222_checked box27686_13_gram1223_checked

def box27686_13_gram1213 : Tree 12 := .split 2 0x75a1a351 3 7 (86575239000243) box27686_13_gram1214 box27686_13_gram1221
theorem box27686_13_gram1213_checked : box27686_13_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1105_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1213_run box27686_13_gram1213_left_eq box27686_13_gram1213_right_eq box27686_13_gram1214_checked box27686_13_gram1221_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
