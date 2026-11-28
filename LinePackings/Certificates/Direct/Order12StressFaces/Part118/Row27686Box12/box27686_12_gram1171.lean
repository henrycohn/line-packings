module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1069_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_12_gram1171_run0 : Option (Grid 12) := box27686_12_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1171_run0_eq : (box27686_12_gram1069_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_12_gram1171_run0 := by decide +kernel

private theorem box27686_12_gram1171_run : box27686_12_gram1069_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_12_gram1171_run0 :=
  box27686_12_gram1171_run0_eq

private def box27686_12_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1171_run0 0 0 3 7 (86250498329925) false).map Grid.toRows)
private def box27686_12_gram1171_left : Option (Grid 12) := box27686_12_gram1171_leftRows.map Grid.ofRows
private theorem box27686_12_gram1171_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1171_run0 0 0 3 7 (86250498329925) false = box27686_12_gram1171_left := by decide +kernel

private def box27686_12_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1171_run0 0 0 3 7 (86250498329925) true).map Grid.toRows)
private def box27686_12_gram1171_right : Option (Grid 12) := box27686_12_gram1171_rightRows.map Grid.ofRows
private theorem box27686_12_gram1171_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1171_run0 0 0 3 7 (86250498329925) true = box27686_12_gram1171_right := by decide +kernel

private def box27686_12_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1171_left.bind (run row27686Orientation.signs 8 0x2130327070a2a031703171a575a3a273))).map Grid.toRows)
private def box27686_12_gram1172_run0 : Option (Grid 12) := box27686_12_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1172_run0_eq : (box27686_12_gram1171_left.bind (run row27686Orientation.signs 8 0x2130327070a2a031703171a575a3a273)) = box27686_12_gram1172_run0 := by decide +kernel

private theorem box27686_12_gram1172_run : box27686_12_gram1171_left.bind (run row27686Orientation.signs 8 0x2130327070a2a031703171a575a3a273) = box27686_12_gram1172_run0 :=
  box27686_12_gram1172_run0_eq

private def box27686_12_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1172_run0 0 0 1 7 (-45580700750221) false).map Grid.toRows)
private def box27686_12_gram1172_left : Option (Grid 12) := box27686_12_gram1172_leftRows.map Grid.ofRows
private theorem box27686_12_gram1172_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1172_run0 0 0 1 7 (-45580700750221) false = box27686_12_gram1172_left := by decide +kernel

private def box27686_12_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1172_run0 0 0 1 7 (-45580700750221) true).map Grid.toRows)
private def box27686_12_gram1172_right : Option (Grid 12) := box27686_12_gram1172_rightRows.map Grid.ofRows
private theorem box27686_12_gram1172_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1172_run0 0 0 1 7 (-45580700750221) true = box27686_12_gram1172_right := by decide +kernel

private def box27686_12_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1172_left.bind (run row27686Orientation.signs 5 0xa175a273a072a3717031))).map Grid.toRows)
private def box27686_12_gram1173_run0 : Option (Grid 12) := box27686_12_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1173_run0_eq : (box27686_12_gram1172_left.bind (run row27686Orientation.signs 5 0xa175a273a072a3717031)) = box27686_12_gram1173_run0 := by decide +kernel

private theorem box27686_12_gram1173_run : box27686_12_gram1172_left.bind (run row27686Orientation.signs 5 0xa175a273a072a3717031) = box27686_12_gram1173_run0 :=
  box27686_12_gram1173_run0_eq

private def box27686_12_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1173_run0 0 0 1 10 (174258583054273) false).map Grid.toRows)
private def box27686_12_gram1173_left : Option (Grid 12) := box27686_12_gram1173_leftRows.map Grid.ofRows
private theorem box27686_12_gram1173_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1173_run0 0 0 1 10 (174258583054273) false = box27686_12_gram1173_left := by decide +kernel

private def box27686_12_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1173_run0 0 0 1 10 (174258583054273) true).map Grid.toRows)
private def box27686_12_gram1173_right : Option (Grid 12) := box27686_12_gram1173_rightRows.map Grid.ofRows
private theorem box27686_12_gram1173_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1173_run0 0 0 1 10 (174258583054273) true = box27686_12_gram1173_right := by decide +kernel

private def box27686_12_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1173_left.bind (run row27686Orientation.signs 9 0x70a2a05170515031a2735073537175a132a0))).map Grid.toRows)
private def box27686_12_gram1174_run0 : Option (Grid 12) := box27686_12_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1174_run0_eq : (box27686_12_gram1173_left.bind (run row27686Orientation.signs 9 0x70a2a05170515031a2735073537175a132a0)) = box27686_12_gram1174_run0 := by decide +kernel

private theorem box27686_12_gram1174_run : box27686_12_gram1173_left.bind (run row27686Orientation.signs 9 0x70a2a05170515031a2735073537175a132a0) = box27686_12_gram1174_run0 :=
  box27686_12_gram1174_run0_eq

private def box27686_12_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1174_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram1174_left : Option (Grid 12) := box27686_12_gram1174_leftRows.map Grid.ofRows
private theorem box27686_12_gram1174_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1174_run0 0 0 3 7 (74256626509560) false = box27686_12_gram1174_left := by decide +kernel

private def box27686_12_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1174_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram1174_right : Option (Grid 12) := box27686_12_gram1174_rightRows.map Grid.ofRows
private theorem box27686_12_gram1174_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1174_run0 0 0 3 7 (74256626509560) true = box27686_12_gram1174_right := by decide +kernel

private def box27686_12_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1174_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a371703132702130))).map Grid.toRows)
private def box27686_12_gram1175_run0 : Option (Grid 12) := box27686_12_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1175_run0_eq : (box27686_12_gram1174_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a371703132702130)) = box27686_12_gram1175_run0 := by decide +kernel

private theorem box27686_12_gram1175_run : box27686_12_gram1174_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a371703132702130) = box27686_12_gram1175_run0 :=
  box27686_12_gram1175_run0_eq

def box27686_12_gram1175 : Tree 12 := .close 21 0x321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a371703132702130
private theorem box27686_12_gram1175_checked : box27686_12_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1174_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1175_run (by decide +kernel)

private def box27686_12_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1174_right.bind (run row27686Orientation.signs 10 0x312021a7a27332a032a7a273a072a371703132a0))).map Grid.toRows)
private def box27686_12_gram1176_run0 : Option (Grid 12) := box27686_12_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1176_run0_eq : (box27686_12_gram1174_right.bind (run row27686Orientation.signs 10 0x312021a7a27332a032a7a273a072a371703132a0)) = box27686_12_gram1176_run0 := by decide +kernel

private theorem box27686_12_gram1176_run : box27686_12_gram1174_right.bind (run row27686Orientation.signs 10 0x312021a7a27332a032a7a273a072a371703132a0) = box27686_12_gram1176_run0 :=
  box27686_12_gram1176_run0_eq

def box27686_12_gram1176 : Tree 12 := .close 10 0x312021a7a27332a032a7a273a072a371703132a0
private theorem box27686_12_gram1176_checked : box27686_12_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1174_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1176_run (by decide +kernel)

def box27686_12_gram1174 : Tree 12 := .split 9 0x70a2a05170515031a2735073537175a132a0 3 7 (74256626509560) box27686_12_gram1175 box27686_12_gram1176
private theorem box27686_12_gram1174_checked : box27686_12_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1173_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1174_run box27686_12_gram1174_left_eq box27686_12_gram1174_right_eq box27686_12_gram1175_checked box27686_12_gram1176_checked

private def box27686_12_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1173_right.bind (run row27686Orientation.signs 7 0x312032a721a7a27373a1a37132a0))).map Grid.toRows)
private def box27686_12_gram1177_run0 : Option (Grid 12) := box27686_12_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1177_run0_eq : (box27686_12_gram1173_right.bind (run row27686Orientation.signs 7 0x312032a721a7a27373a1a37132a0)) = box27686_12_gram1177_run0 := by decide +kernel

private theorem box27686_12_gram1177_run : box27686_12_gram1173_right.bind (run row27686Orientation.signs 7 0x312032a721a7a27373a1a37132a0) = box27686_12_gram1177_run0 :=
  box27686_12_gram1177_run0_eq

def box27686_12_gram1177 : Tree 12 := .close 7 0x312032a721a7a27373a1a37132a0
private theorem box27686_12_gram1177_checked : box27686_12_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1173_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1177_run (by decide +kernel)

def box27686_12_gram1173 : Tree 12 := .split 5 0xa175a273a072a3717031 1 10 (174258583054273) box27686_12_gram1174 box27686_12_gram1177
private theorem box27686_12_gram1173_checked : box27686_12_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1172_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1173_run box27686_12_gram1173_left_eq box27686_12_gram1173_right_eq box27686_12_gram1174_checked box27686_12_gram1177_checked

private def box27686_12_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1172_right.bind (run row27686Orientation.signs 10 0x21a7a273a37232712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_12_gram1178_run0 : Option (Grid 12) := box27686_12_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1178_run0_eq : (box27686_12_gram1172_right.bind (run row27686Orientation.signs 10 0x21a7a273a37232712130321032a721a7a273a371)) = box27686_12_gram1178_run0 := by decide +kernel

private theorem box27686_12_gram1178_run : box27686_12_gram1172_right.bind (run row27686Orientation.signs 10 0x21a7a273a37232712130321032a721a7a273a371) = box27686_12_gram1178_run0 :=
  box27686_12_gram1178_run0_eq

def box27686_12_gram1178 : Tree 12 := .close 10 0x21a7a273a37232712130321032a721a7a273a371
private theorem box27686_12_gram1178_checked : box27686_12_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1172_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1178_run (by decide +kernel)

def box27686_12_gram1172 : Tree 12 := .split 8 0x2130327070a2a031703171a575a3a273 1 7 (-45580700750221) box27686_12_gram1173 box27686_12_gram1178
private theorem box27686_12_gram1172_checked : box27686_12_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1171_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1172_run box27686_12_gram1172_left_eq box27686_12_gram1172_right_eq box27686_12_gram1173_checked box27686_12_gram1178_checked

private def box27686_12_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1171_right.bind (run row27686Orientation.signs 12 0x2130321043512130321054a1a471213032a7a17575a3a273))).map Grid.toRows)
private def box27686_12_gram1179_run0 : Option (Grid 12) := box27686_12_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1179_run0_eq : (box27686_12_gram1171_right.bind (run row27686Orientation.signs 12 0x2130321043512130321054a1a471213032a7a17575a3a273)) = box27686_12_gram1179_run0 := by decide +kernel

private theorem box27686_12_gram1179_run : box27686_12_gram1171_right.bind (run row27686Orientation.signs 12 0x2130321043512130321054a1a471213032a7a17575a3a273) = box27686_12_gram1179_run0 :=
  box27686_12_gram1179_run0_eq

private def box27686_12_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1179_run0 0 0 1 7 (-45558487146020) false).map Grid.toRows)
private def box27686_12_gram1179_left : Option (Grid 12) := box27686_12_gram1179_leftRows.map Grid.ofRows
private theorem box27686_12_gram1179_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1179_run0 0 0 1 7 (-45558487146020) false = box27686_12_gram1179_left := by decide +kernel

private def box27686_12_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1179_run0 0 0 1 7 (-45558487146020) true).map Grid.toRows)
private def box27686_12_gram1179_right : Option (Grid 12) := box27686_12_gram1179_rightRows.map Grid.ofRows
private theorem box27686_12_gram1179_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1179_run0 0 0 1 7 (-45558487146020) true = box27686_12_gram1179_right := by decide +kernel

private def box27686_12_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1179_left.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a321213032102174a2734271423142a7a4714371))).map Grid.toRows)
private def box27686_12_gram1180_run0 : Option (Grid 12) := box27686_12_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1180_run0_eq : (box27686_12_gram1179_left.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a321213032102174a2734271423142a7a4714371)) = box27686_12_gram1180_run0 := by decide +kernel

private theorem box27686_12_gram1180_run : box27686_12_gram1179_left.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a321213032102174a2734271423142a7a4714371) = box27686_12_gram1180_run0 :=
  box27686_12_gram1180_run0_eq

def box27686_12_gram1180 : Tree 12 := .close 15 0x321032a721a7a273a372a321213032102174a2734271423142a7a4714371
private theorem box27686_12_gram1180_checked : box27686_12_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1179_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1180_run (by decide +kernel)

private def box27686_12_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1179_right.bind (run row27686Orientation.signs 4 0x21a7a273a3723271))).map Grid.toRows)
private def box27686_12_gram1181_run0 : Option (Grid 12) := box27686_12_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1181_run0_eq : (box27686_12_gram1179_right.bind (run row27686Orientation.signs 4 0x21a7a273a3723271)) = box27686_12_gram1181_run0 := by decide +kernel

private theorem box27686_12_gram1181_run : box27686_12_gram1179_right.bind (run row27686Orientation.signs 4 0x21a7a273a3723271) = box27686_12_gram1181_run0 :=
  box27686_12_gram1181_run0_eq

def box27686_12_gram1181 : Tree 12 := .close 4 0x21a7a273a3723271
private theorem box27686_12_gram1181_checked : box27686_12_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1179_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1181_run (by decide +kernel)

def box27686_12_gram1179 : Tree 12 := .split 12 0x2130321043512130321054a1a471213032a7a17575a3a273 1 7 (-45558487146020) box27686_12_gram1180 box27686_12_gram1181
private theorem box27686_12_gram1179_checked : box27686_12_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1171_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1179_run box27686_12_gram1179_left_eq box27686_12_gram1179_right_eq box27686_12_gram1180_checked box27686_12_gram1181_checked

def box27686_12_gram1171 : Tree 12 := .split 2 0x75a1a351 3 7 (86250498329925) box27686_12_gram1172 box27686_12_gram1179
theorem box27686_12_gram1171_checked : box27686_12_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1069_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1171_run box27686_12_gram1171_left_eq box27686_12_gram1171_right_eq box27686_12_gram1172_checked box27686_12_gram1179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
