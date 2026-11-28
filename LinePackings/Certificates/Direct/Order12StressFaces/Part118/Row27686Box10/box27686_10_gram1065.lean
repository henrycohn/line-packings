module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram979_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_10_gram1065_run0 : Option (Grid 12) := box27686_10_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1065_run0_eq : (box27686_10_gram979_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_10_gram1065_run0 := by decide +kernel

private theorem box27686_10_gram1065_run : box27686_10_gram979_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_10_gram1065_run0 :=
  box27686_10_gram1065_run0_eq

private def box27686_10_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1065_run0 0 0 3 7 (85603011320107) false).map Grid.toRows)
private def box27686_10_gram1065_left : Option (Grid 12) := box27686_10_gram1065_leftRows.map Grid.ofRows
private theorem box27686_10_gram1065_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1065_run0 0 0 3 7 (85603011320107) false = box27686_10_gram1065_left := by decide +kernel

private def box27686_10_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1065_run0 0 0 3 7 (85603011320107) true).map Grid.toRows)
private def box27686_10_gram1065_right : Option (Grid 12) := box27686_10_gram1065_rightRows.map Grid.ofRows
private theorem box27686_10_gram1065_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1065_run0 0 0 3 7 (85603011320107) true = box27686_10_gram1065_right := by decide +kernel

private def box27686_10_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1065_left.bind (run row27686Orientation.signs 8 0x2130327070a2a031703171a575a3a273))).map Grid.toRows)
private def box27686_10_gram1066_run0 : Option (Grid 12) := box27686_10_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1066_run0_eq : (box27686_10_gram1065_left.bind (run row27686Orientation.signs 8 0x2130327070a2a031703171a575a3a273)) = box27686_10_gram1066_run0 := by decide +kernel

private theorem box27686_10_gram1066_run : box27686_10_gram1065_left.bind (run row27686Orientation.signs 8 0x2130327070a2a031703171a575a3a273) = box27686_10_gram1066_run0 :=
  box27686_10_gram1066_run0_eq

private def box27686_10_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1066_run0 0 0 1 7 (-44692925695020) false).map Grid.toRows)
private def box27686_10_gram1066_left : Option (Grid 12) := box27686_10_gram1066_leftRows.map Grid.ofRows
private theorem box27686_10_gram1066_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1066_run0 0 0 1 7 (-44692925695020) false = box27686_10_gram1066_left := by decide +kernel

private def box27686_10_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1066_run0 0 0 1 7 (-44692925695020) true).map Grid.toRows)
private def box27686_10_gram1066_right : Option (Grid 12) := box27686_10_gram1066_rightRows.map Grid.ofRows
private theorem box27686_10_gram1066_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1066_run0 0 0 1 7 (-44692925695020) true = box27686_10_gram1066_right := by decide +kernel

private def box27686_10_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1066_left.bind (run row27686Orientation.signs 7 0x32a0a273327032a7a072a3717031))).map Grid.toRows)
private def box27686_10_gram1067_run0 : Option (Grid 12) := box27686_10_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1067_run0_eq : (box27686_10_gram1066_left.bind (run row27686Orientation.signs 7 0x32a0a273327032a7a072a3717031)) = box27686_10_gram1067_run0 := by decide +kernel

private theorem box27686_10_gram1067_run : box27686_10_gram1066_left.bind (run row27686Orientation.signs 7 0x32a0a273327032a7a072a3717031) = box27686_10_gram1067_run0 :=
  box27686_10_gram1067_run0_eq

private def box27686_10_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1067_run0 0 0 1 10 (173697655797618) false).map Grid.toRows)
private def box27686_10_gram1067_left : Option (Grid 12) := box27686_10_gram1067_leftRows.map Grid.ofRows
private theorem box27686_10_gram1067_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1067_run0 0 0 1 10 (173697655797618) false = box27686_10_gram1067_left := by decide +kernel

private def box27686_10_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1067_run0 0 0 1 10 (173697655797618) true).map Grid.toRows)
private def box27686_10_gram1067_right : Option (Grid 12) := box27686_10_gram1067_rightRows.map Grid.ofRows
private theorem box27686_10_gram1067_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1067_run0 0 0 1 10 (173697655797618) true = box27686_10_gram1067_right := by decide +kernel

private def box27686_10_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1067_left.bind (run row27686Orientation.signs 9 0x21a7a273321021a7a273321021a7a2732130))).map Grid.toRows)
private def box27686_10_gram1068_run0 : Option (Grid 12) := box27686_10_gram1068_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1068_run0_eq : (box27686_10_gram1067_left.bind (run row27686Orientation.signs 9 0x21a7a273321021a7a273321021a7a2732130)) = box27686_10_gram1068_run0 := by decide +kernel

private theorem box27686_10_gram1068_run : box27686_10_gram1067_left.bind (run row27686Orientation.signs 9 0x21a7a273321021a7a273321021a7a2732130) = box27686_10_gram1068_run0 :=
  box27686_10_gram1068_run0_eq

private def box27686_10_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1068_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram1068_left : Option (Grid 12) := box27686_10_gram1068_leftRows.map Grid.ofRows
private theorem box27686_10_gram1068_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1068_run0 0 0 3 7 (73581334389453) false = box27686_10_gram1068_left := by decide +kernel

private def box27686_10_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1068_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram1068_right : Option (Grid 12) := box27686_10_gram1068_rightRows.map Grid.ofRows
private theorem box27686_10_gram1068_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1068_run0 0 0 3 7 (73581334389453) true = box27686_10_gram1068_right := by decide +kernel

private def box27686_10_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1068_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031))).map Grid.toRows)
private def box27686_10_gram1069_run0 : Option (Grid 12) := box27686_10_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1069_run0_eq : (box27686_10_gram1068_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031)) = box27686_10_gram1069_run0 := by decide +kernel

private theorem box27686_10_gram1069_run : box27686_10_gram1068_left.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031) = box27686_10_gram1069_run0 :=
  box27686_10_gram1069_run0_eq

def box27686_10_gram1069 : Tree 12 := .close 17 0x321032a721a7a273a372a3212130321021a7a27332a0213032a7a273a072a3717031
private theorem box27686_10_gram1069_checked : box27686_10_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1068_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1069_run (by decide +kernel)

private def box27686_10_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1068_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a2732173a072a37170313210))).map Grid.toRows)
private def box27686_10_gram1070_run0 : Option (Grid 12) := box27686_10_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1070_run0_eq : (box27686_10_gram1068_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a2732173a072a37170313210)) = box27686_10_gram1070_run0 := by decide +kernel

private theorem box27686_10_gram1070_run : box27686_10_gram1068_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a2732173a072a37170313210) = box27686_10_gram1070_run0 :=
  box27686_10_gram1070_run0_eq

def box27686_10_gram1070 : Tree 12 := .close 18 0x321032a721a7a273a3723271a32132a02130321032a721a7a2732173a072a37170313210
private theorem box27686_10_gram1070_checked : box27686_10_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1068_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1070_run (by decide +kernel)

def box27686_10_gram1068 : Tree 12 := .split 9 0x21a7a273321021a7a273321021a7a2732130 3 7 (73581334389453) box27686_10_gram1069 box27686_10_gram1070
private theorem box27686_10_gram1068_checked : box27686_10_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1067_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1068_run box27686_10_gram1068_left_eq box27686_10_gram1068_right_eq box27686_10_gram1069_checked box27686_10_gram1070_checked

private def box27686_10_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1067_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_10_gram1071_run0 : Option (Grid 12) := box27686_10_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1071_run0_eq : (box27686_10_gram1067_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_10_gram1071_run0 := by decide +kernel

private theorem box27686_10_gram1071_run : box27686_10_gram1067_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_10_gram1071_run0 :=
  box27686_10_gram1071_run0_eq

def box27686_10_gram1071 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_10_gram1071_checked : box27686_10_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1067_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1071_run (by decide +kernel)

def box27686_10_gram1067 : Tree 12 := .split 7 0x32a0a273327032a7a072a3717031 1 10 (173697655797618) box27686_10_gram1068 box27686_10_gram1071
private theorem box27686_10_gram1067_checked : box27686_10_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1066_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1067_run box27686_10_gram1067_left_eq box27686_10_gram1067_right_eq box27686_10_gram1068_checked box27686_10_gram1071_checked

private def box27686_10_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1066_right.bind (run row27686Orientation.signs 9 0x21a7a27332712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_10_gram1072_run0 : Option (Grid 12) := box27686_10_gram1072_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1072_run0_eq : (box27686_10_gram1066_right.bind (run row27686Orientation.signs 9 0x21a7a27332712130321032a721a7a273a371)) = box27686_10_gram1072_run0 := by decide +kernel

private theorem box27686_10_gram1072_run : box27686_10_gram1066_right.bind (run row27686Orientation.signs 9 0x21a7a27332712130321032a721a7a273a371) = box27686_10_gram1072_run0 :=
  box27686_10_gram1072_run0_eq

def box27686_10_gram1072 : Tree 12 := .close 9 0x21a7a27332712130321032a721a7a273a371
private theorem box27686_10_gram1072_checked : box27686_10_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1066_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1072_run (by decide +kernel)

def box27686_10_gram1066 : Tree 12 := .split 8 0x2130327070a2a031703171a575a3a273 1 7 (-44692925695020) box27686_10_gram1067 box27686_10_gram1072
private theorem box27686_10_gram1066_checked : box27686_10_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1065_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1066_run box27686_10_gram1066_left_eq box27686_10_gram1066_right_eq box27686_10_gram1067_checked box27686_10_gram1072_checked

private def box27686_10_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1065_right.bind (run row27686Orientation.signs 28 0x321021a7a273a372a3212130321021a7a273321021a7a27332102130321032a7a35153412130321043a754a1a471213032a7a17575a3a273))).map Grid.toRows)
private def box27686_10_gram1073_run0 : Option (Grid 12) := box27686_10_gram1073_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1073_run0_eq : (box27686_10_gram1065_right.bind (run row27686Orientation.signs 28 0x321021a7a273a372a3212130321021a7a273321021a7a27332102130321032a7a35153412130321043a754a1a471213032a7a17575a3a273)) = box27686_10_gram1073_run0 := by decide +kernel

private theorem box27686_10_gram1073_run : box27686_10_gram1065_right.bind (run row27686Orientation.signs 28 0x321021a7a273a372a3212130321021a7a273321021a7a27332102130321032a7a35153412130321043a754a1a471213032a7a17575a3a273) = box27686_10_gram1073_run0 :=
  box27686_10_gram1073_run0_eq

def box27686_10_gram1073 : Tree 12 := .close 28 0x321021a7a273a372a3212130321021a7a273321021a7a27332102130321032a7a35153412130321043a754a1a471213032a7a17575a3a273
private theorem box27686_10_gram1073_checked : box27686_10_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1065_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1073_run (by decide +kernel)

def box27686_10_gram1065 : Tree 12 := .split 2 0x75a1a351 3 7 (85603011320107) box27686_10_gram1066 box27686_10_gram1073
theorem box27686_10_gram1065_checked : box27686_10_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram979_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1065_run box27686_10_gram1065_left_eq box27686_10_gram1065_right_eq box27686_10_gram1066_checked box27686_10_gram1073_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
