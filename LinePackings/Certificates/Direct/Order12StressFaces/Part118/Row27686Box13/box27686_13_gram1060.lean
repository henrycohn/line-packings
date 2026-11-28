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
private def box27686_13_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1054_right.bind (run row27686Orientation.signs 7 0x435195415471a94175a1a4717031))).map Grid.toRows)
private def box27686_13_gram1060_run0 : Option (Grid 12) := box27686_13_gram1060_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1060_run0_eq : (box27686_13_gram1054_right.bind (run row27686Orientation.signs 7 0x435195415471a94175a1a4717031)) = box27686_13_gram1060_run0 := by decide +kernel

private theorem box27686_13_gram1060_run : box27686_13_gram1054_right.bind (run row27686Orientation.signs 7 0x435195415471a94175a1a4717031) = box27686_13_gram1060_run0 :=
  box27686_13_gram1060_run0_eq

private def box27686_13_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1060_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram1060_left : Option (Grid 12) := box27686_13_gram1060_leftRows.map Grid.ofRows
private theorem box27686_13_gram1060_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1060_run0 0 0 1 10 (136710626180799) false = box27686_13_gram1060_left := by decide +kernel

private def box27686_13_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1060_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram1060_right : Option (Grid 12) := box27686_13_gram1060_rightRows.map Grid.ofRows
private theorem box27686_13_gram1060_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1060_run0 0 0 1 10 (136710626180799) true = box27686_13_gram1060_right := by decide +kernel

private def box27686_13_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1060_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_13_gram1061_run0 : Option (Grid 12) := box27686_13_gram1061_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1061_run0_eq : (box27686_13_gram1060_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_13_gram1061_run0 := by decide +kernel

private theorem box27686_13_gram1061_run : box27686_13_gram1060_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_13_gram1061_run0 :=
  box27686_13_gram1061_run0_eq

private def box27686_13_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1061_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram1061_left : Option (Grid 12) := box27686_13_gram1061_leftRows.map Grid.ofRows
private theorem box27686_13_gram1061_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1061_run0 0 0 3 7 (74595369451563) false = box27686_13_gram1061_left := by decide +kernel

private def box27686_13_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1061_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram1061_right : Option (Grid 12) := box27686_13_gram1061_rightRows.map Grid.ofRows
private theorem box27686_13_gram1061_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1061_run0 0 0 3 7 (74595369451563) true = box27686_13_gram1061_right := by decide +kernel

private def box27686_13_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1061_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_13_gram1062_run0 : Option (Grid 12) := box27686_13_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1062_run0_eq : (box27686_13_gram1061_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_13_gram1062_run0 := by decide +kernel

private theorem box27686_13_gram1062_run : box27686_13_gram1061_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_13_gram1062_run0 :=
  box27686_13_gram1062_run0_eq

private def box27686_13_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1062_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram1062_left : Option (Grid 12) := box27686_13_gram1062_leftRows.map Grid.ofRows
private theorem box27686_13_gram1062_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1062_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram1062_left := by decide +kernel

private def box27686_13_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1062_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram1062_right : Option (Grid 12) := box27686_13_gram1062_rightRows.map Grid.ofRows
private theorem box27686_13_gram1062_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1062_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram1062_right := by decide +kernel

private def box27686_13_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1062_left.bind (run row27686Orientation.signs 32 0x93a8a398a983987387a1a341a490a940a398a08498a384938193a98380739843a34198a084a0a490a9409740914087a38493a983a07380739871a3414031974087a3975395439143a4715471a37143717031))).map Grid.toRows)
private def box27686_13_gram1063_run0 : Option (Grid 12) := box27686_13_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1063_run0_eq : (box27686_13_gram1062_left.bind (run row27686Orientation.signs 32 0x93a8a398a983987387a1a341a490a940a398a08498a384938193a98380739843a34198a084a0a490a9409740914087a38493a983a07380739871a3414031974087a3975395439143a4715471a37143717031)) = box27686_13_gram1063_run0 := by decide +kernel

private def box27686_13_gram1063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1063_run0.bind (run row27686Orientation.signs 9 0x93a8a398a983987387a1a341a490a940a398))).map Grid.toRows)
private def box27686_13_gram1063_run32 : Option (Grid 12) := box27686_13_gram1063_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1063_run32_eq : (box27686_13_gram1063_run0.bind (run row27686Orientation.signs 9 0x93a8a398a983987387a1a341a490a940a398)) = box27686_13_gram1063_run32 := by decide +kernel

private theorem box27686_13_gram1063_run : box27686_13_gram1062_left.bind (run row27686Orientation.signs 41 0x93a8a398a983987387a1a341a490a940a398a08498a384938193a98380739843a34198a084a0a490a9409740914087a38493a983a07380739871a3414031974087a3975395439143a4715471a37143717031) = box27686_13_gram1063_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x93a8a398a983987387a1a341a490a940a398a08498a384938193a98380739843a34198a084a0a490a9409740914087a38493a983a07380739871a3414031974087a3975395439143a4715471a37143717031 box27686_13_gram1063_run0_eq (box27686_13_gram1063_run32_eq)

def box27686_13_gram1063 : Tree 12 := .close 41 0x93a8a398a983987387a1a341a490a940a398a08498a384938193a98380739843a34198a084a0a490a9409740914087a38493a983a07380739871a3414031974087a3975395439143a4715471a37143717031
private theorem box27686_13_gram1063_checked : box27686_13_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1062_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1063_run (by decide +kernel)

private def box27686_13_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1062_right.bind (run row27686Orientation.signs 32 0x87a187418490984071a884a781a7819398739173807387a18091a4818741973190318490984084a79174819397839173807387a19031984084a79174819397839173807387a1917481939783987387a1874184a08193987398a09740914087a38493a98380739871a3414031a940974087a3a073975395439143a4715471a37143717031))).map Grid.toRows)
private def box27686_13_gram1064_run0 : Option (Grid 12) := box27686_13_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1064_run0_eq : (box27686_13_gram1062_right.bind (run row27686Orientation.signs 32 0x87a187418490984071a884a781a7819398739173807387a18091a4818741973190318490984084a79174819397839173807387a19031984084a79174819397839173807387a1917481939783987387a1874184a08193987398a09740914087a38493a98380739871a3414031a940974087a3a073975395439143a4715471a37143717031)) = box27686_13_gram1064_run0 := by decide +kernel

private def box27686_13_gram1064_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1064_run0.bind (run row27686Orientation.signs 32 0x87a187418490984071a884a781a7819398739173807387a18091a4818741973190318490984084a79174819397839173807387a19031984084a791748193978391738073))).map Grid.toRows)
private def box27686_13_gram1064_run32 : Option (Grid 12) := box27686_13_gram1064_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1064_run32_eq : (box27686_13_gram1064_run0.bind (run row27686Orientation.signs 32 0x87a187418490984071a884a781a7819398739173807387a18091a4818741973190318490984084a79174819397839173807387a19031984084a791748193978391738073)) = box27686_13_gram1064_run32 := by decide +kernel

private def box27686_13_gram1064_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1064_run32.bind (run row27686Orientation.signs 2 0x87a18741))).map Grid.toRows)
private def box27686_13_gram1064_run64 : Option (Grid 12) := box27686_13_gram1064_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1064_run64_eq : (box27686_13_gram1064_run32.bind (run row27686Orientation.signs 2 0x87a18741)) = box27686_13_gram1064_run64 := by decide +kernel

private theorem box27686_13_gram1064_run : box27686_13_gram1062_right.bind (run row27686Orientation.signs 66 0x87a187418490984071a884a781a7819398739173807387a18091a4818741973190318490984084a79174819397839173807387a19031984084a79174819397839173807387a1917481939783987387a1874184a08193987398a09740914087a38493a98380739871a3414031a940974087a3a073975395439143a4715471a37143717031) = box27686_13_gram1064_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x87a187418490984071a884a781a7819398739173807387a18091a4818741973190318490984084a79174819397839173807387a19031984084a79174819397839173807387a1917481939783987387a1874184a08193987398a09740914087a38493a98380739871a3414031a940974087a3a073975395439143a4715471a37143717031 box27686_13_gram1064_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x87a187418490984071a884a781a7819398739173807387a18091a4818741973190318490984084a79174819397839173807387a19031984084a791748193978391738073 box27686_13_gram1064_run32_eq (box27686_13_gram1064_run64_eq))

def box27686_13_gram1064 : Tree 12 := .close 66 0x87a187418490984071a884a781a7819398739173807387a18091a4818741973190318490984084a79174819397839173807387a19031984084a79174819397839173807387a1917481939783987387a1874184a08193987398a09740914087a38493a98380739871a3414031a940974087a3a073975395439143a4715471a37143717031
private theorem box27686_13_gram1064_checked : box27686_13_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1062_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1064_run (by decide +kernel)

def box27686_13_gram1062 : Tree 12 := .split 2 0x40314371 1 7 (-78657869258932) box27686_13_gram1063 box27686_13_gram1064
private theorem box27686_13_gram1062_checked : box27686_13_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1061_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1062_run box27686_13_gram1062_left_eq box27686_13_gram1062_right_eq box27686_13_gram1063_checked box27686_13_gram1064_checked

private theorem box27686_13_gram1065_run : box27686_13_gram1061_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1061_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1061_right

private def box27686_13_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1061_right 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram1065_left : Option (Grid 12) := box27686_13_gram1065_leftRows.map Grid.ofRows
private theorem box27686_13_gram1065_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1061_right 0 0 1 7 (-78657869258932) false = box27686_13_gram1065_left := by decide +kernel

private def box27686_13_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1061_right 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram1065_right : Option (Grid 12) := box27686_13_gram1065_rightRows.map Grid.ofRows
private theorem box27686_13_gram1065_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1061_right 0 0 1 7 (-78657869258932) true = box27686_13_gram1065_right := by decide +kernel

private def box27686_13_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1065_left.bind (run row27686Orientation.signs 32 0x983090a8807387a187a0a94080a4a084807387a084a0849381938073403198a0a940984084a787a38493a9839173a0738073985395439143a4715471a3715371437187317031))).map Grid.toRows)
private def box27686_13_gram1066_run0 : Option (Grid 12) := box27686_13_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1066_run0_eq : (box27686_13_gram1065_left.bind (run row27686Orientation.signs 32 0x983090a8807387a187a0a94080a4a084807387a084a0849381938073403198a0a940984084a787a38493a9839173a0738073985395439143a4715471a3715371437187317031)) = box27686_13_gram1066_run0 := by decide +kernel

private def box27686_13_gram1066_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1066_run0.bind (run row27686Orientation.signs 3 0x983090a88073))).map Grid.toRows)
private def box27686_13_gram1066_run32 : Option (Grid 12) := box27686_13_gram1066_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1066_run32_eq : (box27686_13_gram1066_run0.bind (run row27686Orientation.signs 3 0x983090a88073)) = box27686_13_gram1066_run32 := by decide +kernel

private theorem box27686_13_gram1066_run : box27686_13_gram1065_left.bind (run row27686Orientation.signs 35 0x983090a8807387a187a0a94080a4a084807387a084a0849381938073403198a0a940984084a787a38493a9839173a0738073985395439143a4715471a3715371437187317031) = box27686_13_gram1066_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x983090a8807387a187a0a94080a4a084807387a084a0849381938073403198a0a940984084a787a38493a9839173a0738073985395439143a4715471a3715371437187317031 box27686_13_gram1066_run0_eq (box27686_13_gram1066_run32_eq)

def box27686_13_gram1066 : Tree 12 := .close 35 0x983090a8807387a187a0a94080a4a084807387a084a0849381938073403198a0a940984084a787a38493a9839173a0738073985395439143a4715471a3715371437187317031
private theorem box27686_13_gram1066_checked : box27686_13_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1065_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1066_run (by decide +kernel)

private def box27686_13_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1065_right.bind (run row27686Orientation.signs 32 0x91739174978387a181939173984084a79174978387a1874184938193984398a084a08490a940984084938073983084a787a3a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_13_gram1067_run0 : Option (Grid 12) := box27686_13_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1067_run0_eq : (box27686_13_gram1065_right.bind (run row27686Orientation.signs 32 0x91739174978387a181939173984084a79174978387a1874184938193984398a084a08490a940984084938073983084a787a3a07380739143a471a37143717031)) = box27686_13_gram1067_run0 := by decide +kernel

private theorem box27686_13_gram1067_run : box27686_13_gram1065_right.bind (run row27686Orientation.signs 32 0x91739174978387a181939173984084a79174978387a1874184938193984398a084a08490a940984084938073983084a787a3a07380739143a471a37143717031) = box27686_13_gram1067_run0 :=
  box27686_13_gram1067_run0_eq

def box27686_13_gram1067 : Tree 12 := .close 32 0x91739174978387a181939173984084a79174978387a1874184938193984398a084a08490a940984084938073983084a787a3a07380739143a471a37143717031
private theorem box27686_13_gram1067_checked : box27686_13_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1065_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1067_run (by decide +kernel)

def box27686_13_gram1065 : Tree 12 := .split 0 0x0 1 7 (-78657869258932) box27686_13_gram1066 box27686_13_gram1067
private theorem box27686_13_gram1065_checked : box27686_13_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1061_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1065_run box27686_13_gram1065_left_eq box27686_13_gram1065_right_eq box27686_13_gram1066_checked box27686_13_gram1067_checked

def box27686_13_gram1061 : Tree 12 := .split 3 0xa051507375a1 3 7 (74595369451563) box27686_13_gram1062 box27686_13_gram1065
private theorem box27686_13_gram1061_checked : box27686_13_gram1061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1060_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1061_run box27686_13_gram1061_left_eq box27686_13_gram1061_right_eq box27686_13_gram1062_checked box27686_13_gram1065_checked

private def box27686_13_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1060_right.bind (run row27686Orientation.signs 2 0x923075a1))).map Grid.toRows)
private def box27686_13_gram1068_run0 : Option (Grid 12) := box27686_13_gram1068_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1068_run0_eq : (box27686_13_gram1060_right.bind (run row27686Orientation.signs 2 0x923075a1)) = box27686_13_gram1068_run0 := by decide +kernel

private theorem box27686_13_gram1068_run : box27686_13_gram1060_right.bind (run row27686Orientation.signs 2 0x923075a1) = box27686_13_gram1068_run0 :=
  box27686_13_gram1068_run0_eq

private def box27686_13_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1068_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram1068_left : Option (Grid 12) := box27686_13_gram1068_leftRows.map Grid.ofRows
private theorem box27686_13_gram1068_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1068_run0 0 0 3 7 (74595369451563) false = box27686_13_gram1068_left := by decide +kernel

private def box27686_13_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1068_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram1068_right : Option (Grid 12) := box27686_13_gram1068_rightRows.map Grid.ofRows
private theorem box27686_13_gram1068_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1068_run0 0 0 3 7 (74595369451563) true = box27686_13_gram1068_right := by decide +kernel

private def box27686_13_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1068_left.bind (run row27686Orientation.signs 2 0x97535371))).map Grid.toRows)
private def box27686_13_gram1069_run0 : Option (Grid 12) := box27686_13_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1069_run0_eq : (box27686_13_gram1068_left.bind (run row27686Orientation.signs 2 0x97535371)) = box27686_13_gram1069_run0 := by decide +kernel

private theorem box27686_13_gram1069_run : box27686_13_gram1068_left.bind (run row27686Orientation.signs 2 0x97535371) = box27686_13_gram1069_run0 :=
  box27686_13_gram1069_run0_eq

private def box27686_13_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1069_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram1069_left : Option (Grid 12) := box27686_13_gram1069_leftRows.map Grid.ofRows
private theorem box27686_13_gram1069_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1069_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram1069_left := by decide +kernel

private def box27686_13_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1069_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram1069_right : Option (Grid 12) := box27686_13_gram1069_rightRows.map Grid.ofRows
private theorem box27686_13_gram1069_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1069_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram1069_right := by decide +kernel

private def box27686_13_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1069_left.bind (run row27686Orientation.signs 12 0x2173327070514031507375a1a47163714371327175317031))).map Grid.toRows)
private def box27686_13_gram1070_run0 : Option (Grid 12) := box27686_13_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1070_run0_eq : (box27686_13_gram1069_left.bind (run row27686Orientation.signs 12 0x2173327070514031507375a1a47163714371327175317031)) = box27686_13_gram1070_run0 := by decide +kernel

private theorem box27686_13_gram1070_run : box27686_13_gram1069_left.bind (run row27686Orientation.signs 12 0x2173327070514031507375a1a47163714371327175317031) = box27686_13_gram1070_run0 :=
  box27686_13_gram1070_run0_eq

private def box27686_13_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1070_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram1070_left : Option (Grid 12) := box27686_13_gram1070_leftRows.map Grid.ofRows
private theorem box27686_13_gram1070_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1070_run0 0 0 1 10 (148321177565173) false = box27686_13_gram1070_left := by decide +kernel

private def box27686_13_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1070_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram1070_right : Option (Grid 12) := box27686_13_gram1070_rightRows.map Grid.ofRows
private theorem box27686_13_gram1070_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1070_run0 0 0 1 10 (148321177565173) true = box27686_13_gram1070_right := by decide +kernel

private def box27686_13_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1070_left.bind (run row27686Orientation.signs 32 0x71527532215052b6b2a3ba83b573a2735273b792a341503192a032a0a490a9409740b398b79498a397a390a3a9839873a273a0735371a34132a0a9409840974084a787a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram1071_run0 : Option (Grid 12) := box27686_13_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1071_run0_eq : (box27686_13_gram1070_left.bind (run row27686Orientation.signs 32 0x71527532215052b6b2a3ba83b573a2735273b792a341503192a032a0a490a9409740b398b79498a397a390a3a9839873a273a0735371a34132a0a9409840974084a787a380a3a273a07375a1a471a051a341)) = box27686_13_gram1071_run0 := by decide +kernel

private def box27686_13_gram1071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1071_run0.bind (run row27686Orientation.signs 9 0x71527532215052b6b2a3ba83b573a2735273))).map Grid.toRows)
private def box27686_13_gram1071_run32 : Option (Grid 12) := box27686_13_gram1071_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1071_run32_eq : (box27686_13_gram1071_run0.bind (run row27686Orientation.signs 9 0x71527532215052b6b2a3ba83b573a2735273)) = box27686_13_gram1071_run32 := by decide +kernel

private theorem box27686_13_gram1071_run : box27686_13_gram1070_left.bind (run row27686Orientation.signs 41 0x71527532215052b6b2a3ba83b573a2735273b792a341503192a032a0a490a9409740b398b79498a397a390a3a9839873a273a0735371a34132a0a9409840974084a787a380a3a273a07375a1a471a051a341) = box27686_13_gram1071_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x71527532215052b6b2a3ba83b573a2735273b792a341503192a032a0a490a9409740b398b79498a397a390a3a9839873a273a0735371a34132a0a9409840974084a787a380a3a273a07375a1a471a051a341 box27686_13_gram1071_run0_eq (box27686_13_gram1071_run32_eq)

def box27686_13_gram1071 : Tree 12 := .close 41 0x71527532215052b6b2a3ba83b573a2735273b792a341503192a032a0a490a9409740b398b79498a397a390a3a9839873a273a0735371a34132a0a9409840974084a787a380a3a273a07375a1a471a051a341
private theorem box27686_13_gram1071_checked : box27686_13_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1070_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1071_run (by decide +kernel)

private def box27686_13_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1070_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563758621762182a098409740954086b984a782a761a587a396a390a387938193a983a27321738073a653914396726352a451a341543150314031a62132a0a940984084a743a732a761a587a392a390a387938493a983a2735273217380737653637254715371a4517051a34154314031a62132a0a9409840974084a743a732a761a5a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram1072_run0 : Option (Grid 12) := box27686_13_gram1072_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1072_run0_eq : (box27686_13_gram1070_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563758621762182a098409740954086b984a782a761a587a396a390a387938193a983a27321738073a653914396726352a451a341543150314031a62132a0a940984084a743a732a761a587a392a390a387938493a983a2735273217380737653637254715371a4517051a34154314031a62132a0a9409840974084a743a732a761a5a67587a380a3a273a07375a1a471a051a341)) = box27686_13_gram1072_run0 := by decide +kernel

private def box27686_13_gram1072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1072_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563758621762182a098409740954086b984a782a761a587a396a390a387938193a983a27321738073a653914396726352a451a341543150314031a62132a0a940984084a743a732a761a587a392a390a387938493))).map Grid.toRows)
private def box27686_13_gram1072_run32 : Option (Grid 12) := box27686_13_gram1072_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1072_run32_eq : (box27686_13_gram1072_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563758621762182a098409740954086b984a782a761a587a396a390a387938193a983a27321738073a653914396726352a451a341543150314031a62132a0a940984084a743a732a761a587a392a390a387938493)) = box27686_13_gram1072_run32 := by decide +kernel

private def box27686_13_gram1072_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1072_run32.bind (run row27686Orientation.signs 14 0x63b8b39898b6967563758621762182a098409740954086b984a782a7))).map Grid.toRows)
private def box27686_13_gram1072_run64 : Option (Grid 12) := box27686_13_gram1072_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1072_run64_eq : (box27686_13_gram1072_run32.bind (run row27686Orientation.signs 14 0x63b8b39898b6967563758621762182a098409740954086b984a782a7)) = box27686_13_gram1072_run64 := by decide +kernel

private theorem box27686_13_gram1072_run : box27686_13_gram1070_right.bind (run row27686Orientation.signs 78 0x63b8b39898b6967563758621762182a098409740954086b984a782a761a587a396a390a387938193a983a27321738073a653914396726352a451a341543150314031a62132a0a940984084a743a732a761a587a392a390a387938493a983a2735273217380737653637254715371a4517051a34154314031a62132a0a9409840974084a743a732a761a5a67587a380a3a273a07375a1a471a051a341) = box27686_13_gram1072_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x63b8b39898b6967563758621762182a098409740954086b984a782a761a587a396a390a387938193a983a27321738073a653914396726352a451a341543150314031a62132a0a940984084a743a732a761a587a392a390a387938493a983a2735273217380737653637254715371a4517051a34154314031a62132a0a9409840974084a743a732a761a5a67587a380a3a273a07375a1a471a051a341 box27686_13_gram1072_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x63b8b39898b6967563758621762182a098409740954086b984a782a761a587a396a390a387938193a983a27321738073a653914396726352a451a341543150314031a62132a0a940984084a743a732a761a587a392a390a387938493 box27686_13_gram1072_run32_eq (box27686_13_gram1072_run64_eq))

def box27686_13_gram1072 : Tree 12 := .close 78 0x63b8b39898b6967563758621762182a098409740954086b984a782a761a587a396a390a387938193a983a27321738073a653914396726352a451a341543150314031a62132a0a940984084a743a732a761a587a392a390a387938493a983a2735273217380737653637254715371a4517051a34154314031a62132a0a9409840974084a743a732a761a5a67587a380a3a273a07375a1a471a051a341
private theorem box27686_13_gram1072_checked : box27686_13_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1070_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1072_run (by decide +kernel)

def box27686_13_gram1070 : Tree 12 := .split 12 0x2173327070514031507375a1a47163714371327175317031 1 10 (148321177565173) box27686_13_gram1071 box27686_13_gram1072
private theorem box27686_13_gram1070_checked : box27686_13_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1069_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1070_run box27686_13_gram1070_left_eq box27686_13_gram1070_right_eq box27686_13_gram1071_checked box27686_13_gram1072_checked

private def box27686_13_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1069_right.bind (run row27686Orientation.signs 9 0x7653637253713270507375a1a47143717031))).map Grid.toRows)
private def box27686_13_gram1073_run0 : Option (Grid 12) := box27686_13_gram1073_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1073_run0_eq : (box27686_13_gram1069_right.bind (run row27686Orientation.signs 9 0x7653637253713270507375a1a47143717031)) = box27686_13_gram1073_run0 := by decide +kernel

private theorem box27686_13_gram1073_run : box27686_13_gram1069_right.bind (run row27686Orientation.signs 9 0x7653637253713270507375a1a47143717031) = box27686_13_gram1073_run0 :=
  box27686_13_gram1073_run0_eq

private def box27686_13_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1073_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram1073_left : Option (Grid 12) := box27686_13_gram1073_leftRows.map Grid.ofRows
private theorem box27686_13_gram1073_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1073_run0 0 0 1 10 (148321177565173) false = box27686_13_gram1073_left := by decide +kernel

private def box27686_13_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1073_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram1073_right : Option (Grid 12) := box27686_13_gram1073_rightRows.map Grid.ofRows
private theorem box27686_13_gram1073_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1073_run0 0 0 1 10 (148321177565173) true = box27686_13_gram1073_right := by decide +kernel

private def box27686_13_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1073_left.bind (run row27686Orientation.signs 23 0x8471a0515031a940984084a743a797a387a384935371a3414031a940984084a7a67587a380a375a1a471a371a051))).map Grid.toRows)
private def box27686_13_gram1074_run0 : Option (Grid 12) := box27686_13_gram1074_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1074_run0_eq : (box27686_13_gram1073_left.bind (run row27686Orientation.signs 23 0x8471a0515031a940984084a743a797a387a384935371a3414031a940984084a7a67587a380a375a1a471a371a051)) = box27686_13_gram1074_run0 := by decide +kernel

private theorem box27686_13_gram1074_run : box27686_13_gram1073_left.bind (run row27686Orientation.signs 23 0x8471a0515031a940984084a743a797a387a384935371a3414031a940984084a7a67587a380a375a1a471a371a051) = box27686_13_gram1074_run0 :=
  box27686_13_gram1074_run0_eq

private def box27686_13_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1074_run0 0 0 3 7 (68605434677223) false).map Grid.toRows)
private def box27686_13_gram1074_left : Option (Grid 12) := box27686_13_gram1074_leftRows.map Grid.ofRows
private theorem box27686_13_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1074_run0 0 0 3 7 (68605434677223) false = box27686_13_gram1074_left := by decide +kernel

private def box27686_13_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1074_run0 0 0 3 7 (68605434677223) true).map Grid.toRows)
private def box27686_13_gram1074_right : Option (Grid 12) := box27686_13_gram1074_rightRows.map Grid.ofRows
private theorem box27686_13_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1074_run0 0 0 3 7 (68605434677223) true = box27686_13_gram1074_right := by decide +kernel

private def box27686_13_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1074_left.bind (run row27686Orientation.signs 32 0x98b6967598a3a983978396719571a34186217621a9409740914043a782a761a587a382a3819397839873a2732173a653914390437692967263528741a341403192a03270a940974043a787a392a384938193a9839783a27382735273914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_13_gram1075_run0 : Option (Grid 12) := box27686_13_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1075_run0_eq : (box27686_13_gram1074_left.bind (run row27686Orientation.signs 32 0x98b6967598a3a983978396719571a34186217621a9409740914043a782a761a587a382a3819397839873a2732173a653914390437692967263528741a341403192a03270a940974043a787a392a384938193a9839783a27382735273914390436372a3715371437170313270)) = box27686_13_gram1075_run0 := by decide +kernel

private def box27686_13_gram1075_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1075_run0.bind (run row27686Orientation.signs 22 0x98b6967598a3a983978396719571a34186217621a9409740914043a782a761a587a382a3819397839873a273))).map Grid.toRows)
private def box27686_13_gram1075_run32 : Option (Grid 12) := box27686_13_gram1075_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1075_run32_eq : (box27686_13_gram1075_run0.bind (run row27686Orientation.signs 22 0x98b6967598a3a983978396719571a34186217621a9409740914043a782a761a587a382a3819397839873a273)) = box27686_13_gram1075_run32 := by decide +kernel

private theorem box27686_13_gram1075_run : box27686_13_gram1074_left.bind (run row27686Orientation.signs 54 0x98b6967598a3a983978396719571a34186217621a9409740914043a782a761a587a382a3819397839873a2732173a653914390437692967263528741a341403192a03270a940974043a787a392a384938193a9839783a27382735273914390436372a3715371437170313270) = box27686_13_gram1075_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b6967598a3a983978396719571a34186217621a9409740914043a782a761a587a382a3819397839873a2732173a653914390437692967263528741a341403192a03270a940974043a787a392a384938193a9839783a27382735273914390436372a3715371437170313270 box27686_13_gram1075_run0_eq (box27686_13_gram1075_run32_eq)

def box27686_13_gram1075 : Tree 12 := .close 54 0x98b6967598a3a983978396719571a34186217621a9409740914043a782a761a587a382a3819397839873a2732173a653914390437692967263528741a341403192a03270a940974043a787a392a384938193a9839783a27382735273914390436372a3715371437170313270
private theorem box27686_13_gram1075_checked : box27686_13_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1074_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1075_run (by decide +kernel)

private def box27686_13_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1074_right.bind (run row27686Orientation.signs 32 0x98b696759783987387a1957186217621974086b982a761a596a38193a98382732173a653765391439043967263528741a341403132a03270a9409840974043a787a392a384938193a9839783a2735273a0738073914390436372a37163715371437170313270))).map Grid.toRows)
private def box27686_13_gram1076_run0 : Option (Grid 12) := box27686_13_gram1076_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1076_run0_eq : (box27686_13_gram1074_right.bind (run row27686Orientation.signs 32 0x98b696759783987387a1957186217621974086b982a761a596a38193a98382732173a653765391439043967263528741a341403132a03270a9409840974043a787a392a384938193a9839783a2735273a0738073914390436372a37163715371437170313270)) = box27686_13_gram1076_run0 := by decide +kernel

private def box27686_13_gram1076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1076_run0.bind (run row27686Orientation.signs 19 0x98b696759783987387a1957186217621974086b982a761a596a38193a98382732173a6537653))).map Grid.toRows)
private def box27686_13_gram1076_run32 : Option (Grid 12) := box27686_13_gram1076_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1076_run32_eq : (box27686_13_gram1076_run0.bind (run row27686Orientation.signs 19 0x98b696759783987387a1957186217621974086b982a761a596a38193a98382732173a6537653)) = box27686_13_gram1076_run32 := by decide +kernel

private theorem box27686_13_gram1076_run : box27686_13_gram1074_right.bind (run row27686Orientation.signs 51 0x98b696759783987387a1957186217621974086b982a761a596a38193a98382732173a653765391439043967263528741a341403132a03270a9409840974043a787a392a384938193a9839783a2735273a0738073914390436372a37163715371437170313270) = box27686_13_gram1076_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b696759783987387a1957186217621974086b982a761a596a38193a98382732173a653765391439043967263528741a341403132a03270a9409840974043a787a392a384938193a9839783a2735273a0738073914390436372a37163715371437170313270 box27686_13_gram1076_run0_eq (box27686_13_gram1076_run32_eq)

def box27686_13_gram1076 : Tree 12 := .close 51 0x98b696759783987387a1957186217621974086b982a761a596a38193a98382732173a653765391439043967263528741a341403132a03270a9409840974043a787a392a384938193a9839783a2735273a0738073914390436372a37163715371437170313270
private theorem box27686_13_gram1076_checked : box27686_13_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1074_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1076_run (by decide +kernel)

def box27686_13_gram1074 : Tree 12 := .split 23 0x8471a0515031a940984084a743a797a387a384935371a3414031a940984084a7a67587a380a375a1a471a371a051 3 7 (68605434677223) box27686_13_gram1075 box27686_13_gram1076
private theorem box27686_13_gram1074_checked : box27686_13_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1073_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1074_run box27686_13_gram1074_left_eq box27686_13_gram1074_right_eq box27686_13_gram1075_checked box27686_13_gram1076_checked

private def box27686_13_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1073_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840974086b984a761a5827321738073914387a196718261a6514031a6218621762132a061a58193a27382732173a62132a09840974084a743a732a761a587a38493a27321738073a6537653914390436352a34132a0984084a743a732a787a3a2735273807363725371a341403132a043a732a7a675a27375a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram1077_run0 : Option (Grid 12) := box27686_13_gram1077_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1077_run0_eq : (box27686_13_gram1073_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840974086b984a761a5827321738073914387a196718261a6514031a6218621762132a061a58193a27382732173a62132a09840974084a743a732a761a587a38493a27321738073a6537653914390436352a34132a0984084a743a732a787a3a2735273807363725371a341403132a043a732a7a675a27375a1a471a051a341)) = box27686_13_gram1077_run0 := by decide +kernel

private def box27686_13_gram1077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1077_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840974086b984a761a5827321738073914387a196718261a6514031a6218621762132a061a58193a27382732173a62132a09840974084a743a732a761a587a3))).map Grid.toRows)
private def box27686_13_gram1077_run32 : Option (Grid 12) := box27686_13_gram1077_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1077_run32_eq : (box27686_13_gram1077_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840974086b984a761a5827321738073914387a196718261a6514031a6218621762132a061a58193a27382732173a62132a09840974084a743a732a761a587a3)) = box27686_13_gram1077_run32 := by decide +kernel

private def box27686_13_gram1077_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1077_run32.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621))).map Grid.toRows)
private def box27686_13_gram1077_run64 : Option (Grid 12) := box27686_13_gram1077_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1077_run64_eq : (box27686_13_gram1077_run32.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621)) = box27686_13_gram1077_run64 := by decide +kernel

private theorem box27686_13_gram1077_run : box27686_13_gram1073_right.bind (run row27686Orientation.signs 70 0x86b996b898b69671862176219840974086b984a761a5827321738073914387a196718261a6514031a6218621762132a061a58193a27382732173a62132a09840974084a743a732a761a587a38493a27321738073a6537653914390436352a34132a0984084a743a732a787a3a2735273807363725371a341403132a043a732a7a675a27375a1a471a051a341) = box27686_13_gram1077_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x86b996b898b69671862176219840974086b984a761a5827321738073914387a196718261a6514031a6218621762132a061a58193a27382732173a62132a09840974084a743a732a761a587a38493a27321738073a6537653914390436352a34132a0984084a743a732a787a3a2735273807363725371a341403132a043a732a7a675a27375a1a471a051a341 box27686_13_gram1077_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x86b996b898b69671862176219840974086b984a761a5827321738073914387a196718261a6514031a6218621762132a061a58193a27382732173a62132a09840974084a743a732a761a587a3 box27686_13_gram1077_run32_eq (box27686_13_gram1077_run64_eq))

def box27686_13_gram1077 : Tree 12 := .close 70 0x86b996b898b69671862176219840974086b984a761a5827321738073914387a196718261a6514031a6218621762132a061a58193a27382732173a62132a09840974084a743a732a761a587a38493a27321738073a6537653914390436352a34132a0984084a743a732a787a3a2735273807363725371a341403132a043a732a7a675a27375a1a471a051a341
private theorem box27686_13_gram1077_checked : box27686_13_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1073_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1077_run (by decide +kernel)

def box27686_13_gram1073 : Tree 12 := .split 9 0x7653637253713270507375a1a47143717031 1 10 (148321177565173) box27686_13_gram1074 box27686_13_gram1077
private theorem box27686_13_gram1073_checked : box27686_13_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1069_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1073_run box27686_13_gram1073_left_eq box27686_13_gram1073_right_eq box27686_13_gram1074_checked box27686_13_gram1077_checked

def box27686_13_gram1069 : Tree 12 := .split 2 0x97535371 1 7 (-78657869258932) box27686_13_gram1070 box27686_13_gram1073
private theorem box27686_13_gram1069_checked : box27686_13_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1068_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1069_run box27686_13_gram1069_left_eq box27686_13_gram1069_right_eq box27686_13_gram1070_checked box27686_13_gram1073_checked

private def box27686_13_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1068_right.bind (run row27686Orientation.signs 3 0x507397533271))).map Grid.toRows)
private def box27686_13_gram1078_run0 : Option (Grid 12) := box27686_13_gram1078_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1078_run0_eq : (box27686_13_gram1068_right.bind (run row27686Orientation.signs 3 0x507397533271)) = box27686_13_gram1078_run0 := by decide +kernel

private theorem box27686_13_gram1078_run : box27686_13_gram1068_right.bind (run row27686Orientation.signs 3 0x507397533271) = box27686_13_gram1078_run0 :=
  box27686_13_gram1078_run0_eq

private def box27686_13_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1078_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram1078_left : Option (Grid 12) := box27686_13_gram1078_leftRows.map Grid.ofRows
private theorem box27686_13_gram1078_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1078_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram1078_left := by decide +kernel

private def box27686_13_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1078_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram1078_right : Option (Grid 12) := box27686_13_gram1078_rightRows.map Grid.ofRows
private theorem box27686_13_gram1078_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1078_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram1078_right := by decide +kernel

private def box27686_13_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1078_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_13_gram1079_run0 : Option (Grid 12) := box27686_13_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1079_run0_eq : (box27686_13_gram1078_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_13_gram1079_run0 := by decide +kernel

private theorem box27686_13_gram1079_run : box27686_13_gram1078_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_13_gram1079_run0 :=
  box27686_13_gram1079_run0_eq

def box27686_13_gram1079 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_13_gram1079_checked : box27686_13_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1078_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1079_run (by decide +kernel)

private def box27686_13_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1078_right.bind (run row27686Orientation.signs 9 0x3270537170515031807375a1537143717031))).map Grid.toRows)
private def box27686_13_gram1080_run0 : Option (Grid 12) := box27686_13_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1080_run0_eq : (box27686_13_gram1078_right.bind (run row27686Orientation.signs 9 0x3270537170515031807375a1537143717031)) = box27686_13_gram1080_run0 := by decide +kernel

private theorem box27686_13_gram1080_run : box27686_13_gram1078_right.bind (run row27686Orientation.signs 9 0x3270537170515031807375a1537143717031) = box27686_13_gram1080_run0 :=
  box27686_13_gram1080_run0_eq

private def box27686_13_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1080_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram1080_left : Option (Grid 12) := box27686_13_gram1080_leftRows.map Grid.ofRows
private theorem box27686_13_gram1080_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1080_run0 0 0 1 10 (148321177565173) false = box27686_13_gram1080_left := by decide +kernel

private def box27686_13_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1080_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram1080_right : Option (Grid 12) := box27686_13_gram1080_rightRows.map Grid.ofRows
private theorem box27686_13_gram1080_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1080_run0 0 0 1 10 (148321177565173) true = box27686_13_gram1080_right := by decide +kernel

private def box27686_13_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1080_left.bind (run row27686Orientation.signs 17 0x76536372984084a0807387a3a351a05153717051a341403184a743a775a1a471a371))).map Grid.toRows)
private def box27686_13_gram1081_run0 : Option (Grid 12) := box27686_13_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1081_run0_eq : (box27686_13_gram1080_left.bind (run row27686Orientation.signs 17 0x76536372984084a0807387a3a351a05153717051a341403184a743a775a1a471a371)) = box27686_13_gram1081_run0 := by decide +kernel

private theorem box27686_13_gram1081_run : box27686_13_gram1080_left.bind (run row27686Orientation.signs 17 0x76536372984084a0807387a3a351a05153717051a341403184a743a775a1a471a371) = box27686_13_gram1081_run0 :=
  box27686_13_gram1081_run0_eq

private def box27686_13_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1081_run0 0 0 3 7 (80585304225903) false).map Grid.toRows)
private def box27686_13_gram1081_left : Option (Grid 12) := box27686_13_gram1081_leftRows.map Grid.ofRows
private theorem box27686_13_gram1081_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1081_run0 0 0 3 7 (80585304225903) false = box27686_13_gram1081_left := by decide +kernel

private def box27686_13_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1081_run0 0 0 3 7 (80585304225903) true).map Grid.toRows)
private def box27686_13_gram1081_right : Option (Grid 12) := box27686_13_gram1081_rightRows.map Grid.ofRows
private theorem box27686_13_gram1081_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1081_run0 0 0 3 7 (80585304225903) true = box27686_13_gram1081_right := by decide +kernel

private def box27686_13_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1081_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a1967195718621762184a082a0974061a581939783a27321738073a65376539143635287a182a1327043a732a781935273984391436372a371437170313270))).map Grid.toRows)
private def box27686_13_gram1082_run0 : Option (Grid 12) := box27686_13_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1082_run0_eq : (box27686_13_gram1081_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a1967195718621762184a082a0974061a581939783a27321738073a65376539143635287a182a1327043a732a781935273984391436372a371437170313270)) = box27686_13_gram1082_run0 := by decide +kernel

private def box27686_13_gram1082_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1082_run0.bind (run row27686Orientation.signs 4 0x98b6967597839843))).map Grid.toRows)
private def box27686_13_gram1082_run32 : Option (Grid 12) := box27686_13_gram1082_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1082_run32_eq : (box27686_13_gram1082_run0.bind (run row27686Orientation.signs 4 0x98b6967597839843)) = box27686_13_gram1082_run32 := by decide +kernel

private theorem box27686_13_gram1082_run : box27686_13_gram1081_left.bind (run row27686Orientation.signs 36 0x98b696759783984387a1967195718621762184a082a0974061a581939783a27321738073a65376539143635287a182a1327043a732a781935273984391436372a371437170313270) = box27686_13_gram1082_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b696759783984387a1967195718621762184a082a0974061a581939783a27321738073a65376539143635287a182a1327043a732a781935273984391436372a371437170313270 box27686_13_gram1082_run0_eq (box27686_13_gram1082_run32_eq)

def box27686_13_gram1082 : Tree 12 := .close 36 0x98b696759783984387a1967195718621762184a082a0974061a581939783a27321738073a65376539143635287a182a1327043a732a781935273984391436372a371437170313270
private theorem box27686_13_gram1082_checked : box27686_13_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1081_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1082_run (by decide +kernel)

private def box27686_13_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1081_right.bind (run row27686Orientation.signs 32 0x108381a280a2826182a0213086b932a761a596a38193a983a273a653984391436352a35184a03270a94043a732a7a6755273a0738073a3716371537132717051753170313270))).map Grid.toRows)
private def box27686_13_gram1083_run0 : Option (Grid 12) := box27686_13_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1083_run0_eq : (box27686_13_gram1081_right.bind (run row27686Orientation.signs 32 0x108381a280a2826182a0213086b932a761a596a38193a983a273a653984391436352a35184a03270a94043a732a7a6755273a0738073a3716371537132717051753170313270)) = box27686_13_gram1083_run0 := by decide +kernel

private def box27686_13_gram1083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1083_run0.bind (run row27686Orientation.signs 3 0x108381a280a2))).map Grid.toRows)
private def box27686_13_gram1083_run32 : Option (Grid 12) := box27686_13_gram1083_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1083_run32_eq : (box27686_13_gram1083_run0.bind (run row27686Orientation.signs 3 0x108381a280a2)) = box27686_13_gram1083_run32 := by decide +kernel

private theorem box27686_13_gram1083_run : box27686_13_gram1081_right.bind (run row27686Orientation.signs 35 0x108381a280a2826182a0213086b932a761a596a38193a983a273a653984391436352a35184a03270a94043a732a7a6755273a0738073a3716371537132717051753170313270) = box27686_13_gram1083_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x108381a280a2826182a0213086b932a761a596a38193a983a273a653984391436352a35184a03270a94043a732a7a6755273a0738073a3716371537132717051753170313270 box27686_13_gram1083_run0_eq (box27686_13_gram1083_run32_eq)

def box27686_13_gram1083 : Tree 12 := .close 35 0x108381a280a2826182a0213086b932a761a596a38193a983a273a653984391436352a35184a03270a94043a732a7a6755273a0738073a3716371537132717051753170313270
private theorem box27686_13_gram1083_checked : box27686_13_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1081_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1083_run (by decide +kernel)

def box27686_13_gram1081 : Tree 12 := .split 17 0x76536372984084a0807387a3a351a05153717051a341403184a743a775a1a471a371 3 7 (80585304225903) box27686_13_gram1082 box27686_13_gram1083
private theorem box27686_13_gram1081_checked : box27686_13_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1080_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1081_run box27686_13_gram1081_left_eq box27686_13_gram1081_right_eq box27686_13_gram1082_checked box27686_13_gram1083_checked

private def box27686_13_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1080_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b998b661a5967587a38193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a351a05150314031a6213270a9409840213084a743a761a58493a27354715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a351a051))).map Grid.toRows)
private def box27686_13_gram1084_run0 : Option (Grid 12) := box27686_13_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1084_run0_eq : (box27686_13_gram1080_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b998b661a5967587a38193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a351a05150314031a6213270a9409840213084a743a761a58493a27354715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a351a051)) = box27686_13_gram1084_run0 := by decide +kernel

private def box27686_13_gram1084_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1084_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b998b661a5967587a38193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a351a0515031))).map Grid.toRows)
private def box27686_13_gram1084_run32 : Option (Grid 12) := box27686_13_gram1084_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1084_run32_eq : (box27686_13_gram1084_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a0213086b998b661a5967587a38193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a351a0515031)) = box27686_13_gram1084_run32 := by decide +kernel

private def box27686_13_gram1084_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1084_run32.bind (run row27686Orientation.signs 9 0xa283a2738273a382a372826132a0213086b9))).map Grid.toRows)
private def box27686_13_gram1084_run64 : Option (Grid 12) := box27686_13_gram1084_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1084_run64_eq : (box27686_13_gram1084_run32.bind (run row27686Orientation.signs 9 0xa283a2738273a382a372826132a0213086b9)) = box27686_13_gram1084_run64 := by decide +kernel

private theorem box27686_13_gram1084_run : box27686_13_gram1080_right.bind (run row27686Orientation.signs 73 0xa283a2738273a382a372826132a0213086b998b661a5967587a38193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a351a05150314031a6213270a9409840213084a743a761a58493a27354715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a351a051) = box27686_13_gram1084_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xa283a2738273a382a372826132a0213086b998b661a5967587a38193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a351a05150314031a6213270a9409840213084a743a761a58493a27354715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a351a051 box27686_13_gram1084_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xa283a2738273a382a372826132a0213086b998b661a5967587a38193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a351a0515031 box27686_13_gram1084_run32_eq (box27686_13_gram1084_run64_eq))

def box27686_13_gram1084 : Tree 12 := .close 73 0xa283a2738273a382a372826132a0213086b998b661a5967587a38193a273827395439143a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a351a05150314031a6213270a9409840213084a743a761a58493a27354715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a351a051
private theorem box27686_13_gram1084_checked : box27686_13_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1080_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1084_run (by decide +kernel)

def box27686_13_gram1080 : Tree 12 := .split 9 0x3270537170515031807375a1537143717031 1 10 (148321177565173) box27686_13_gram1081 box27686_13_gram1084
private theorem box27686_13_gram1080_checked : box27686_13_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1078_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1080_run box27686_13_gram1080_left_eq box27686_13_gram1080_right_eq box27686_13_gram1081_checked box27686_13_gram1084_checked

def box27686_13_gram1078 : Tree 12 := .split 3 0x507397533271 1 7 (-78657869258932) box27686_13_gram1079 box27686_13_gram1080
private theorem box27686_13_gram1078_checked : box27686_13_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1068_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1078_run box27686_13_gram1078_left_eq box27686_13_gram1078_right_eq box27686_13_gram1079_checked box27686_13_gram1080_checked

def box27686_13_gram1068 : Tree 12 := .split 2 0x923075a1 3 7 (74595369451563) box27686_13_gram1069 box27686_13_gram1078
private theorem box27686_13_gram1068_checked : box27686_13_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1060_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1068_run box27686_13_gram1068_left_eq box27686_13_gram1068_right_eq box27686_13_gram1069_checked box27686_13_gram1078_checked

def box27686_13_gram1060 : Tree 12 := .split 7 0x435195415471a94175a1a4717031 1 10 (136710626180799) box27686_13_gram1061 box27686_13_gram1068
theorem box27686_13_gram1060_checked : box27686_13_gram1060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1054_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1060_run box27686_13_gram1060_left_eq box27686_13_gram1060_right_eq box27686_13_gram1061_checked box27686_13_gram1068_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
