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
private def box27686_11_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1029_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_11_gram1061_run0 : Option (Grid 12) := box27686_11_gram1061_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1061_run0_eq : (box27686_11_gram1029_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_11_gram1061_run0 := by decide +kernel

private theorem box27686_11_gram1061_run : box27686_11_gram1029_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_11_gram1061_run0 :=
  box27686_11_gram1061_run0_eq

private def box27686_11_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1061_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram1061_left : Option (Grid 12) := box27686_11_gram1061_leftRows.map Grid.ofRows
private theorem box27686_11_gram1061_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1061_run0 0 0 1 10 (136074157382387) false = box27686_11_gram1061_left := by decide +kernel

private def box27686_11_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1061_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram1061_right : Option (Grid 12) := box27686_11_gram1061_rightRows.map Grid.ofRows
private theorem box27686_11_gram1061_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1061_run0 0 0 1 10 (136074157382387) true = box27686_11_gram1061_right := by decide +kernel

private def box27686_11_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1061_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_11_gram1062_run0 : Option (Grid 12) := box27686_11_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1062_run0_eq : (box27686_11_gram1061_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_11_gram1062_run0 := by decide +kernel

private theorem box27686_11_gram1062_run : box27686_11_gram1061_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_11_gram1062_run0 :=
  box27686_11_gram1062_run0_eq

private def box27686_11_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1062_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram1062_left : Option (Grid 12) := box27686_11_gram1062_leftRows.map Grid.ofRows
private theorem box27686_11_gram1062_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1062_run0 0 0 3 7 (73918615040905) false = box27686_11_gram1062_left := by decide +kernel

private def box27686_11_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1062_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram1062_right : Option (Grid 12) := box27686_11_gram1062_rightRows.map Grid.ofRows
private theorem box27686_11_gram1062_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1062_run0 0 0 3 7 (73918615040905) true = box27686_11_gram1062_right := by decide +kernel

private def box27686_11_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1062_left.bind (run row27686Orientation.signs 14 0x21306320321060722173765321306320321043a721736072a3715371))).map Grid.toRows)
private def box27686_11_gram1063_run0 : Option (Grid 12) := box27686_11_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1063_run0_eq : (box27686_11_gram1062_left.bind (run row27686Orientation.signs 14 0x21306320321060722173765321306320321043a721736072a3715371)) = box27686_11_gram1063_run0 := by decide +kernel

private theorem box27686_11_gram1063_run : box27686_11_gram1062_left.bind (run row27686Orientation.signs 14 0x21306320321060722173765321306320321043a721736072a3715371) = box27686_11_gram1063_run0 :=
  box27686_11_gram1063_run0_eq

private def box27686_11_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1063_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram1063_left : Option (Grid 12) := box27686_11_gram1063_leftRows.map Grid.ofRows
private theorem box27686_11_gram1063_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1063_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram1063_left := by decide +kernel

private def box27686_11_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1063_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram1063_right : Option (Grid 12) := box27686_11_gram1063_rightRows.map Grid.ofRows
private theorem box27686_11_gram1063_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1063_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram1063_right := by decide +kernel

private def box27686_11_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1063_left.bind (run row27686Orientation.signs 32 0x6175762161a5217376536352a621321061a5a27352732173a621321061a5a2732173a6536352537197314031321087a352732173914375a1a371537143717031))).map Grid.toRows)
private def box27686_11_gram1064_run0 : Option (Grid 12) := box27686_11_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1064_run0_eq : (box27686_11_gram1063_left.bind (run row27686Orientation.signs 32 0x6175762161a5217376536352a621321061a5a27352732173a621321061a5a2732173a6536352537197314031321087a352732173914375a1a371537143717031)) = box27686_11_gram1064_run0 := by decide +kernel

private theorem box27686_11_gram1064_run : box27686_11_gram1063_left.bind (run row27686Orientation.signs 32 0x6175762161a5217376536352a621321061a5a27352732173a621321061a5a2732173a6536352537197314031321087a352732173914375a1a371537143717031) = box27686_11_gram1064_run0 :=
  box27686_11_gram1064_run0_eq

private def box27686_11_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1064_run0 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1064_left : Option (Grid 12) := box27686_11_gram1064_leftRows.map Grid.ofRows
private theorem box27686_11_gram1064_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1064_run0 0 0 1 10 (124419100516100) false = box27686_11_gram1064_left := by decide +kernel

private def box27686_11_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1064_run0 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1064_right : Option (Grid 12) := box27686_11_gram1064_rightRows.map Grid.ofRows
private theorem box27686_11_gram1064_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1064_run0 0 0 1 10 (124419100516100) true = box27686_11_gram1064_right := by decide +kernel

private def box27686_11_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1064_left.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967186716371984084a7617587a38173807387a175a1a471a3717621))).map Grid.toRows)
private def box27686_11_gram1065_run0 : Option (Grid 12) := box27686_11_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1065_run0_eq : (box27686_11_gram1064_left.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967186716371984084a7617587a38173807387a175a1a471a3717621)) = box27686_11_gram1065_run0 := by decide +kernel

private theorem box27686_11_gram1065_run : box27686_11_gram1064_left.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967186716371984084a7617587a38173807387a175a1a471a3717621) = box27686_11_gram1065_run0 :=
  box27686_11_gram1065_run0_eq

def box27686_11_gram1065 : Tree 12 := .close 18 0x63b996b8b39898b6967186716371984084a7617587a38173807387a175a1a471a3717621
private theorem box27686_11_gram1065_checked : box27686_11_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1064_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1065_run (by decide +kernel)

private def box27686_11_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1064_right.bind (run row27686Orientation.signs 19 0x826186b996b898b682a3a273827396718671984084a7617587a3807387a175a1a471a3717621))).map Grid.toRows)
private def box27686_11_gram1066_run0 : Option (Grid 12) := box27686_11_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1066_run0_eq : (box27686_11_gram1064_right.bind (run row27686Orientation.signs 19 0x826186b996b898b682a3a273827396718671984084a7617587a3807387a175a1a471a3717621)) = box27686_11_gram1066_run0 := by decide +kernel

private theorem box27686_11_gram1066_run : box27686_11_gram1064_right.bind (run row27686Orientation.signs 19 0x826186b996b898b682a3a273827396718671984084a7617587a3807387a175a1a471a3717621) = box27686_11_gram1066_run0 :=
  box27686_11_gram1066_run0_eq

def box27686_11_gram1066 : Tree 12 := .close 19 0x826186b996b898b682a3a273827396718671984084a7617587a3807387a175a1a471a3717621
private theorem box27686_11_gram1066_checked : box27686_11_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1064_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1066_run (by decide +kernel)

def box27686_11_gram1064 : Tree 12 := .split 32 0x6175762161a5217376536352a621321061a5a27352732173a621321061a5a2732173a6536352537197314031321087a352732173914375a1a371537143717031 1 10 (124419100516100) box27686_11_gram1065 box27686_11_gram1066
private theorem box27686_11_gram1064_checked : box27686_11_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1063_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1064_run box27686_11_gram1064_left_eq box27686_11_gram1064_right_eq box27686_11_gram1065_checked box27686_11_gram1066_checked

private def box27686_11_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1063_right.bind (run row27686Orientation.signs 30 0xa372a0726471617587a376216021213032106175a273954176212130321076539143635261524031213032105273217375a15471a371537143717031))).map Grid.toRows)
private def box27686_11_gram1067_run0 : Option (Grid 12) := box27686_11_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1067_run0_eq : (box27686_11_gram1063_right.bind (run row27686Orientation.signs 30 0xa372a0726471617587a376216021213032106175a273954176212130321076539143635261524031213032105273217375a15471a371537143717031)) = box27686_11_gram1067_run0 := by decide +kernel

private theorem box27686_11_gram1067_run : box27686_11_gram1063_right.bind (run row27686Orientation.signs 30 0xa372a0726471617587a376216021213032106175a273954176212130321076539143635261524031213032105273217375a15471a371537143717031) = box27686_11_gram1067_run0 :=
  box27686_11_gram1067_run0_eq

private def box27686_11_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1067_run0 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1067_left : Option (Grid 12) := box27686_11_gram1067_leftRows.map Grid.ofRows
private theorem box27686_11_gram1067_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1067_run0 0 0 1 10 (124419100516100) false = box27686_11_gram1067_left := by decide +kernel

private def box27686_11_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1067_run0 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1067_right : Option (Grid 12) := box27686_11_gram1067_rightRows.map Grid.ofRows
private theorem box27686_11_gram1067_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1067_run0 0 0 1 10 (124419100516100) true = box27686_11_gram1067_right := by decide +kernel

private def box27686_11_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1067_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6867163719840964084a76475617587a380a38173a07387a175a164a154a1a671a371))).map Grid.toRows)
private def box27686_11_gram1068_run0 : Option (Grid 12) := box27686_11_gram1068_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1068_run0_eq : (box27686_11_gram1067_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6867163719840964084a76475617587a380a38173a07387a175a164a154a1a671a371)) = box27686_11_gram1068_run0 := by decide +kernel

private theorem box27686_11_gram1068_run : box27686_11_gram1067_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6867163719840964084a76475617587a380a38173a07387a175a164a154a1a671a371) = box27686_11_gram1068_run0 :=
  box27686_11_gram1068_run0_eq

def box27686_11_gram1068 : Tree 12 := .close 21 0x63b996b8b39898b6867163719840964084a76475617587a380a38173a07387a175a164a154a1a671a371
private theorem box27686_11_gram1068_checked : box27686_11_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1067_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1068_run (by decide +kernel)

private def box27686_11_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1067_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967595749753954386716371537153417621984096402130321084a743a721a76175957487a380a3a2738173a07380739753954387a175a154a1a371))).map Grid.toRows)
private def box27686_11_gram1069_run0 : Option (Grid 12) := box27686_11_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1069_run0_eq : (box27686_11_gram1067_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967595749753954386716371537153417621984096402130321084a743a721a76175957487a380a3a2738173a07380739753954387a175a154a1a371)) = box27686_11_gram1069_run0 := by decide +kernel

private def box27686_11_gram1069_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1069_run0.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_11_gram1069_run32 : Option (Grid 12) := box27686_11_gram1069_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1069_run32_eq : (box27686_11_gram1069_run0.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_11_gram1069_run32 := by decide +kernel

private theorem box27686_11_gram1069_run : box27686_11_gram1067_right.bind (run row27686Orientation.signs 34 0x63b996b8b39898b6967595749753954386716371537153417621984096402130321084a743a721a76175957487a380a3a2738173a07380739753954387a175a154a1a371) = box27686_11_gram1069_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b6967595749753954386716371537153417621984096402130321084a743a721a76175957487a380a3a2738173a07380739753954387a175a154a1a371 box27686_11_gram1069_run0_eq (box27686_11_gram1069_run32_eq)

def box27686_11_gram1069 : Tree 12 := .close 34 0x63b996b8b39898b6967595749753954386716371537153417621984096402130321084a743a721a76175957487a380a3a2738173a07380739753954387a175a154a1a371
private theorem box27686_11_gram1069_checked : box27686_11_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1067_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1069_run (by decide +kernel)

def box27686_11_gram1067 : Tree 12 := .split 30 0xa372a0726471617587a376216021213032106175a273954176212130321076539143635261524031213032105273217375a15471a371537143717031 1 10 (124419100516100) box27686_11_gram1068 box27686_11_gram1069
private theorem box27686_11_gram1067_checked : box27686_11_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1063_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1067_run box27686_11_gram1067_left_eq box27686_11_gram1067_right_eq box27686_11_gram1068_checked box27686_11_gram1069_checked

def box27686_11_gram1063 : Tree 12 := .split 14 0x21306320321060722173765321306320321043a721736072a3715371 1 7 (-31178645585804) box27686_11_gram1064 box27686_11_gram1067
private theorem box27686_11_gram1063_checked : box27686_11_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1062_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1063_run box27686_11_gram1063_left_eq box27686_11_gram1063_right_eq box27686_11_gram1064_checked box27686_11_gram1067_checked

private def box27686_11_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1062_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_11_gram1070_run0 : Option (Grid 12) := box27686_11_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1070_run0_eq : (box27686_11_gram1062_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_11_gram1070_run0 := by decide +kernel

private theorem box27686_11_gram1070_run : box27686_11_gram1062_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_11_gram1070_run0 :=
  box27686_11_gram1070_run0_eq

private def box27686_11_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1070_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram1070_left : Option (Grid 12) := box27686_11_gram1070_leftRows.map Grid.ofRows
private theorem box27686_11_gram1070_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1070_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram1070_left := by decide +kernel

private def box27686_11_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1070_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram1070_right : Option (Grid 12) := box27686_11_gram1070_rightRows.map Grid.ofRows
private theorem box27686_11_gram1070_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1070_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram1070_right := by decide +kernel

private def box27686_11_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1070_left.bind (run row27686Orientation.signs 14 0x2173537153414031327087a39143a072607275a15471a37143717031))).map Grid.toRows)
private def box27686_11_gram1071_run0 : Option (Grid 12) := box27686_11_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1071_run0_eq : (box27686_11_gram1070_left.bind (run row27686Orientation.signs 14 0x2173537153414031327087a39143a072607275a15471a37143717031)) = box27686_11_gram1071_run0 := by decide +kernel

private theorem box27686_11_gram1071_run : box27686_11_gram1070_left.bind (run row27686Orientation.signs 14 0x2173537153414031327087a39143a072607275a15471a37143717031) = box27686_11_gram1071_run0 :=
  box27686_11_gram1071_run0_eq

private def box27686_11_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1071_run0 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1071_left : Option (Grid 12) := box27686_11_gram1071_leftRows.map Grid.ofRows
private theorem box27686_11_gram1071_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1071_run0 0 0 1 10 (124419100516100) false = box27686_11_gram1071_left := by decide +kernel

private def box27686_11_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1071_run0 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1071_right : Option (Grid 12) := box27686_11_gram1071_rightRows.map Grid.ofRows
private theorem box27686_11_gram1071_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1071_run0 0 0 1 10 (124419100516100) true = box27686_11_gram1071_right := by decide +kernel

private def box27686_11_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1071_left.bind (run row27686Orientation.signs 32 0x409898b696759671867195718471762196b861a5978321738073765387a184a1a62186213270984082a761a5819382738073975387a184a1705195415031a621984061a584938193a6539143635254715371403198a084a0a94084a743a7a2735273a0738073507387a175a1a471a3716320))).map Grid.toRows)
private def box27686_11_gram1072_run0 : Option (Grid 12) := box27686_11_gram1072_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1072_run0_eq : (box27686_11_gram1071_left.bind (run row27686Orientation.signs 32 0x409898b696759671867195718471762196b861a5978321738073765387a184a1a62186213270984082a761a5819382738073975387a184a1705195415031a621984061a584938193a6539143635254715371403198a084a0a94084a743a7a2735273a0738073507387a175a1a471a3716320)) = box27686_11_gram1072_run0 := by decide +kernel

private def box27686_11_gram1072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1072_run0.bind (run row27686Orientation.signs 25 0x409898b696759671867195718471762196b861a5978321738073765387a184a1a62186213270984082a761a5819382738073))).map Grid.toRows)
private def box27686_11_gram1072_run32 : Option (Grid 12) := box27686_11_gram1072_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1072_run32_eq : (box27686_11_gram1072_run0.bind (run row27686Orientation.signs 25 0x409898b696759671867195718471762196b861a5978321738073765387a184a1a62186213270984082a761a5819382738073)) = box27686_11_gram1072_run32 := by decide +kernel

private theorem box27686_11_gram1072_run : box27686_11_gram1071_left.bind (run row27686Orientation.signs 57 0x409898b696759671867195718471762196b861a5978321738073765387a184a1a62186213270984082a761a5819382738073975387a184a1705195415031a621984061a584938193a6539143635254715371403198a084a0a94084a743a7a2735273a0738073507387a175a1a471a3716320) = box27686_11_gram1072_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x409898b696759671867195718471762196b861a5978321738073765387a184a1a62186213270984082a761a5819382738073975387a184a1705195415031a621984061a584938193a6539143635254715371403198a084a0a94084a743a7a2735273a0738073507387a175a1a471a3716320 box27686_11_gram1072_run0_eq (box27686_11_gram1072_run32_eq)

def box27686_11_gram1072 : Tree 12 := .close 57 0x409898b696759671867195718471762196b861a5978321738073765387a184a1a62186213270984082a761a5819382738073975387a184a1705195415031a621984061a584938193a6539143635254715371403198a084a0a94084a743a7a2735273a0738073507387a175a1a471a3716320
private theorem box27686_11_gram1072_checked : box27686_11_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1071_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1072_run (by decide +kernel)

private def box27686_11_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1071_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967561759671957195418621762198a032a0a940974021a761a582a3a273827381732173a07380739753a65376536352547153717051954132a082a787a3a2735273a073507387a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_11_gram1073_run0 : Option (Grid 12) := box27686_11_gram1073_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1073_run0_eq : (box27686_11_gram1071_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967561759671957195418621762198a032a0a940974021a761a582a3a273827381732173a07380739753a65376536352547153717051954132a082a787a3a2735273a073507387a175a154a1a471a3716320)) = box27686_11_gram1073_run0 := by decide +kernel

private def box27686_11_gram1073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1073_run0.bind (run row27686Orientation.signs 15 0x81628132826186b996b898b6967561759671957195418621762198a032a0))).map Grid.toRows)
private def box27686_11_gram1073_run32 : Option (Grid 12) := box27686_11_gram1073_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1073_run32_eq : (box27686_11_gram1073_run0.bind (run row27686Orientation.signs 15 0x81628132826186b996b898b6967561759671957195418621762198a032a0)) = box27686_11_gram1073_run32 := by decide +kernel

private theorem box27686_11_gram1073_run : box27686_11_gram1071_right.bind (run row27686Orientation.signs 47 0x81628132826186b996b898b6967561759671957195418621762198a032a0a940974021a761a582a3a273827381732173a07380739753a65376536352547153717051954132a082a787a3a2735273a073507387a175a154a1a471a3716320) = box27686_11_gram1073_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x81628132826186b996b898b6967561759671957195418621762198a032a0a940974021a761a582a3a273827381732173a07380739753a65376536352547153717051954132a082a787a3a2735273a073507387a175a154a1a471a3716320 box27686_11_gram1073_run0_eq (box27686_11_gram1073_run32_eq)

def box27686_11_gram1073 : Tree 12 := .close 47 0x81628132826186b996b898b6967561759671957195418621762198a032a0a940974021a761a582a3a273827381732173a07380739753a65376536352547153717051954132a082a787a3a2735273a073507387a175a154a1a471a3716320
private theorem box27686_11_gram1073_checked : box27686_11_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1071_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1073_run (by decide +kernel)

def box27686_11_gram1071 : Tree 12 := .split 14 0x2173537153414031327087a39143a072607275a15471a37143717031 1 10 (124419100516100) box27686_11_gram1072 box27686_11_gram1073
private theorem box27686_11_gram1071_checked : box27686_11_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1070_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1071_run box27686_11_gram1071_left_eq box27686_11_gram1071_right_eq box27686_11_gram1072_checked box27686_11_gram1073_checked

private def box27686_11_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1070_right.bind (run row27686Orientation.signs 32 0x76216175762132a061a5a62161a5a2732173a65376536352954132a097406320a27352739143a0725371403132a043a780a3a273a073a072607275a15471a371437176517031))).map Grid.toRows)
private def box27686_11_gram1074_run0 : Option (Grid 12) := box27686_11_gram1074_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1074_run0_eq : (box27686_11_gram1070_right.bind (run row27686Orientation.signs 32 0x76216175762132a061a5a62161a5a2732173a65376536352954132a097406320a27352739143a0725371403132a043a780a3a273a073a072607275a15471a371437176517031)) = box27686_11_gram1074_run0 := by decide +kernel

private def box27686_11_gram1074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1074_run0.bind (run row27686Orientation.signs 3 0x762161757621))).map Grid.toRows)
private def box27686_11_gram1074_run32 : Option (Grid 12) := box27686_11_gram1074_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1074_run32_eq : (box27686_11_gram1074_run0.bind (run row27686Orientation.signs 3 0x762161757621)) = box27686_11_gram1074_run32 := by decide +kernel

private theorem box27686_11_gram1074_run : box27686_11_gram1070_right.bind (run row27686Orientation.signs 35 0x76216175762132a061a5a62161a5a2732173a65376536352954132a097406320a27352739143a0725371403132a043a780a3a273a073a072607275a15471a371437176517031) = box27686_11_gram1074_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x76216175762132a061a5a62161a5a2732173a65376536352954132a097406320a27352739143a0725371403132a043a780a3a273a073a072607275a15471a371437176517031 box27686_11_gram1074_run0_eq (box27686_11_gram1074_run32_eq)

private def box27686_11_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1074_run32 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1074_left : Option (Grid 12) := box27686_11_gram1074_leftRows.map Grid.ofRows
private theorem box27686_11_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1074_run32 0 0 1 10 (124419100516100) false = box27686_11_gram1074_left := by decide +kernel

private def box27686_11_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1074_run32 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1074_right : Option (Grid 12) := box27686_11_gram1074_rightRows.map Grid.ofRows
private theorem box27686_11_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1074_run32 0 0 1 10 (124419100516100) true = box27686_11_gram1074_right := by decide +kernel

private def box27686_11_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1074_left.bind (run row27686Orientation.signs 25 0x70627681608186b996b898b696758173807397539671867153719541984084a7617587a381738073975387a175a154a1a371))).map Grid.toRows)
private def box27686_11_gram1075_run0 : Option (Grid 12) := box27686_11_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1075_run0_eq : (box27686_11_gram1074_left.bind (run row27686Orientation.signs 25 0x70627681608186b996b898b696758173807397539671867153719541984084a7617587a381738073975387a175a154a1a371)) = box27686_11_gram1075_run0 := by decide +kernel

private theorem box27686_11_gram1075_run : box27686_11_gram1074_left.bind (run row27686Orientation.signs 25 0x70627681608186b996b898b696758173807397539671867153719541984084a7617587a381738073975387a175a154a1a371) = box27686_11_gram1075_run0 :=
  box27686_11_gram1075_run0_eq

def box27686_11_gram1075 : Tree 12 := .close 25 0x70627681608186b996b898b696758173807397539671867153719541984084a7617587a381738073975387a175a154a1a371
private theorem box27686_11_gram1075_checked : box27686_11_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1074_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1075_run (by decide +kernel)

private def box27686_11_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1074_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a59675637585a385739753a372a6715371a271954185415341762132a0984095402130321084a732a721a7617587a3a273a073507387a175a154a180a150a1a471a371))).map Grid.toRows)
private def box27686_11_gram1076_run0 : Option (Grid 12) := box27686_11_gram1076_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1076_run0_eq : (box27686_11_gram1074_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a59675637585a385739753a372a6715371a271954185415341762132a0984095402130321084a732a721a7617587a3a273a073507387a175a154a180a150a1a471a371)) = box27686_11_gram1076_run0 := by decide +kernel

private def box27686_11_gram1076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1076_run0.bind (run row27686Orientation.signs 5 0x63b8b39898b686a59675))).map Grid.toRows)
private def box27686_11_gram1076_run32 : Option (Grid 12) := box27686_11_gram1076_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1076_run32_eq : (box27686_11_gram1076_run0.bind (run row27686Orientation.signs 5 0x63b8b39898b686a59675)) = box27686_11_gram1076_run32 := by decide +kernel

private theorem box27686_11_gram1076_run : box27686_11_gram1074_right.bind (run row27686Orientation.signs 37 0x63b8b39898b686a59675637585a385739753a372a6715371a271954185415341762132a0984095402130321084a732a721a7617587a3a273a073507387a175a154a180a150a1a471a371) = box27686_11_gram1076_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b8b39898b686a59675637585a385739753a372a6715371a271954185415341762132a0984095402130321084a732a721a7617587a3a273a073507387a175a154a180a150a1a471a371 box27686_11_gram1076_run0_eq (box27686_11_gram1076_run32_eq)

def box27686_11_gram1076 : Tree 12 := .close 37 0x63b8b39898b686a59675637585a385739753a372a6715371a271954185415341762132a0984095402130321084a732a721a7617587a3a273a073507387a175a154a180a150a1a471a371
private theorem box27686_11_gram1076_checked : box27686_11_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1074_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1076_run (by decide +kernel)

def box27686_11_gram1074 : Tree 12 := .split 35 0x76216175762132a061a5a62161a5a2732173a65376536352954132a097406320a27352739143a0725371403132a043a780a3a273a073a072607275a15471a371437176517031 1 10 (124419100516100) box27686_11_gram1075 box27686_11_gram1076
private theorem box27686_11_gram1074_checked : box27686_11_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1070_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1074_run box27686_11_gram1074_left_eq box27686_11_gram1074_right_eq box27686_11_gram1075_checked box27686_11_gram1076_checked

def box27686_11_gram1070 : Tree 12 := .split 2 0x43a7a371 1 7 (-31178645585804) box27686_11_gram1071 box27686_11_gram1074
private theorem box27686_11_gram1070_checked : box27686_11_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1062_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1070_run box27686_11_gram1070_left_eq box27686_11_gram1070_right_eq box27686_11_gram1071_checked box27686_11_gram1074_checked

def box27686_11_gram1062 : Tree 12 := .split 2 0x75a1a471 3 7 (73918615040905) box27686_11_gram1063 box27686_11_gram1070
private theorem box27686_11_gram1062_checked : box27686_11_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1061_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1062_run box27686_11_gram1062_left_eq box27686_11_gram1062_right_eq box27686_11_gram1063_checked box27686_11_gram1070_checked

private def box27686_11_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1061_right.bind (run row27686Orientation.signs 13 0x21a7a2732130321021a7a273321021a7a27375a1a471a3712130))).map Grid.toRows)
private def box27686_11_gram1077_run0 : Option (Grid 12) := box27686_11_gram1077_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1077_run0_eq : (box27686_11_gram1061_right.bind (run row27686Orientation.signs 13 0x21a7a2732130321021a7a273321021a7a27375a1a471a3712130)) = box27686_11_gram1077_run0 := by decide +kernel

private theorem box27686_11_gram1077_run : box27686_11_gram1061_right.bind (run row27686Orientation.signs 13 0x21a7a2732130321021a7a273321021a7a27375a1a471a3712130) = box27686_11_gram1077_run0 :=
  box27686_11_gram1077_run0_eq

private def box27686_11_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1077_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram1077_left : Option (Grid 12) := box27686_11_gram1077_leftRows.map Grid.ofRows
private theorem box27686_11_gram1077_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1077_run0 0 0 3 7 (73918615040905) false = box27686_11_gram1077_left := by decide +kernel

private def box27686_11_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1077_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram1077_right : Option (Grid 12) := box27686_11_gram1077_rightRows.map Grid.ofRows
private theorem box27686_11_gram1077_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1077_run0 0 0 3 7 (73918615040905) true = box27686_11_gram1077_right := by decide +kernel

private def box27686_11_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1077_left.bind (run row27686Orientation.signs 32 0x21a761a587a3a273a372a6212130321021a761a5a2738273a3722130321021a787a3a273a3722130321021a7a273a3722130321021a7a273a65376a2a372635221306320321043a721a7a2735273a37232a02130321021a7a273a073a0726072a3715371703121303210))).map Grid.toRows)
private def box27686_11_gram1078_run0 : Option (Grid 12) := box27686_11_gram1078_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1078_run0_eq : (box27686_11_gram1077_left.bind (run row27686Orientation.signs 32 0x21a761a587a3a273a372a6212130321021a761a5a2738273a3722130321021a787a3a273a3722130321021a7a273a3722130321021a7a273a65376a2a372635221306320321043a721a7a2735273a37232a02130321021a7a273a073a0726072a3715371703121303210)) = box27686_11_gram1078_run0 := by decide +kernel

private def box27686_11_gram1078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1078_run0.bind (run row27686Orientation.signs 21 0x21a761a587a3a273a372a6212130321021a761a5a2738273a3722130321021a787a3a273a37221303210))).map Grid.toRows)
private def box27686_11_gram1078_run32 : Option (Grid 12) := box27686_11_gram1078_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1078_run32_eq : (box27686_11_gram1078_run0.bind (run row27686Orientation.signs 21 0x21a761a587a3a273a372a6212130321021a761a5a2738273a3722130321021a787a3a273a37221303210)) = box27686_11_gram1078_run32 := by decide +kernel

private theorem box27686_11_gram1078_run : box27686_11_gram1077_left.bind (run row27686Orientation.signs 53 0x21a761a587a3a273a372a6212130321021a761a5a2738273a3722130321021a787a3a273a3722130321021a7a273a3722130321021a7a273a65376a2a372635221306320321043a721a7a2735273a37232a02130321021a7a273a073a0726072a3715371703121303210) = box27686_11_gram1078_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x21a761a587a3a273a372a6212130321021a761a5a2738273a3722130321021a787a3a273a3722130321021a7a273a3722130321021a7a273a65376a2a372635221306320321043a721a7a2735273a37232a02130321021a7a273a073a0726072a3715371703121303210 box27686_11_gram1078_run0_eq (box27686_11_gram1078_run32_eq)

private def box27686_11_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1078_run32 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram1078_left : Option (Grid 12) := box27686_11_gram1078_leftRows.map Grid.ofRows
private theorem box27686_11_gram1078_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1078_run32 0 0 1 7 (-31178645585804) false = box27686_11_gram1078_left := by decide +kernel

private def box27686_11_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1078_run32 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram1078_right : Option (Grid 12) := box27686_11_gram1078_rightRows.map Grid.ofRows
private theorem box27686_11_gram1078_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1078_run32 0 0 1 7 (-31178645585804) true = box27686_11_gram1078_right := by decide +kernel

private def box27686_11_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1078_left.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b6617575a382a3a273a372967197318621762198a032a0a94021a7617582a3a27381732173a07380739143a372a07287a175a1a3715371437170314031762121303210))).map Grid.toRows)
private def box27686_11_gram1079_run0 : Option (Grid 12) := box27686_11_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1079_run0_eq : (box27686_11_gram1078_left.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b6617575a382a3a273a372967197318621762198a032a0a94021a7617582a3a27381732173a07380739143a372a07287a175a1a3715371437170314031762121303210)) = box27686_11_gram1079_run0 := by decide +kernel

private def box27686_11_gram1079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1079_run0.bind (run row27686Orientation.signs 9 0x81628132826132a086b996b821a798b66175))).map Grid.toRows)
private def box27686_11_gram1079_run32 : Option (Grid 12) := box27686_11_gram1079_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1079_run32_eq : (box27686_11_gram1079_run0.bind (run row27686Orientation.signs 9 0x81628132826132a086b996b821a798b66175)) = box27686_11_gram1079_run32 := by decide +kernel

private theorem box27686_11_gram1079_run : box27686_11_gram1078_left.bind (run row27686Orientation.signs 41 0x81628132826132a086b996b821a798b6617575a382a3a273a372967197318621762198a032a0a94021a7617582a3a27381732173a07380739143a372a07287a175a1a3715371437170314031762121303210) = box27686_11_gram1079_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x81628132826132a086b996b821a798b6617575a382a3a273a372967197318621762198a032a0a94021a7617582a3a27381732173a07380739143a372a07287a175a1a3715371437170314031762121303210 box27686_11_gram1079_run0_eq (box27686_11_gram1079_run32_eq)

def box27686_11_gram1079 : Tree 12 := .close 41 0x81628132826132a086b996b821a798b6617575a382a3a273a372967197318621762198a032a0a94021a7617582a3a27381732173a07380739143a372a07287a175a1a3715371437170314031762121303210
private theorem box27686_11_gram1079_checked : box27686_11_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1078_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1079_run (by decide +kernel)

private def box27686_11_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1078_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_11_gram1080_run0 : Option (Grid 12) := box27686_11_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1080_run0_eq : (box27686_11_gram1078_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_11_gram1080_run0 := by decide +kernel

private theorem box27686_11_gram1080_run : box27686_11_gram1078_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_11_gram1080_run0 :=
  box27686_11_gram1080_run0_eq

def box27686_11_gram1080 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_11_gram1080_checked : box27686_11_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1078_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1080_run (by decide +kernel)

def box27686_11_gram1078 : Tree 12 := .split 53 0x21a761a587a3a273a372a6212130321021a761a5a2738273a3722130321021a787a3a273a3722130321021a7a273a3722130321021a7a273a65376a2a372635221306320321043a721a7a2735273a37232a02130321021a7a273a073a0726072a3715371703121303210 1 7 (-31178645585804) box27686_11_gram1079 box27686_11_gram1080
private theorem box27686_11_gram1078_checked : box27686_11_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1077_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1078_run box27686_11_gram1078_left_eq box27686_11_gram1078_right_eq box27686_11_gram1079_checked box27686_11_gram1080_checked

private def box27686_11_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1077_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a273a3722130321032a721a7a273a372a37121303210))).map Grid.toRows)
private def box27686_11_gram1081_run0 : Option (Grid 12) := box27686_11_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1081_run0_eq : (box27686_11_gram1077_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a273a3722130321032a721a7a273a372a37121303210)) = box27686_11_gram1081_run0 := by decide +kernel

private theorem box27686_11_gram1081_run : box27686_11_gram1077_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a273a3722130321032a721a7a273a372a37121303210) = box27686_11_gram1081_run0 :=
  box27686_11_gram1081_run0_eq

def box27686_11_gram1081 : Tree 12 := .close 20 0x312032a721a7a273a372a3212130321021a7a273a3722130321032a721a7a273a372a37121303210
private theorem box27686_11_gram1081_checked : box27686_11_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1077_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1081_run (by decide +kernel)

def box27686_11_gram1077 : Tree 12 := .split 13 0x21a7a2732130321021a7a273321021a7a27375a1a471a3712130 3 7 (73918615040905) box27686_11_gram1078 box27686_11_gram1081
private theorem box27686_11_gram1077_checked : box27686_11_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1061_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1077_run box27686_11_gram1077_left_eq box27686_11_gram1077_right_eq box27686_11_gram1078_checked box27686_11_gram1081_checked

def box27686_11_gram1061 : Tree 12 := .split 2 0x32707031 1 10 (136074157382387) box27686_11_gram1062 box27686_11_gram1077
theorem box27686_11_gram1061_checked : box27686_11_gram1061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1029_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1061_run box27686_11_gram1061_left_eq box27686_11_gram1061_right_eq box27686_11_gram1062_checked box27686_11_gram1077_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
