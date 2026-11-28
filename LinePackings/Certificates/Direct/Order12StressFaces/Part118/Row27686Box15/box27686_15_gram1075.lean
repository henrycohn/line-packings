module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1074_left.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371))).map Grid.toRows)
private def box27686_15_gram1075_run0 : Option (Grid 12) := box27686_15_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1075_run0_eq : (box27686_15_gram1074_left.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371)) = box27686_15_gram1075_run0 := by decide +kernel

private theorem box27686_15_gram1075_run : box27686_15_gram1074_left.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371) = box27686_15_gram1075_run0 :=
  box27686_15_gram1075_run0_eq

private def box27686_15_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1075_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram1075_left : Option (Grid 12) := box27686_15_gram1075_leftRows.map Grid.ofRows
private theorem box27686_15_gram1075_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1075_run0 0 0 3 7 (51371721832347) false = box27686_15_gram1075_left := by decide +kernel

private def box27686_15_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1075_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram1075_right : Option (Grid 12) := box27686_15_gram1075_rightRows.map Grid.ofRows
private theorem box27686_15_gram1075_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1075_run0 0 0 3 7 (51371721832347) true = box27686_15_gram1075_right := by decide +kernel

private def box27686_15_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1075_left.bind (run row27686Orientation.signs 3 0x327092307031))).map Grid.toRows)
private def box27686_15_gram1076_run0 : Option (Grid 12) := box27686_15_gram1076_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1076_run0_eq : (box27686_15_gram1075_left.bind (run row27686Orientation.signs 3 0x327092307031)) = box27686_15_gram1076_run0 := by decide +kernel

private theorem box27686_15_gram1076_run : box27686_15_gram1075_left.bind (run row27686Orientation.signs 3 0x327092307031) = box27686_15_gram1076_run0 :=
  box27686_15_gram1076_run0_eq

private def box27686_15_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1076_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1076_left : Option (Grid 12) := box27686_15_gram1076_leftRows.map Grid.ofRows
private theorem box27686_15_gram1076_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1076_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram1076_left := by decide +kernel

private def box27686_15_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1076_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1076_right : Option (Grid 12) := box27686_15_gram1076_rightRows.map Grid.ofRows
private theorem box27686_15_gram1076_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1076_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram1076_right := by decide +kernel

private def box27686_15_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1076_left.bind (run row27686Orientation.signs 14 0x8493217363729871537197414031327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_15_gram1077_run0 : Option (Grid 12) := box27686_15_gram1077_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1077_run0_eq : (box27686_15_gram1076_left.bind (run row27686Orientation.signs 14 0x8493217363729871537197414031327087a3914375a1a37143717031)) = box27686_15_gram1077_run0 := by decide +kernel

private theorem box27686_15_gram1077_run : box27686_15_gram1076_left.bind (run row27686Orientation.signs 14 0x8493217363729871537197414031327087a3914375a1a37143717031) = box27686_15_gram1077_run0 :=
  box27686_15_gram1077_run0_eq

private def box27686_15_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1077_run0 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1077_left : Option (Grid 12) := box27686_15_gram1077_leftRows.map Grid.ofRows
private theorem box27686_15_gram1077_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1077_run0 0 0 1 10 (125747291568416) false = box27686_15_gram1077_left := by decide +kernel

private def box27686_15_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1077_run0 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1077_right : Option (Grid 12) := box27686_15_gram1077_rightRows.map Grid.ofRows
private theorem box27686_15_gram1077_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1077_run0 0 0 1 10 (125747291568416) true = box27686_15_gram1077_right := by decide +kernel

private def box27686_15_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1077_left.bind (run row27686Orientation.signs 32 0xa9659574a6939783a653635287a1967195713270a940914063b996b8b39861a598a352738173a07370518741504197315031a6218621a94061a58493a9839783a27382738173a073a653765398436352847154715371a341984084a7a67587a35273807387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1078_run0 : Option (Grid 12) := box27686_15_gram1078_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1078_run0_eq : (box27686_15_gram1077_left.bind (run row27686Orientation.signs 32 0xa9659574a6939783a653635287a1967195713270a940914063b996b8b39861a598a352738173a07370518741504197315031a6218621a94061a58493a9839783a27382738173a073a653765398436352847154715371a341984084a7a67587a35273807387a175a1a471a371)) = box27686_15_gram1078_run0 := by decide +kernel

private def box27686_15_gram1078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1078_run0.bind (run row27686Orientation.signs 22 0xa9659574a6939783a653635287a1967195713270a940914063b996b8b39861a598a352738173a07370518741))).map Grid.toRows)
private def box27686_15_gram1078_run32 : Option (Grid 12) := box27686_15_gram1078_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1078_run32_eq : (box27686_15_gram1078_run0.bind (run row27686Orientation.signs 22 0xa9659574a6939783a653635287a1967195713270a940914063b996b8b39861a598a352738173a07370518741)) = box27686_15_gram1078_run32 := by decide +kernel

private theorem box27686_15_gram1078_run : box27686_15_gram1077_left.bind (run row27686Orientation.signs 54 0xa9659574a6939783a653635287a1967195713270a940914063b996b8b39861a598a352738173a07370518741504197315031a6218621a94061a58493a9839783a27382738173a073a653765398436352847154715371a341984084a7a67587a35273807387a175a1a471a371) = box27686_15_gram1078_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xa9659574a6939783a653635287a1967195713270a940914063b996b8b39861a598a352738173a07370518741504197315031a6218621a94061a58493a9839783a27382738173a073a653765398436352847154715371a341984084a7a67587a35273807387a175a1a471a371 box27686_15_gram1078_run0_eq (box27686_15_gram1078_run32_eq)

def box27686_15_gram1078 : Tree 12 := .close 54 0xa9659574a6939783a653635287a1967195713270a940914063b996b8b39861a598a352738173a07370518741504197315031a6218621a94061a58493a9839783a27382738173a073a653765398436352847154715371a341984084a7a67587a35273807387a175a1a471a371
private theorem box27686_15_gram1078_checked : box27686_15_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1077_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1078_run (by decide +kernel)

private def box27686_15_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1077_right.bind (run row27686Orientation.signs 32 0xa96595a3a693a983a38295629671957182617621632192a086b996b861a592a3819396719741a6218621a940984061a590a3819397838273807376a28471a05187415031a621a9409840914061a587a38493a983a2738173a07380735073a653635284715371a341984084a7a67587a35273807387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1079_run0 : Option (Grid 12) := box27686_15_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1079_run0_eq : (box27686_15_gram1077_right.bind (run row27686Orientation.signs 32 0xa96595a3a693a983a38295629671957182617621632192a086b996b861a592a3819396719741a6218621a940984061a590a3819397838273807376a28471a05187415031a621a9409840914061a587a38493a983a2738173a07380735073a653635284715371a341984084a7a67587a35273807387a175a1a471a371)) = box27686_15_gram1079_run0 := by decide +kernel

private def box27686_15_gram1079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1079_run0.bind (run row27686Orientation.signs 30 0xa96595a3a693a983a38295629671957182617621632192a086b996b861a592a3819396719741a6218621a940984061a590a3819397838273807376a2))).map Grid.toRows)
private def box27686_15_gram1079_run32 : Option (Grid 12) := box27686_15_gram1079_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1079_run32_eq : (box27686_15_gram1079_run0.bind (run row27686Orientation.signs 30 0xa96595a3a693a983a38295629671957182617621632192a086b996b861a592a3819396719741a6218621a940984061a590a3819397838273807376a2)) = box27686_15_gram1079_run32 := by decide +kernel

private theorem box27686_15_gram1079_run : box27686_15_gram1077_right.bind (run row27686Orientation.signs 62 0xa96595a3a693a983a38295629671957182617621632192a086b996b861a592a3819396719741a6218621a940984061a590a3819397838273807376a28471a05187415031a621a9409840914061a587a38493a983a2738173a07380735073a653635284715371a341984084a7a67587a35273807387a175a1a471a371) = box27686_15_gram1079_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xa96595a3a693a983a38295629671957182617621632192a086b996b861a592a3819396719741a6218621a940984061a590a3819397838273807376a28471a05187415031a621a9409840914061a587a38493a983a2738173a07380735073a653635284715371a341984084a7a67587a35273807387a175a1a471a371 box27686_15_gram1079_run0_eq (box27686_15_gram1079_run32_eq)

def box27686_15_gram1079 : Tree 12 := .close 62 0xa96595a3a693a983a38295629671957182617621632192a086b996b861a592a3819396719741a6218621a940984061a590a3819397838273807376a28471a05187415031a621a9409840914061a587a38493a983a2738173a07380735073a653635284715371a341984084a7a67587a35273807387a175a1a471a371
private theorem box27686_15_gram1079_checked : box27686_15_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1077_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1079_run (by decide +kernel)

def box27686_15_gram1077 : Tree 12 := .split 14 0x8493217363729871537197414031327087a3914375a1a37143717031 1 10 (125747291568416) box27686_15_gram1078 box27686_15_gram1079
private theorem box27686_15_gram1077_checked : box27686_15_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1076_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1077_run box27686_15_gram1077_left_eq box27686_15_gram1077_right_eq box27686_15_gram1078_checked box27686_15_gram1079_checked

private def box27686_15_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1076_right.bind (run row27686Orientation.signs 32 0x61a52173a621321061a52173a62161a5a273321084932173a65376536352973198409140843032108493527321738073637298715371973140312130321087a32173914375a1a371437170312130))).map Grid.toRows)
private def box27686_15_gram1080_run0 : Option (Grid 12) := box27686_15_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1080_run0_eq : (box27686_15_gram1076_right.bind (run row27686Orientation.signs 32 0x61a52173a621321061a52173a62161a5a273321084932173a65376536352973198409140843032108493527321738073637298715371973140312130321087a32173914375a1a371437170312130)) = box27686_15_gram1080_run0 := by decide +kernel

private def box27686_15_gram1080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1080_run0.bind (run row27686Orientation.signs 7 0x61a52173a621321061a52173a621))).map Grid.toRows)
private def box27686_15_gram1080_run32 : Option (Grid 12) := box27686_15_gram1080_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1080_run32_eq : (box27686_15_gram1080_run0.bind (run row27686Orientation.signs 7 0x61a52173a621321061a52173a621)) = box27686_15_gram1080_run32 := by decide +kernel

private theorem box27686_15_gram1080_run : box27686_15_gram1076_right.bind (run row27686Orientation.signs 39 0x61a52173a621321061a52173a62161a5a273321084932173a65376536352973198409140843032108493527321738073637298715371973140312130321087a32173914375a1a371437170312130) = box27686_15_gram1080_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a52173a621321061a52173a62161a5a273321084932173a65376536352973198409140843032108493527321738073637298715371973140312130321087a32173914375a1a371437170312130 box27686_15_gram1080_run0_eq (box27686_15_gram1080_run32_eq)

private def box27686_15_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1080_run32 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1080_left : Option (Grid 12) := box27686_15_gram1080_leftRows.map Grid.ofRows
private theorem box27686_15_gram1080_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1080_run32 0 0 1 10 (125747291568416) false = box27686_15_gram1080_left := by decide +kernel

private def box27686_15_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1080_run32 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1080_right : Option (Grid 12) := box27686_15_gram1080_rightRows.map Grid.ofRows
private theorem box27686_15_gram1080_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1080_run32 0 0 1 10 (125747291568416) true = box27686_15_gram1080_right := by decide +kernel

private def box27686_15_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1080_left.bind (run row27686Orientation.signs 19 0x86b996b898b6967186217621984084a7617587a382a3a273827387a175a1a471a37176213210))).map Grid.toRows)
private def box27686_15_gram1081_run0 : Option (Grid 12) := box27686_15_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1081_run0_eq : (box27686_15_gram1080_left.bind (run row27686Orientation.signs 19 0x86b996b898b6967186217621984084a7617587a382a3a273827387a175a1a471a37176213210)) = box27686_15_gram1081_run0 := by decide +kernel

private theorem box27686_15_gram1081_run : box27686_15_gram1080_left.bind (run row27686Orientation.signs 19 0x86b996b898b6967186217621984084a7617587a382a3a273827387a175a1a471a37176213210) = box27686_15_gram1081_run0 :=
  box27686_15_gram1081_run0_eq

def box27686_15_gram1081 : Tree 12 := .close 19 0x86b996b898b6967186217621984084a7617587a382a3a273827387a175a1a471a37176213210
private theorem box27686_15_gram1081_checked : box27686_15_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1080_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1081_run (by decide +kernel)

private def box27686_15_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1080_right.bind (run row27686Orientation.signs 31 0x826186b996b898b661a582a3a273817321739671a621862176219840321084a7617587a382a3a273827381732173807387a175a182a1a471a37176213210))).map Grid.toRows)
private def box27686_15_gram1082_run0 : Option (Grid 12) := box27686_15_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1082_run0_eq : (box27686_15_gram1080_right.bind (run row27686Orientation.signs 31 0x826186b996b898b661a582a3a273817321739671a621862176219840321084a7617587a382a3a273827381732173807387a175a182a1a471a37176213210)) = box27686_15_gram1082_run0 := by decide +kernel

private theorem box27686_15_gram1082_run : box27686_15_gram1080_right.bind (run row27686Orientation.signs 31 0x826186b996b898b661a582a3a273817321739671a621862176219840321084a7617587a382a3a273827381732173807387a175a182a1a471a37176213210) = box27686_15_gram1082_run0 :=
  box27686_15_gram1082_run0_eq

def box27686_15_gram1082 : Tree 12 := .close 31 0x826186b996b898b661a582a3a273817321739671a621862176219840321084a7617587a382a3a273827381732173807387a175a182a1a471a37176213210
private theorem box27686_15_gram1082_checked : box27686_15_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1080_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1082_run (by decide +kernel)

def box27686_15_gram1080 : Tree 12 := .split 39 0x61a52173a621321061a52173a62161a5a273321084932173a65376536352973198409140843032108493527321738073637298715371973140312130321087a32173914375a1a371437170312130 1 10 (125747291568416) box27686_15_gram1081 box27686_15_gram1082
private theorem box27686_15_gram1080_checked : box27686_15_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1076_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1080_run box27686_15_gram1080_left_eq box27686_15_gram1080_right_eq box27686_15_gram1081_checked box27686_15_gram1082_checked

def box27686_15_gram1076 : Tree 12 := .split 3 0x327092307031 1 7 (-56386349537031) box27686_15_gram1077 box27686_15_gram1080
private theorem box27686_15_gram1076_checked : box27686_15_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1075_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1076_run box27686_15_gram1076_left_eq box27686_15_gram1076_right_eq box27686_15_gram1077_checked box27686_15_gram1080_checked

private def box27686_15_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1075_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_15_gram1083_run0 : Option (Grid 12) := box27686_15_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1083_run0_eq : (box27686_15_gram1075_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_15_gram1083_run0 := by decide +kernel

private theorem box27686_15_gram1083_run : box27686_15_gram1075_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_15_gram1083_run0 :=
  box27686_15_gram1083_run0_eq

private def box27686_15_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1083_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1083_left : Option (Grid 12) := box27686_15_gram1083_leftRows.map Grid.ofRows
private theorem box27686_15_gram1083_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1083_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram1083_left := by decide +kernel

private def box27686_15_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1083_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1083_right : Option (Grid 12) := box27686_15_gram1083_rightRows.map Grid.ofRows
private theorem box27686_15_gram1083_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1083_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram1083_right := by decide +kernel

private def box27686_15_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1083_left.bind (run row27686Orientation.signs 17 0x6372765391408493217363729871537197314031327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_15_gram1084_run0 : Option (Grid 12) := box27686_15_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1084_run0_eq : (box27686_15_gram1083_left.bind (run row27686Orientation.signs 17 0x6372765391408493217363729871537197314031327087a3914375a1a37143717031)) = box27686_15_gram1084_run0 := by decide +kernel

private theorem box27686_15_gram1084_run : box27686_15_gram1083_left.bind (run row27686Orientation.signs 17 0x6372765391408493217363729871537197314031327087a3914375a1a37143717031) = box27686_15_gram1084_run0 :=
  box27686_15_gram1084_run0_eq

private def box27686_15_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1084_run0 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1084_left : Option (Grid 12) := box27686_15_gram1084_leftRows.map Grid.ofRows
private theorem box27686_15_gram1084_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1084_run0 0 0 1 10 (125747291568416) false = box27686_15_gram1084_left := by decide +kernel

private def box27686_15_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1084_run0 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1084_right : Option (Grid 12) := box27686_15_gram1084_rightRows.map Grid.ofRows
private theorem box27686_15_gram1084_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1084_run0 0 0 1 10 (125747291568416) true = box27686_15_gram1084_right := by decide +kernel

private def box27686_15_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1084_left.bind (run row27686Orientation.signs 32 0x76327691967197619731762163b996b8b39861a5917497832173769287a1a621862192a03270984096b861a581938273807387a184a1a051705187415031a621862161a5917498a384938193a98397835073a6539843635284715371a940984084a787a382a3a983a27382735273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1085_run0 : Option (Grid 12) := box27686_15_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1085_run0_eq : (box27686_15_gram1084_left.bind (run row27686Orientation.signs 32 0x76327691967197619731762163b996b8b39861a5917497832173769287a1a621862192a03270984096b861a581938273807387a184a1a051705187415031a621862161a5917498a384938193a98397835073a6539843635284715371a940984084a787a382a3a983a27382735273a073807387a175a1a471a371)) = box27686_15_gram1085_run0 := by decide +kernel

private def box27686_15_gram1085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1085_run0.bind (run row27686Orientation.signs 29 0x76327691967197619731762163b996b8b39861a5917497832173769287a1a621862192a03270984096b861a581938273807387a184a1a0517051))).map Grid.toRows)
private def box27686_15_gram1085_run32 : Option (Grid 12) := box27686_15_gram1085_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1085_run32_eq : (box27686_15_gram1085_run0.bind (run row27686Orientation.signs 29 0x76327691967197619731762163b996b8b39861a5917497832173769287a1a621862192a03270984096b861a581938273807387a184a1a0517051)) = box27686_15_gram1085_run32 := by decide +kernel

private theorem box27686_15_gram1085_run : box27686_15_gram1084_left.bind (run row27686Orientation.signs 61 0x76327691967197619731762163b996b8b39861a5917497832173769287a1a621862192a03270984096b861a581938273807387a184a1a051705187415031a621862161a5917498a384938193a98397835073a6539843635284715371a940984084a787a382a3a983a27382735273a073807387a175a1a471a371) = box27686_15_gram1085_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x76327691967197619731762163b996b8b39861a5917497832173769287a1a621862192a03270984096b861a581938273807387a184a1a051705187415031a621862161a5917498a384938193a98397835073a6539843635284715371a940984084a787a382a3a983a27382735273a073807387a175a1a471a371 box27686_15_gram1085_run0_eq (box27686_15_gram1085_run32_eq)

def box27686_15_gram1085 : Tree 12 := .close 61 0x76327691967197619731762163b996b8b39861a5917497832173769287a1a621862192a03270984096b861a581938273807387a184a1a051705187415031a621862161a5917498a384938193a98397835073a6539843635284715371a940984084a787a382a3a983a27382735273a073807387a175a1a471a371
private theorem box27686_15_gram1085_checked : box27686_15_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1084_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1085_run (by decide +kernel)

private def box27686_15_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1084_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b861a582737692967184718741a621862161a592a3a62192a0a94061a58193a0515031a621984061a584939783827380735073a6537653635284715371984084a787a3a983a2735273807387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1086_run0 : Option (Grid 12) := box27686_15_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1086_run0_eq : (box27686_15_gram1084_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b861a582737692967184718741a621862161a592a3a62192a0a94061a58193a0515031a621984061a584939783827380735073a6537653635284715371984084a787a3a983a2735273807387a175a1a471a371)) = box27686_15_gram1086_run0 := by decide +kernel

private def box27686_15_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1086_run0.bind (run row27686Orientation.signs 16 0x98b6967186217621984086b996b861a582737692967184718741a621862161a5))).map Grid.toRows)
private def box27686_15_gram1086_run32 : Option (Grid 12) := box27686_15_gram1086_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1086_run32_eq : (box27686_15_gram1086_run0.bind (run row27686Orientation.signs 16 0x98b6967186217621984086b996b861a582737692967184718741a621862161a5)) = box27686_15_gram1086_run32 := by decide +kernel

private theorem box27686_15_gram1086_run : box27686_15_gram1084_right.bind (run row27686Orientation.signs 48 0x98b6967186217621984086b996b861a582737692967184718741a621862161a592a3a62192a0a94061a58193a0515031a621984061a584939783827380735073a6537653635284715371984084a787a3a983a2735273807387a175a1a471a371) = box27686_15_gram1086_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b6967186217621984086b996b861a582737692967184718741a621862161a592a3a62192a0a94061a58193a0515031a621984061a584939783827380735073a6537653635284715371984084a787a3a983a2735273807387a175a1a471a371 box27686_15_gram1086_run0_eq (box27686_15_gram1086_run32_eq)

def box27686_15_gram1086 : Tree 12 := .close 48 0x98b6967186217621984086b996b861a582737692967184718741a621862161a592a3a62192a0a94061a58193a0515031a621984061a584939783827380735073a6537653635284715371984084a787a3a983a2735273807387a175a1a471a371
private theorem box27686_15_gram1086_checked : box27686_15_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1084_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1086_run (by decide +kernel)

def box27686_15_gram1084 : Tree 12 := .split 17 0x6372765391408493217363729871537197314031327087a3914375a1a37143717031 1 10 (125747291568416) box27686_15_gram1085 box27686_15_gram1086
private theorem box27686_15_gram1084_checked : box27686_15_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1083_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1084_run box27686_15_gram1084_left_eq box27686_15_gram1084_right_eq box27686_15_gram1085_checked box27686_15_gram1086_checked

private def box27686_15_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1083_right.bind (run row27686Orientation.signs 11 0x9731503121736372537140313270914375a143717031))).map Grid.toRows)
private def box27686_15_gram1087_run0 : Option (Grid 12) := box27686_15_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1087_run0_eq : (box27686_15_gram1083_right.bind (run row27686Orientation.signs 11 0x9731503121736372537140313270914375a143717031)) = box27686_15_gram1087_run0 := by decide +kernel

private theorem box27686_15_gram1087_run : box27686_15_gram1083_right.bind (run row27686Orientation.signs 11 0x9731503121736372537140313270914375a143717031) = box27686_15_gram1087_run0 :=
  box27686_15_gram1087_run0_eq

private def box27686_15_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1087_run0 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1087_left : Option (Grid 12) := box27686_15_gram1087_leftRows.map Grid.ofRows
private theorem box27686_15_gram1087_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1087_run0 0 0 1 10 (125747291568416) false = box27686_15_gram1087_left := by decide +kernel

private def box27686_15_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1087_run0 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1087_right : Option (Grid 12) := box27686_15_gram1087_rightRows.map Grid.ofRows
private theorem box27686_15_gram1087_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1087_run0 0 0 1 10 (125747291568416) true = box27686_15_gram1087_right := by decide +kernel

private def box27686_15_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1087_left.bind (run row27686Orientation.signs 32 0x98b698a3a98396718621762186b996b861a582739671a62186213270a940984061a5a273827381732173a07380737653635287a18471a05170515031a621327061a58493a98352738173a653635253717051984084a787a3a27352738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1088_run0 : Option (Grid 12) := box27686_15_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1088_run0_eq : (box27686_15_gram1087_left.bind (run row27686Orientation.signs 32 0x98b698a3a98396718621762186b996b861a582739671a62186213270a940984061a5a273827381732173a07380737653635287a18471a05170515031a621327061a58493a98352738173a653635253717051984084a787a3a27352738073507387a175a1a471a371)) = box27686_15_gram1088_run0 := by decide +kernel

private def box27686_15_gram1088_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1088_run0.bind (run row27686Orientation.signs 20 0x98b698a3a98396718621762186b996b861a582739671a62186213270a940984061a5a27382738173))).map Grid.toRows)
private def box27686_15_gram1088_run32 : Option (Grid 12) := box27686_15_gram1088_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1088_run32_eq : (box27686_15_gram1088_run0.bind (run row27686Orientation.signs 20 0x98b698a3a98396718621762186b996b861a582739671a62186213270a940984061a5a27382738173)) = box27686_15_gram1088_run32 := by decide +kernel

private theorem box27686_15_gram1088_run : box27686_15_gram1087_left.bind (run row27686Orientation.signs 52 0x98b698a3a98396718621762186b996b861a582739671a62186213270a940984061a5a273827381732173a07380737653635287a18471a05170515031a621327061a58493a98352738173a653635253717051984084a787a3a27352738073507387a175a1a471a371) = box27686_15_gram1088_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b698a3a98396718621762186b996b861a582739671a62186213270a940984061a5a273827381732173a07380737653635287a18471a05170515031a621327061a58493a98352738173a653635253717051984084a787a3a27352738073507387a175a1a471a371 box27686_15_gram1088_run0_eq (box27686_15_gram1088_run32_eq)

def box27686_15_gram1088 : Tree 12 := .close 52 0x98b698a3a98396718621762186b996b861a582739671a62186213270a940984061a5a273827381732173a07380737653635287a18471a05170515031a621327061a58493a98352738173a653635253717051984084a787a3a27352738073507387a175a1a471a371
private theorem box27686_15_gram1088_checked : box27686_15_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1087_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1088_run (by decide +kernel)

private def box27686_15_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1087_right.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b898b66175967186217621984084a761a582a38493a2738273817321738073765387a1705197315031a62132709840914061a581738073a653914390436352537170515041403184a743a787a3a273527387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_15_gram1089_run0 : Option (Grid 12) := box27686_15_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1089_run0_eq : (box27686_15_gram1087_right.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b898b66175967186217621984084a761a582a38493a2738273817321738073765387a1705197315031a62132709840914061a581738073a653914390436352537170515041403184a743a787a3a273527387a175a154a182a1a471a371)) = box27686_15_gram1089_run0 := by decide +kernel

private def box27686_15_gram1089_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1089_run0.bind (run row27686Orientation.signs 22 0x10838173807281628732826186b996b898b66175967186217621984084a761a582a38493a273827381732173))).map Grid.toRows)
private def box27686_15_gram1089_run32 : Option (Grid 12) := box27686_15_gram1089_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1089_run32_eq : (box27686_15_gram1089_run0.bind (run row27686Orientation.signs 22 0x10838173807281628732826186b996b898b66175967186217621984084a761a582a38493a273827381732173)) = box27686_15_gram1089_run32 := by decide +kernel

private theorem box27686_15_gram1089_run : box27686_15_gram1087_right.bind (run row27686Orientation.signs 54 0x10838173807281628732826186b996b898b66175967186217621984084a761a582a38493a2738273817321738073765387a1705197315031a62132709840914061a581738073a653914390436352537170515041403184a743a787a3a273527387a175a154a182a1a471a371) = box27686_15_gram1089_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x10838173807281628732826186b996b898b66175967186217621984084a761a582a38493a2738273817321738073765387a1705197315031a62132709840914061a581738073a653914390436352537170515041403184a743a787a3a273527387a175a154a182a1a471a371 box27686_15_gram1089_run0_eq (box27686_15_gram1089_run32_eq)

def box27686_15_gram1089 : Tree 12 := .close 54 0x10838173807281628732826186b996b898b66175967186217621984084a761a582a38493a2738273817321738073765387a1705197315031a62132709840914061a581738073a653914390436352537170515041403184a743a787a3a273527387a175a154a182a1a471a371
private theorem box27686_15_gram1089_checked : box27686_15_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1087_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1089_run (by decide +kernel)

def box27686_15_gram1087 : Tree 12 := .split 11 0x9731503121736372537140313270914375a143717031 1 10 (125747291568416) box27686_15_gram1088 box27686_15_gram1089
private theorem box27686_15_gram1087_checked : box27686_15_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1083_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1087_run box27686_15_gram1087_left_eq box27686_15_gram1087_right_eq box27686_15_gram1088_checked box27686_15_gram1089_checked

def box27686_15_gram1083 : Tree 12 := .split 1 0x9230 1 7 (-56386349537031) box27686_15_gram1084 box27686_15_gram1087
private theorem box27686_15_gram1083_checked : box27686_15_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1075_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1083_run box27686_15_gram1083_left_eq box27686_15_gram1083_right_eq box27686_15_gram1084_checked box27686_15_gram1087_checked

def box27686_15_gram1075 : Tree 12 := .split 5 0x954143a754a1a471a371 3 7 (51371721832347) box27686_15_gram1076 box27686_15_gram1083
theorem box27686_15_gram1075_checked : box27686_15_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1074_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1075_run box27686_15_gram1075_left_eq box27686_15_gram1075_right_eq box27686_15_gram1076_checked box27686_15_gram1083_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
