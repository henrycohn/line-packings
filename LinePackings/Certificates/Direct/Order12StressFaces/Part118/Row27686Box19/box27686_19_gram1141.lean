module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1127_right.bind (run row27686Orientation.signs 4 0x9140403143a74371))).map Grid.toRows)
private def box27686_19_gram1141_run0 : Option (Grid 12) := box27686_19_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1141_run0_eq : (box27686_19_gram1127_right.bind (run row27686Orientation.signs 4 0x9140403143a74371)) = box27686_19_gram1141_run0 := by decide +kernel

private theorem box27686_19_gram1141_run : box27686_19_gram1127_right.bind (run row27686Orientation.signs 4 0x9140403143a74371) = box27686_19_gram1141_run0 :=
  box27686_19_gram1141_run0_eq

private def box27686_19_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1141_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1141_left : Option (Grid 12) := box27686_19_gram1141_leftRows.map Grid.ofRows
private theorem box27686_19_gram1141_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1141_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram1141_left := by decide +kernel

private def box27686_19_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1141_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1141_right : Option (Grid 12) := box27686_19_gram1141_rightRows.map Grid.ofRows
private theorem box27686_19_gram1141_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1141_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram1141_right := by decide +kernel

private def box27686_19_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1141_left.bind (run row27686Orientation.signs 12 0x98408493984084a7807387a3a3414031a471437197417031))).map Grid.toRows)
private def box27686_19_gram1142_run0 : Option (Grid 12) := box27686_19_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1142_run0_eq : (box27686_19_gram1141_left.bind (run row27686Orientation.signs 12 0x98408493984084a7807387a3a3414031a471437197417031)) = box27686_19_gram1142_run0 := by decide +kernel

private theorem box27686_19_gram1142_run : box27686_19_gram1141_left.bind (run row27686Orientation.signs 12 0x98408493984084a7807387a3a3414031a471437197417031) = box27686_19_gram1142_run0 :=
  box27686_19_gram1142_run0_eq

private def box27686_19_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1142_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1142_left : Option (Grid 12) := box27686_19_gram1142_leftRows.map Grid.ofRows
private theorem box27686_19_gram1142_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1142_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1142_left := by decide +kernel

private def box27686_19_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1142_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1142_right : Option (Grid 12) := box27686_19_gram1142_rightRows.map Grid.ofRows
private theorem box27686_19_gram1142_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1142_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1142_right := by decide +kernel

private def box27686_19_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1142_left.bind (run row27686Orientation.signs 10 0x974097a387a390a3a983a341a940a07375a1a471))).map Grid.toRows)
private def box27686_19_gram1143_run0 : Option (Grid 12) := box27686_19_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1143_run0_eq : (box27686_19_gram1142_left.bind (run row27686Orientation.signs 10 0x974097a387a390a3a983a341a940a07375a1a471)) = box27686_19_gram1143_run0 := by decide +kernel

private theorem box27686_19_gram1143_run : box27686_19_gram1142_left.bind (run row27686Orientation.signs 10 0x974097a387a390a3a983a341a940a07375a1a471) = box27686_19_gram1143_run0 :=
  box27686_19_gram1143_run0_eq

private def box27686_19_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1143_run0 0 0 3 7 (35012628337542) false).map Grid.toRows)
private def box27686_19_gram1143_left : Option (Grid 12) := box27686_19_gram1143_leftRows.map Grid.ofRows
private theorem box27686_19_gram1143_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1143_run0 0 0 3 7 (35012628337542) false = box27686_19_gram1143_left := by decide +kernel

private def box27686_19_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1143_run0 0 0 3 7 (35012628337542) true).map Grid.toRows)
private def box27686_19_gram1143_right : Option (Grid 12) := box27686_19_gram1143_rightRows.map Grid.ofRows
private theorem box27686_19_gram1143_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1143_run0 0 0 3 7 (35012628337542) true = box27686_19_gram1143_right := by decide +kernel

private def box27686_19_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1143_left.bind (run row27686Orientation.signs 32 0x97657693769263729762769196719571762192a0a94063b996b8b39861a598737692a62186219740914061a597a387a392a390a38193a9839873a27382732173a073a6536352a34140313270a9409740914087a390a38793a98398735273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1144_run0 : Option (Grid 12) := box27686_19_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1144_run0_eq : (box27686_19_gram1143_left.bind (run row27686Orientation.signs 32 0x97657693769263729762769196719571762192a0a94063b996b8b39861a598737692a62186219740914061a597a387a392a390a38193a9839873a27382732173a073a6536352a34140313270a9409740914087a390a38793a98398735273a07391436372a3715371437170313270)) = box27686_19_gram1144_run0 := by decide +kernel

private def box27686_19_gram1144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1144_run0.bind (run row27686Orientation.signs 23 0x97657693769263729762769196719571762192a0a94063b996b8b39861a598737692a62186219740914061a597a3))).map Grid.toRows)
private def box27686_19_gram1144_run32 : Option (Grid 12) := box27686_19_gram1144_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1144_run32_eq : (box27686_19_gram1144_run0.bind (run row27686Orientation.signs 23 0x97657693769263729762769196719571762192a0a94063b996b8b39861a598737692a62186219740914061a597a3)) = box27686_19_gram1144_run32 := by decide +kernel

private theorem box27686_19_gram1144_run : box27686_19_gram1143_left.bind (run row27686Orientation.signs 55 0x97657693769263729762769196719571762192a0a94063b996b8b39861a598737692a62186219740914061a597a387a392a390a38193a9839873a27382732173a073a6536352a34140313270a9409740914087a390a38793a98398735273a07391436372a3715371437170313270) = box27686_19_gram1144_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x97657693769263729762769196719571762192a0a94063b996b8b39861a598737692a62186219740914061a597a387a392a390a38193a9839873a27382732173a073a6536352a34140313270a9409740914087a390a38793a98398735273a07391436372a3715371437170313270 box27686_19_gram1144_run0_eq (box27686_19_gram1144_run32_eq)

def box27686_19_gram1144 : Tree 12 := .close 55 0x97657693769263729762769196719571762192a0a94063b996b8b39861a598737692a62186219740914061a597a387a392a390a38193a9839873a27382732173a073a6536352a34140313270a9409740914087a390a38793a98398735273a07391436372a3715371437170313270
private theorem box27686_19_gram1144_checked : box27686_19_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1143_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1144_run (by decide +kernel)

private def box27686_19_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1143_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a581939873827396719571a6218621a9409740914061a597a387a390a38193a9839873a27382732173a653769296726352a341403192a03270a940974097a387a392a3a9839873a2735273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1145_run0 : Option (Grid 12) := box27686_19_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1145_run0_eq : (box27686_19_gram1143_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a581939873827396719571a6218621a9409740914061a597a387a390a38193a9839873a27382732173a653769296726352a341403192a03270a940974097a387a392a3a9839873a2735273a07391436372a3715371437170313270)) = box27686_19_gram1145_run0 := by decide +kernel

private def box27686_19_gram1145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1145_run0.bind (run row27686Orientation.signs 18 0x826186b996b896a561a581939873827396719571a6218621a9409740914061a597a387a3))).map Grid.toRows)
private def box27686_19_gram1145_run32 : Option (Grid 12) := box27686_19_gram1145_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1145_run32_eq : (box27686_19_gram1145_run0.bind (run row27686Orientation.signs 18 0x826186b996b896a561a581939873827396719571a6218621a9409740914061a597a387a3)) = box27686_19_gram1145_run32 := by decide +kernel

private theorem box27686_19_gram1145_run : box27686_19_gram1143_right.bind (run row27686Orientation.signs 50 0x826186b996b896a561a581939873827396719571a6218621a9409740914061a597a387a390a38193a9839873a27382732173a653769296726352a341403192a03270a940974097a387a392a3a9839873a2735273a07391436372a3715371437170313270) = box27686_19_gram1145_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x826186b996b896a561a581939873827396719571a6218621a9409740914061a597a387a390a38193a9839873a27382732173a653769296726352a341403192a03270a940974097a387a392a3a9839873a2735273a07391436372a3715371437170313270 box27686_19_gram1145_run0_eq (box27686_19_gram1145_run32_eq)

def box27686_19_gram1145 : Tree 12 := .close 50 0x826186b996b896a561a581939873827396719571a6218621a9409740914061a597a387a390a38193a9839873a27382732173a653769296726352a341403192a03270a940974097a387a392a3a9839873a2735273a07391436372a3715371437170313270
private theorem box27686_19_gram1145_checked : box27686_19_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1143_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1145_run (by decide +kernel)

def box27686_19_gram1143 : Tree 12 := .split 10 0x974097a387a390a3a983a341a940a07375a1a471 3 7 (35012628337542) box27686_19_gram1144 box27686_19_gram1145
private theorem box27686_19_gram1143_checked : box27686_19_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1142_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1143_run box27686_19_gram1143_left_eq box27686_19_gram1143_right_eq box27686_19_gram1144_checked box27686_19_gram1145_checked

private def box27686_19_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1142_right.bind (run row27686Orientation.signs 27 0x76a232a090a3a27332a0a94090a3a27332a0a273a051a3415031403132a0a940a2735073537132a043a7a675a273a07375a1a471a341))).map Grid.toRows)
private def box27686_19_gram1146_run0 : Option (Grid 12) := box27686_19_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1146_run0_eq : (box27686_19_gram1142_right.bind (run row27686Orientation.signs 27 0x76a232a090a3a27332a0a94090a3a27332a0a273a051a3415031403132a0a940a2735073537132a043a7a675a273a07375a1a471a341)) = box27686_19_gram1146_run0 := by decide +kernel

private theorem box27686_19_gram1146_run : box27686_19_gram1142_right.bind (run row27686Orientation.signs 27 0x76a232a090a3a27332a0a94090a3a27332a0a273a051a3415031403132a0a940a2735073537132a043a7a675a273a07375a1a471a341) = box27686_19_gram1146_run0 :=
  box27686_19_gram1146_run0_eq

private def box27686_19_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1146_run0 0 0 3 7 (35012628337542) false).map Grid.toRows)
private def box27686_19_gram1146_left : Option (Grid 12) := box27686_19_gram1146_leftRows.map Grid.ofRows
private theorem box27686_19_gram1146_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1146_run0 0 0 3 7 (35012628337542) false = box27686_19_gram1146_left := by decide +kernel

private def box27686_19_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1146_run0 0 0 3 7 (35012628337542) true).map Grid.toRows)
private def box27686_19_gram1146_right : Option (Grid 12) := box27686_19_gram1146_rightRows.map Grid.ofRows
private theorem box27686_19_gram1146_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1146_run0 0 0 3 7 (35012628337542) true = box27686_19_gram1146_right := by decide +kernel

private def box27686_19_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1146_left.bind (run row27686Orientation.signs 28 0x96b898b6967186217621974061a581939873827376a24031a621914061a587a32173a653914363523270974043a7a2735273637270313270))).map Grid.toRows)
private def box27686_19_gram1147_run0 : Option (Grid 12) := box27686_19_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1147_run0_eq : (box27686_19_gram1146_left.bind (run row27686Orientation.signs 28 0x96b898b6967186217621974061a581939873827376a24031a621914061a587a32173a653914363523270974043a7a2735273637270313270)) = box27686_19_gram1147_run0 := by decide +kernel

private theorem box27686_19_gram1147_run : box27686_19_gram1146_left.bind (run row27686Orientation.signs 28 0x96b898b6967186217621974061a581939873827376a24031a621914061a587a32173a653914363523270974043a7a2735273637270313270) = box27686_19_gram1147_run0 :=
  box27686_19_gram1147_run0_eq

def box27686_19_gram1147 : Tree 12 := .close 28 0x96b898b6967186217621974061a581939873827376a24031a621914061a587a32173a653914363523270974043a7a2735273637270313270
private theorem box27686_19_gram1147_checked : box27686_19_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1146_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1147_run (by decide +kernel)

private def box27686_19_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1146_right.bind (run row27686Orientation.signs 32 0x98b6987396718621762186b996a561a596719571a621a9409740914061a590a39873a27382732173a6539143769296726352403192a03270a940974043a787a392a3a2735273a073637253717031))).map Grid.toRows)
private def box27686_19_gram1148_run0 : Option (Grid 12) := box27686_19_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1148_run0_eq : (box27686_19_gram1146_right.bind (run row27686Orientation.signs 32 0x98b6987396718621762186b996a561a596719571a621a9409740914061a590a39873a27382732173a6539143769296726352403192a03270a940974043a787a392a3a2735273a073637253717031)) = box27686_19_gram1148_run0 := by decide +kernel

private def box27686_19_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1148_run0.bind (run row27686Orientation.signs 7 0x98b6987396718621762186b996a5))).map Grid.toRows)
private def box27686_19_gram1148_run32 : Option (Grid 12) := box27686_19_gram1148_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1148_run32_eq : (box27686_19_gram1148_run0.bind (run row27686Orientation.signs 7 0x98b6987396718621762186b996a5)) = box27686_19_gram1148_run32 := by decide +kernel

private theorem box27686_19_gram1148_run : box27686_19_gram1146_right.bind (run row27686Orientation.signs 39 0x98b6987396718621762186b996a561a596719571a621a9409740914061a590a39873a27382732173a6539143769296726352403192a03270a940974043a787a392a3a2735273a073637253717031) = box27686_19_gram1148_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b6987396718621762186b996a561a596719571a621a9409740914061a590a39873a27382732173a6539143769296726352403192a03270a940974043a787a392a3a2735273a073637253717031 box27686_19_gram1148_run0_eq (box27686_19_gram1148_run32_eq)

def box27686_19_gram1148 : Tree 12 := .close 39 0x98b6987396718621762186b996a561a596719571a621a9409740914061a590a39873a27382732173a6539143769296726352403192a03270a940974043a787a392a3a2735273a073637253717031
private theorem box27686_19_gram1148_checked : box27686_19_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1146_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1148_run (by decide +kernel)

def box27686_19_gram1146 : Tree 12 := .split 27 0x76a232a090a3a27332a0a94090a3a27332a0a273a051a3415031403132a0a940a2735073537132a043a7a675a273a07375a1a471a341 3 7 (35012628337542) box27686_19_gram1147 box27686_19_gram1148
private theorem box27686_19_gram1146_checked : box27686_19_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1142_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1146_run box27686_19_gram1146_left_eq box27686_19_gram1146_right_eq box27686_19_gram1147_checked box27686_19_gram1148_checked

def box27686_19_gram1142 : Tree 12 := .split 12 0x98408493984084a7807387a3a3414031a471437197417031 1 10 (150100704149380) box27686_19_gram1143 box27686_19_gram1146
private theorem box27686_19_gram1142_checked : box27686_19_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1141_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1142_run box27686_19_gram1142_left_eq box27686_19_gram1142_right_eq box27686_19_gram1143_checked box27686_19_gram1146_checked

private def box27686_19_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1141_right.bind (run row27686Orientation.signs 11 0x21735073637297315031403132709143537143717031))).map Grid.toRows)
private def box27686_19_gram1149_run0 : Option (Grid 12) := box27686_19_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1149_run0_eq : (box27686_19_gram1141_right.bind (run row27686Orientation.signs 11 0x21735073637297315031403132709143537143717031)) = box27686_19_gram1149_run0 := by decide +kernel

private theorem box27686_19_gram1149_run : box27686_19_gram1141_right.bind (run row27686Orientation.signs 11 0x21735073637297315031403132709143537143717031) = box27686_19_gram1149_run0 :=
  box27686_19_gram1149_run0_eq

private def box27686_19_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1149_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1149_left : Option (Grid 12) := box27686_19_gram1149_leftRows.map Grid.ofRows
private theorem box27686_19_gram1149_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1149_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1149_left := by decide +kernel

private def box27686_19_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1149_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1149_right : Option (Grid 12) := box27686_19_gram1149_rightRows.map Grid.ofRows
private theorem box27686_19_gram1149_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1149_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1149_right := by decide +kernel

private def box27686_19_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1149_left.bind (run row27686Orientation.signs 32 0x86b961a59671a621762161a5a62161a5a6219740914061a576a2a621984061a590a38493a621a940984061a590a3a27382738073a653635284715371a341a94084a787a35273a07387a175a1a471a371a051a341))).map Grid.toRows)
private def box27686_19_gram1150_run0 : Option (Grid 12) := box27686_19_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1150_run0_eq : (box27686_19_gram1149_left.bind (run row27686Orientation.signs 32 0x86b961a59671a621762161a5a62161a5a6219740914061a576a2a621984061a590a38493a621a940984061a590a3a27382738073a653635284715371a341a94084a787a35273a07387a175a1a471a371a051a341)) = box27686_19_gram1150_run0 := by decide +kernel

private def box27686_19_gram1150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1150_run0.bind (run row27686Orientation.signs 10 0x86b961a59671a621762161a5a62161a5a6219740))).map Grid.toRows)
private def box27686_19_gram1150_run32 : Option (Grid 12) := box27686_19_gram1150_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1150_run32_eq : (box27686_19_gram1150_run0.bind (run row27686Orientation.signs 10 0x86b961a59671a621762161a5a62161a5a6219740)) = box27686_19_gram1150_run32 := by decide +kernel

private theorem box27686_19_gram1150_run : box27686_19_gram1149_left.bind (run row27686Orientation.signs 42 0x86b961a59671a621762161a5a62161a5a6219740914061a576a2a621984061a590a38493a621a940984061a590a3a27382738073a653635284715371a341a94084a787a35273a07387a175a1a471a371a051a341) = box27686_19_gram1150_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b961a59671a621762161a5a62161a5a6219740914061a576a2a621984061a590a38493a621a940984061a590a3a27382738073a653635284715371a341a94084a787a35273a07387a175a1a471a371a051a341 box27686_19_gram1150_run0_eq (box27686_19_gram1150_run32_eq)

private def box27686_19_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1150_run32 0 0 3 7 (35012628337542) false).map Grid.toRows)
private def box27686_19_gram1150_left : Option (Grid 12) := box27686_19_gram1150_leftRows.map Grid.ofRows
private theorem box27686_19_gram1150_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1150_run32 0 0 3 7 (35012628337542) false = box27686_19_gram1150_left := by decide +kernel

private def box27686_19_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1150_run32 0 0 3 7 (35012628337542) true).map Grid.toRows)
private def box27686_19_gram1150_right : Option (Grid 12) := box27686_19_gram1150_rightRows.map Grid.ofRows
private theorem box27686_19_gram1150_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1150_run32 0 0 3 7 (35012628337542) true = box27686_19_gram1150_right := by decide +kernel

private def box27686_19_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1150_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a598738273217396718261a621862176213270974086b961a587a390a3a983a27382732173a07391439671a3714371826197317031a62176213270))).map Grid.toRows)
private def box27686_19_gram1151_run0 : Option (Grid 12) := box27686_19_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1151_run0_eq : (box27686_19_gram1150_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a598738273217396718261a621862176213270974086b961a587a390a3a983a27382732173a07391439671a3714371826197317031a62176213270)) = box27686_19_gram1151_run0 := by decide +kernel

private def box27686_19_gram1151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1151_run0.bind (run row27686Orientation.signs 3 0x8691862186b9))).map Grid.toRows)
private def box27686_19_gram1151_run32 : Option (Grid 12) := box27686_19_gram1151_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1151_run32_eq : (box27686_19_gram1151_run0.bind (run row27686Orientation.signs 3 0x8691862186b9)) = box27686_19_gram1151_run32 := by decide +kernel

private theorem box27686_19_gram1151_run : box27686_19_gram1150_left.bind (run row27686Orientation.signs 35 0x8691862186b996b898b661a598738273217396718261a621862176213270974086b961a587a390a3a983a27382732173a07391439671a3714371826197317031a62176213270) = box27686_19_gram1151_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8691862186b996b898b661a598738273217396718261a621862176213270974086b961a587a390a3a983a27382732173a07391439671a3714371826197317031a62176213270 box27686_19_gram1151_run0_eq (box27686_19_gram1151_run32_eq)

def box27686_19_gram1151 : Tree 12 := .close 35 0x8691862186b996b898b661a598738273217396718261a621862176213270974086b961a587a390a3a983a27382732173a07391439671a3714371826197317031a62176213270
private theorem box27686_19_gram1151_checked : box27686_19_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1150_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1151_run (by decide +kernel)

private def box27686_19_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1150_right.bind (run row27686Orientation.signs 28 0x862186b996b898b661a59873827321739671a621862176213270974086b987a390a3a983a2738273217391439671a3714371826170313270))).map Grid.toRows)
private def box27686_19_gram1152_run0 : Option (Grid 12) := box27686_19_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1152_run0_eq : (box27686_19_gram1150_right.bind (run row27686Orientation.signs 28 0x862186b996b898b661a59873827321739671a621862176213270974086b987a390a3a983a2738273217391439671a3714371826170313270)) = box27686_19_gram1152_run0 := by decide +kernel

private theorem box27686_19_gram1152_run : box27686_19_gram1150_right.bind (run row27686Orientation.signs 28 0x862186b996b898b661a59873827321739671a621862176213270974086b987a390a3a983a2738273217391439671a3714371826170313270) = box27686_19_gram1152_run0 :=
  box27686_19_gram1152_run0_eq

def box27686_19_gram1152 : Tree 12 := .close 28 0x862186b996b898b661a59873827321739671a621862176213270974086b987a390a3a983a2738273217391439671a3714371826170313270
private theorem box27686_19_gram1152_checked : box27686_19_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1150_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1152_run (by decide +kernel)

def box27686_19_gram1150 : Tree 12 := .split 42 0x86b961a59671a621762161a5a62161a5a6219740914061a576a2a621984061a590a38493a621a940984061a590a3a27382738073a653635284715371a341a94084a787a35273a07387a175a1a471a371a051a341 3 7 (35012628337542) box27686_19_gram1151 box27686_19_gram1152
private theorem box27686_19_gram1150_checked : box27686_19_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1149_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1150_run box27686_19_gram1150_left_eq box27686_19_gram1150_right_eq box27686_19_gram1151_checked box27686_19_gram1152_checked

private def box27686_19_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1149_right.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a587a390a398738273217382a19671a34197314031a621762132a061a5a273217391437692a62192a032a0a94098409740914043a761a587a392a390a3a273a0738073a653635284715371a341403132a0a94084a743a7a67587a3a2735273a07387a175a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1153_run0 : Option (Grid 12) := box27686_19_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1153_run0_eq : (box27686_19_gram1149_right.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a587a390a398738273217382a19671a34197314031a621762132a061a5a273217391437692a62192a032a0a94098409740914043a761a587a392a390a3a273a0738073a653635284715371a341403132a0a94084a743a7a67587a3a2735273a07387a175a1a471a051a341)) = box27686_19_gram1153_run0 := by decide +kernel

private def box27686_19_gram1153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1153_run0.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a587a390a398738273217382a19671a34197314031a621762132a061a5a273217391437692a62192a032a0))).map Grid.toRows)
private def box27686_19_gram1153_run32 : Option (Grid 12) := box27686_19_gram1153_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1153_run32_eq : (box27686_19_gram1153_run0.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a587a390a398738273217382a19671a34197314031a621762132a061a5a273217391437692a62192a032a0)) = box27686_19_gram1153_run32 := by decide +kernel

private theorem box27686_19_gram1153_run : box27686_19_gram1149_right.bind (run row27686Orientation.signs 64 0x96b898b6987396719731862176219740914086b961a587a390a398738273217382a19671a34197314031a621762132a061a5a273217391437692a62192a032a0a94098409740914043a761a587a392a390a3a273a0738073a653635284715371a341403132a0a94084a743a7a67587a3a2735273a07387a175a1a471a051a341) = box27686_19_gram1153_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x96b898b6987396719731862176219740914086b961a587a390a398738273217382a19671a34197314031a621762132a061a5a273217391437692a62192a032a0a94098409740914043a761a587a392a390a3a273a0738073a653635284715371a341403132a0a94084a743a7a67587a3a2735273a07387a175a1a471a051a341 box27686_19_gram1153_run0_eq (box27686_19_gram1153_run32_eq)

def box27686_19_gram1153 : Tree 12 := .close 64 0x96b898b6987396719731862176219740914086b961a587a390a398738273217382a19671a34197314031a621762132a061a5a273217391437692a62192a032a0a94098409740914043a761a587a392a390a3a273a0738073a653635284715371a341403132a0a94084a743a7a67587a3a2735273a07387a175a1a471a051a341
private theorem box27686_19_gram1153_checked : box27686_19_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1149_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1153_run (by decide +kernel)

def box27686_19_gram1149 : Tree 12 := .split 11 0x21735073637297315031403132709143537143717031 1 10 (150100704149380) box27686_19_gram1150 box27686_19_gram1153
private theorem box27686_19_gram1149_checked : box27686_19_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1141_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1149_run box27686_19_gram1149_left_eq box27686_19_gram1149_right_eq box27686_19_gram1150_checked box27686_19_gram1153_checked

def box27686_19_gram1141 : Tree 12 := .split 4 0x9140403143a74371 1 7 (-81242858479229) box27686_19_gram1142 box27686_19_gram1149
theorem box27686_19_gram1141_checked : box27686_19_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1127_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1141_run box27686_19_gram1141_left_eq box27686_19_gram1141_right_eq box27686_19_gram1142_checked box27686_19_gram1149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
