module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1162_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_14_gram1163_run0 : Option (Grid 12) := box27686_14_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1163_run0_eq : (box27686_14_gram1162_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_14_gram1163_run0 := by decide +kernel

private theorem box27686_14_gram1163_run : box27686_14_gram1162_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_14_gram1163_run0 :=
  box27686_14_gram1163_run0_eq

private def box27686_14_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1163_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram1163_left : Option (Grid 12) := box27686_14_gram1163_leftRows.map Grid.ofRows
private theorem box27686_14_gram1163_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1163_run0 0 0 3 7 (74934844523091) false = box27686_14_gram1163_left := by decide +kernel

private def box27686_14_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1163_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram1163_right : Option (Grid 12) := box27686_14_gram1163_rightRows.map Grid.ofRows
private theorem box27686_14_gram1163_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1163_run0 0 0 3 7 (74934844523091) true = box27686_14_gram1163_right := by decide +kernel

private def box27686_14_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1163_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_14_gram1164_run0 : Option (Grid 12) := box27686_14_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1164_run0_eq : (box27686_14_gram1163_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_14_gram1164_run0 := by decide +kernel

private theorem box27686_14_gram1164_run : box27686_14_gram1163_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_14_gram1164_run0 :=
  box27686_14_gram1164_run0_eq

private def box27686_14_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1164_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram1164_left : Option (Grid 12) := box27686_14_gram1164_leftRows.map Grid.ofRows
private theorem box27686_14_gram1164_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1164_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram1164_left := by decide +kernel

private def box27686_14_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1164_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram1164_right : Option (Grid 12) := box27686_14_gram1164_rightRows.map Grid.ofRows
private theorem box27686_14_gram1164_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1164_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram1164_right := by decide +kernel

private def box27686_14_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1164_left.bind (run row27686Orientation.signs 21 0x8741849381939840849384a08073987197314031327084a787a3a0739143a072a471a371637143717031))).map Grid.toRows)
private def box27686_14_gram1165_run0 : Option (Grid 12) := box27686_14_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1165_run0_eq : (box27686_14_gram1164_left.bind (run row27686Orientation.signs 21 0x8741849381939840849384a08073987197314031327084a787a3a0739143a072a471a371637143717031)) = box27686_14_gram1165_run0 := by decide +kernel

private theorem box27686_14_gram1165_run : box27686_14_gram1164_left.bind (run row27686Orientation.signs 21 0x8741849381939840849384a08073987197314031327084a787a3a0739143a072a471a371637143717031) = box27686_14_gram1165_run0 :=
  box27686_14_gram1165_run0_eq

private def box27686_14_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1165_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1165_left : Option (Grid 12) := box27686_14_gram1165_leftRows.map Grid.ofRows
private theorem box27686_14_gram1165_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1165_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1165_left := by decide +kernel

private def box27686_14_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1165_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1165_right : Option (Grid 12) := box27686_14_gram1165_rightRows.map Grid.ofRows
private theorem box27686_14_gram1165_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1165_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1165_right := by decide +kernel

private def box27686_14_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1165_left.bind (run row27686Orientation.signs 32 0x52b6b584b573b273527385a184a1b781b481857187418490b398b198b184b19381939173903191809840b398917497838073984387a184a1874181939173847154715371984084a7b7949783807387a175a1a471))).map Grid.toRows)
private def box27686_14_gram1166_run0 : Option (Grid 12) := box27686_14_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1166_run0_eq : (box27686_14_gram1165_left.bind (run row27686Orientation.signs 32 0x52b6b584b573b273527385a184a1b781b481857187418490b398b198b184b19381939173903191809840b398917497838073984387a184a1874181939173847154715371984084a7b7949783807387a175a1a471)) = box27686_14_gram1166_run0 := by decide +kernel

private def box27686_14_gram1166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1166_run0.bind (run row27686Orientation.signs 10 0x52b6b584b573b273527385a184a1b781b4818571))).map Grid.toRows)
private def box27686_14_gram1166_run32 : Option (Grid 12) := box27686_14_gram1166_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1166_run32_eq : (box27686_14_gram1166_run0.bind (run row27686Orientation.signs 10 0x52b6b584b573b273527385a184a1b781b4818571)) = box27686_14_gram1166_run32 := by decide +kernel

private theorem box27686_14_gram1166_run : box27686_14_gram1165_left.bind (run row27686Orientation.signs 42 0x52b6b584b573b273527385a184a1b781b481857187418490b398b198b184b19381939173903191809840b398917497838073984387a184a1874181939173847154715371984084a7b7949783807387a175a1a471) = box27686_14_gram1166_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b584b573b273527385a184a1b781b481857187418490b398b198b184b19381939173903191809840b398917497838073984387a184a1874181939173847154715371984084a7b7949783807387a175a1a471 box27686_14_gram1166_run0_eq (box27686_14_gram1166_run32_eq)

def box27686_14_gram1166 : Tree 12 := .close 42 0x52b6b584b573b273527385a184a1b781b481857187418490b398b198b184b19381939173903191809840b398917497838073984387a184a1874181939173847154715371984084a7b7949783807387a175a1a471
private theorem box27686_14_gram1166_checked : box27686_14_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1165_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1166_run (by decide +kernel)

private def box27686_14_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1165_right.bind (run row27686Orientation.signs 30 0x9840807363728741769292a3978387a184a192a0a9408193a0515031984052738073507391438471537143a7a67587a3a983a27387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram1167_run0 : Option (Grid 12) := box27686_14_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1167_run0_eq : (box27686_14_gram1165_right.bind (run row27686Orientation.signs 30 0x9840807363728741769292a3978387a184a192a0a9408193a0515031984052738073507391438471537143a7a67587a3a983a27387a175a1a471a371)) = box27686_14_gram1167_run0 := by decide +kernel

private theorem box27686_14_gram1167_run : box27686_14_gram1165_right.bind (run row27686Orientation.signs 30 0x9840807363728741769292a3978387a184a192a0a9408193a0515031984052738073507391438471537143a7a67587a3a983a27387a175a1a471a371) = box27686_14_gram1167_run0 :=
  box27686_14_gram1167_run0_eq

private def box27686_14_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1167_run0 0 0 3 7 (68951944163208) false).map Grid.toRows)
private def box27686_14_gram1167_left : Option (Grid 12) := box27686_14_gram1167_leftRows.map Grid.ofRows
private theorem box27686_14_gram1167_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1167_run0 0 0 3 7 (68951944163208) false = box27686_14_gram1167_left := by decide +kernel

private def box27686_14_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1167_run0 0 0 3 7 (68951944163208) true).map Grid.toRows)
private def box27686_14_gram1167_right : Option (Grid 12) := box27686_14_gram1167_rightRows.map Grid.ofRows
private theorem box27686_14_gram1167_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1167_run0 0 0 3 7 (68951944163208) true = box27686_14_gram1167_right := by decide +kernel

private def box27686_14_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1167_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a598a396a381938273217391439672635287a1a621862192a03270a940974043a761a58193a983a273827352732173a65391439043a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_14_gram1168_run0 : Option (Grid 12) := box27686_14_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1168_run0_eq : (box27686_14_gram1167_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a598a396a381938273217391439672635287a1a621862192a03270a940974043a761a58193a983a273827352732173a65391439043a0726352a3715371437170313270)) = box27686_14_gram1168_run0 := by decide +kernel

private def box27686_14_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1168_run0.bind (run row27686Orientation.signs 7 0x21656182826186b996b861a598a3))).map Grid.toRows)
private def box27686_14_gram1168_run32 : Option (Grid 12) := box27686_14_gram1168_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1168_run32_eq : (box27686_14_gram1168_run0.bind (run row27686Orientation.signs 7 0x21656182826186b996b861a598a3)) = box27686_14_gram1168_run32 := by decide +kernel

private theorem box27686_14_gram1168_run : box27686_14_gram1167_left.bind (run row27686Orientation.signs 39 0x21656182826186b996b861a598a396a381938273217391439672635287a1a621862192a03270a940974043a761a58193a983a273827352732173a65391439043a0726352a3715371437170313270) = box27686_14_gram1168_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x21656182826186b996b861a598a396a381938273217391439672635287a1a621862192a03270a940974043a761a58193a983a273827352732173a65391439043a0726352a3715371437170313270 box27686_14_gram1168_run0_eq (box27686_14_gram1168_run32_eq)

def box27686_14_gram1168 : Tree 12 := .close 39 0x21656182826186b996b861a598a396a381938273217391439672635287a1a621862192a03270a940974043a761a58193a983a273827352732173a65391439043a0726352a3715371437170313270
private theorem box27686_14_gram1168_checked : box27686_14_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1167_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1168_run (by decide +kernel)

private def box27686_14_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1167_right.bind (run row27686Orientation.signs 32 0x9765956296719571762192a0974096b861a598a352732173914390434031a62186213270a94043a761a58193a983a27382732173a65391439043a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_14_gram1169_run0 : Option (Grid 12) := box27686_14_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1169_run0_eq : (box27686_14_gram1167_right.bind (run row27686Orientation.signs 32 0x9765956296719571762192a0974096b861a598a352732173914390434031a62186213270a94043a761a58193a983a27382732173a65391439043a0726352a3715371437170313270)) = box27686_14_gram1169_run0 := by decide +kernel

private def box27686_14_gram1169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1169_run0.bind (run row27686Orientation.signs 4 0x9765956296719571))).map Grid.toRows)
private def box27686_14_gram1169_run32 : Option (Grid 12) := box27686_14_gram1169_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1169_run32_eq : (box27686_14_gram1169_run0.bind (run row27686Orientation.signs 4 0x9765956296719571)) = box27686_14_gram1169_run32 := by decide +kernel

private theorem box27686_14_gram1169_run : box27686_14_gram1167_right.bind (run row27686Orientation.signs 36 0x9765956296719571762192a0974096b861a598a352732173914390434031a62186213270a94043a761a58193a983a27382732173a65391439043a0726352a3715371437170313270) = box27686_14_gram1169_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x9765956296719571762192a0974096b861a598a352732173914390434031a62186213270a94043a761a58193a983a27382732173a65391439043a0726352a3715371437170313270 box27686_14_gram1169_run0_eq (box27686_14_gram1169_run32_eq)

def box27686_14_gram1169 : Tree 12 := .close 36 0x9765956296719571762192a0974096b861a598a352732173914390434031a62186213270a94043a761a58193a983a27382732173a65391439043a0726352a3715371437170313270
private theorem box27686_14_gram1169_checked : box27686_14_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1167_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1169_run (by decide +kernel)

def box27686_14_gram1167 : Tree 12 := .split 30 0x9840807363728741769292a3978387a184a192a0a9408193a0515031984052738073507391438471537143a7a67587a3a983a27387a175a1a471a371 3 7 (68951944163208) box27686_14_gram1168 box27686_14_gram1169
private theorem box27686_14_gram1167_checked : box27686_14_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1165_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1167_run box27686_14_gram1167_left_eq box27686_14_gram1167_right_eq box27686_14_gram1168_checked box27686_14_gram1169_checked

def box27686_14_gram1165 : Tree 12 := .split 21 0x8741849381939840849384a08073987197314031327084a787a3a0739143a072a471a371637143717031 1 10 (125440880142127) box27686_14_gram1166 box27686_14_gram1167
private theorem box27686_14_gram1165_checked : box27686_14_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1164_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1165_run box27686_14_gram1165_left_eq box27686_14_gram1165_right_eq box27686_14_gram1166_checked box27686_14_gram1167_checked

private def box27686_14_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1164_right.bind (run row27686Orientation.signs 19 0x6372849321737653637298715371973150314031327087a39143a07275a1a371537143717031))).map Grid.toRows)
private def box27686_14_gram1170_run0 : Option (Grid 12) := box27686_14_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1170_run0_eq : (box27686_14_gram1164_right.bind (run row27686Orientation.signs 19 0x6372849321737653637298715371973150314031327087a39143a07275a1a371537143717031)) = box27686_14_gram1170_run0 := by decide +kernel

private theorem box27686_14_gram1170_run : box27686_14_gram1164_right.bind (run row27686Orientation.signs 19 0x6372849321737653637298715371973150314031327087a39143a07275a1a371537143717031) = box27686_14_gram1170_run0 :=
  box27686_14_gram1170_run0_eq

private def box27686_14_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1170_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1170_left : Option (Grid 12) := box27686_14_gram1170_leftRows.map Grid.ofRows
private theorem box27686_14_gram1170_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1170_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1170_left := by decide +kernel

private def box27686_14_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1170_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1170_right : Option (Grid 12) := box27686_14_gram1170_rightRows.map Grid.ofRows
private theorem box27686_14_gram1170_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1170_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1170_right := by decide +kernel

private def box27686_14_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1170_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984096b861a58471a6218621984061a5978382738073765387a18471a62161a58193a2732173a6536352327098a36372984091408493a98352738073765353717051403184a0a940984084a743a787a3a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram1171_run0 : Option (Grid 12) := box27686_14_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1171_run0_eq : (box27686_14_gram1170_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984096b861a58471a6218621984061a5978382738073765387a18471a62161a58193a2732173a6536352327098a36372984091408493a98352738073765353717051403184a0a940984084a743a787a3a0738073507387a175a1a471a371)) = box27686_14_gram1171_run0 := by decide +kernel

private def box27686_14_gram1171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1171_run0.bind (run row27686Orientation.signs 19 0x98b6967186217621984096b861a58471a6218621984061a5978382738073765387a18471a621))).map Grid.toRows)
private def box27686_14_gram1171_run32 : Option (Grid 12) := box27686_14_gram1171_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1171_run32_eq : (box27686_14_gram1171_run0.bind (run row27686Orientation.signs 19 0x98b6967186217621984096b861a58471a6218621984061a5978382738073765387a18471a621)) = box27686_14_gram1171_run32 := by decide +kernel

private theorem box27686_14_gram1171_run : box27686_14_gram1170_left.bind (run row27686Orientation.signs 51 0x98b6967186217621984096b861a58471a6218621984061a5978382738073765387a18471a62161a58193a2732173a6536352327098a36372984091408493a98352738073765353717051403184a0a940984084a743a787a3a0738073507387a175a1a471a371) = box27686_14_gram1171_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b6967186217621984096b861a58471a6218621984061a5978382738073765387a18471a62161a58193a2732173a6536352327098a36372984091408493a98352738073765353717051403184a0a940984084a743a787a3a0738073507387a175a1a471a371 box27686_14_gram1171_run0_eq (box27686_14_gram1171_run32_eq)

def box27686_14_gram1171 : Tree 12 := .close 51 0x98b6967186217621984096b861a58471a6218621984061a5978382738073765387a18471a62161a58193a2732173a6536352327098a36372984091408493a98352738073765353717051403184a0a940984084a743a787a3a0738073507387a175a1a471a371
private theorem box27686_14_gram1171_checked : box27686_14_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1170_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1171_run (by decide +kernel)

private def box27686_14_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1170_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b861a58193827321738471a62186213270984061a581938273984387a18471705197315031a62184a061a584938193a0738073a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram1172_run0 : Option (Grid 12) := box27686_14_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1172_run0_eq : (box27686_14_gram1170_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b861a58193827321738471a62186213270984061a581938273984387a18471705197315031a62184a061a584938193a0738073a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a1a471a371)) = box27686_14_gram1172_run0 := by decide +kernel

private def box27686_14_gram1172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1172_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967186217621984096b861a58193827321738471a62186213270984061a5819382739843))).map Grid.toRows)
private def box27686_14_gram1172_run32 : Option (Grid 12) := box27686_14_gram1172_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1172_run32_eq : (box27686_14_gram1172_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967186217621984096b861a58193827321738471a62186213270984061a5819382739843)) = box27686_14_gram1172_run32 := by decide +kernel

private theorem box27686_14_gram1172_run : box27686_14_gram1170_right.bind (run row27686Orientation.signs 53 0x86b996b898b6967186217621984096b861a58193827321738471a62186213270984061a581938273984387a18471705197315031a62184a061a584938193a0738073a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a1a471a371) = box27686_14_gram1172_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b6967186217621984096b861a58193827321738471a62186213270984061a581938273984387a18471705197315031a62184a061a584938193a0738073a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a1a471a371 box27686_14_gram1172_run0_eq (box27686_14_gram1172_run32_eq)

def box27686_14_gram1172 : Tree 12 := .close 53 0x86b996b898b6967186217621984096b861a58193827321738471a62186213270984061a581938273984387a18471705197315031a62184a061a584938193a0738073a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a1a471a371
private theorem box27686_14_gram1172_checked : box27686_14_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1170_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1172_run (by decide +kernel)

def box27686_14_gram1170 : Tree 12 := .split 19 0x6372849321737653637298715371973150314031327087a39143a07275a1a371537143717031 1 10 (125440880142127) box27686_14_gram1171 box27686_14_gram1172
private theorem box27686_14_gram1170_checked : box27686_14_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1164_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1170_run box27686_14_gram1170_left_eq box27686_14_gram1170_right_eq box27686_14_gram1171_checked box27686_14_gram1172_checked

def box27686_14_gram1164 : Tree 12 := .split 1 0x9230 1 7 (-55911361029230) box27686_14_gram1165 box27686_14_gram1170
private theorem box27686_14_gram1164_checked : box27686_14_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1163_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1164_run box27686_14_gram1164_left_eq box27686_14_gram1164_right_eq box27686_14_gram1165_checked box27686_14_gram1170_checked

private def box27686_14_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1163_right.bind (run row27686Orientation.signs 4 0xa051923050737031))).map Grid.toRows)
private def box27686_14_gram1173_run0 : Option (Grid 12) := box27686_14_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1173_run0_eq : (box27686_14_gram1163_right.bind (run row27686Orientation.signs 4 0xa051923050737031)) = box27686_14_gram1173_run0 := by decide +kernel

private theorem box27686_14_gram1173_run : box27686_14_gram1163_right.bind (run row27686Orientation.signs 4 0xa051923050737031) = box27686_14_gram1173_run0 :=
  box27686_14_gram1173_run0_eq

private def box27686_14_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1173_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram1173_left : Option (Grid 12) := box27686_14_gram1173_leftRows.map Grid.ofRows
private theorem box27686_14_gram1173_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1173_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram1173_left := by decide +kernel

private def box27686_14_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1173_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram1173_right : Option (Grid 12) := box27686_14_gram1173_rightRows.map Grid.ofRows
private theorem box27686_14_gram1173_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1173_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram1173_right := by decide +kernel

private def box27686_14_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1173_left.bind (run row27686Orientation.signs 17 0x81939840849384a0984080734031327084a787a3a0739143a4718471a37143717031))).map Grid.toRows)
private def box27686_14_gram1174_run0 : Option (Grid 12) := box27686_14_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1174_run0_eq : (box27686_14_gram1173_left.bind (run row27686Orientation.signs 17 0x81939840849384a0984080734031327084a787a3a0739143a4718471a37143717031)) = box27686_14_gram1174_run0 := by decide +kernel

private theorem box27686_14_gram1174_run : box27686_14_gram1173_left.bind (run row27686Orientation.signs 17 0x81939840849384a0984080734031327084a787a3a0739143a4718471a37143717031) = box27686_14_gram1174_run0 :=
  box27686_14_gram1174_run0_eq

private def box27686_14_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1174_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1174_left : Option (Grid 12) := box27686_14_gram1174_leftRows.map Grid.ofRows
private theorem box27686_14_gram1174_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1174_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1174_left := by decide +kernel

private def box27686_14_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1174_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1174_right : Option (Grid 12) := box27686_14_gram1174_rightRows.map Grid.ofRows
private theorem box27686_14_gram1174_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1174_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1174_right := by decide +kernel

private def box27686_14_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1174_left.bind (run row27686Orientation.signs 19 0x409884a7a487807387a18741849098408193917384719031984091749783807387a184a1a471))).map Grid.toRows)
private def box27686_14_gram1175_run0 : Option (Grid 12) := box27686_14_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1175_run0_eq : (box27686_14_gram1174_left.bind (run row27686Orientation.signs 19 0x409884a7a487807387a18741849098408193917384719031984091749783807387a184a1a471)) = box27686_14_gram1175_run0 := by decide +kernel

private theorem box27686_14_gram1175_run : box27686_14_gram1174_left.bind (run row27686Orientation.signs 19 0x409884a7a487807387a18741849098408193917384719031984091749783807387a184a1a471) = box27686_14_gram1175_run0 :=
  box27686_14_gram1175_run0_eq

def box27686_14_gram1175 : Tree 12 := .close 19 0x409884a7a487807387a18741849098408193917384719031984091749783807387a184a1a471
private theorem box27686_14_gram1175_checked : box27686_14_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1174_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1175_run (by decide +kernel)

private def box27686_14_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1174_right.bind (run row27686Orientation.signs 29 0x769292a09840978387a1a0518741503184a0974092a38493819391435471537192a0a94043a7a9839783a273a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_14_gram1176_run0 : Option (Grid 12) := box27686_14_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1176_run0_eq : (box27686_14_gram1174_right.bind (run row27686Orientation.signs 29 0x769292a09840978387a1a0518741503184a0974092a38493819391435471537192a0a94043a7a9839783a273a073807387a175a1a471a371a051)) = box27686_14_gram1176_run0 := by decide +kernel

private theorem box27686_14_gram1176_run : box27686_14_gram1174_right.bind (run row27686Orientation.signs 29 0x769292a09840978387a1a0518741503184a0974092a38493819391435471537192a0a94043a7a9839783a273a073807387a175a1a471a371a051) = box27686_14_gram1176_run0 :=
  box27686_14_gram1176_run0_eq

private def box27686_14_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1176_run0 0 0 3 7 (80917744882973) false).map Grid.toRows)
private def box27686_14_gram1176_left : Option (Grid 12) := box27686_14_gram1176_leftRows.map Grid.ofRows
private theorem box27686_14_gram1176_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1176_run0 0 0 3 7 (80917744882973) false = box27686_14_gram1176_left := by decide +kernel

private def box27686_14_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1176_run0 0 0 3 7 (80917744882973) true).map Grid.toRows)
private def box27686_14_gram1176_right : Option (Grid 12) := box27686_14_gram1176_rightRows.map Grid.ofRows
private theorem box27686_14_gram1176_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1176_run0 0 0 3 7 (80917744882973) true = box27686_14_gram1176_right := by decide +kernel

private def box27686_14_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1176_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281b5718741b398b19882a7917481939783b183827352739173b79287a1b7818741973132a09840b184917492a3b793849381939783b183a273217380739143904387a1403184a092a03270a940b39843a798a38193a983807391439043a072a371537143717031))).map Grid.toRows)
private def box27686_14_gram1177_run0 : Option (Grid 12) := box27686_14_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1177_run0_eq : (box27686_14_gram1176_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281b5718741b398b19882a7917481939783b183827352739173b79287a1b7818741973132a09840b184917492a3b793849381939783b183a273217380739143904387a1403184a092a03270a940b39843a798a38193a983807391439043a072a371537143717031)) = box27686_14_gram1177_run0 := by decide +kernel

private def box27686_14_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1177_run0.bind (run row27686Orientation.signs 25 0xb265b273b753b562b781b281b5718741b398b19882a7917481939783b183827352739173b79287a1b7818741973132a09840))).map Grid.toRows)
private def box27686_14_gram1177_run32 : Option (Grid 12) := box27686_14_gram1177_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1177_run32_eq : (box27686_14_gram1177_run0.bind (run row27686Orientation.signs 25 0xb265b273b753b562b781b281b5718741b398b19882a7917481939783b183827352739173b79287a1b7818741973132a09840)) = box27686_14_gram1177_run32 := by decide +kernel

private theorem box27686_14_gram1177_run : box27686_14_gram1176_left.bind (run row27686Orientation.signs 57 0xb265b273b753b562b781b281b5718741b398b19882a7917481939783b183827352739173b79287a1b7818741973132a09840b184917492a3b793849381939783b183a273217380739143904387a1403184a092a03270a940b39843a798a38193a983807391439043a072a371537143717031) = box27686_14_gram1177_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb265b273b753b562b781b281b5718741b398b19882a7917481939783b183827352739173b79287a1b7818741973132a09840b184917492a3b793849381939783b183a273217380739143904387a1403184a092a03270a940b39843a798a38193a983807391439043a072a371537143717031 box27686_14_gram1177_run0_eq (box27686_14_gram1177_run32_eq)

def box27686_14_gram1177 : Tree 12 := .close 57 0xb265b273b753b562b781b281b5718741b398b19882a7917481939783b183827352739173b79287a1b7818741973132a09840b184917492a3b793849381939783b183a273217380739143904387a1403184a092a03270a940b39843a798a38193a983807391439043a072a371537143717031
private theorem box27686_14_gram1177_checked : box27686_14_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1176_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1177_run (by decide +kernel)

private def box27686_14_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1176_right.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b28160818261903186b996b8b398b19861a5b184917481939783b183827391738073a6539672635287a1862192a0a98098409740b39882a79174849381939783a27382735273217380739843914390436372615287a18741403184a021a0327043a732a78193a27352739173a073807391436072a3715371437170313270))).map Grid.toRows)
private def box27686_14_gram1178_run0 : Option (Grid 12) := box27686_14_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1178_run0_eq : (box27686_14_gram1176_right.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b28160818261903186b996b8b398b19861a5b184917481939783b183827391738073a6539672635287a1862192a0a98098409740b39882a79174849381939783a27382735273217380739843914390436372615287a18741403184a021a0327043a732a78193a27352739173a073807391436072a3715371437170313270)) = box27686_14_gram1178_run0 := by decide +kernel

private def box27686_14_gram1178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1178_run0.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b28160818261903186b996b8b398b19861a5b184917481939783b183827391738073a6539672635287a1862192a0a98098409740b39882a7917484938193))).map Grid.toRows)
private def box27686_14_gram1178_run32 : Option (Grid 12) := box27686_14_gram1178_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1178_run32_eq : (box27686_14_gram1178_run0.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b28160818261903186b996b8b398b19861a5b184917481939783b183827391738073a6539672635287a1862192a0a98098409740b39882a7917484938193)) = box27686_14_gram1178_run32 := by decide +kernel

private def box27686_14_gram1178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1178_run32.bind (run row27686Orientation.signs 4 0xb094b453b562b062))).map Grid.toRows)
private def box27686_14_gram1178_run64 : Option (Grid 12) := box27686_14_gram1178_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1178_run64_eq : (box27686_14_gram1178_run32.bind (run row27686Orientation.signs 4 0xb094b453b562b062)) = box27686_14_gram1178_run64 := by decide +kernel

private theorem box27686_14_gram1178_run : box27686_14_gram1176_right.bind (run row27686Orientation.signs 68 0xb094b453b562b062b481b28160818261903186b996b8b398b19861a5b184917481939783b183827391738073a6539672635287a1862192a0a98098409740b39882a79174849381939783a27382735273217380739843914390436372615287a18741403184a021a0327043a732a78193a27352739173a073807391436072a3715371437170313270) = box27686_14_gram1178_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb094b453b562b062b481b28160818261903186b996b8b398b19861a5b184917481939783b183827391738073a6539672635287a1862192a0a98098409740b39882a79174849381939783a27382735273217380739843914390436372615287a18741403184a021a0327043a732a78193a27352739173a073807391436072a3715371437170313270 box27686_14_gram1178_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb094b453b562b062b481b28160818261903186b996b8b398b19861a5b184917481939783b183827391738073a6539672635287a1862192a0a98098409740b39882a7917484938193 box27686_14_gram1178_run32_eq (box27686_14_gram1178_run64_eq))

def box27686_14_gram1178 : Tree 12 := .close 68 0xb094b453b562b062b481b28160818261903186b996b8b398b19861a5b184917481939783b183827391738073a6539672635287a1862192a0a98098409740b39882a79174849381939783a27382735273217380739843914390436372615287a18741403184a021a0327043a732a78193a27352739173a073807391436072a3715371437170313270
private theorem box27686_14_gram1178_checked : box27686_14_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1176_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1178_run (by decide +kernel)

def box27686_14_gram1176 : Tree 12 := .split 29 0x769292a09840978387a1a0518741503184a0974092a38493819391435471537192a0a94043a7a9839783a273a073807387a175a1a471a371a051 3 7 (80917744882973) box27686_14_gram1177 box27686_14_gram1178
private theorem box27686_14_gram1176_checked : box27686_14_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1174_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1176_run box27686_14_gram1176_left_eq box27686_14_gram1176_right_eq box27686_14_gram1177_checked box27686_14_gram1178_checked

def box27686_14_gram1174 : Tree 12 := .split 17 0x81939840849384a0984080734031327084a787a3a0739143a4718471a37143717031 1 10 (125440880142127) box27686_14_gram1175 box27686_14_gram1176
private theorem box27686_14_gram1174_checked : box27686_14_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1173_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1174_run box27686_14_gram1174_left_eq box27686_14_gram1174_right_eq box27686_14_gram1175_checked box27686_14_gram1176_checked

private def box27686_14_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1173_right.bind (run row27686Orientation.signs 24 0x8193984084a0807387a1849381939840849384a09840807391434031327084a743a787a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_14_gram1179_run0 : Option (Grid 12) := box27686_14_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1179_run0_eq : (box27686_14_gram1173_right.bind (run row27686Orientation.signs 24 0x8193984084a0807387a1849381939840849384a09840807391434031327084a743a787a3a073a072a471a37143717031)) = box27686_14_gram1179_run0 := by decide +kernel

private theorem box27686_14_gram1179_run : box27686_14_gram1173_right.bind (run row27686Orientation.signs 24 0x8193984084a0807387a1849381939840849384a09840807391434031327084a743a787a3a073a072a471a37143717031) = box27686_14_gram1179_run0 :=
  box27686_14_gram1179_run0_eq

private def box27686_14_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1179_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1179_left : Option (Grid 12) := box27686_14_gram1179_leftRows.map Grid.ofRows
private theorem box27686_14_gram1179_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1179_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1179_left := by decide +kernel

private def box27686_14_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1179_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1179_right : Option (Grid 12) := box27686_14_gram1179_rightRows.map Grid.ofRows
private theorem box27686_14_gram1179_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1179_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1179_right := by decide +kernel

private def box27686_14_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1179_left.bind (run row27686Orientation.signs 32 0xb398b198b59781939173b78195718471973190319840b198b18491749783807387a184719031984081939173847190319174978387a1b19781939173b781b1849174b7939783b18387a1b39881939173973198409174978387a184718193917391749783807387a1849381939143984043a79174978387a175a184a1a471))).map Grid.toRows)
private def box27686_14_gram1180_run0 : Option (Grid 12) := box27686_14_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1180_run0_eq : (box27686_14_gram1179_left.bind (run row27686Orientation.signs 32 0xb398b198b59781939173b78195718471973190319840b198b18491749783807387a184719031984081939173847190319174978387a1b19781939173b781b1849174b7939783b18387a1b39881939173973198409174978387a184718193917391749783807387a1849381939143984043a79174978387a175a184a1a471)) = box27686_14_gram1180_run0 := by decide +kernel

private def box27686_14_gram1180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1180_run0.bind (run row27686Orientation.signs 31 0xb398b198b59781939173b78195718471973190319840b198b18491749783807387a184719031984081939173847190319174978387a1b19781939173b781))).map Grid.toRows)
private def box27686_14_gram1180_run32 : Option (Grid 12) := box27686_14_gram1180_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1180_run32_eq : (box27686_14_gram1180_run0.bind (run row27686Orientation.signs 31 0xb398b198b59781939173b78195718471973190319840b198b18491749783807387a184719031984081939173847190319174978387a1b19781939173b781)) = box27686_14_gram1180_run32 := by decide +kernel

private theorem box27686_14_gram1180_run : box27686_14_gram1179_left.bind (run row27686Orientation.signs 63 0xb398b198b59781939173b78195718471973190319840b198b18491749783807387a184719031984081939173847190319174978387a1b19781939173b781b1849174b7939783b18387a1b39881939173973198409174978387a184718193917391749783807387a1849381939143984043a79174978387a175a184a1a471) = box27686_14_gram1180_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb398b198b59781939173b78195718471973190319840b198b18491749783807387a184719031984081939173847190319174978387a1b19781939173b781b1849174b7939783b18387a1b39881939173973198409174978387a184718193917391749783807387a1849381939143984043a79174978387a175a184a1a471 box27686_14_gram1180_run0_eq (box27686_14_gram1180_run32_eq)

private def box27686_14_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1180_run32 0 0 3 7 (80917744882973) false).map Grid.toRows)
private def box27686_14_gram1180_left : Option (Grid 12) := box27686_14_gram1180_leftRows.map Grid.ofRows
private theorem box27686_14_gram1180_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1180_run32 0 0 3 7 (80917744882973) false = box27686_14_gram1180_left := by decide +kernel

private def box27686_14_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1180_run32 0 0 3 7 (80917744882973) true).map Grid.toRows)
private def box27686_14_gram1180_right : Option (Grid 12) := box27686_14_gram1180_rightRows.map Grid.ofRows
private theorem box27686_14_gram1180_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1180_run32 0 0 3 7 (80917744882973) true = box27686_14_gram1180_right := by decide +kernel

private def box27686_14_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1180_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b573b2732173a653b7926352b781973192a03270b398b19852b6b265b1849174b2a384938193a9839783a27352739173a0736372a07287a1ba81a37153714371903170313270a9409840))).map Grid.toRows)
private def box27686_14_gram1181_run0 : Option (Grid 12) := box27686_14_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1181_run0_eq : (box27686_14_gram1180_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b573b2732173a653b7926352b781973192a03270b398b19852b6b265b1849174b2a384938193a9839783a27352739173a0736372a07287a1ba81a37153714371903170313270a9409840)) = box27686_14_gram1181_run0 := by decide +kernel

private def box27686_14_gram1181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1181_run0.bind (run row27686Orientation.signs 8 0x21b661a5b175b573b2732173a653b792))).map Grid.toRows)
private def box27686_14_gram1181_run32 : Option (Grid 12) := box27686_14_gram1181_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1181_run32_eq : (box27686_14_gram1181_run0.bind (run row27686Orientation.signs 8 0x21b661a5b175b573b2732173a653b792)) = box27686_14_gram1181_run32 := by decide +kernel

private theorem box27686_14_gram1181_run : box27686_14_gram1180_left.bind (run row27686Orientation.signs 40 0x21b661a5b175b573b2732173a653b7926352b781973192a03270b398b19852b6b265b1849174b2a384938193a9839783a27352739173a0736372a07287a1ba81a37153714371903170313270a9409840) = box27686_14_gram1181_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21b661a5b175b573b2732173a653b7926352b781973192a03270b398b19852b6b265b1849174b2a384938193a9839783a27352739173a0736372a07287a1ba81a37153714371903170313270a9409840 box27686_14_gram1181_run0_eq (box27686_14_gram1181_run32_eq)

def box27686_14_gram1181 : Tree 12 := .close 40 0x21b661a5b175b573b2732173a653b7926352b781973192a03270b398b19852b6b265b1849174b2a384938193a9839783a27352739173a0736372a07287a1ba81a37153714371903170313270a9409840
private theorem box27686_14_gram1181_checked : box27686_14_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1180_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1181_run (by decide +kernel)

private def box27686_14_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1180_right.bind (run row27686Orientation.signs 24 0x52b6b573b273b792b781973192a0a940b265b1849174b2a384938193a9839783a27352739173a07387a1a37153714371))).map Grid.toRows)
private def box27686_14_gram1182_run0 : Option (Grid 12) := box27686_14_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1182_run0_eq : (box27686_14_gram1180_right.bind (run row27686Orientation.signs 24 0x52b6b573b273b792b781973192a0a940b265b1849174b2a384938193a9839783a27352739173a07387a1a37153714371)) = box27686_14_gram1182_run0 := by decide +kernel

private theorem box27686_14_gram1182_run : box27686_14_gram1180_right.bind (run row27686Orientation.signs 24 0x52b6b573b273b792b781973192a0a940b265b1849174b2a384938193a9839783a27352739173a07387a1a37153714371) = box27686_14_gram1182_run0 :=
  box27686_14_gram1182_run0_eq

def box27686_14_gram1182 : Tree 12 := .close 24 0x52b6b573b273b792b781973192a0a940b265b1849174b2a384938193a9839783a27352739173a07387a1a37153714371
private theorem box27686_14_gram1182_checked : box27686_14_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1180_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1182_run (by decide +kernel)

def box27686_14_gram1180 : Tree 12 := .split 63 0xb398b198b59781939173b78195718471973190319840b198b18491749783807387a184719031984081939173847190319174978387a1b19781939173b781b1849174b7939783b18387a1b39881939173973198409174978387a184718193917391749783807387a1849381939143984043a79174978387a175a184a1a471 3 7 (80917744882973) box27686_14_gram1181 box27686_14_gram1182
private theorem box27686_14_gram1180_checked : box27686_14_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1179_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1180_run box27686_14_gram1180_left_eq box27686_14_gram1180_right_eq box27686_14_gram1181_checked box27686_14_gram1182_checked

private def box27686_14_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1179_right.bind (run row27686Orientation.signs 19 0x98407692847192a0a940978387a1a05197315031819391435371403143a7a27375a1a471a371))).map Grid.toRows)
private def box27686_14_gram1183_run0 : Option (Grid 12) := box27686_14_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1183_run0_eq : (box27686_14_gram1179_right.bind (run row27686Orientation.signs 19 0x98407692847192a0a940978387a1a05197315031819391435371403143a7a27375a1a471a371)) = box27686_14_gram1183_run0 := by decide +kernel

private theorem box27686_14_gram1183_run : box27686_14_gram1179_right.bind (run row27686Orientation.signs 19 0x98407692847192a0a940978387a1a05197315031819391435371403143a7a27375a1a471a371) = box27686_14_gram1183_run0 :=
  box27686_14_gram1183_run0_eq

private def box27686_14_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1183_run0 0 0 3 7 (80917744882973) false).map Grid.toRows)
private def box27686_14_gram1183_left : Option (Grid 12) := box27686_14_gram1183_leftRows.map Grid.ofRows
private theorem box27686_14_gram1183_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1183_run0 0 0 3 7 (80917744882973) false = box27686_14_gram1183_left := by decide +kernel

private def box27686_14_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1183_run0 0 0 3 7 (80917744882973) true).map Grid.toRows)
private def box27686_14_gram1183_right : Option (Grid 12) := box27686_14_gram1183_rightRows.map Grid.ofRows
private theorem box27686_14_gram1183_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1183_run0 0 0 3 7 (80917744882973) true = box27686_14_gram1183_right := by decide +kernel

private def box27686_14_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1183_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a19671957197318621762184a0984082a721a761a58193a273827321738073a653914390437692635287a1403192a0327043a78193a983527391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_14_gram1184_run0 : Option (Grid 12) := box27686_14_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1184_run0_eq : (box27686_14_gram1183_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a19671957197318621762184a0984082a721a761a58193a273827321738073a653914390437692635287a1403192a0327043a78193a983527391436372a072a3715371437170313270)) = box27686_14_gram1184_run0 := by decide +kernel

private def box27686_14_gram1184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1184_run0.bind (run row27686Orientation.signs 10 0x409898b696759783807387a19671957197318621))).map Grid.toRows)
private def box27686_14_gram1184_run32 : Option (Grid 12) := box27686_14_gram1184_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1184_run32_eq : (box27686_14_gram1184_run0.bind (run row27686Orientation.signs 10 0x409898b696759783807387a19671957197318621)) = box27686_14_gram1184_run32 := by decide +kernel

private theorem box27686_14_gram1184_run : box27686_14_gram1183_left.bind (run row27686Orientation.signs 42 0x409898b696759783807387a19671957197318621762184a0984082a721a761a58193a273827321738073a653914390437692635287a1403192a0327043a78193a983527391436372a072a3715371437170313270) = box27686_14_gram1184_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b696759783807387a19671957197318621762184a0984082a721a761a58193a273827321738073a653914390437692635287a1403192a0327043a78193a983527391436372a072a3715371437170313270 box27686_14_gram1184_run0_eq (box27686_14_gram1184_run32_eq)

def box27686_14_gram1184 : Tree 12 := .close 42 0x409898b696759783807387a19671957197318621762184a0984082a721a761a58193a273827321738073a653914390437692635287a1403192a0327043a78193a983527391436372a072a3715371437170313270
private theorem box27686_14_gram1184_checked : box27686_14_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1183_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1184_run (by decide +kernel)

private def box27686_14_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1183_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6967561759783b18387a1957197318621762198402130b39821a761a584938193a2738273a65398439143904376926352403184a092a0327043a732a7a2735273a07380736372a072a371537170313270))).map Grid.toRows)
private def box27686_14_gram1185_run0 : Option (Grid 12) := box27686_14_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1185_run0_eq : (box27686_14_gram1183_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6967561759783b18387a1957197318621762198402130b39821a761a584938193a2738273a65398439143904376926352403184a092a0327043a732a7a2735273a07380736372a072a371537170313270)) = box27686_14_gram1185_run0 := by decide +kernel

private def box27686_14_gram1185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1185_run0.bind (run row27686Orientation.signs 11 0x61b8b19898b6967561759783b18387a1957197318621))).map Grid.toRows)
private def box27686_14_gram1185_run32 : Option (Grid 12) := box27686_14_gram1185_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1185_run32_eq : (box27686_14_gram1185_run0.bind (run row27686Orientation.signs 11 0x61b8b19898b6967561759783b18387a1957197318621)) = box27686_14_gram1185_run32 := by decide +kernel

private theorem box27686_14_gram1185_run : box27686_14_gram1183_right.bind (run row27686Orientation.signs 43 0x61b8b19898b6967561759783b18387a1957197318621762198402130b39821a761a584938193a2738273a65398439143904376926352403184a092a0327043a732a7a2735273a07380736372a072a371537170313270) = box27686_14_gram1185_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61b8b19898b6967561759783b18387a1957197318621762198402130b39821a761a584938193a2738273a65398439143904376926352403184a092a0327043a732a7a2735273a07380736372a072a371537170313270 box27686_14_gram1185_run0_eq (box27686_14_gram1185_run32_eq)

def box27686_14_gram1185 : Tree 12 := .close 43 0x61b8b19898b6967561759783b18387a1957197318621762198402130b39821a761a584938193a2738273a65398439143904376926352403184a092a0327043a732a7a2735273a07380736372a072a371537170313270
private theorem box27686_14_gram1185_checked : box27686_14_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1183_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1185_run (by decide +kernel)

def box27686_14_gram1183 : Tree 12 := .split 19 0x98407692847192a0a940978387a1a05197315031819391435371403143a7a27375a1a471a371 3 7 (80917744882973) box27686_14_gram1184 box27686_14_gram1185
private theorem box27686_14_gram1183_checked : box27686_14_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1179_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1183_run box27686_14_gram1183_left_eq box27686_14_gram1183_right_eq box27686_14_gram1184_checked box27686_14_gram1185_checked

def box27686_14_gram1179 : Tree 12 := .split 24 0x8193984084a0807387a1849381939840849384a09840807391434031327084a743a787a3a073a072a471a37143717031 1 10 (125440880142127) box27686_14_gram1180 box27686_14_gram1183
private theorem box27686_14_gram1179_checked : box27686_14_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1173_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1179_run box27686_14_gram1179_left_eq box27686_14_gram1179_right_eq box27686_14_gram1180_checked box27686_14_gram1183_checked

def box27686_14_gram1173 : Tree 12 := .split 4 0xa051923050737031 1 7 (-55911361029230) box27686_14_gram1174 box27686_14_gram1179
private theorem box27686_14_gram1173_checked : box27686_14_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1163_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1173_run box27686_14_gram1173_left_eq box27686_14_gram1173_right_eq box27686_14_gram1174_checked box27686_14_gram1179_checked

def box27686_14_gram1163 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (74934844523091) box27686_14_gram1164 box27686_14_gram1173
theorem box27686_14_gram1163_checked : box27686_14_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1162_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1163_run box27686_14_gram1163_left_eq box27686_14_gram1163_right_eq box27686_14_gram1164_checked box27686_14_gram1173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
