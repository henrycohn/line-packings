module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram1180_run : box27686_20_gram1179_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1179_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1179_left

private def box27686_20_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1179_left 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1180_left : Option (Grid 12) := box27686_20_gram1180_leftRows.map Grid.ofRows
private theorem box27686_20_gram1180_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1179_left 0 0 1 7 (-81674856769581) false = box27686_20_gram1180_left := by decide +kernel

private def box27686_20_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1179_left 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1180_right : Option (Grid 12) := box27686_20_gram1180_rightRows.map Grid.ofRows
private theorem box27686_20_gram1180_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1179_left 0 0 1 7 (-81674856769581) true = box27686_20_gram1180_right := by decide +kernel

private def box27686_20_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1180_left.bind (run row27686Orientation.signs 8 0x87a3a341973140319143637143717031))).map Grid.toRows)
private def box27686_20_gram1181_run0 : Option (Grid 12) := box27686_20_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1181_run0_eq : (box27686_20_gram1180_left.bind (run row27686Orientation.signs 8 0x87a3a341973140319143637143717031)) = box27686_20_gram1181_run0 := by decide +kernel

private theorem box27686_20_gram1181_run : box27686_20_gram1180_left.bind (run row27686Orientation.signs 8 0x87a3a341973140319143637143717031) = box27686_20_gram1181_run0 :=
  box27686_20_gram1181_run0_eq

private def box27686_20_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1181_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1181_left : Option (Grid 12) := box27686_20_gram1181_leftRows.map Grid.ofRows
private theorem box27686_20_gram1181_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1181_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1181_left := by decide +kernel

private def box27686_20_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1181_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1181_right : Option (Grid 12) := box27686_20_gram1181_rightRows.map Grid.ofRows
private theorem box27686_20_gram1181_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1181_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1181_right := by decide +kernel

private def box27686_20_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1181_left.bind (run row27686Orientation.signs 12 0xa94098408493a0738471a341984084a7807387a175a1a471))).map Grid.toRows)
private def box27686_20_gram1182_run0 : Option (Grid 12) := box27686_20_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1182_run0_eq : (box27686_20_gram1181_left.bind (run row27686Orientation.signs 12 0xa94098408493a0738471a341984084a7807387a175a1a471)) = box27686_20_gram1182_run0 := by decide +kernel

private theorem box27686_20_gram1182_run : box27686_20_gram1181_left.bind (run row27686Orientation.signs 12 0xa94098408493a0738471a341984084a7807387a175a1a471) = box27686_20_gram1182_run0 :=
  box27686_20_gram1182_run0_eq

private def box27686_20_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1182_run0 0 0 3 7 (23527166248751) false).map Grid.toRows)
private def box27686_20_gram1182_left : Option (Grid 12) := box27686_20_gram1182_leftRows.map Grid.ofRows
private theorem box27686_20_gram1182_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1182_run0 0 0 3 7 (23527166248751) false = box27686_20_gram1182_left := by decide +kernel

private def box27686_20_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1182_run0 0 0 3 7 (23527166248751) true).map Grid.toRows)
private def box27686_20_gram1182_right : Option (Grid 12) := box27686_20_gram1182_rightRows.map Grid.ofRows
private theorem box27686_20_gram1182_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1182_run0 0 0 3 7 (23527166248751) true = box27686_20_gram1182_right := by decide +kernel

private def box27686_20_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1182_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a598739671a6218621762161a5827381737692a62192a09740914061a587a392a390a38793a983a2732173a073a653635232709740527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1183_run0 : Option (Grid 12) := box27686_20_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1183_run0_eq : (box27686_20_gram1182_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a598739671a6218621762161a5827381737692a62192a09740914061a587a392a390a38793a983a2732173a073a653635232709740527391436372a3715371437170313270)) = box27686_20_gram1183_run0 := by decide +kernel

private def box27686_20_gram1183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1183_run0.bind (run row27686Orientation.signs 7 0x869186b996b898b661a598739671))).map Grid.toRows)
private def box27686_20_gram1183_run32 : Option (Grid 12) := box27686_20_gram1183_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1183_run32_eq : (box27686_20_gram1183_run0.bind (run row27686Orientation.signs 7 0x869186b996b898b661a598739671)) = box27686_20_gram1183_run32 := by decide +kernel

private theorem box27686_20_gram1183_run : box27686_20_gram1182_left.bind (run row27686Orientation.signs 39 0x869186b996b898b661a598739671a6218621762161a5827381737692a62192a09740914061a587a392a390a38793a983a2732173a073a653635232709740527391436372a3715371437170313270) = box27686_20_gram1183_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x869186b996b898b661a598739671a6218621762161a5827381737692a62192a09740914061a587a392a390a38793a983a2732173a073a653635232709740527391436372a3715371437170313270 box27686_20_gram1183_run0_eq (box27686_20_gram1183_run32_eq)

def box27686_20_gram1183 : Tree 12 := .close 39 0x869186b996b898b661a598739671a6218621762161a5827381737692a62192a09740914061a587a392a390a38793a983a2732173a073a653635232709740527391436372a3715371437170313270
private theorem box27686_20_gram1183_checked : box27686_20_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1182_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1183_run (by decide +kernel)

private def box27686_20_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1182_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a6218621762161a58193987382737692a6219740914061a597a392a390a38793a9839873a2732173a6536352403192a03270a940974087a390a35273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1184_run0 : Option (Grid 12) := box27686_20_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1184_run0_eq : (box27686_20_gram1182_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a6218621762161a58193987382737692a6219740914061a597a392a390a38793a9839873a2732173a6536352403192a03270a940974087a390a35273a07391436372a3715371437170313270)) = box27686_20_gram1184_run0 := by decide +kernel

private def box27686_20_gram1184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1184_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b661a59671a6218621762161a581939873))).map Grid.toRows)
private def box27686_20_gram1184_run32 : Option (Grid 12) := box27686_20_gram1184_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1184_run32_eq : (box27686_20_gram1184_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b661a59671a6218621762161a581939873)) = box27686_20_gram1184_run32 := by decide +kernel

private theorem box27686_20_gram1184_run : box27686_20_gram1182_right.bind (run row27686Orientation.signs 44 0x826186b996b898b661a59671a6218621762161a58193987382737692a6219740914061a597a392a390a38793a9839873a2732173a6536352403192a03270a940974087a390a35273a07391436372a3715371437170313270) = box27686_20_gram1184_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b898b661a59671a6218621762161a58193987382737692a6219740914061a597a392a390a38793a9839873a2732173a6536352403192a03270a940974087a390a35273a07391436372a3715371437170313270 box27686_20_gram1184_run0_eq (box27686_20_gram1184_run32_eq)

def box27686_20_gram1184 : Tree 12 := .close 44 0x826186b996b898b661a59671a6218621762161a58193987382737692a6219740914061a597a392a390a38793a9839873a2732173a6536352403192a03270a940974087a390a35273a07391436372a3715371437170313270
private theorem box27686_20_gram1184_checked : box27686_20_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1182_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1184_run (by decide +kernel)

def box27686_20_gram1182 : Tree 12 := .split 12 0xa94098408493a0738471a341984084a7807387a175a1a471 3 7 (23527166248751) box27686_20_gram1183 box27686_20_gram1184
private theorem box27686_20_gram1182_checked : box27686_20_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1181_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1182_run box27686_20_gram1182_left_eq box27686_20_gram1182_right_eq box27686_20_gram1183_checked box27686_20_gram1184_checked

private def box27686_20_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1181_right.bind (run row27686Orientation.signs 24 0xa94090a3a94090a3a940a051a3415031403143a790a35371a341a940984084a7a675a0738073507387a175a1a471a341))).map Grid.toRows)
private def box27686_20_gram1185_run0 : Option (Grid 12) := box27686_20_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1185_run0_eq : (box27686_20_gram1181_right.bind (run row27686Orientation.signs 24 0xa94090a3a94090a3a940a051a3415031403143a790a35371a341a940984084a7a675a0738073507387a175a1a471a341)) = box27686_20_gram1185_run0 := by decide +kernel

private theorem box27686_20_gram1185_run : box27686_20_gram1181_right.bind (run row27686Orientation.signs 24 0xa94090a3a94090a3a940a051a3415031403143a790a35371a341a940984084a7a675a0738073507387a175a1a471a341) = box27686_20_gram1185_run0 :=
  box27686_20_gram1185_run0_eq

private def box27686_20_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1185_run0 0 0 3 7 (23527166248751) false).map Grid.toRows)
private def box27686_20_gram1185_left : Option (Grid 12) := box27686_20_gram1185_leftRows.map Grid.ofRows
private theorem box27686_20_gram1185_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1185_run0 0 0 3 7 (23527166248751) false = box27686_20_gram1185_left := by decide +kernel

private def box27686_20_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1185_run0 0 0 3 7 (23527166248751) true).map Grid.toRows)
private def box27686_20_gram1185_right : Option (Grid 12) := box27686_20_gram1185_rightRows.map Grid.ofRows
private theorem box27686_20_gram1185_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1185_run0 0 0 3 7 (23527166248751) true = box27686_20_gram1185_right := by decide +kernel

private def box27686_20_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1185_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a596a398739671a62186219740914061a5a273827381732173a65376926352403192a03270a940974087a392a390a3a2735273a073914363725371437170313270))).map Grid.toRows)
private def box27686_20_gram1186_run0 : Option (Grid 12) := box27686_20_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1186_run0_eq : (box27686_20_gram1185_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a596a398739671a62186219740914061a5a273827381732173a65376926352403192a03270a940974087a392a390a3a2735273a073914363725371437170313270)) = box27686_20_gram1186_run0 := by decide +kernel

private def box27686_20_gram1186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1186_run0.bind (run row27686Orientation.signs 7 0x98b696718621762186b996b861a5))).map Grid.toRows)
private def box27686_20_gram1186_run32 : Option (Grid 12) := box27686_20_gram1186_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1186_run32_eq : (box27686_20_gram1186_run0.bind (run row27686Orientation.signs 7 0x98b696718621762186b996b861a5)) = box27686_20_gram1186_run32 := by decide +kernel

private theorem box27686_20_gram1186_run : box27686_20_gram1185_left.bind (run row27686Orientation.signs 39 0x98b696718621762186b996b861a596a398739671a62186219740914061a5a273827381732173a65376926352403192a03270a940974087a392a390a3a2735273a073914363725371437170313270) = box27686_20_gram1186_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b696718621762186b996b861a596a398739671a62186219740914061a5a273827381732173a65376926352403192a03270a940974087a392a390a3a2735273a073914363725371437170313270 box27686_20_gram1186_run0_eq (box27686_20_gram1186_run32_eq)

def box27686_20_gram1186 : Tree 12 := .close 39 0x98b696718621762186b996b861a596a398739671a62186219740914061a5a273827381732173a65376926352403192a03270a940974087a392a390a3a2735273a073914363725371437170313270
private theorem box27686_20_gram1186_checked : box27686_20_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1185_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1186_run (by decide +kernel)

private def box27686_20_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1185_right.bind (run row27686Orientation.signs 32 0x98b6967186217621974086b996a561a590a39873827382a196719571a621a9409740914061a587a390a3a2732173a073a653914376926352a341403192a03270a940974043a792a390a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_20_gram1187_run0 : Option (Grid 12) := box27686_20_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1187_run0_eq : (box27686_20_gram1185_right.bind (run row27686Orientation.signs 32 0x98b6967186217621974086b996a561a590a39873827382a196719571a621a9409740914061a587a390a3a2732173a073a653914376926352a341403192a03270a940974043a792a390a3a2735273a0736372537170313270)) = box27686_20_gram1187_run0 := by decide +kernel

private def box27686_20_gram1187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1187_run0.bind (run row27686Orientation.signs 12 0x98b6967186217621974086b996a561a590a39873827382a1))).map Grid.toRows)
private def box27686_20_gram1187_run32 : Option (Grid 12) := box27686_20_gram1187_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1187_run32_eq : (box27686_20_gram1187_run0.bind (run row27686Orientation.signs 12 0x98b6967186217621974086b996a561a590a39873827382a1)) = box27686_20_gram1187_run32 := by decide +kernel

private theorem box27686_20_gram1187_run : box27686_20_gram1185_right.bind (run row27686Orientation.signs 44 0x98b6967186217621974086b996a561a590a39873827382a196719571a621a9409740914061a587a390a3a2732173a073a653914376926352a341403192a03270a940974043a792a390a3a2735273a0736372537170313270) = box27686_20_gram1187_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967186217621974086b996a561a590a39873827382a196719571a621a9409740914061a587a390a3a2732173a073a653914376926352a341403192a03270a940974043a792a390a3a2735273a0736372537170313270 box27686_20_gram1187_run0_eq (box27686_20_gram1187_run32_eq)

def box27686_20_gram1187 : Tree 12 := .close 44 0x98b6967186217621974086b996a561a590a39873827382a196719571a621a9409740914061a587a390a3a2732173a073a653914376926352a341403192a03270a940974043a792a390a3a2735273a0736372537170313270
private theorem box27686_20_gram1187_checked : box27686_20_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1185_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1187_run (by decide +kernel)

def box27686_20_gram1185 : Tree 12 := .split 24 0xa94090a3a94090a3a940a051a3415031403143a790a35371a341a940984084a7a675a0738073507387a175a1a471a341 3 7 (23527166248751) box27686_20_gram1186 box27686_20_gram1187
private theorem box27686_20_gram1185_checked : box27686_20_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1181_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1185_run box27686_20_gram1185_left_eq box27686_20_gram1185_right_eq box27686_20_gram1186_checked box27686_20_gram1187_checked

def box27686_20_gram1181 : Tree 12 := .split 8 0x87a3a341973140319143637143717031 1 10 (150397822255976) box27686_20_gram1182 box27686_20_gram1185
private theorem box27686_20_gram1181_checked : box27686_20_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1180_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1181_run box27686_20_gram1181_left_eq box27686_20_gram1181_right_eq box27686_20_gram1182_checked box27686_20_gram1185_checked

private def box27686_20_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1180_right.bind (run row27686Orientation.signs 12 0x50736372503140313270914375a1a4716371537143717031))).map Grid.toRows)
private def box27686_20_gram1188_run0 : Option (Grid 12) := box27686_20_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1188_run0_eq : (box27686_20_gram1180_right.bind (run row27686Orientation.signs 12 0x50736372503140313270914375a1a4716371537143717031)) = box27686_20_gram1188_run0 := by decide +kernel

private theorem box27686_20_gram1188_run : box27686_20_gram1180_right.bind (run row27686Orientation.signs 12 0x50736372503140313270914375a1a4716371537143717031) = box27686_20_gram1188_run0 :=
  box27686_20_gram1188_run0_eq

private def box27686_20_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1188_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1188_left : Option (Grid 12) := box27686_20_gram1188_leftRows.map Grid.ofRows
private theorem box27686_20_gram1188_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1188_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1188_left := by decide +kernel

private def box27686_20_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1188_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1188_right : Option (Grid 12) := box27686_20_gram1188_rightRows.map Grid.ofRows
private theorem box27686_20_gram1188_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1188_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1188_right := by decide +kernel

private def box27686_20_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1188_left.bind (run row27686Orientation.signs 32 0x86b961a5827321739671a621762132a061a5a2732173a62132a0974061a5a2732173a62132a09840914061a590a38493a273217376a2a62132a0a940984061a590a38493a273217380738471a0515031a62132a0a940984061a587a390a3a2732173a653635253719741a34132a0a940914084a787a3a2735273a073807387a175a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1189_run0 : Option (Grid 12) := box27686_20_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1189_run0_eq : (box27686_20_gram1188_left.bind (run row27686Orientation.signs 32 0x86b961a5827321739671a621762132a061a5a2732173a62132a0974061a5a2732173a62132a09840914061a590a38493a273217376a2a62132a0a940984061a590a38493a273217380738471a0515031a62132a0a940984061a587a390a3a2732173a653635253719741a34132a0a940914084a787a3a2735273a073807387a175a1a471a051a341)) = box27686_20_gram1189_run0 := by decide +kernel

private def box27686_20_gram1189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1189_run0.bind (run row27686Orientation.signs 32 0x86b961a5827321739671a621762132a061a5a2732173a62132a0974061a5a2732173a62132a09840914061a590a38493a273217376a2a62132a0a940984061a590a38493a2732173))).map Grid.toRows)
private def box27686_20_gram1189_run32 : Option (Grid 12) := box27686_20_gram1189_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1189_run32_eq : (box27686_20_gram1189_run0.bind (run row27686Orientation.signs 32 0x86b961a5827321739671a621762132a061a5a2732173a62132a0974061a5a2732173a62132a09840914061a590a38493a273217376a2a62132a0a940984061a590a38493a2732173)) = box27686_20_gram1189_run32 := by decide +kernel

private def box27686_20_gram1189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1189_run32.bind (run row27686Orientation.signs 4 0x86b961a582732173))).map Grid.toRows)
private def box27686_20_gram1189_run64 : Option (Grid 12) := box27686_20_gram1189_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1189_run64_eq : (box27686_20_gram1189_run32.bind (run row27686Orientation.signs 4 0x86b961a582732173)) = box27686_20_gram1189_run64 := by decide +kernel

private theorem box27686_20_gram1189_run : box27686_20_gram1188_left.bind (run row27686Orientation.signs 68 0x86b961a5827321739671a621762132a061a5a2732173a62132a0974061a5a2732173a62132a09840914061a590a38493a273217376a2a62132a0a940984061a590a38493a273217380738471a0515031a62132a0a940984061a587a390a3a2732173a653635253719741a34132a0a940914084a787a3a2735273a073807387a175a1a471a051a341) = box27686_20_gram1189_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x86b961a5827321739671a621762132a061a5a2732173a62132a0974061a5a2732173a62132a09840914061a590a38493a273217376a2a62132a0a940984061a590a38493a273217380738471a0515031a62132a0a940984061a587a390a3a2732173a653635253719741a34132a0a940914084a787a3a2735273a073807387a175a1a471a051a341 box27686_20_gram1189_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x86b961a5827321739671a621762132a061a5a2732173a62132a0974061a5a2732173a62132a09840914061a590a38493a273217376a2a62132a0a940984061a590a38493a2732173 box27686_20_gram1189_run32_eq (box27686_20_gram1189_run64_eq))

private def box27686_20_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1189_run64 0 0 3 7 (23527166248751) false).map Grid.toRows)
private def box27686_20_gram1189_left : Option (Grid 12) := box27686_20_gram1189_leftRows.map Grid.ofRows
private theorem box27686_20_gram1189_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1189_run64 0 0 3 7 (23527166248751) false = box27686_20_gram1189_left := by decide +kernel

private def box27686_20_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1189_run64 0 0 3 7 (23527166248751) true).map Grid.toRows)
private def box27686_20_gram1189_right : Option (Grid 12) := box27686_20_gram1189_rightRows.map Grid.ofRows
private theorem box27686_20_gram1189_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1189_run64 0 0 3 7 (23527166248751) true = box27686_20_gram1189_right := by decide +kernel

private def box27686_20_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1189_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b961a587a390a398738273217396718261a051a34150314031a62176213270a9409840974086b987a390a3a2732173a073807391439671a3715371437197317031))).map Grid.toRows)
private def box27686_20_gram1190_run0 : Option (Grid 12) := box27686_20_gram1190_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1190_run0_eq : (box27686_20_gram1189_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b961a587a390a398738273217396718261a051a34150314031a62176213270a9409840974086b987a390a3a2732173a073807391439671a3715371437197317031)) = box27686_20_gram1190_run0 := by decide +kernel

private def box27686_20_gram1190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1190_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6987396718621762163219740914086b9))).map Grid.toRows)
private def box27686_20_gram1190_run32 : Option (Grid 12) := box27686_20_gram1190_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1190_run32_eq : (box27686_20_gram1190_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6987396718621762163219740914086b9)) = box27686_20_gram1190_run32 := by decide +kernel

private theorem box27686_20_gram1190_run : box27686_20_gram1189_left.bind (run row27686Orientation.signs 44 0x63b996b8b39898b6987396718621762163219740914086b961a587a390a398738273217396718261a051a34150314031a62176213270a9409840974086b987a390a3a2732173a073807391439671a3715371437197317031) = box27686_20_gram1190_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b6987396718621762163219740914086b961a587a390a398738273217396718261a051a34150314031a62176213270a9409840974086b987a390a3a2732173a073807391439671a3715371437197317031 box27686_20_gram1190_run0_eq (box27686_20_gram1190_run32_eq)

def box27686_20_gram1190 : Tree 12 := .close 44 0x63b996b8b39898b6987396718621762163219740914086b961a587a390a398738273217396718261a051a34150314031a62176213270a9409840974086b987a390a3a2732173a073807391439671a3715371437197317031
private theorem box27686_20_gram1190_checked : box27686_20_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1189_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1190_run (by decide +kernel)

private def box27686_20_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1189_right.bind (run row27686Orientation.signs 32 0x529696a595a3a693a983a38295629671957182617621632192a0a9409740914086b996b898b661a592a390a39873a2738273527321739671a05150314031a621862176213270a94098409740914086b961a587a390a3a27382732173a073807391439671a3715371437182617031a621))).map Grid.toRows)
private def box27686_20_gram1191_run0 : Option (Grid 12) := box27686_20_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1191_run0_eq : (box27686_20_gram1189_right.bind (run row27686Orientation.signs 32 0x529696a595a3a693a983a38295629671957182617621632192a0a9409740914086b996b898b661a592a390a39873a2738273527321739671a05150314031a621862176213270a94098409740914086b961a587a390a3a27382732173a073807391439671a3715371437182617031a621)) = box27686_20_gram1191_run0 := by decide +kernel

private def box27686_20_gram1191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1191_run0.bind (run row27686Orientation.signs 24 0x529696a595a3a693a983a38295629671957182617621632192a0a9409740914086b996b898b661a592a390a39873a273))).map Grid.toRows)
private def box27686_20_gram1191_run32 : Option (Grid 12) := box27686_20_gram1191_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1191_run32_eq : (box27686_20_gram1191_run0.bind (run row27686Orientation.signs 24 0x529696a595a3a693a983a38295629671957182617621632192a0a9409740914086b996b898b661a592a390a39873a273)) = box27686_20_gram1191_run32 := by decide +kernel

private theorem box27686_20_gram1191_run : box27686_20_gram1189_right.bind (run row27686Orientation.signs 56 0x529696a595a3a693a983a38295629671957182617621632192a0a9409740914086b996b898b661a592a390a39873a2738273527321739671a05150314031a621862176213270a94098409740914086b961a587a390a3a27382732173a073807391439671a3715371437182617031a621) = box27686_20_gram1191_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x529696a595a3a693a983a38295629671957182617621632192a0a9409740914086b996b898b661a592a390a39873a2738273527321739671a05150314031a621862176213270a94098409740914086b961a587a390a3a27382732173a073807391439671a3715371437182617031a621 box27686_20_gram1191_run0_eq (box27686_20_gram1191_run32_eq)

def box27686_20_gram1191 : Tree 12 := .close 56 0x529696a595a3a693a983a38295629671957182617621632192a0a9409740914086b996b898b661a592a390a39873a2738273527321739671a05150314031a621862176213270a94098409740914086b961a587a390a3a27382732173a073807391439671a3715371437182617031a621
private theorem box27686_20_gram1191_checked : box27686_20_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1189_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1191_run (by decide +kernel)

def box27686_20_gram1189 : Tree 12 := .split 68 0x86b961a5827321739671a621762132a061a5a2732173a62132a0974061a5a2732173a62132a09840914061a590a38493a273217376a2a62132a0a940984061a590a38493a273217380738471a0515031a62132a0a940984061a587a390a3a2732173a653635253719741a34132a0a940914084a787a3a2735273a073807387a175a1a471a051a341 3 7 (23527166248751) box27686_20_gram1190 box27686_20_gram1191
private theorem box27686_20_gram1189_checked : box27686_20_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1188_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1189_run box27686_20_gram1189_left_eq box27686_20_gram1189_right_eq box27686_20_gram1190_checked box27686_20_gram1191_checked

private def box27686_20_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1188_right.bind (run row27686Orientation.signs 32 0x98636372769198618621974086b996b898b661a59671a62186217621914086b961a596a390a39873a2738273817321739143635287a182a19671a62132a0a9409840974043a761a5a67597a387a375a390a3a273527321738073a6537653635284715371a051a3415041403132a0a94084a743a787a3a2735273a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1192_run0 : Option (Grid 12) := box27686_20_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1192_run0_eq : (box27686_20_gram1188_right.bind (run row27686Orientation.signs 32 0x98636372769198618621974086b996b898b661a59671a62186217621914086b961a596a390a39873a2738273817321739143635287a182a19671a62132a0a9409840974043a761a5a67597a387a375a390a3a273527321738073a6537653635284715371a051a3415041403132a0a94084a743a787a3a2735273a07375a154a1a471a051a341)) = box27686_20_gram1192_run0 := by decide +kernel

private def box27686_20_gram1192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1192_run0.bind (run row27686Orientation.signs 32 0x98636372769198618621974086b996b898b661a59671a62186217621914086b961a596a390a39873a2738273817321739143635287a182a19671a62132a0a9409840974043a7))).map Grid.toRows)
private def box27686_20_gram1192_run32 : Option (Grid 12) := box27686_20_gram1192_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1192_run32_eq : (box27686_20_gram1192_run0.bind (run row27686Orientation.signs 32 0x98636372769198618621974086b996b898b661a59671a62186217621914086b961a596a390a39873a2738273817321739143635287a182a19671a62132a0a9409840974043a7)) = box27686_20_gram1192_run32 := by decide +kernel

private def box27686_20_gram1192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1192_run32.bind (run row27686Orientation.signs 3 0x986363727691))).map Grid.toRows)
private def box27686_20_gram1192_run64 : Option (Grid 12) := box27686_20_gram1192_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1192_run64_eq : (box27686_20_gram1192_run32.bind (run row27686Orientation.signs 3 0x986363727691)) = box27686_20_gram1192_run64 := by decide +kernel

private theorem box27686_20_gram1192_run : box27686_20_gram1188_right.bind (run row27686Orientation.signs 67 0x98636372769198618621974086b996b898b661a59671a62186217621914086b961a596a390a39873a2738273817321739143635287a182a19671a62132a0a9409840974043a761a5a67597a387a375a390a3a273527321738073a6537653635284715371a051a3415041403132a0a94084a743a787a3a2735273a07375a154a1a471a051a341) = box27686_20_gram1192_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x98636372769198618621974086b996b898b661a59671a62186217621914086b961a596a390a39873a2738273817321739143635287a182a19671a62132a0a9409840974043a761a5a67597a387a375a390a3a273527321738073a6537653635284715371a051a3415041403132a0a94084a743a787a3a2735273a07375a154a1a471a051a341 box27686_20_gram1192_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x98636372769198618621974086b996b898b661a59671a62186217621914086b961a596a390a39873a2738273817321739143635287a182a19671a62132a0a9409840974043a7 box27686_20_gram1192_run32_eq (box27686_20_gram1192_run64_eq))

def box27686_20_gram1192 : Tree 12 := .close 67 0x98636372769198618621974086b996b898b661a59671a62186217621914086b961a596a390a39873a2738273817321739143635287a182a19671a62132a0a9409840974043a761a5a67597a387a375a390a3a273527321738073a6537653635284715371a051a3415041403132a0a94084a743a787a3a2735273a07375a154a1a471a051a341
private theorem box27686_20_gram1192_checked : box27686_20_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1188_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1192_run (by decide +kernel)

def box27686_20_gram1188 : Tree 12 := .split 12 0x50736372503140313270914375a1a4716371537143717031 1 10 (150397822255976) box27686_20_gram1189 box27686_20_gram1192
private theorem box27686_20_gram1188_checked : box27686_20_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1180_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1188_run box27686_20_gram1188_left_eq box27686_20_gram1188_right_eq box27686_20_gram1189_checked box27686_20_gram1192_checked

def box27686_20_gram1180 : Tree 12 := .split 0 0x0 1 7 (-81674856769581) box27686_20_gram1181 box27686_20_gram1188
theorem box27686_20_gram1180_checked : box27686_20_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1179_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1180_run box27686_20_gram1180_left_eq box27686_20_gram1180_right_eq box27686_20_gram1181_checked box27686_20_gram1188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
