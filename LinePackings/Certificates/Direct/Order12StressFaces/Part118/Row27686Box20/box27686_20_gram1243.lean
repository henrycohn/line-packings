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
private def box27686_20_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1242_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_20_gram1243_run0 : Option (Grid 12) := box27686_20_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1243_run0_eq : (box27686_20_gram1242_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_20_gram1243_run0 := by decide +kernel

private theorem box27686_20_gram1243_run : box27686_20_gram1242_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_20_gram1243_run0 :=
  box27686_20_gram1243_run0_eq

private def box27686_20_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1243_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1243_left : Option (Grid 12) := box27686_20_gram1243_leftRows.map Grid.ofRows
private theorem box27686_20_gram1243_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1243_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram1243_left := by decide +kernel

private def box27686_20_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1243_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1243_right : Option (Grid 12) := box27686_20_gram1243_rightRows.map Grid.ofRows
private theorem box27686_20_gram1243_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1243_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram1243_right := by decide +kernel

private def box27686_20_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1243_left.bind (run row27686Orientation.signs 19 0x984084a7879398408493984084a78073974087a3a341403132705073a4716371437197317031))).map Grid.toRows)
private def box27686_20_gram1244_run0 : Option (Grid 12) := box27686_20_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1244_run0_eq : (box27686_20_gram1243_left.bind (run row27686Orientation.signs 19 0x984084a7879398408493984084a78073974087a3a341403132705073a4716371437197317031)) = box27686_20_gram1244_run0 := by decide +kernel

private theorem box27686_20_gram1244_run : box27686_20_gram1243_left.bind (run row27686Orientation.signs 19 0x984084a7879398408493984084a78073974087a3a341403132705073a4716371437197317031) = box27686_20_gram1244_run0 :=
  box27686_20_gram1244_run0_eq

private def box27686_20_gram1244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1244_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1244_left : Option (Grid 12) := box27686_20_gram1244_leftRows.map Grid.ofRows
private theorem box27686_20_gram1244_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1244_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1244_left := by decide +kernel

private def box27686_20_gram1244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1244_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1244_right : Option (Grid 12) := box27686_20_gram1244_rightRows.map Grid.ofRows
private theorem box27686_20_gram1244_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1244_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1244_right := by decide +kernel

private def box27686_20_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1244_left.bind (run row27686Orientation.signs 14 0x8471914090a3a94087a390a3a983a341a940a675a07375a1a471a051))).map Grid.toRows)
private def box27686_20_gram1245_run0 : Option (Grid 12) := box27686_20_gram1245_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1245_run0_eq : (box27686_20_gram1244_left.bind (run row27686Orientation.signs 14 0x8471914090a3a94087a390a3a983a341a940a675a07375a1a471a051)) = box27686_20_gram1245_run0 := by decide +kernel

private theorem box27686_20_gram1245_run : box27686_20_gram1244_left.bind (run row27686Orientation.signs 14 0x8471914090a3a94087a390a3a983a341a940a675a07375a1a471a051) = box27686_20_gram1245_run0 :=
  box27686_20_gram1245_run0_eq

private def box27686_20_gram1245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1245_run0 0 0 3 7 (47287139656823) false).map Grid.toRows)
private def box27686_20_gram1245_left : Option (Grid 12) := box27686_20_gram1245_leftRows.map Grid.ofRows
private theorem box27686_20_gram1245_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1245_run0 0 0 3 7 (47287139656823) false = box27686_20_gram1245_left := by decide +kernel

private def box27686_20_gram1245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1245_run0 0 0 3 7 (47287139656823) true).map Grid.toRows)
private def box27686_20_gram1245_right : Option (Grid 12) := box27686_20_gram1245_rightRows.map Grid.ofRows
private theorem box27686_20_gram1245_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1245_run0 0 0 3 7 (47287139656823) true = box27686_20_gram1245_right := by decide +kernel

private def box27686_20_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1245_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b573a2735273ba81b781b398b198b79498a38793b1938193a98397839873a3413270a9409740b3989873914343717031))).map Grid.toRows)
private def box27686_20_gram1246_run0 : Option (Grid 12) := box27686_20_gram1246_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1246_run0_eq : (box27686_20_gram1245_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b573a2735273ba81b781b398b198b79498a38793b1938193a98397839873a3413270a9409740b3989873914343717031)) = box27686_20_gram1246_run0 := by decide +kernel

private theorem box27686_20_gram1246_run : box27686_20_gram1245_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b573a2735273ba81b781b398b198b79498a38793b1938193a98397839873a3413270a9409740b3989873914343717031) = box27686_20_gram1246_run0 :=
  box27686_20_gram1246_run0_eq

def box27686_20_gram1246 : Tree 12 := .close 26 0x52b6b2a3b573a2735273ba81b781b398b198b79498a38793b1938193a98397839873a3413270a9409740b3989873914343717031
private theorem box27686_20_gram1246_checked : box27686_20_gram1246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1245_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1246_run (by decide +kernel)

private def box27686_20_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1245_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a598a3957363529571a6218621a9409740914086b961a598a396a382a390a38193a9839873a2738273527391732173a653967263528741a341403192a032a03270a94097408493819397839873a2735273a0739143637263715371437170313270))).map Grid.toRows)
private def box27686_20_gram1247_run0 : Option (Grid 12) := box27686_20_gram1247_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1247_run0_eq : (box27686_20_gram1245_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a598a3957363529571a6218621a9409740914086b961a598a396a382a390a38193a9839873a2738273527391732173a653967263528741a341403192a032a03270a94097408493819397839873a2735273a0739143637263715371437170313270)) = box27686_20_gram1247_run0 := by decide +kernel

private def box27686_20_gram1247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1247_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b696a598a3957363529571a6218621a9409740914086b961a598a396a382a390a38193))).map Grid.toRows)
private def box27686_20_gram1247_run32 : Option (Grid 12) := box27686_20_gram1247_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1247_run32_eq : (box27686_20_gram1247_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b696a598a3957363529571a6218621a9409740914086b961a598a396a382a390a38193)) = box27686_20_gram1247_run32 := by decide +kernel

private theorem box27686_20_gram1247_run : box27686_20_gram1245_right.bind (run row27686Orientation.signs 53 0x63b996b8b39898b696a598a3957363529571a6218621a9409740914086b961a598a396a382a390a38193a9839873a2738273527391732173a653967263528741a341403192a032a03270a94097408493819397839873a2735273a0739143637263715371437170313270) = box27686_20_gram1247_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b696a598a3957363529571a6218621a9409740914086b961a598a396a382a390a38193a9839873a2738273527391732173a653967263528741a341403192a032a03270a94097408493819397839873a2735273a0739143637263715371437170313270 box27686_20_gram1247_run0_eq (box27686_20_gram1247_run32_eq)

def box27686_20_gram1247 : Tree 12 := .close 53 0x63b996b8b39898b696a598a3957363529571a6218621a9409740914086b961a598a396a382a390a38193a9839873a2738273527391732173a653967263528741a341403192a032a03270a94097408493819397839873a2735273a0739143637263715371437170313270
private theorem box27686_20_gram1247_checked : box27686_20_gram1247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1245_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1247_run (by decide +kernel)

def box27686_20_gram1245 : Tree 12 := .split 14 0x8471914090a3a94087a390a3a983a341a940a675a07375a1a471a051 3 7 (47287139656823) box27686_20_gram1246 box27686_20_gram1247
private theorem box27686_20_gram1245_checked : box27686_20_gram1245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1244_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1245_run box27686_20_gram1245_left_eq box27686_20_gram1245_right_eq box27686_20_gram1246_checked box27686_20_gram1247_checked

private def box27686_20_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1244_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b898b661a59671a651a62186217621974086b961a596a390a381939873827321739671a621632132a0a9409740914061a590a3a273217376a2a62132a0a94061a5a6536352a2735273217391436372a0515031403132a043a787a390a3a2735371a34132a0a940a675a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1248_run0 : Option (Grid 12) := box27686_20_gram1248_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1248_run0_eq : (box27686_20_gram1244_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b898b661a59671a651a62186217621974086b961a596a390a381939873827321739671a621632132a0a9409740914061a590a3a273217376a2a62132a0a94061a5a6536352a2735273217391436372a0515031403132a043a787a390a3a2735371a34132a0a940a675a273a07375a1a471a051a341)) = box27686_20_gram1248_run0 := by decide +kernel

private def box27686_20_gram1248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1248_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b898b661a59671a651a62186217621974086b961a596a390a381939873827321739671a621632132a0a9409740914061a590a3a273))).map Grid.toRows)
private def box27686_20_gram1248_run32 : Option (Grid 12) := box27686_20_gram1248_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1248_run32_eq : (box27686_20_gram1248_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b898b661a59671a651a62186217621974086b961a596a390a381939873827321739671a621632132a0a9409740914061a590a3a273)) = box27686_20_gram1248_run32 := by decide +kernel

private def box27686_20_gram1248_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1248_run32.bind (run row27686Orientation.signs 3 0x63b8b39898b6))).map Grid.toRows)
private def box27686_20_gram1248_run64 : Option (Grid 12) := box27686_20_gram1248_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1248_run64_eq : (box27686_20_gram1248_run32.bind (run row27686Orientation.signs 3 0x63b8b39898b6)) = box27686_20_gram1248_run64 := by decide +kernel

private theorem box27686_20_gram1248_run : box27686_20_gram1244_right.bind (run row27686Orientation.signs 67 0x63b8b39898b6967186217621632186b996b898b661a59671a651a62186217621974086b961a596a390a381939873827321739671a621632132a0a9409740914061a590a3a273217376a2a62132a0a94061a5a6536352a2735273217391436372a0515031403132a043a787a390a3a2735371a34132a0a940a675a273a07375a1a471a051a341) = box27686_20_gram1248_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x63b8b39898b6967186217621632186b996b898b661a59671a651a62186217621974086b961a596a390a381939873827321739671a621632132a0a9409740914061a590a3a273217376a2a62132a0a94061a5a6536352a2735273217391436372a0515031403132a043a787a390a3a2735371a34132a0a940a675a273a07375a1a471a051a341 box27686_20_gram1248_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x63b8b39898b6967186217621632186b996b898b661a59671a651a62186217621974086b961a596a390a381939873827321739671a621632132a0a9409740914061a590a3a273 box27686_20_gram1248_run32_eq (box27686_20_gram1248_run64_eq))

def box27686_20_gram1248 : Tree 12 := .close 67 0x63b8b39898b6967186217621632186b996b898b661a59671a651a62186217621974086b961a596a390a381939873827321739671a621632132a0a9409740914061a590a3a273217376a2a62132a0a94061a5a6536352a2735273217391436372a0515031403132a043a787a390a3a2735371a34132a0a940a675a273a07375a1a471a051a341
private theorem box27686_20_gram1248_checked : box27686_20_gram1248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1244_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1248_run (by decide +kernel)

def box27686_20_gram1244 : Tree 12 := .split 19 0x984084a7879398408493984084a78073974087a3a341403132705073a4716371437197317031 1 10 (150397822255976) box27686_20_gram1245 box27686_20_gram1248
private theorem box27686_20_gram1244_checked : box27686_20_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1243_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1244_run box27686_20_gram1244_left_eq box27686_20_gram1244_right_eq box27686_20_gram1245_checked box27686_20_gram1248_checked

private def box27686_20_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1243_right.bind (run row27686Orientation.signs 7 0x217363725371327075a143717031))).map Grid.toRows)
private def box27686_20_gram1249_run0 : Option (Grid 12) := box27686_20_gram1249_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1249_run0_eq : (box27686_20_gram1243_right.bind (run row27686Orientation.signs 7 0x217363725371327075a143717031)) = box27686_20_gram1249_run0 := by decide +kernel

private theorem box27686_20_gram1249_run : box27686_20_gram1243_right.bind (run row27686Orientation.signs 7 0x217363725371327075a143717031) = box27686_20_gram1249_run0 :=
  box27686_20_gram1249_run0_eq

private def box27686_20_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1249_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1249_left : Option (Grid 12) := box27686_20_gram1249_leftRows.map Grid.ofRows
private theorem box27686_20_gram1249_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1249_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1249_left := by decide +kernel

private def box27686_20_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1249_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1249_right : Option (Grid 12) := box27686_20_gram1249_rightRows.map Grid.ofRows
private theorem box27686_20_gram1249_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1249_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1249_right := by decide +kernel

private def box27686_20_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1249_left.bind (run row27686Orientation.signs 13 0x97419840914084a7807343a787a352735371a341403175a1a471))).map Grid.toRows)
private def box27686_20_gram1250_run0 : Option (Grid 12) := box27686_20_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1250_run0_eq : (box27686_20_gram1249_left.bind (run row27686Orientation.signs 13 0x97419840914084a7807343a787a352735371a341403175a1a471)) = box27686_20_gram1250_run0 := by decide +kernel

private theorem box27686_20_gram1250_run : box27686_20_gram1249_left.bind (run row27686Orientation.signs 13 0x97419840914084a7807343a787a352735371a341403175a1a471) = box27686_20_gram1250_run0 :=
  box27686_20_gram1250_run0_eq

private def box27686_20_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1250_run0 0 0 3 7 (47287139656823) false).map Grid.toRows)
private def box27686_20_gram1250_left : Option (Grid 12) := box27686_20_gram1250_leftRows.map Grid.ofRows
private theorem box27686_20_gram1250_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1250_run0 0 0 3 7 (47287139656823) false = box27686_20_gram1250_left := by decide +kernel

private def box27686_20_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1250_run0 0 0 3 7 (47287139656823) true).map Grid.toRows)
private def box27686_20_gram1250_right : Option (Grid 12) := box27686_20_gram1250_rightRows.map Grid.ofRows
private theorem box27686_20_gram1250_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1250_run0 0 0 3 7 (47287139656823) true = box27686_20_gram1250_right := by decide +kernel

private def box27686_20_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1250_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a581939873827396719731a621862176219740914061a587a38793819398738273914382a1a34190314031a6219740914043a761a587a3a2732173a3414031a6213270984084a761a587a38493a2732173a6537653914390436352a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1251_run0 : Option (Grid 12) := box27686_20_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1251_run0_eq : (box27686_20_gram1250_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a581939873827396719731a621862176219740914061a587a38793819398738273914382a1a34190314031a6219740914043a761a587a3a2732173a3414031a6213270984084a761a587a38493a2732173a6537653914390436352a3715371437170313270)) = box27686_20_gram1251_run0 := by decide +kernel

private def box27686_20_gram1251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1251_run0.bind (run row27686Orientation.signs 23 0x862186b996b898b661a581939873827396719731a621862176219740914061a587a38793819398738273914382a1))).map Grid.toRows)
private def box27686_20_gram1251_run32 : Option (Grid 12) := box27686_20_gram1251_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1251_run32_eq : (box27686_20_gram1251_run0.bind (run row27686Orientation.signs 23 0x862186b996b898b661a581939873827396719731a621862176219740914061a587a38793819398738273914382a1)) = box27686_20_gram1251_run32 := by decide +kernel

private theorem box27686_20_gram1251_run : box27686_20_gram1250_left.bind (run row27686Orientation.signs 55 0x862186b996b898b661a581939873827396719731a621862176219740914061a587a38793819398738273914382a1a34190314031a6219740914043a761a587a3a2732173a3414031a6213270984084a761a587a38493a2732173a6537653914390436352a3715371437170313270) = box27686_20_gram1251_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x862186b996b898b661a581939873827396719731a621862176219740914061a587a38793819398738273914382a1a34190314031a6219740914043a761a587a3a2732173a3414031a6213270984084a761a587a38493a2732173a6537653914390436352a3715371437170313270 box27686_20_gram1251_run0_eq (box27686_20_gram1251_run32_eq)

def box27686_20_gram1251 : Tree 12 := .close 55 0x862186b996b898b661a581939873827396719731a621862176219740914061a587a38793819398738273914382a1a34190314031a6219740914043a761a587a3a2732173a3414031a6213270984084a761a587a38493a2732173a6537653914390436352a3715371437170313270
private theorem box27686_20_gram1251_checked : box27686_20_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1250_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1251_run (by decide +kernel)

private def box27686_20_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1250_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a58193a9839873827396719571a6219740914061a587a3a27321739143904376a2a3414031a6213270a940984084a743a761a587a3a2732173a073a6536352a371537170313270))).map Grid.toRows)
private def box27686_20_gram1252_run0 : Option (Grid 12) := box27686_20_gram1252_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1252_run0_eq : (box27686_20_gram1250_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a58193a9839873827396719571a6219740914061a587a3a27321739143904376a2a3414031a6213270a940984084a743a761a587a3a2732173a073a6536352a371537170313270)) = box27686_20_gram1252_run0 := by decide +kernel

private def box27686_20_gram1252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1252_run0.bind (run row27686Orientation.signs 10 0x98b696718621762186b996a561a58193a9839873))).map Grid.toRows)
private def box27686_20_gram1252_run32 : Option (Grid 12) := box27686_20_gram1252_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1252_run32_eq : (box27686_20_gram1252_run0.bind (run row27686Orientation.signs 10 0x98b696718621762186b996a561a58193a9839873)) = box27686_20_gram1252_run32 := by decide +kernel

private theorem box27686_20_gram1252_run : box27686_20_gram1250_right.bind (run row27686Orientation.signs 42 0x98b696718621762186b996a561a58193a9839873827396719571a6219740914061a587a3a27321739143904376a2a3414031a6213270a940984084a743a761a587a3a2732173a073a6536352a371537170313270) = box27686_20_gram1252_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b696718621762186b996a561a58193a9839873827396719571a6219740914061a587a3a27321739143904376a2a3414031a6213270a940984084a743a761a587a3a2732173a073a6536352a371537170313270 box27686_20_gram1252_run0_eq (box27686_20_gram1252_run32_eq)

def box27686_20_gram1252 : Tree 12 := .close 42 0x98b696718621762186b996a561a58193a9839873827396719571a6219740914061a587a3a27321739143904376a2a3414031a6213270a940984084a743a761a587a3a2732173a073a6536352a371537170313270
private theorem box27686_20_gram1252_checked : box27686_20_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1250_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1252_run (by decide +kernel)

def box27686_20_gram1250 : Tree 12 := .split 13 0x97419840914084a7807343a787a352735371a341403175a1a471 3 7 (47287139656823) box27686_20_gram1251 box27686_20_gram1252
private theorem box27686_20_gram1250_checked : box27686_20_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1249_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1250_run box27686_20_gram1250_left_eq box27686_20_gram1250_right_eq box27686_20_gram1251_checked box27686_20_gram1252_checked

private def box27686_20_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1249_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b898b661a5819398738273914396719741a621862176219740914086b943a761a587a381939873a2738273914396719741a34190314031a62176219740914043a761a587a3a2739143769296719741a3414031a62143a761a592a3a341a62192a0a94061a5a621984043a761a58493a2738073a65376539143904363525371a051a34150414031984084a743a7a67587a380a35273a07387a175a1a471a341))).map Grid.toRows)
private def box27686_20_gram1253_run0 : Option (Grid 12) := box27686_20_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1253_run0_eq : (box27686_20_gram1249_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b898b661a5819398738273914396719741a621862176219740914086b943a761a587a381939873a2738273914396719741a34190314031a62176219740914043a761a587a3a2739143769296719741a3414031a62143a761a592a3a341a62192a0a94061a5a621984043a761a58493a2738073a65376539143904363525371a051a34150414031984084a743a7a67587a380a35273a07387a175a1a471a341)) = box27686_20_gram1253_run0 := by decide +kernel

private def box27686_20_gram1253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1253_run0.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b898b661a5819398738273914396719741a621862176219740914086b943a761a587a381939873a2738273914396719741a34190314031a62176219740914043a761a587a3a2739143769296719741a3414031a62143a761a592a3a341a621))).map Grid.toRows)
private def box27686_20_gram1253_run32 : Option (Grid 12) := box27686_20_gram1253_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1253_run32_eq : (box27686_20_gram1253_run0.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b898b661a5819398738273914396719741a621862176219740914086b943a761a587a381939873a2738273914396719741a34190314031a62176219740914043a761a587a3a2739143769296719741a3414031a62143a761a592a3a341a621)) = box27686_20_gram1253_run32 := by decide +kernel

private def box27686_20_gram1253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1253_run32.bind (run row27686Orientation.signs 22 0x96b898b696718621762186b996b898b661a5819398738273914396719741a621862176219740914086b943a7))).map Grid.toRows)
private def box27686_20_gram1253_run64 : Option (Grid 12) := box27686_20_gram1253_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1253_run64_eq : (box27686_20_gram1253_run32.bind (run row27686Orientation.signs 22 0x96b898b696718621762186b996b898b661a5819398738273914396719741a621862176219740914086b943a7)) = box27686_20_gram1253_run64 := by decide +kernel

private theorem box27686_20_gram1253_run : box27686_20_gram1249_right.bind (run row27686Orientation.signs 86 0x96b898b696718621762186b996b898b661a5819398738273914396719741a621862176219740914086b943a761a587a381939873a2738273914396719741a34190314031a62176219740914043a761a587a3a2739143769296719741a3414031a62143a761a592a3a341a62192a0a94061a5a621984043a761a58493a2738073a65376539143904363525371a051a34150414031984084a743a7a67587a380a35273a07387a175a1a471a341) = box27686_20_gram1253_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x96b898b696718621762186b996b898b661a5819398738273914396719741a621862176219740914086b943a761a587a381939873a2738273914396719741a34190314031a62176219740914043a761a587a3a2739143769296719741a3414031a62143a761a592a3a341a62192a0a94061a5a621984043a761a58493a2738073a65376539143904363525371a051a34150414031984084a743a7a67587a380a35273a07387a175a1a471a341 box27686_20_gram1253_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x96b898b696718621762186b996b898b661a5819398738273914396719741a621862176219740914086b943a761a587a381939873a2738273914396719741a34190314031a62176219740914043a761a587a3a2739143769296719741a3414031a62143a761a592a3a341a621 box27686_20_gram1253_run32_eq (box27686_20_gram1253_run64_eq))

def box27686_20_gram1253 : Tree 12 := .close 86 0x96b898b696718621762186b996b898b661a5819398738273914396719741a621862176219740914086b943a761a587a381939873a2738273914396719741a34190314031a62176219740914043a761a587a3a2739143769296719741a3414031a62143a761a592a3a341a62192a0a94061a5a621984043a761a58493a2738073a65376539143904363525371a051a34150414031984084a743a7a67587a380a35273a07387a175a1a471a341
private theorem box27686_20_gram1253_checked : box27686_20_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1249_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1253_run (by decide +kernel)

def box27686_20_gram1249 : Tree 12 := .split 7 0x217363725371327075a143717031 1 10 (150397822255976) box27686_20_gram1250 box27686_20_gram1253
private theorem box27686_20_gram1249_checked : box27686_20_gram1249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1243_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1249_run box27686_20_gram1249_left_eq box27686_20_gram1249_right_eq box27686_20_gram1250_checked box27686_20_gram1253_checked

def box27686_20_gram1243 : Tree 12 := .split 2 0x92303270 1 7 (-81674856769581) box27686_20_gram1244 box27686_20_gram1249
theorem box27686_20_gram1243_checked : box27686_20_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1242_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1243_run box27686_20_gram1243_left_eq box27686_20_gram1243_right_eq box27686_20_gram1244_checked box27686_20_gram1249_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
