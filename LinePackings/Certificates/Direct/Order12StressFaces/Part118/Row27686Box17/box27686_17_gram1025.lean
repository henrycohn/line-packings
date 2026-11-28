module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1009_right.bind (run row27686Orientation.signs 2 0x75a1a341))).map Grid.toRows)
private def box27686_17_gram1025_run0 : Option (Grid 12) := box27686_17_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1025_run0_eq : (box27686_17_gram1009_right.bind (run row27686Orientation.signs 2 0x75a1a341)) = box27686_17_gram1025_run0 := by decide +kernel

private theorem box27686_17_gram1025_run : box27686_17_gram1009_right.bind (run row27686Orientation.signs 2 0x75a1a341) = box27686_17_gram1025_run0 :=
  box27686_17_gram1025_run0_eq

private def box27686_17_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1025_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram1025_left : Option (Grid 12) := box27686_17_gram1025_leftRows.map Grid.ofRows
private theorem box27686_17_gram1025_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1025_run0 0 0 3 7 (28264891903790) false = box27686_17_gram1025_left := by decide +kernel

private def box27686_17_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1025_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram1025_right : Option (Grid 12) := box27686_17_gram1025_rightRows.map Grid.ofRows
private theorem box27686_17_gram1025_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1025_run0 0 0 3 7 (28264891903790) true = box27686_17_gram1025_right := by decide +kernel

private def box27686_17_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1025_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_17_gram1026_run0 : Option (Grid 12) := box27686_17_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1026_run0_eq : (box27686_17_gram1025_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_17_gram1026_run0 := by decide +kernel

private theorem box27686_17_gram1026_run : box27686_17_gram1025_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_17_gram1026_run0 :=
  box27686_17_gram1026_run0_eq

private def box27686_17_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1026_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1026_left : Option (Grid 12) := box27686_17_gram1026_leftRows.map Grid.ofRows
private theorem box27686_17_gram1026_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1026_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram1026_left := by decide +kernel

private def box27686_17_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1026_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1026_right : Option (Grid 12) := box27686_17_gram1026_rightRows.map Grid.ofRows
private theorem box27686_17_gram1026_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1026_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram1026_right := by decide +kernel

private def box27686_17_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1026_left.bind (run row27686Orientation.signs 21 0x849398408493807384a787a35073a34197315031403132709853954391438571a4715471537143717031))).map Grid.toRows)
private def box27686_17_gram1027_run0 : Option (Grid 12) := box27686_17_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1027_run0_eq : (box27686_17_gram1026_left.bind (run row27686Orientation.signs 21 0x849398408493807384a787a35073a34197315031403132709853954391438571a4715471537143717031)) = box27686_17_gram1027_run0 := by decide +kernel

private theorem box27686_17_gram1027_run : box27686_17_gram1026_left.bind (run row27686Orientation.signs 21 0x849398408493807384a787a35073a34197315031403132709853954391438571a4715471537143717031) = box27686_17_gram1027_run0 :=
  box27686_17_gram1027_run0_eq

private def box27686_17_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1027_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1027_left : Option (Grid 12) := box27686_17_gram1027_leftRows.map Grid.ofRows
private theorem box27686_17_gram1027_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1027_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1027_left := by decide +kernel

private def box27686_17_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1027_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1027_right : Option (Grid 12) := box27686_17_gram1027_rightRows.map Grid.ofRows
private theorem box27686_17_gram1027_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1027_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1027_right := by decide +kernel

private def box27686_17_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1027_left.bind (run row27686Orientation.signs 11 0xa9409840a9838471a3419840974084a775a1a471a051))).map Grid.toRows)
private def box27686_17_gram1028_run0 : Option (Grid 12) := box27686_17_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1028_run0_eq : (box27686_17_gram1027_left.bind (run row27686Orientation.signs 11 0xa9409840a9838471a3419840974084a775a1a471a051)) = box27686_17_gram1028_run0 := by decide +kernel

private theorem box27686_17_gram1028_run : box27686_17_gram1027_left.bind (run row27686Orientation.signs 11 0xa9409840a9838471a3419840974084a775a1a471a051) = box27686_17_gram1028_run0 :=
  box27686_17_gram1028_run0_eq

private def box27686_17_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1028_run0 0 0 3 7 (22303294757219) false).map Grid.toRows)
private def box27686_17_gram1028_left : Option (Grid 12) := box27686_17_gram1028_leftRows.map Grid.ofRows
private theorem box27686_17_gram1028_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1028_run0 0 0 3 7 (22303294757219) false = box27686_17_gram1028_left := by decide +kernel

private def box27686_17_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1028_run0 0 0 3 7 (22303294757219) true).map Grid.toRows)
private def box27686_17_gram1028_right : Option (Grid 12) := box27686_17_gram1028_rightRows.map Grid.ofRows
private theorem box27686_17_gram1028_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1028_run0 0 0 3 7 (22303294757219) true = box27686_17_gram1028_right := by decide +kernel

private def box27686_17_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1028_left.bind (run row27686Orientation.signs 32 0x86919671976186217621914086b996b896a561a598739573827381739671a621862161a587a390a38793a273827381732173a653769296726352a341403192a03270a940974097a387a392a38793a983a2735273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram1029_run0 : Option (Grid 12) := box27686_17_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1029_run0_eq : (box27686_17_gram1028_left.bind (run row27686Orientation.signs 32 0x86919671976186217621914086b996b896a561a598739573827381739671a621862161a587a390a38793a273827381732173a653769296726352a341403192a03270a940974097a387a392a38793a983a2735273a07391436372a3715371437170313270)) = box27686_17_gram1029_run0 := by decide +kernel

private def box27686_17_gram1029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1029_run0.bind (run row27686Orientation.signs 18 0x86919671976186217621914086b996b896a561a598739573827381739671a621862161a5))).map Grid.toRows)
private def box27686_17_gram1029_run32 : Option (Grid 12) := box27686_17_gram1029_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1029_run32_eq : (box27686_17_gram1029_run0.bind (run row27686Orientation.signs 18 0x86919671976186217621914086b996b896a561a598739573827381739671a621862161a5)) = box27686_17_gram1029_run32 := by decide +kernel

private theorem box27686_17_gram1029_run : box27686_17_gram1028_left.bind (run row27686Orientation.signs 50 0x86919671976186217621914086b996b896a561a598739573827381739671a621862161a587a390a38793a273827381732173a653769296726352a341403192a03270a940974097a387a392a38793a983a2735273a07391436372a3715371437170313270) = box27686_17_gram1029_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86919671976186217621914086b996b896a561a598739573827381739671a621862161a587a390a38793a273827381732173a653769296726352a341403192a03270a940974097a387a392a38793a983a2735273a07391436372a3715371437170313270 box27686_17_gram1029_run0_eq (box27686_17_gram1029_run32_eq)

def box27686_17_gram1029 : Tree 12 := .close 50 0x86919671976186217621914086b996b896a561a598739573827381739671a621862161a587a390a38793a273827381732173a653769296726352a341403192a03270a940974097a387a392a38793a983a2735273a07391436372a3715371437170313270
private theorem box27686_17_gram1029_checked : box27686_17_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1028_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1029_run (by decide +kernel)

private def box27686_17_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1028_right.bind (run row27686Orientation.signs 32 0x862186b996b896a561a5987396719571a6218621a9409740914061a590a3a273827381732173a65376926352403192a0327097a387a392a38793a983a2735273a07391436372a371537143717031))).map Grid.toRows)
private def box27686_17_gram1030_run0 : Option (Grid 12) := box27686_17_gram1030_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1030_run0_eq : (box27686_17_gram1028_right.bind (run row27686Orientation.signs 32 0x862186b996b896a561a5987396719571a6218621a9409740914061a590a3a273827381732173a65376926352403192a0327097a387a392a38793a983a2735273a07391436372a371537143717031)) = box27686_17_gram1030_run0 := by decide +kernel

private def box27686_17_gram1030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1030_run0.bind (run row27686Orientation.signs 7 0x862186b996b896a561a598739671))).map Grid.toRows)
private def box27686_17_gram1030_run32 : Option (Grid 12) := box27686_17_gram1030_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1030_run32_eq : (box27686_17_gram1030_run0.bind (run row27686Orientation.signs 7 0x862186b996b896a561a598739671)) = box27686_17_gram1030_run32 := by decide +kernel

private theorem box27686_17_gram1030_run : box27686_17_gram1028_right.bind (run row27686Orientation.signs 39 0x862186b996b896a561a5987396719571a6218621a9409740914061a590a3a273827381732173a65376926352403192a0327097a387a392a38793a983a2735273a07391436372a371537143717031) = box27686_17_gram1030_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x862186b996b896a561a5987396719571a6218621a9409740914061a590a3a273827381732173a65376926352403192a0327097a387a392a38793a983a2735273a07391436372a371537143717031 box27686_17_gram1030_run0_eq (box27686_17_gram1030_run32_eq)

def box27686_17_gram1030 : Tree 12 := .close 39 0x862186b996b896a561a5987396719571a6218621a9409740914061a590a3a273827381732173a65376926352403192a0327097a387a392a38793a983a2735273a07391436372a371537143717031
private theorem box27686_17_gram1030_checked : box27686_17_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1028_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1030_run (by decide +kernel)

def box27686_17_gram1028 : Tree 12 := .split 11 0xa9409840a9838471a3419840974084a775a1a471a051 3 7 (22303294757219) box27686_17_gram1029 box27686_17_gram1030
private theorem box27686_17_gram1028_checked : box27686_17_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1027_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1028_run box27686_17_gram1028_left_eq box27686_17_gram1028_right_eq box27686_17_gram1029_checked box27686_17_gram1030_checked

private def box27686_17_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1027_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a651a6218621762186b961a598738273217382a19671a651a62132a09740914061a590a3a273217376a2a62132a0a94061a590a3a2732173a653635232a0a94090a3a2736372a051503132a0a94087a390a3a2735273a0735371a341a940984084a7a67587a3a073807387a175a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1031_run0 : Option (Grid 12) := box27686_17_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1031_run0_eq : (box27686_17_gram1027_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a651a6218621762186b961a598738273217382a19671a651a62132a09740914061a590a3a273217376a2a62132a0a94061a590a3a2732173a653635232a0a94090a3a2736372a051503132a0a94087a390a3a2735273a0735371a341a940984084a7a67587a3a073807387a175a1a471a051a341)) = box27686_17_gram1031_run0 := by decide +kernel

private def box27686_17_gram1031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1031_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a651a6218621762186b961a598738273217382a19671a651a62132a09740914061a590a3a273217376a2a62132a0a94061a590a3))).map Grid.toRows)
private def box27686_17_gram1031_run32 : Option (Grid 12) := box27686_17_gram1031_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1031_run32_eq : (box27686_17_gram1031_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a651a6218621762186b961a598738273217382a19671a651a62132a09740914061a590a3a273217376a2a62132a0a94061a590a3)) = box27686_17_gram1031_run32 := by decide +kernel

private def box27686_17_gram1031_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1031_run32.bind (run row27686Orientation.signs 2 0x86918621))).map Grid.toRows)
private def box27686_17_gram1031_run64 : Option (Grid 12) := box27686_17_gram1031_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1031_run64_eq : (box27686_17_gram1031_run32.bind (run row27686Orientation.signs 2 0x86918621)) = box27686_17_gram1031_run64 := by decide +kernel

private theorem box27686_17_gram1031_run : box27686_17_gram1027_right.bind (run row27686Orientation.signs 66 0x8691862186b996b898b661a596718261a651a6218621762186b961a598738273217382a19671a651a62132a09740914061a590a3a273217376a2a62132a0a94061a590a3a2732173a653635232a0a94090a3a2736372a051503132a0a94087a390a3a2735273a0735371a341a940984084a7a67587a3a073807387a175a1a471a051a341) = box27686_17_gram1031_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x8691862186b996b898b661a596718261a651a6218621762186b961a598738273217382a19671a651a62132a09740914061a590a3a273217376a2a62132a0a94061a590a3a2732173a653635232a0a94090a3a2736372a051503132a0a94087a390a3a2735273a0735371a341a940984084a7a67587a3a073807387a175a1a471a051a341 box27686_17_gram1031_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x8691862186b996b898b661a596718261a651a6218621762186b961a598738273217382a19671a651a62132a09740914061a590a3a273217376a2a62132a0a94061a590a3 box27686_17_gram1031_run32_eq (box27686_17_gram1031_run64_eq))

def box27686_17_gram1031 : Tree 12 := .close 66 0x8691862186b996b898b661a596718261a651a6218621762186b961a598738273217382a19671a651a62132a09740914061a590a3a273217376a2a62132a0a94061a590a3a2732173a653635232a0a94090a3a2736372a051503132a0a94087a390a3a2735273a0735371a341a940984084a7a67587a3a073807387a175a1a471a051a341
private theorem box27686_17_gram1031_checked : box27686_17_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1027_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1031_run (by decide +kernel)

def box27686_17_gram1027 : Tree 12 := .split 21 0x849398408493807384a787a35073a34197315031403132709853954391438571a4715471537143717031 1 10 (149506922515527) box27686_17_gram1028 box27686_17_gram1031
private theorem box27686_17_gram1027_checked : box27686_17_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1026_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1027_run box27686_17_gram1027_left_eq box27686_17_gram1027_right_eq box27686_17_gram1028_checked box27686_17_gram1031_checked

private def box27686_17_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1026_right.bind (run row27686Orientation.signs 22 0x61a5a65363525041632060525471a2735273217350735371a341503140313270914375a1a471537143717031))).map Grid.toRows)
private def box27686_17_gram1032_run0 : Option (Grid 12) := box27686_17_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1032_run0_eq : (box27686_17_gram1026_right.bind (run row27686Orientation.signs 22 0x61a5a65363525041632060525471a2735273217350735371a341503140313270914375a1a471537143717031)) = box27686_17_gram1032_run0 := by decide +kernel

private theorem box27686_17_gram1032_run : box27686_17_gram1026_right.bind (run row27686Orientation.signs 22 0x61a5a65363525041632060525471a2735273217350735371a341503140313270914375a1a471537143717031) = box27686_17_gram1032_run0 :=
  box27686_17_gram1032_run0_eq

private def box27686_17_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1032_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1032_left : Option (Grid 12) := box27686_17_gram1032_leftRows.map Grid.ofRows
private theorem box27686_17_gram1032_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1032_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1032_left := by decide +kernel

private def box27686_17_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1032_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1032_right : Option (Grid 12) := box27686_17_gram1032_rightRows.map Grid.ofRows
private theorem box27686_17_gram1032_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1032_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1032_right := by decide +kernel

private def box27686_17_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1032_left.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b686b996b898b661a59671a62186217621984086b998b661a590a382732173967182619741a6218621762132a0a94098409740914086b961a590a38493a2738273217382a196719741a621762132a0a94098409740914061a590a38493a2732173807376a28471a0515031a62132a0a940984061a587a390a38493a273217384715371a341a62132a0a940984084a761a5a273a073807387a175a1a471a371a051a341a621))).map Grid.toRows)
private def box27686_17_gram1033_run0 : Option (Grid 12) := box27686_17_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1033_run0_eq : (box27686_17_gram1032_left.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b686b996b898b661a59671a62186217621984086b998b661a590a382732173967182619741a6218621762132a0a94098409740914086b961a590a38493a2738273217382a196719741a621762132a0a94098409740914061a590a38493a2732173807376a28471a0515031a62132a0a940984061a587a390a38493a273217384715371a341a62132a0a940984084a761a5a273a073807387a175a1a471a371a051a341a621)) = box27686_17_gram1033_run0 := by decide +kernel

private def box27686_17_gram1033_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1033_run0.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b686b996b898b661a59671a62186217621984086b998b661a590a382732173967182619741a6218621762132a0a94098409740914086b961a590a38493a2738273217382a196719741a621762132a0a94098409740914061a590a38493a2732173807376a2))).map Grid.toRows)
private def box27686_17_gram1033_run32 : Option (Grid 12) := box27686_17_gram1033_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1033_run32_eq : (box27686_17_gram1033_run0.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b686b996b898b661a59671a62186217621984086b998b661a590a382732173967182619741a6218621762132a0a94098409740914086b961a590a38493a2738273217382a196719741a621762132a0a94098409740914061a590a38493a2732173807376a2)) = box27686_17_gram1033_run32 := by decide +kernel

private def box27686_17_gram1033_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1033_run32.bind (run row27686Orientation.signs 24 0x86919681986186b996b898b686b996b898b661a59671a62186217621984086b998b661a590a382732173967182619741))).map Grid.toRows)
private def box27686_17_gram1033_run64 : Option (Grid 12) := box27686_17_gram1033_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1033_run64_eq : (box27686_17_gram1033_run32.bind (run row27686Orientation.signs 24 0x86919681986186b996b898b686b996b898b661a59671a62186217621984086b998b661a590a382732173967182619741)) = box27686_17_gram1033_run64 := by decide +kernel

private theorem box27686_17_gram1033_run : box27686_17_gram1032_left.bind (run row27686Orientation.signs 88 0x86919681986186b996b898b686b996b898b661a59671a62186217621984086b998b661a590a382732173967182619741a6218621762132a0a94098409740914086b961a590a38493a2738273217382a196719741a621762132a0a94098409740914061a590a38493a2732173807376a28471a0515031a62132a0a940984061a587a390a38493a273217384715371a341a62132a0a940984084a761a5a273a073807387a175a1a471a371a051a341a621) = box27686_17_gram1033_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x86919681986186b996b898b686b996b898b661a59671a62186217621984086b998b661a590a382732173967182619741a6218621762132a0a94098409740914086b961a590a38493a2738273217382a196719741a621762132a0a94098409740914061a590a38493a2732173807376a28471a0515031a62132a0a940984061a587a390a38493a273217384715371a341a62132a0a940984084a761a5a273a073807387a175a1a471a371a051a341a621 box27686_17_gram1033_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x86919681986186b996b898b686b996b898b661a59671a62186217621984086b998b661a590a382732173967182619741a6218621762132a0a94098409740914086b961a590a38493a2738273217382a196719741a621762132a0a94098409740914061a590a38493a2732173807376a2 box27686_17_gram1033_run32_eq (box27686_17_gram1033_run64_eq))

def box27686_17_gram1033 : Tree 12 := .close 88 0x86919681986186b996b898b686b996b898b661a59671a62186217621984086b998b661a590a382732173967182619741a6218621762132a0a94098409740914086b961a590a38493a2738273217382a196719741a621762132a0a94098409740914061a590a38493a2732173807376a28471a0515031a62132a0a940984061a587a390a38493a273217384715371a341a62132a0a940984084a761a5a273a073807387a175a1a471a371a051a341a621
private theorem box27686_17_gram1033_checked : box27686_17_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1032_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1033_run (by decide +kernel)

private def box27686_17_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1032_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740914086b961a5a67575a390a380a384939873827321738073914382a19671a051a34150314031a621762132a0a94098409740914043a761a597a387a390a38493a27321738073914376a284715371a051a34150414031a62132a0a940984084a743a761a5a67587a380a3a273a07375a154a1a471a051a341a621))).map Grid.toRows)
private def box27686_17_gram1034_run0 : Option (Grid 12) := box27686_17_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1034_run0_eq : (box27686_17_gram1032_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740914086b961a5a67575a390a380a384939873827321738073914382a19671a051a34150314031a621762132a0a94098409740914043a761a597a387a390a38493a27321738073914376a284715371a051a34150414031a62132a0a940984084a743a761a5a67587a380a3a273a07375a154a1a471a051a341a621)) = box27686_17_gram1034_run0 := by decide +kernel

private def box27686_17_gram1034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1034_run0.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740914086b961a5a67575a390a380a384939873827321738073914382a19671a051a34150314031a621762132a0a94098409740914043a761a597a3))).map Grid.toRows)
private def box27686_17_gram1034_run32 : Option (Grid 12) := box27686_17_gram1034_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1034_run32_eq : (box27686_17_gram1034_run0.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740914086b961a5a67575a390a380a384939873827321738073914382a19671a051a34150314031a621762132a0a94098409740914043a761a597a3)) = box27686_17_gram1034_run32 := by decide +kernel

private def box27686_17_gram1034_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1034_run32.bind (run row27686Orientation.signs 4 0x96b898b696718621))).map Grid.toRows)
private def box27686_17_gram1034_run64 : Option (Grid 12) := box27686_17_gram1034_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1034_run64_eq : (box27686_17_gram1034_run32.bind (run row27686Orientation.signs 4 0x96b898b696718621)) = box27686_17_gram1034_run64 := by decide +kernel

private theorem box27686_17_gram1034_run : box27686_17_gram1032_right.bind (run row27686Orientation.signs 68 0x96b898b696718621762198409740914086b961a5a67575a390a380a384939873827321738073914382a19671a051a34150314031a621762132a0a94098409740914043a761a597a387a390a38493a27321738073914376a284715371a051a34150414031a62132a0a940984084a743a761a5a67587a380a3a273a07375a154a1a471a051a341a621) = box27686_17_gram1034_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x96b898b696718621762198409740914086b961a5a67575a390a380a384939873827321738073914382a19671a051a34150314031a621762132a0a94098409740914043a761a597a387a390a38493a27321738073914376a284715371a051a34150414031a62132a0a940984084a743a761a5a67587a380a3a273a07375a154a1a471a051a341a621 box27686_17_gram1034_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x96b898b696718621762198409740914086b961a5a67575a390a380a384939873827321738073914382a19671a051a34150314031a621762132a0a94098409740914043a761a597a3 box27686_17_gram1034_run32_eq (box27686_17_gram1034_run64_eq))

def box27686_17_gram1034 : Tree 12 := .close 68 0x96b898b696718621762198409740914086b961a5a67575a390a380a384939873827321738073914382a19671a051a34150314031a621762132a0a94098409740914043a761a597a387a390a38493a27321738073914376a284715371a051a34150414031a62132a0a940984084a743a761a5a67587a380a3a273a07375a154a1a471a051a341a621
private theorem box27686_17_gram1034_checked : box27686_17_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1032_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1034_run (by decide +kernel)

def box27686_17_gram1032 : Tree 12 := .split 22 0x61a5a65363525041632060525471a2735273217350735371a341503140313270914375a1a471537143717031 1 10 (149506922515527) box27686_17_gram1033 box27686_17_gram1034
private theorem box27686_17_gram1032_checked : box27686_17_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1026_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1032_run box27686_17_gram1032_left_eq box27686_17_gram1032_right_eq box27686_17_gram1033_checked box27686_17_gram1034_checked

def box27686_17_gram1026 : Tree 12 := .split 1 0x87a3 1 7 (-80379861973071) box27686_17_gram1027 box27686_17_gram1032
private theorem box27686_17_gram1026_checked : box27686_17_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1025_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1026_run box27686_17_gram1026_left_eq box27686_17_gram1026_right_eq box27686_17_gram1027_checked box27686_17_gram1032_checked

private def box27686_17_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1025_right.bind (run row27686Orientation.signs 3 0x87a391434371))).map Grid.toRows)
private def box27686_17_gram1035_run0 : Option (Grid 12) := box27686_17_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1035_run0_eq : (box27686_17_gram1025_right.bind (run row27686Orientation.signs 3 0x87a391434371)) = box27686_17_gram1035_run0 := by decide +kernel

private theorem box27686_17_gram1035_run : box27686_17_gram1025_right.bind (run row27686Orientation.signs 3 0x87a391434371) = box27686_17_gram1035_run0 :=
  box27686_17_gram1035_run0_eq

private def box27686_17_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1035_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1035_left : Option (Grid 12) := box27686_17_gram1035_leftRows.map Grid.ofRows
private theorem box27686_17_gram1035_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1035_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram1035_left := by decide +kernel

private def box27686_17_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1035_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1035_right : Option (Grid 12) := box27686_17_gram1035_rightRows.map Grid.ofRows
private theorem box27686_17_gram1035_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1035_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram1035_right := by decide +kernel

private def box27686_17_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1035_left.bind (run row27686Orientation.signs 21 0x98408073847184a787939840974084a787a38493a341403132709810807350739143a471437197317031))).map Grid.toRows)
private def box27686_17_gram1036_run0 : Option (Grid 12) := box27686_17_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1036_run0_eq : (box27686_17_gram1035_left.bind (run row27686Orientation.signs 21 0x98408073847184a787939840974084a787a38493a341403132709810807350739143a471437197317031)) = box27686_17_gram1036_run0 := by decide +kernel

private theorem box27686_17_gram1036_run : box27686_17_gram1035_left.bind (run row27686Orientation.signs 21 0x98408073847184a787939840974084a787a38493a341403132709810807350739143a471437197317031) = box27686_17_gram1036_run0 :=
  box27686_17_gram1036_run0_eq

private def box27686_17_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1036_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1036_left : Option (Grid 12) := box27686_17_gram1036_leftRows.map Grid.ofRows
private theorem box27686_17_gram1036_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1036_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1036_left := by decide +kernel

private def box27686_17_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1036_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1036_right : Option (Grid 12) := box27686_17_gram1036_rightRows.map Grid.ofRows
private theorem box27686_17_gram1036_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1036_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1036_right := by decide +kernel

private def box27686_17_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1036_left.bind (run row27686Orientation.signs 7 0x87a3a341a940a07375a1a471a051))).map Grid.toRows)
private def box27686_17_gram1037_run0 : Option (Grid 12) := box27686_17_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1037_run0_eq : (box27686_17_gram1036_left.bind (run row27686Orientation.signs 7 0x87a3a341a940a07375a1a471a051)) = box27686_17_gram1037_run0 := by decide +kernel

private theorem box27686_17_gram1037_run : box27686_17_gram1036_left.bind (run row27686Orientation.signs 7 0x87a3a341a940a07375a1a471a051) = box27686_17_gram1037_run0 :=
  box27686_17_gram1037_run0_eq

private def box27686_17_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1037_run0 0 0 3 7 (34226489050360) false).map Grid.toRows)
private def box27686_17_gram1037_left : Option (Grid 12) := box27686_17_gram1037_leftRows.map Grid.ofRows
private theorem box27686_17_gram1037_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1037_run0 0 0 3 7 (34226489050360) false = box27686_17_gram1037_left := by decide +kernel

private def box27686_17_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1037_run0 0 0 3 7 (34226489050360) true).map Grid.toRows)
private def box27686_17_gram1037_right : Option (Grid 12) := box27686_17_gram1037_rightRows.map Grid.ofRows
private theorem box27686_17_gram1037_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1037_run0 0 0 3 7 (34226489050360) true = box27686_17_gram1037_right := by decide +kernel

private def box27686_17_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1037_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573b792b398b79492a3a98397839873a2735273a34192a03270a940974087a390a3a983a371537143717031))).map Grid.toRows)
private def box27686_17_gram1038_run0 : Option (Grid 12) := box27686_17_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1038_run0_eq : (box27686_17_gram1037_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573b792b398b79492a3a98397839873a2735273a34192a03270a940974087a390a3a983a371537143717031)) = box27686_17_gram1038_run0 := by decide +kernel

private theorem box27686_17_gram1038_run : box27686_17_gram1037_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573b792b398b79492a3a98397839873a2735273a34192a03270a940974087a390a3a983a371537143717031) = box27686_17_gram1038_run0 :=
  box27686_17_gram1038_run0_eq

def box27686_17_gram1038 : Tree 12 := .close 24 0x52b6b2a3b573b792b398b79492a3a98397839873a2735273a34192a03270a940974087a390a3a983a371537143717031
private theorem box27686_17_gram1038_checked : box27686_17_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1037_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1038_run (by decide +kernel)

private def box27686_17_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1037_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b7929740b398b26592a39873b573a2735273b792403192a03270a9409740b398b79497a387a392a390a3a9839873a273a073a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram1039_run0 : Option (Grid 12) := box27686_17_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1039_run0_eq : (box27686_17_gram1037_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b7929740b398b26592a39873b573a2735273b792403192a03270a9409740b398b79497a387a392a390a3a9839873a273a073a3715371437170313270)) = box27686_17_gram1039_run0 := by decide +kernel

private def box27686_17_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1039_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_17_gram1039_run32 : Option (Grid 12) := box27686_17_gram1039_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1039_run32_eq : (box27686_17_gram1039_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_17_gram1039_run32 := by decide +kernel

private theorem box27686_17_gram1039_run : box27686_17_gram1037_right.bind (run row27686Orientation.signs 33 0x52b6b2a3b573b7929740b398b26592a39873b573a2735273b792403192a03270a9409740b398b79497a387a392a390a3a9839873a273a073a3715371437170313270) = box27686_17_gram1039_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3b573b7929740b398b26592a39873b573a2735273b792403192a03270a9409740b398b79497a387a392a390a3a9839873a273a073a3715371437170313270 box27686_17_gram1039_run0_eq (box27686_17_gram1039_run32_eq)

def box27686_17_gram1039 : Tree 12 := .close 33 0x52b6b2a3b573b7929740b398b26592a39873b573a2735273b792403192a03270a9409740b398b79497a387a392a390a3a9839873a273a073a3715371437170313270
private theorem box27686_17_gram1039_checked : box27686_17_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1037_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1039_run (by decide +kernel)

def box27686_17_gram1037 : Tree 12 := .split 7 0x87a3a341a940a07375a1a471a051 3 7 (34226489050360) box27686_17_gram1038 box27686_17_gram1039
private theorem box27686_17_gram1037_checked : box27686_17_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1036_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1037_run box27686_17_gram1037_left_eq box27686_17_gram1037_right_eq box27686_17_gram1038_checked box27686_17_gram1039_checked

private def box27686_17_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1036_right.bind (run row27686Orientation.signs 32 0x9762769196719761926196b898b661a592a39671a651a6218621762192a0914086b961a582a390a3819398739671a621a9409740914061a590a376a2a621a94061a590a3a27382732173a653635232a0a27352739143a0515031403132a0a94043a787a3a27363725371a34132a0a675a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1040_run0 : Option (Grid 12) := box27686_17_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1040_run0_eq : (box27686_17_gram1036_right.bind (run row27686Orientation.signs 32 0x9762769196719761926196b898b661a592a39671a651a6218621762192a0914086b961a582a390a3819398739671a621a9409740914061a590a376a2a621a94061a590a3a27382732173a653635232a0a27352739143a0515031403132a0a94043a787a3a27363725371a34132a0a675a273a07375a1a471a051a341)) = box27686_17_gram1040_run0 := by decide +kernel

private def box27686_17_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1040_run0.bind (run row27686Orientation.signs 30 0x9762769196719761926196b898b661a592a39671a651a6218621762192a0914086b961a582a390a3819398739671a621a9409740914061a590a376a2))).map Grid.toRows)
private def box27686_17_gram1040_run32 : Option (Grid 12) := box27686_17_gram1040_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1040_run32_eq : (box27686_17_gram1040_run0.bind (run row27686Orientation.signs 30 0x9762769196719761926196b898b661a592a39671a651a6218621762192a0914086b961a582a390a3819398739671a621a9409740914061a590a376a2)) = box27686_17_gram1040_run32 := by decide +kernel

private theorem box27686_17_gram1040_run : box27686_17_gram1036_right.bind (run row27686Orientation.signs 62 0x9762769196719761926196b898b661a592a39671a651a6218621762192a0914086b961a582a390a3819398739671a621a9409740914061a590a376a2a621a94061a590a3a27382732173a653635232a0a27352739143a0515031403132a0a94043a787a3a27363725371a34132a0a675a273a07375a1a471a051a341) = box27686_17_gram1040_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x9762769196719761926196b898b661a592a39671a651a6218621762192a0914086b961a582a390a3819398739671a621a9409740914061a590a376a2a621a94061a590a3a27382732173a653635232a0a27352739143a0515031403132a0a94043a787a3a27363725371a34132a0a675a273a07375a1a471a051a341 box27686_17_gram1040_run0_eq (box27686_17_gram1040_run32_eq)

def box27686_17_gram1040 : Tree 12 := .close 62 0x9762769196719761926196b898b661a592a39671a651a6218621762192a0914086b961a582a390a3819398739671a621a9409740914061a590a376a2a621a94061a590a3a27382732173a653635232a0a27352739143a0515031403132a0a94043a787a3a27363725371a34132a0a675a273a07375a1a471a051a341
private theorem box27686_17_gram1040_checked : box27686_17_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1036_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1040_run (by decide +kernel)

def box27686_17_gram1036 : Tree 12 := .split 21 0x98408073847184a787939840974084a787a38493a341403132709810807350739143a471437197317031 1 10 (149506922515527) box27686_17_gram1037 box27686_17_gram1040
private theorem box27686_17_gram1036_checked : box27686_17_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1035_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1036_run box27686_17_gram1036_left_eq box27686_17_gram1036_right_eq box27686_17_gram1037_checked box27686_17_gram1040_checked

private def box27686_17_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1035_right.bind (run row27686Orientation.signs 15 0x21735073637253719741503140313270914375a1a4716371537143717031))).map Grid.toRows)
private def box27686_17_gram1041_run0 : Option (Grid 12) := box27686_17_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1041_run0_eq : (box27686_17_gram1035_right.bind (run row27686Orientation.signs 15 0x21735073637253719741503140313270914375a1a4716371537143717031)) = box27686_17_gram1041_run0 := by decide +kernel

private theorem box27686_17_gram1041_run : box27686_17_gram1035_right.bind (run row27686Orientation.signs 15 0x21735073637253719741503140313270914375a1a4716371537143717031) = box27686_17_gram1041_run0 :=
  box27686_17_gram1041_run0_eq

private def box27686_17_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1041_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1041_left : Option (Grid 12) := box27686_17_gram1041_leftRows.map Grid.ofRows
private theorem box27686_17_gram1041_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1041_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1041_left := by decide +kernel

private def box27686_17_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1041_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1041_right : Option (Grid 12) := box27686_17_gram1041_rightRows.map Grid.ofRows
private theorem box27686_17_gram1041_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1041_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1041_right := by decide +kernel

private def box27686_17_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1041_left.bind (run row27686Orientation.signs 32 0x632132a0213063b961a996b832a8a698b39898b661a5a693a9839873a273a382873296718261a9409740914086b996b898b690a3a98396718621632198409740914086b998b661a590a396718261a62186217621a9409840974086b961a590a39671a6217621a94098409740914061a590a3a62161a58493a9838273807376a28471a0515031a621984061a587a390a38493a2738073a653635284715371a3419731a940984084a787a35273a073807387a175a182a1a471a371a051a341))).map Grid.toRows)
private def box27686_17_gram1042_run0 : Option (Grid 12) := box27686_17_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1042_run0_eq : (box27686_17_gram1041_left.bind (run row27686Orientation.signs 32 0x632132a0213063b961a996b832a8a698b39898b661a5a693a9839873a273a382873296718261a9409740914086b996b898b690a3a98396718621632198409740914086b998b661a590a396718261a62186217621a9409840974086b961a590a39671a6217621a94098409740914061a590a3a62161a58493a9838273807376a28471a0515031a621984061a587a390a38493a2738073a653635284715371a3419731a940984084a787a35273a073807387a175a182a1a471a371a051a341)) = box27686_17_gram1042_run0 := by decide +kernel

private def box27686_17_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1042_run0.bind (run row27686Orientation.signs 32 0x632132a0213063b961a996b832a8a698b39898b661a5a693a9839873a273a382873296718261a9409740914086b996b898b690a3a98396718621632198409740914086b998b661a590a396718261a62186217621a9409840974086b961a590a39671a6217621a94098409740914061a590a3a62161a58493a98382738073))).map Grid.toRows)
private def box27686_17_gram1042_run32 : Option (Grid 12) := box27686_17_gram1042_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1042_run32_eq : (box27686_17_gram1042_run0.bind (run row27686Orientation.signs 32 0x632132a0213063b961a996b832a8a698b39898b661a5a693a9839873a273a382873296718261a9409740914086b996b898b690a3a98396718621632198409740914086b998b661a590a396718261a62186217621a9409840974086b961a590a39671a6217621a94098409740914061a590a3a62161a58493a98382738073)) = box27686_17_gram1042_run32 := by decide +kernel

private def box27686_17_gram1042_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1042_run32.bind (run row27686Orientation.signs 31 0x632132a0213063b961a996b832a8a698b39898b661a5a693a9839873a273a382873296718261a9409740914086b996b898b690a3a9839671862163219840))).map Grid.toRows)
private def box27686_17_gram1042_run64 : Option (Grid 12) := box27686_17_gram1042_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1042_run64_eq : (box27686_17_gram1042_run32.bind (run row27686Orientation.signs 31 0x632132a0213063b961a996b832a8a698b39898b661a5a693a9839873a273a382873296718261a9409740914086b996b898b690a3a9839671862163219840)) = box27686_17_gram1042_run64 := by decide +kernel

private theorem box27686_17_gram1042_run : box27686_17_gram1041_left.bind (run row27686Orientation.signs 95 0x632132a0213063b961a996b832a8a698b39898b661a5a693a9839873a273a382873296718261a9409740914086b996b898b690a3a98396718621632198409740914086b998b661a590a396718261a62186217621a9409840974086b961a590a39671a6217621a94098409740914061a590a3a62161a58493a9838273807376a28471a0515031a621984061a587a390a38493a2738073a653635284715371a3419731a940984084a787a35273a073807387a175a182a1a471a371a051a341) = box27686_17_gram1042_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x632132a0213063b961a996b832a8a698b39898b661a5a693a9839873a273a382873296718261a9409740914086b996b898b690a3a98396718621632198409740914086b998b661a590a396718261a62186217621a9409840974086b961a590a39671a6217621a94098409740914061a590a3a62161a58493a9838273807376a28471a0515031a621984061a587a390a38493a2738073a653635284715371a3419731a940984084a787a35273a073807387a175a182a1a471a371a051a341 box27686_17_gram1042_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x632132a0213063b961a996b832a8a698b39898b661a5a693a9839873a273a382873296718261a9409740914086b996b898b690a3a98396718621632198409740914086b998b661a590a396718261a62186217621a9409840974086b961a590a39671a6217621a94098409740914061a590a3a62161a58493a98382738073 box27686_17_gram1042_run32_eq (box27686_17_gram1042_run64_eq))

def box27686_17_gram1042 : Tree 12 := .close 95 0x632132a0213063b961a996b832a8a698b39898b661a5a693a9839873a273a382873296718261a9409740914086b996b898b690a3a98396718621632198409740914086b998b661a590a396718261a62186217621a9409840974086b961a590a39671a6217621a94098409740914061a590a3a62161a58493a9838273807376a28471a0515031a621984061a587a390a38493a2738073a653635284715371a3419731a940984084a787a35273a073807387a175a182a1a471a371a051a341
private theorem box27686_17_gram1042_checked : box27686_17_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1041_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1042_run (by decide +kernel)

private def box27686_17_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1041_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a651a6218621762186b961a596a39873827321739143635282a19671a62132a0a94098409740914043a761a590a38493a27352732173a65376539143635284715371a341403132a0a940984084a743a7a67587a380a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1043_run0 : Option (Grid 12) := box27686_17_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1043_run0_eq : (box27686_17_gram1041_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a651a6218621762186b961a596a39873827321739143635282a19671a62132a0a94098409740914043a761a590a38493a27352732173a65376539143635284715371a341403132a0a940984084a743a7a67587a380a3a2735273a07375a1a471a051a341)) = box27686_17_gram1043_run0 := by decide +kernel

private def box27686_17_gram1043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1043_run0.bind (run row27686Orientation.signs 24 0x869186b996b898b661a59671a651a6218621762186b961a596a39873827321739143635282a19671a62132a0a9409840))).map Grid.toRows)
private def box27686_17_gram1043_run32 : Option (Grid 12) := box27686_17_gram1043_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1043_run32_eq : (box27686_17_gram1043_run0.bind (run row27686Orientation.signs 24 0x869186b996b898b661a59671a651a6218621762186b961a596a39873827321739143635282a19671a62132a0a9409840)) = box27686_17_gram1043_run32 := by decide +kernel

private theorem box27686_17_gram1043_run : box27686_17_gram1041_right.bind (run row27686Orientation.signs 56 0x869186b996b898b661a59671a651a6218621762186b961a596a39873827321739143635282a19671a62132a0a94098409740914043a761a590a38493a27352732173a65376539143635284715371a341403132a0a940984084a743a7a67587a380a3a2735273a07375a1a471a051a341) = box27686_17_gram1043_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x869186b996b898b661a59671a651a6218621762186b961a596a39873827321739143635282a19671a62132a0a94098409740914043a761a590a38493a27352732173a65376539143635284715371a341403132a0a940984084a743a7a67587a380a3a2735273a07375a1a471a051a341 box27686_17_gram1043_run0_eq (box27686_17_gram1043_run32_eq)

def box27686_17_gram1043 : Tree 12 := .close 56 0x869186b996b898b661a59671a651a6218621762186b961a596a39873827321739143635282a19671a62132a0a94098409740914043a761a590a38493a27352732173a65376539143635284715371a341403132a0a940984084a743a7a67587a380a3a2735273a07375a1a471a051a341
private theorem box27686_17_gram1043_checked : box27686_17_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1041_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1043_run (by decide +kernel)

def box27686_17_gram1041 : Tree 12 := .split 15 0x21735073637253719741503140313270914375a1a4716371537143717031 1 10 (149506922515527) box27686_17_gram1042 box27686_17_gram1043
private theorem box27686_17_gram1041_checked : box27686_17_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1035_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1041_run box27686_17_gram1041_left_eq box27686_17_gram1041_right_eq box27686_17_gram1042_checked box27686_17_gram1043_checked

def box27686_17_gram1035 : Tree 12 := .split 3 0x87a391434371 1 7 (-80379861973071) box27686_17_gram1036 box27686_17_gram1041
private theorem box27686_17_gram1035_checked : box27686_17_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1025_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1035_run box27686_17_gram1035_left_eq box27686_17_gram1035_right_eq box27686_17_gram1036_checked box27686_17_gram1041_checked

def box27686_17_gram1025 : Tree 12 := .split 2 0x75a1a341 3 7 (28264891903790) box27686_17_gram1026 box27686_17_gram1035
theorem box27686_17_gram1025_checked : box27686_17_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1009_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1025_run box27686_17_gram1025_left_eq box27686_17_gram1025_right_eq box27686_17_gram1026_checked box27686_17_gram1035_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
