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
private theorem box27686_19_gram1190_run : box27686_19_gram1174_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1174_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1174_right

private def box27686_19_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1174_right 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram1190_left : Option (Grid 12) := box27686_19_gram1190_leftRows.map Grid.ofRows
private theorem box27686_19_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1174_right 0 0 3 7 (52854312531021) false = box27686_19_gram1190_left := by decide +kernel

private def box27686_19_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1174_right 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram1190_right : Option (Grid 12) := box27686_19_gram1190_rightRows.map Grid.ofRows
private theorem box27686_19_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1174_right 0 0 3 7 (52854312531021) true = box27686_19_gram1190_right := by decide +kernel

private def box27686_19_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1190_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_19_gram1191_run0 : Option (Grid 12) := box27686_19_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1191_run0_eq : (box27686_19_gram1190_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_19_gram1191_run0 := by decide +kernel

private theorem box27686_19_gram1191_run : box27686_19_gram1190_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_19_gram1191_run0 :=
  box27686_19_gram1191_run0_eq

private def box27686_19_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1191_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1191_left : Option (Grid 12) := box27686_19_gram1191_leftRows.map Grid.ofRows
private theorem box27686_19_gram1191_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1191_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram1191_left := by decide +kernel

private def box27686_19_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1191_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1191_right : Option (Grid 12) := box27686_19_gram1191_rightRows.map Grid.ofRows
private theorem box27686_19_gram1191_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1191_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram1191_right := by decide +kernel

private def box27686_19_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1191_left.bind (run row27686Orientation.signs 23 0x8493984084a787939840849380739840974084a787a38073a3414031327087a350739143a471a371437197317031))).map Grid.toRows)
private def box27686_19_gram1192_run0 : Option (Grid 12) := box27686_19_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1192_run0_eq : (box27686_19_gram1191_left.bind (run row27686Orientation.signs 23 0x8493984084a787939840849380739840974084a787a38073a3414031327087a350739143a471a371437197317031)) = box27686_19_gram1192_run0 := by decide +kernel

private theorem box27686_19_gram1192_run : box27686_19_gram1191_left.bind (run row27686Orientation.signs 23 0x8493984084a787939840849380739840974084a787a38073a3414031327087a350739143a471a371437197317031) = box27686_19_gram1192_run0 :=
  box27686_19_gram1192_run0_eq

private def box27686_19_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1192_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1192_left : Option (Grid 12) := box27686_19_gram1192_leftRows.map Grid.ofRows
private theorem box27686_19_gram1192_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1192_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1192_left := by decide +kernel

private def box27686_19_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1192_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1192_right : Option (Grid 12) := box27686_19_gram1192_rightRows.map Grid.ofRows
private theorem box27686_19_gram1192_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1192_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1192_right := by decide +kernel

private def box27686_19_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1192_left.bind (run row27686Orientation.signs 28 0x8741a940b39890a3819398738471a9409740914090a3a0515031a94087a390a3a9839873a0735371a341a94087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1193_run0 : Option (Grid 12) := box27686_19_gram1193_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1193_run0_eq : (box27686_19_gram1192_left.bind (run row27686Orientation.signs 28 0x8741a940b39890a3819398738471a9409740914090a3a0515031a94087a390a3a9839873a0735371a341a94087a3a07375a1a471a051a341)) = box27686_19_gram1193_run0 := by decide +kernel

private theorem box27686_19_gram1193_run : box27686_19_gram1192_left.bind (run row27686Orientation.signs 28 0x8741a940b39890a3819398738471a9409740914090a3a0515031a94087a390a3a9839873a0735371a341a94087a3a07375a1a471a051a341) = box27686_19_gram1193_run0 :=
  box27686_19_gram1193_run0_eq

private def box27686_19_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1193_run0 0 0 3 7 (46907084466528) false).map Grid.toRows)
private def box27686_19_gram1193_left : Option (Grid 12) := box27686_19_gram1193_leftRows.map Grid.ofRows
private theorem box27686_19_gram1193_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1193_run0 0 0 3 7 (46907084466528) false = box27686_19_gram1193_left := by decide +kernel

private def box27686_19_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1193_run0 0 0 3 7 (46907084466528) true).map Grid.toRows)
private def box27686_19_gram1193_right : Option (Grid 12) := box27686_19_gram1193_rightRows.map Grid.ofRows
private theorem box27686_19_gram1193_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1193_run0 0 0 3 7 (46907084466528) true = box27686_19_gram1193_right := by decide +kernel

private def box27686_19_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1193_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a2735273ba81b7813270b398b198b79498a397a3b1938193987391434371))).map Grid.toRows)
private def box27686_19_gram1194_run0 : Option (Grid 12) := box27686_19_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1194_run0_eq : (box27686_19_gram1193_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a2735273ba81b7813270b398b198b79498a397a3b1938193987391434371)) = box27686_19_gram1194_run0 := by decide +kernel

private theorem box27686_19_gram1194_run : box27686_19_gram1193_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a2735273ba81b7813270b398b198b79498a397a3b1938193987391434371) = box27686_19_gram1194_run0 :=
  box27686_19_gram1194_run0_eq

def box27686_19_gram1194 : Tree 12 := .close 18 0x52b6b2a3b573a2735273ba81b7813270b398b198b79498a397a3b1938193987391434371
private theorem box27686_19_gram1194_checked : box27686_19_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1193_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1194_run (by decide +kernel)

private def box27686_19_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1193_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b573a273b792ba81a62192a032a0a940b7409740b398b198b09861a5b26598a3b2a392a3a9839783b183b573a27352732173a6536352a34140313270a940b740b398b0988193b783b08398735273a0738073914363725371437170313270))).map Grid.toRows)
private def box27686_19_gram1195_run0 : Option (Grid 12) := box27686_19_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1195_run0_eq : (box27686_19_gram1193_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b573a273b792ba81a62192a032a0a940b7409740b398b198b09861a5b26598a3b2a392a3a9839783b183b573a27352732173a6536352a34140313270a940b740b398b0988193b783b08398735273a0738073914363725371437170313270)) = box27686_19_gram1195_run0 := by decide +kernel

private def box27686_19_gram1195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1195_run0.bind (run row27686Orientation.signs 20 0x21b6b1a561a5ba65b2a3b573a273b792ba81a62192a032a0a940b7409740b398b198b09861a5b265))).map Grid.toRows)
private def box27686_19_gram1195_run32 : Option (Grid 12) := box27686_19_gram1195_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1195_run32_eq : (box27686_19_gram1195_run0.bind (run row27686Orientation.signs 20 0x21b6b1a561a5ba65b2a3b573a273b792ba81a62192a032a0a940b7409740b398b198b09861a5b265)) = box27686_19_gram1195_run32 := by decide +kernel

private theorem box27686_19_gram1195_run : box27686_19_gram1193_right.bind (run row27686Orientation.signs 52 0x21b6b1a561a5ba65b2a3b573a273b792ba81a62192a032a0a940b7409740b398b198b09861a5b26598a3b2a392a3a9839783b183b573a27352732173a6536352a34140313270a940b740b398b0988193b783b08398735273a0738073914363725371437170313270) = box27686_19_gram1195_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x21b6b1a561a5ba65b2a3b573a273b792ba81a62192a032a0a940b7409740b398b198b09861a5b26598a3b2a392a3a9839783b183b573a27352732173a6536352a34140313270a940b740b398b0988193b783b08398735273a0738073914363725371437170313270 box27686_19_gram1195_run0_eq (box27686_19_gram1195_run32_eq)

def box27686_19_gram1195 : Tree 12 := .close 52 0x21b6b1a561a5ba65b2a3b573a273b792ba81a62192a032a0a940b7409740b398b198b09861a5b26598a3b2a392a3a9839783b183b573a27352732173a6536352a34140313270a940b740b398b0988193b783b08398735273a0738073914363725371437170313270
private theorem box27686_19_gram1195_checked : box27686_19_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1193_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1195_run (by decide +kernel)

def box27686_19_gram1193 : Tree 12 := .split 28 0x8741a940b39890a3819398738471a9409740914090a3a0515031a94087a390a3a9839873a0735371a341a94087a3a07375a1a471a051a341 3 7 (46907084466528) box27686_19_gram1194 box27686_19_gram1195
private theorem box27686_19_gram1193_checked : box27686_19_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1192_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1193_run box27686_19_gram1193_left_eq box27686_19_gram1193_right_eq box27686_19_gram1194_checked box27686_19_gram1195_checked

private def box27686_19_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1192_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a590a38193987382739671a621762132a0a9409740914061a590a3a273217376a2a62132a0a94061a5a2732173a65391436352a0515031403132a043a787a3a273527363725371a34132a0a675a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1196_run0 : Option (Grid 12) := box27686_19_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1196_run0_eq : (box27686_19_gram1192_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a590a38193987382739671a621762132a0a9409740914061a590a3a273217376a2a62132a0a94061a5a2732173a65391436352a0515031403132a043a787a3a273527363725371a34132a0a675a273a07375a1a471a051a341)) = box27686_19_gram1196_run0 := by decide +kernel

private def box27686_19_gram1196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1196_run0.bind (run row27686Orientation.signs 22 0x86b996b898b69873967186217621974086b961a590a38193987382739671a621762132a0a9409740914061a5))).map Grid.toRows)
private def box27686_19_gram1196_run32 : Option (Grid 12) := box27686_19_gram1196_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1196_run32_eq : (box27686_19_gram1196_run0.bind (run row27686Orientation.signs 22 0x86b996b898b69873967186217621974086b961a590a38193987382739671a621762132a0a9409740914061a5)) = box27686_19_gram1196_run32 := by decide +kernel

private theorem box27686_19_gram1196_run : box27686_19_gram1192_right.bind (run row27686Orientation.signs 54 0x86b996b898b69873967186217621974086b961a590a38193987382739671a621762132a0a9409740914061a590a3a273217376a2a62132a0a94061a5a2732173a65391436352a0515031403132a043a787a3a273527363725371a34132a0a675a273a07375a1a471a051a341) = box27686_19_gram1196_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b69873967186217621974086b961a590a38193987382739671a621762132a0a9409740914061a590a3a273217376a2a62132a0a94061a5a2732173a65391436352a0515031403132a043a787a3a273527363725371a34132a0a675a273a07375a1a471a051a341 box27686_19_gram1196_run0_eq (box27686_19_gram1196_run32_eq)

def box27686_19_gram1196 : Tree 12 := .close 54 0x86b996b898b69873967186217621974086b961a590a38193987382739671a621762132a0a9409740914061a590a3a273217376a2a62132a0a94061a5a2732173a65391436352a0515031403132a043a787a3a273527363725371a34132a0a675a273a07375a1a471a051a341
private theorem box27686_19_gram1196_checked : box27686_19_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1192_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1196_run (by decide +kernel)

def box27686_19_gram1192 : Tree 12 := .split 23 0x8493984084a787939840849380739840974084a787a38073a3414031327087a350739143a471a371437197317031 1 10 (150100704149380) box27686_19_gram1193 box27686_19_gram1196
private theorem box27686_19_gram1192_checked : box27686_19_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1191_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1192_run box27686_19_gram1192_left_eq box27686_19_gram1192_right_eq box27686_19_gram1193_checked box27686_19_gram1196_checked

private def box27686_19_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1191_right.bind (run row27686Orientation.signs 7 0x217363725371327075a143717031))).map Grid.toRows)
private def box27686_19_gram1197_run0 : Option (Grid 12) := box27686_19_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1197_run0_eq : (box27686_19_gram1191_right.bind (run row27686Orientation.signs 7 0x217363725371327075a143717031)) = box27686_19_gram1197_run0 := by decide +kernel

private theorem box27686_19_gram1197_run : box27686_19_gram1191_right.bind (run row27686Orientation.signs 7 0x217363725371327075a143717031) = box27686_19_gram1197_run0 :=
  box27686_19_gram1197_run0_eq

private def box27686_19_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1197_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1197_left : Option (Grid 12) := box27686_19_gram1197_leftRows.map Grid.ofRows
private theorem box27686_19_gram1197_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1197_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1197_left := by decide +kernel

private def box27686_19_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1197_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1197_right : Option (Grid 12) := box27686_19_gram1197_rightRows.map Grid.ofRows
private theorem box27686_19_gram1197_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1197_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1197_right := by decide +kernel

private def box27686_19_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1197_left.bind (run row27686Orientation.signs 12 0x9741a3419840914084a7527353714031807387a175a1a471))).map Grid.toRows)
private def box27686_19_gram1198_run0 : Option (Grid 12) := box27686_19_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1198_run0_eq : (box27686_19_gram1197_left.bind (run row27686Orientation.signs 12 0x9741a3419840914084a7527353714031807387a175a1a471)) = box27686_19_gram1198_run0 := by decide +kernel

private theorem box27686_19_gram1198_run : box27686_19_gram1197_left.bind (run row27686Orientation.signs 12 0x9741a3419840914084a7527353714031807387a175a1a471) = box27686_19_gram1198_run0 :=
  box27686_19_gram1198_run0_eq

private def box27686_19_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1198_run0 0 0 3 7 (46907084466528) false).map Grid.toRows)
private def box27686_19_gram1198_left : Option (Grid 12) := box27686_19_gram1198_leftRows.map Grid.ofRows
private theorem box27686_19_gram1198_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1198_run0 0 0 3 7 (46907084466528) false = box27686_19_gram1198_left := by decide +kernel

private def box27686_19_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1198_run0 0 0 3 7 (46907084466528) true).map Grid.toRows)
private def box27686_19_gram1198_right : Option (Grid 12) := box27686_19_gram1198_rightRows.map Grid.ofRows
private theorem box27686_19_gram1198_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1198_run0 0 0 3 7 (46907084466528) true = box27686_19_gram1198_right := by decide +kernel

private def box27686_19_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1198_left.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996a561a5819398738273967195714031a621914043a761a587a3a2732173a341a6213270a9409840974084a761a587a380a38493a2732173a0738073a6537653914390436352a37153714371973170313270))).map Grid.toRows)
private def box27686_19_gram1199_run0 : Option (Grid 12) := box27686_19_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1199_run0_eq : (box27686_19_gram1198_left.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996a561a5819398738273967195714031a621914043a761a587a3a2732173a341a6213270a9409840974084a761a587a380a38493a2732173a0738073a6537653914390436352a37153714371973170313270)) = box27686_19_gram1199_run0 := by decide +kernel

private def box27686_19_gram1199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1199_run0.bind (run row27686Orientation.signs 16 0x98b69873967186217621974086b996a561a5819398738273967195714031a621))).map Grid.toRows)
private def box27686_19_gram1199_run32 : Option (Grid 12) := box27686_19_gram1199_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1199_run32_eq : (box27686_19_gram1199_run0.bind (run row27686Orientation.signs 16 0x98b69873967186217621974086b996a561a5819398738273967195714031a621)) = box27686_19_gram1199_run32 := by decide +kernel

private theorem box27686_19_gram1199_run : box27686_19_gram1198_left.bind (run row27686Orientation.signs 48 0x98b69873967186217621974086b996a561a5819398738273967195714031a621914043a761a587a3a2732173a341a6213270a9409840974084a761a587a380a38493a2732173a0738073a6537653914390436352a37153714371973170313270) = box27686_19_gram1199_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b69873967186217621974086b996a561a5819398738273967195714031a621914043a761a587a3a2732173a341a6213270a9409840974084a761a587a380a38493a2732173a0738073a6537653914390436352a37153714371973170313270 box27686_19_gram1199_run0_eq (box27686_19_gram1199_run32_eq)

def box27686_19_gram1199 : Tree 12 := .close 48 0x98b69873967186217621974086b996a561a5819398738273967195714031a621914043a761a587a3a2732173a341a6213270a9409840974084a761a587a380a38493a2732173a0738073a6537653914390436352a37153714371973170313270
private theorem box27686_19_gram1199_checked : box27686_19_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1198_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1199_run (by decide +kernel)

private def box27686_19_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1198_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382826186b996b896a561a58193a983987396719571a6218621a9409740914061a587a381939873a273827321739143904376a2a3414031a62132709840974084a743a761a587a380a3a2732173a073a6536352a371537170313270))).map Grid.toRows)
private def box27686_19_gram1200_run0 : Option (Grid 12) := box27686_19_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1200_run0_eq : (box27686_19_gram1198_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382826186b996b896a561a58193a983987396719571a6218621a9409740914061a587a381939873a273827321739143904376a2a3414031a62132709840974084a743a761a587a380a3a2732173a073a6536352a371537170313270)) = box27686_19_gram1200_run0 := by decide +kernel

private def box27686_19_gram1200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1200_run0.bind (run row27686Orientation.signs 17 0xa283a2738273a382826186b996b896a561a58193a983987396719571a6218621a940))).map Grid.toRows)
private def box27686_19_gram1200_run32 : Option (Grid 12) := box27686_19_gram1200_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1200_run32_eq : (box27686_19_gram1200_run0.bind (run row27686Orientation.signs 17 0xa283a2738273a382826186b996b896a561a58193a983987396719571a6218621a940)) = box27686_19_gram1200_run32 := by decide +kernel

private theorem box27686_19_gram1200_run : box27686_19_gram1198_right.bind (run row27686Orientation.signs 49 0xa283a2738273a382826186b996b896a561a58193a983987396719571a6218621a9409740914061a587a381939873a273827321739143904376a2a3414031a62132709840974084a743a761a587a380a3a2732173a073a6536352a371537170313270) = box27686_19_gram1200_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa283a2738273a382826186b996b896a561a58193a983987396719571a6218621a9409740914061a587a381939873a273827321739143904376a2a3414031a62132709840974084a743a761a587a380a3a2732173a073a6536352a371537170313270 box27686_19_gram1200_run0_eq (box27686_19_gram1200_run32_eq)

def box27686_19_gram1200 : Tree 12 := .close 49 0xa283a2738273a382826186b996b896a561a58193a983987396719571a6218621a9409740914061a587a381939873a273827321739143904376a2a3414031a62132709840974084a743a761a587a380a3a2732173a073a6536352a371537170313270
private theorem box27686_19_gram1200_checked : box27686_19_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1198_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1200_run (by decide +kernel)

def box27686_19_gram1198 : Tree 12 := .split 12 0x9741a3419840914084a7527353714031807387a175a1a471 3 7 (46907084466528) box27686_19_gram1199 box27686_19_gram1200
private theorem box27686_19_gram1198_checked : box27686_19_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1197_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1198_run box27686_19_gram1198_left_eq box27686_19_gram1198_right_eq box27686_19_gram1199_checked box27686_19_gram1200_checked

private def box27686_19_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1197_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a580739671a6218621762186b961a581939873827396719741a62176219740914061a587a39143769296719741a34190314031a62143a761a592a3a62192a0a9409840914061a58493a2738073a65376539143904363525371a051a34150414031984084a743a7a67587a380a35273a07387a175a154a182a1a471a341))).map Grid.toRows)
private def box27686_19_gram1201_run0 : Option (Grid 12) := box27686_19_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1201_run0_eq : (box27686_19_gram1197_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a580739671a6218621762186b961a581939873827396719741a62176219740914061a587a39143769296719741a34190314031a62143a761a592a3a62192a0a9409840914061a58493a2738073a65376539143904363525371a051a34150414031984084a743a7a67587a380a35273a07387a175a154a182a1a471a341)) = box27686_19_gram1201_run0 := by decide +kernel

private def box27686_19_gram1201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1201_run0.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a580739671a6218621762186b961a581939873827396719741a62176219740914061a587a39143769296719741a34190314031a62143a761a592a3a621))).map Grid.toRows)
private def box27686_19_gram1201_run32 : Option (Grid 12) := box27686_19_gram1201_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1201_run32_eq : (box27686_19_gram1201_run0.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a580739671a6218621762186b961a581939873827396719741a62176219740914061a587a39143769296719741a34190314031a62143a761a592a3a621)) = box27686_19_gram1201_run32 := by decide +kernel

private def box27686_19_gram1201_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1201_run32.bind (run row27686Orientation.signs 10 0x409884a798b68732967182618621762186b996b8))).map Grid.toRows)
private def box27686_19_gram1201_run64 : Option (Grid 12) := box27686_19_gram1201_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1201_run64_eq : (box27686_19_gram1201_run32.bind (run row27686Orientation.signs 10 0x409884a798b68732967182618621762186b996b8)) = box27686_19_gram1201_run64 := by decide +kernel

private theorem box27686_19_gram1201_run : box27686_19_gram1197_right.bind (run row27686Orientation.signs 74 0x409884a798b68732967182618621762186b996b898b661a580739671a6218621762186b961a581939873827396719741a62176219740914061a587a39143769296719741a34190314031a62143a761a592a3a62192a0a9409840914061a58493a2738073a65376539143904363525371a051a34150414031984084a743a7a67587a380a35273a07387a175a154a182a1a471a341) = box27686_19_gram1201_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x409884a798b68732967182618621762186b996b898b661a580739671a6218621762186b961a581939873827396719741a62176219740914061a587a39143769296719741a34190314031a62143a761a592a3a62192a0a9409840914061a58493a2738073a65376539143904363525371a051a34150414031984084a743a7a67587a380a35273a07387a175a154a182a1a471a341 box27686_19_gram1201_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x409884a798b68732967182618621762186b996b898b661a580739671a6218621762186b961a581939873827396719741a62176219740914061a587a39143769296719741a34190314031a62143a761a592a3a621 box27686_19_gram1201_run32_eq (box27686_19_gram1201_run64_eq))

def box27686_19_gram1201 : Tree 12 := .close 74 0x409884a798b68732967182618621762186b996b898b661a580739671a6218621762186b961a581939873827396719741a62176219740914061a587a39143769296719741a34190314031a62143a761a592a3a62192a0a9409840914061a58493a2738073a65376539143904363525371a051a34150414031984084a743a7a67587a380a35273a07387a175a154a182a1a471a341
private theorem box27686_19_gram1201_checked : box27686_19_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1197_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1201_run (by decide +kernel)

def box27686_19_gram1197 : Tree 12 := .split 7 0x217363725371327075a143717031 1 10 (150100704149380) box27686_19_gram1198 box27686_19_gram1201
private theorem box27686_19_gram1197_checked : box27686_19_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1191_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1197_run box27686_19_gram1197_left_eq box27686_19_gram1197_right_eq box27686_19_gram1198_checked box27686_19_gram1201_checked

def box27686_19_gram1191 : Tree 12 := .split 1 0x9230 1 7 (-81242858479229) box27686_19_gram1192 box27686_19_gram1197
private theorem box27686_19_gram1191_checked : box27686_19_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1190_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1191_run box27686_19_gram1191_left_eq box27686_19_gram1191_right_eq box27686_19_gram1192_checked box27686_19_gram1197_checked

private def box27686_19_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1190_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_19_gram1202_run0 : Option (Grid 12) := box27686_19_gram1202_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1202_run0_eq : (box27686_19_gram1190_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_19_gram1202_run0 := by decide +kernel

private theorem box27686_19_gram1202_run : box27686_19_gram1190_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_19_gram1202_run0 :=
  box27686_19_gram1202_run0_eq

private def box27686_19_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1202_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1202_left : Option (Grid 12) := box27686_19_gram1202_leftRows.map Grid.ofRows
private theorem box27686_19_gram1202_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1202_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram1202_left := by decide +kernel

private def box27686_19_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1202_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1202_right : Option (Grid 12) := box27686_19_gram1202_rightRows.map Grid.ofRows
private theorem box27686_19_gram1202_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1202_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram1202_right := by decide +kernel

private def box27686_19_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1202_left.bind (run row27686Orientation.signs 7 0x403132705073a471437197317031))).map Grid.toRows)
private def box27686_19_gram1203_run0 : Option (Grid 12) := box27686_19_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1203_run0_eq : (box27686_19_gram1202_left.bind (run row27686Orientation.signs 7 0x403132705073a471437197317031)) = box27686_19_gram1203_run0 := by decide +kernel

private theorem box27686_19_gram1203_run : box27686_19_gram1202_left.bind (run row27686Orientation.signs 7 0x403132705073a471437197317031) = box27686_19_gram1203_run0 :=
  box27686_19_gram1203_run0_eq

private def box27686_19_gram1203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1203_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1203_left : Option (Grid 12) := box27686_19_gram1203_leftRows.map Grid.ofRows
private theorem box27686_19_gram1203_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1203_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1203_left := by decide +kernel

private def box27686_19_gram1203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1203_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1203_right : Option (Grid 12) := box27686_19_gram1203_rightRows.map Grid.ofRows
private theorem box27686_19_gram1203_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1203_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1203_right := by decide +kernel

private def box27686_19_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1203_left.bind (run row27686Orientation.signs 19 0xa27332a0974087a390a3a983a273a073a341a940984084a787a380a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1204_run0 : Option (Grid 12) := box27686_19_gram1204_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1204_run0_eq : (box27686_19_gram1203_left.bind (run row27686Orientation.signs 19 0xa27332a0974087a390a3a983a273a073a341a940984084a787a380a3a07375a1a471a051a341)) = box27686_19_gram1204_run0 := by decide +kernel

private theorem box27686_19_gram1204_run : box27686_19_gram1203_left.bind (run row27686Orientation.signs 19 0xa27332a0974087a390a3a983a273a073a341a940984084a787a380a3a07375a1a471a051a341) = box27686_19_gram1204_run0 :=
  box27686_19_gram1204_run0_eq

private def box27686_19_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1204_run0 0 0 3 7 (58801540595514) false).map Grid.toRows)
private def box27686_19_gram1204_left : Option (Grid 12) := box27686_19_gram1204_leftRows.map Grid.ofRows
private theorem box27686_19_gram1204_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1204_run0 0 0 3 7 (58801540595514) false = box27686_19_gram1204_left := by decide +kernel

private def box27686_19_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1204_run0 0 0 3 7 (58801540595514) true).map Grid.toRows)
private def box27686_19_gram1204_right : Option (Grid 12) := box27686_19_gram1204_rightRows.map Grid.ofRows
private theorem box27686_19_gram1204_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1204_run0 0 0 3 7 (58801540595514) true = box27686_19_gram1204_right := by decide +kernel

private def box27686_19_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1204_left.bind (run row27686Orientation.signs 32 0xb182b1626152b261b19882a752b661a5b265b184917498a3b2a387938193ba839783b183b57382739173a653b7926352a9409740b39898a397a387a392a390a3b793a983a273527321736372a341403192a032a03270a940b398849381939873a0739143537143717031))).map Grid.toRows)
private def box27686_19_gram1205_run0 : Option (Grid 12) := box27686_19_gram1205_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1205_run0_eq : (box27686_19_gram1204_left.bind (run row27686Orientation.signs 32 0xb182b1626152b261b19882a752b661a5b265b184917498a3b2a387938193ba839783b183b57382739173a653b7926352a9409740b39898a397a387a392a390a3b793a983a273527321736372a341403192a032a03270a940b398849381939873a0739143537143717031)) = box27686_19_gram1205_run0 := by decide +kernel

private def box27686_19_gram1205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1205_run0.bind (run row27686Orientation.signs 21 0xb182b1626152b261b19882a752b661a5b265b184917498a3b2a387938193ba839783b183b57382739173))).map Grid.toRows)
private def box27686_19_gram1205_run32 : Option (Grid 12) := box27686_19_gram1205_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1205_run32_eq : (box27686_19_gram1205_run0.bind (run row27686Orientation.signs 21 0xb182b1626152b261b19882a752b661a5b265b184917498a3b2a387938193ba839783b183b57382739173)) = box27686_19_gram1205_run32 := by decide +kernel

private theorem box27686_19_gram1205_run : box27686_19_gram1204_left.bind (run row27686Orientation.signs 53 0xb182b1626152b261b19882a752b661a5b265b184917498a3b2a387938193ba839783b183b57382739173a653b7926352a9409740b39898a397a387a392a390a3b793a983a273527321736372a341403192a032a03270a940b398849381939873a0739143537143717031) = box27686_19_gram1205_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb182b1626152b261b19882a752b661a5b265b184917498a3b2a387938193ba839783b183b57382739173a653b7926352a9409740b39898a397a387a392a390a3b793a983a273527321736372a341403192a032a03270a940b398849381939873a0739143537143717031 box27686_19_gram1205_run0_eq (box27686_19_gram1205_run32_eq)

def box27686_19_gram1205 : Tree 12 := .close 53 0xb182b1626152b261b19882a752b661a5b265b184917498a3b2a387938193ba839783b183b57382739173a653b7926352a9409740b39898a397a387a392a390a3b793a983a273527321736372a341403192a032a03270a940b398849381939873a0739143537143717031
private theorem box27686_19_gram1205_checked : box27686_19_gram1205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1204_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1205_run (by decide +kernel)

private def box27686_19_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1204_right.bind (run row27686Orientation.signs 32 0x98b696a598a39573a621862182a0a9409740954086b982a761a598a396a390a38193a983a273917321738073a65363528741a34154315031403184a03270a940a67587a384938193978398735273a07380739143637263715371437132717531703132a0))).map Grid.toRows)
private def box27686_19_gram1206_run0 : Option (Grid 12) := box27686_19_gram1206_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1206_run0_eq : (box27686_19_gram1204_right.bind (run row27686Orientation.signs 32 0x98b696a598a39573a621862182a0a9409740954086b982a761a598a396a390a38193a983a273917321738073a65363528741a34154315031403184a03270a940a67587a384938193978398735273a07380739143637263715371437132717531703132a0)) = box27686_19_gram1206_run0 := by decide +kernel

private def box27686_19_gram1206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1206_run0.bind (run row27686Orientation.signs 18 0x98b696a598a39573a621862182a0a9409740954086b982a761a598a396a390a38193a983))).map Grid.toRows)
private def box27686_19_gram1206_run32 : Option (Grid 12) := box27686_19_gram1206_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1206_run32_eq : (box27686_19_gram1206_run0.bind (run row27686Orientation.signs 18 0x98b696a598a39573a621862182a0a9409740954086b982a761a598a396a390a38193a983)) = box27686_19_gram1206_run32 := by decide +kernel

private theorem box27686_19_gram1206_run : box27686_19_gram1204_right.bind (run row27686Orientation.signs 50 0x98b696a598a39573a621862182a0a9409740954086b982a761a598a396a390a38193a983a273917321738073a65363528741a34154315031403184a03270a940a67587a384938193978398735273a07380739143637263715371437132717531703132a0) = box27686_19_gram1206_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b696a598a39573a621862182a0a9409740954086b982a761a598a396a390a38193a983a273917321738073a65363528741a34154315031403184a03270a940a67587a384938193978398735273a07380739143637263715371437132717531703132a0 box27686_19_gram1206_run0_eq (box27686_19_gram1206_run32_eq)

def box27686_19_gram1206 : Tree 12 := .close 50 0x98b696a598a39573a621862182a0a9409740954086b982a761a598a396a390a38193a983a273917321738073a65363528741a34154315031403184a03270a940a67587a384938193978398735273a07380739143637263715371437132717531703132a0
private theorem box27686_19_gram1206_checked : box27686_19_gram1206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1204_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1206_run (by decide +kernel)

def box27686_19_gram1204 : Tree 12 := .split 19 0xa27332a0974087a390a3a983a273a073a341a940984084a787a380a3a07375a1a471a051a341 3 7 (58801540595514) box27686_19_gram1205 box27686_19_gram1206
private theorem box27686_19_gram1204_checked : box27686_19_gram1204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1203_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1204_run box27686_19_gram1204_left_eq box27686_19_gram1204_right_eq box27686_19_gram1205_checked box27686_19_gram1206_checked

private def box27686_19_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1203_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b961a581939873827321739671a651a621762132a061a58793a6219740914061a587a390a3a2732173914376a24031a62132a0a27321736372a34132a0a940984084a743a761a5a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1207_run0 : Option (Grid 12) := box27686_19_gram1207_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1207_run0_eq : (box27686_19_gram1203_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b961a581939873827321739671a651a621762132a061a58793a6219740914061a587a390a3a2732173914376a24031a62132a0a27321736372a34132a0a940984084a743a761a5a67587a380a3a273a07375a1a471a051a341)) = box27686_19_gram1207_run0 := by decide +kernel

private def box27686_19_gram1207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1207_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6967186217621632186b961a581939873827321739671a651a621762132a061a58793))).map Grid.toRows)
private def box27686_19_gram1207_run32 : Option (Grid 12) := box27686_19_gram1207_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1207_run32_eq : (box27686_19_gram1207_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6967186217621632186b961a581939873827321739671a651a621762132a061a58793)) = box27686_19_gram1207_run32 := by decide +kernel

private theorem box27686_19_gram1207_run : box27686_19_gram1203_right.bind (run row27686Orientation.signs 53 0x63b996b8b39898b6967186217621632186b961a581939873827321739671a651a621762132a061a58793a6219740914061a587a390a3a2732173914376a24031a62132a0a27321736372a34132a0a940984084a743a761a5a67587a380a3a273a07375a1a471a051a341) = box27686_19_gram1207_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b6967186217621632186b961a581939873827321739671a651a621762132a061a58793a6219740914061a587a390a3a2732173914376a24031a62132a0a27321736372a34132a0a940984084a743a761a5a67587a380a3a273a07375a1a471a051a341 box27686_19_gram1207_run0_eq (box27686_19_gram1207_run32_eq)

def box27686_19_gram1207 : Tree 12 := .close 53 0x63b996b8b39898b6967186217621632186b961a581939873827321739671a651a621762132a061a58793a6219740914061a587a390a3a2732173914376a24031a62132a0a27321736372a34132a0a940984084a743a761a5a67587a380a3a273a07375a1a471a051a341
private theorem box27686_19_gram1207_checked : box27686_19_gram1207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1203_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1207_run (by decide +kernel)

def box27686_19_gram1203 : Tree 12 := .split 7 0x403132705073a471437197317031 1 10 (150100704149380) box27686_19_gram1204 box27686_19_gram1207
private theorem box27686_19_gram1203_checked : box27686_19_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1202_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1203_run box27686_19_gram1203_left_eq box27686_19_gram1203_right_eq box27686_19_gram1204_checked box27686_19_gram1207_checked

private def box27686_19_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1202_right.bind (run row27686Orientation.signs 8 0x637276a2a273a3413270437197317031))).map Grid.toRows)
private def box27686_19_gram1208_run0 : Option (Grid 12) := box27686_19_gram1208_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1208_run0_eq : (box27686_19_gram1202_right.bind (run row27686Orientation.signs 8 0x637276a2a273a3413270437197317031)) = box27686_19_gram1208_run0 := by decide +kernel

private theorem box27686_19_gram1208_run : box27686_19_gram1202_right.bind (run row27686Orientation.signs 8 0x637276a2a273a3413270437197317031) = box27686_19_gram1208_run0 :=
  box27686_19_gram1208_run0_eq

private def box27686_19_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1208_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1208_left : Option (Grid 12) := box27686_19_gram1208_leftRows.map Grid.ofRows
private theorem box27686_19_gram1208_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1208_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1208_left := by decide +kernel

private def box27686_19_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1208_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1208_right : Option (Grid 12) := box27686_19_gram1208_rightRows.map Grid.ofRows
private theorem box27686_19_gram1208_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1208_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1208_right := by decide +kernel

private def box27686_19_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1208_left.bind (run row27686Orientation.signs 12 0x984084938073984084a787a38073a073a341403175a1a471))).map Grid.toRows)
private def box27686_19_gram1209_run0 : Option (Grid 12) := box27686_19_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1209_run0_eq : (box27686_19_gram1208_left.bind (run row27686Orientation.signs 12 0x984084938073984084a787a38073a073a341403175a1a471)) = box27686_19_gram1209_run0 := by decide +kernel

private theorem box27686_19_gram1209_run : box27686_19_gram1208_left.bind (run row27686Orientation.signs 12 0x984084938073984084a787a38073a073a341403175a1a471) = box27686_19_gram1209_run0 :=
  box27686_19_gram1209_run0_eq

private def box27686_19_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1209_run0 0 0 3 7 (58801540595514) false).map Grid.toRows)
private def box27686_19_gram1209_left : Option (Grid 12) := box27686_19_gram1209_leftRows.map Grid.ofRows
private theorem box27686_19_gram1209_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1209_run0 0 0 3 7 (58801540595514) false = box27686_19_gram1209_left := by decide +kernel

private def box27686_19_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1209_run0 0 0 3 7 (58801540595514) true).map Grid.toRows)
private def box27686_19_gram1209_right : Option (Grid 12) := box27686_19_gram1209_rightRows.map Grid.ofRows
private theorem box27686_19_gram1209_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1209_run0 0 0 3 7 (58801540595514) true = box27686_19_gram1209_right := by decide +kernel

private def box27686_19_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1209_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a581939873827396729571a621a9409740914061a587a392a3a983a2732173a6537653914390436352a34140313270a94043a75273a371537170313270))).map Grid.toRows)
private def box27686_19_gram1210_run0 : Option (Grid 12) := box27686_19_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1210_run0_eq : (box27686_19_gram1209_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a581939873827396729571a621a9409740914061a587a392a3a983a2732173a6537653914390436352a34140313270a94043a75273a371537170313270)) = box27686_19_gram1210_run0 := by decide +kernel

private def box27686_19_gram1210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1210_run0.bind (run row27686Orientation.signs 5 0x98b696718621762186b9))).map Grid.toRows)
private def box27686_19_gram1210_run32 : Option (Grid 12) := box27686_19_gram1210_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1210_run32_eq : (box27686_19_gram1210_run0.bind (run row27686Orientation.signs 5 0x98b696718621762186b9)) = box27686_19_gram1210_run32 := by decide +kernel

private theorem box27686_19_gram1210_run : box27686_19_gram1209_left.bind (run row27686Orientation.signs 37 0x98b696718621762186b996a561a581939873827396729571a621a9409740914061a587a392a3a983a2732173a6537653914390436352a34140313270a94043a75273a371537170313270) = box27686_19_gram1210_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b696718621762186b996a561a581939873827396729571a621a9409740914061a587a392a3a983a2732173a6537653914390436352a34140313270a94043a75273a371537170313270 box27686_19_gram1210_run0_eq (box27686_19_gram1210_run32_eq)

def box27686_19_gram1210 : Tree 12 := .close 37 0x98b696718621762186b996a561a581939873827396729571a621a9409740914061a587a392a3a983a2732173a6537653914390436352a34140313270a94043a75273a371537170313270
private theorem box27686_19_gram1210_checked : box27686_19_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1209_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1210_run (by decide +kernel)

private def box27686_19_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1209_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b982a796a561a5879381939873827396729571a621a940974061a587a392a3a983a2732173a6537653914390436352a34140313270a94043a75273a37153717031))).map Grid.toRows)
private def box27686_19_gram1211_run0 : Option (Grid 12) := box27686_19_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1211_run0_eq : (box27686_19_gram1209_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b982a796a561a5879381939873827396729571a621a940974061a587a392a3a983a2732173a6537653914390436352a34140313270a94043a75273a37153717031)) = box27686_19_gram1211_run0 := by decide +kernel

private def box27686_19_gram1211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1211_run0.bind (run row27686Orientation.signs 5 0x98b696718621762186b9))).map Grid.toRows)
private def box27686_19_gram1211_run32 : Option (Grid 12) := box27686_19_gram1211_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1211_run32_eq : (box27686_19_gram1211_run0.bind (run row27686Orientation.signs 5 0x98b696718621762186b9)) = box27686_19_gram1211_run32 := by decide +kernel

private theorem box27686_19_gram1211_run : box27686_19_gram1209_right.bind (run row27686Orientation.signs 37 0x98b696718621762186b982a796a561a5879381939873827396729571a621a940974061a587a392a3a983a2732173a6537653914390436352a34140313270a94043a75273a37153717031) = box27686_19_gram1211_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b696718621762186b982a796a561a5879381939873827396729571a621a940974061a587a392a3a983a2732173a6537653914390436352a34140313270a94043a75273a37153717031 box27686_19_gram1211_run0_eq (box27686_19_gram1211_run32_eq)

def box27686_19_gram1211 : Tree 12 := .close 37 0x98b696718621762186b982a796a561a5879381939873827396729571a621a940974061a587a392a3a983a2732173a6537653914390436352a34140313270a94043a75273a37153717031
private theorem box27686_19_gram1211_checked : box27686_19_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1209_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1211_run (by decide +kernel)

def box27686_19_gram1209 : Tree 12 := .split 12 0x984084938073984084a787a38073a073a341403175a1a471 3 7 (58801540595514) box27686_19_gram1210 box27686_19_gram1211
private theorem box27686_19_gram1209_checked : box27686_19_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1208_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1209_run box27686_19_gram1209_left_eq box27686_19_gram1209_right_eq box27686_19_gram1210_checked box27686_19_gram1211_checked

private def box27686_19_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1208_right.bind (run row27686Orientation.signs 32 0x409884a798b687328261862186b996b898b661a581939873873296718261a621862186b998b661a59671a651a62186217621984086b984a761a58193a27382732173807387a19671a621762132a0984084a761a58193a2732173807387a19741a62132a098409740914084a761a58193a27387a14031a62143a761a5a62132a09840914084a761a587a380a38493a27321738073a6537653914390436352a051a34150314031984043a787a35273807350735371a34184a743a7a67587a375a182a1a471a341))).map Grid.toRows)
private def box27686_19_gram1212_run0 : Option (Grid 12) := box27686_19_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1212_run0_eq : (box27686_19_gram1208_right.bind (run row27686Orientation.signs 32 0x409884a798b687328261862186b996b898b661a581939873873296718261a621862186b998b661a59671a651a62186217621984086b984a761a58193a27382732173807387a19671a621762132a0984084a761a58193a2732173807387a19741a62132a098409740914084a761a58193a27387a14031a62143a761a5a62132a09840914084a761a587a380a38493a27321738073a6537653914390436352a051a34150314031984043a787a35273807350735371a34184a743a7a67587a375a182a1a471a341)) = box27686_19_gram1212_run0 := by decide +kernel

private def box27686_19_gram1212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1212_run0.bind (run row27686Orientation.signs 32 0x409884a798b687328261862186b996b898b661a581939873873296718261a621862186b998b661a59671a651a62186217621984086b984a761a58193a27382732173807387a19671a621762132a0984084a761a58193a2732173807387a19741a62132a098409740914084a761a58193a27387a14031a62143a761a5a62132a09840914084a7))).map Grid.toRows)
private def box27686_19_gram1212_run32 : Option (Grid 12) := box27686_19_gram1212_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1212_run32_eq : (box27686_19_gram1212_run0.bind (run row27686Orientation.signs 32 0x409884a798b687328261862186b996b898b661a581939873873296718261a621862186b998b661a59671a651a62186217621984086b984a761a58193a27382732173807387a19671a621762132a0984084a761a58193a2732173807387a19741a62132a098409740914084a761a58193a27387a14031a62143a761a5a62132a09840914084a7)) = box27686_19_gram1212_run32 := by decide +kernel

private def box27686_19_gram1212_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1212_run32.bind (run row27686Orientation.signs 32 0x409884a798b687328261862186b996b898b661a581939873873296718261a621862186b998b661a59671a651a62186217621984086b984a761a58193a27382732173807387a1))).map Grid.toRows)
private def box27686_19_gram1212_run64 : Option (Grid 12) := box27686_19_gram1212_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1212_run64_eq : (box27686_19_gram1212_run32.bind (run row27686Orientation.signs 32 0x409884a798b687328261862186b996b898b661a581939873873296718261a621862186b998b661a59671a651a62186217621984086b984a761a58193a27382732173807387a1)) = box27686_19_gram1212_run64 := by decide +kernel

private def box27686_19_gram1212_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1212_run64.bind (run row27686Orientation.signs 3 0x409884a798b6))).map Grid.toRows)
private def box27686_19_gram1212_run96 : Option (Grid 12) := box27686_19_gram1212_run96Rows.map Grid.ofRows
private theorem box27686_19_gram1212_run96_eq : (box27686_19_gram1212_run64.bind (run row27686Orientation.signs 3 0x409884a798b6)) = box27686_19_gram1212_run96 := by decide +kernel

private theorem box27686_19_gram1212_run : box27686_19_gram1208_right.bind (run row27686Orientation.signs 99 0x409884a798b687328261862186b996b898b661a581939873873296718261a621862186b998b661a59671a651a62186217621984086b984a761a58193a27382732173807387a19671a621762132a0984084a761a58193a2732173807387a19741a62132a098409740914084a761a58193a27387a14031a62143a761a5a62132a09840914084a761a587a380a38493a27321738073a6537653914390436352a051a34150314031984043a787a35273807350735371a34184a743a7a67587a375a182a1a471a341) = box27686_19_gram1212_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x409884a798b687328261862186b996b898b661a581939873873296718261a621862186b998b661a59671a651a62186217621984086b984a761a58193a27382732173807387a19671a621762132a0984084a761a58193a2732173807387a19741a62132a098409740914084a761a58193a27387a14031a62143a761a5a62132a09840914084a761a587a380a38493a27321738073a6537653914390436352a051a34150314031984043a787a35273807350735371a34184a743a7a67587a375a182a1a471a341 box27686_19_gram1212_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x409884a798b687328261862186b996b898b661a581939873873296718261a621862186b998b661a59671a651a62186217621984086b984a761a58193a27382732173807387a19671a621762132a0984084a761a58193a2732173807387a19741a62132a098409740914084a761a58193a27387a14031a62143a761a5a62132a09840914084a7 box27686_19_gram1212_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x409884a798b687328261862186b996b898b661a581939873873296718261a621862186b998b661a59671a651a62186217621984086b984a761a58193a27382732173807387a1 box27686_19_gram1212_run64_eq (box27686_19_gram1212_run96_eq)))

def box27686_19_gram1212 : Tree 12 := .close 99 0x409884a798b687328261862186b996b898b661a581939873873296718261a621862186b998b661a59671a651a62186217621984086b984a761a58193a27382732173807387a19671a621762132a0984084a761a58193a2732173807387a19741a62132a098409740914084a761a58193a27387a14031a62143a761a5a62132a09840914084a761a587a380a38493a27321738073a6537653914390436352a051a34150314031984043a787a35273807350735371a34184a743a7a67587a375a182a1a471a341
private theorem box27686_19_gram1212_checked : box27686_19_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1208_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1212_run (by decide +kernel)

def box27686_19_gram1208 : Tree 12 := .split 8 0x637276a2a273a3413270437197317031 1 10 (150100704149380) box27686_19_gram1209 box27686_19_gram1212
private theorem box27686_19_gram1208_checked : box27686_19_gram1208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1202_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1208_run box27686_19_gram1208_left_eq box27686_19_gram1208_right_eq box27686_19_gram1209_checked box27686_19_gram1212_checked

def box27686_19_gram1202 : Tree 12 := .split 1 0x9230 1 7 (-81242858479229) box27686_19_gram1203 box27686_19_gram1208
private theorem box27686_19_gram1202_checked : box27686_19_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1190_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1202_run box27686_19_gram1202_left_eq box27686_19_gram1202_right_eq box27686_19_gram1203_checked box27686_19_gram1208_checked

def box27686_19_gram1190 : Tree 12 := .split 0 0x0 3 7 (52854312531021) box27686_19_gram1191 box27686_19_gram1202
theorem box27686_19_gram1190_checked : box27686_19_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1174_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1190_run box27686_19_gram1190_left_eq box27686_19_gram1190_right_eq box27686_19_gram1191_checked box27686_19_gram1202_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
