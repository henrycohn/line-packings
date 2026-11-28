module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1310_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_21_gram1311_run0 : Option (Grid 12) := box27686_21_gram1311_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1311_run0_eq : (box27686_21_gram1310_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_21_gram1311_run0 := by decide +kernel

private theorem box27686_21_gram1311_run : box27686_21_gram1310_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_21_gram1311_run0 :=
  box27686_21_gram1311_run0_eq

private def box27686_21_gram1311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1311_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1311_left : Option (Grid 12) := box27686_21_gram1311_leftRows.map Grid.ofRows
private theorem box27686_21_gram1311_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1311_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1311_left := by decide +kernel

private def box27686_21_gram1311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1311_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1311_right : Option (Grid 12) := box27686_21_gram1311_rightRows.map Grid.ofRows
private theorem box27686_21_gram1311_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1311_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1311_right := by decide +kernel

private def box27686_21_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1311_left.bind (run row27686Orientation.signs 8 0x807387a3a34140315073437197317031))).map Grid.toRows)
private def box27686_21_gram1312_run0 : Option (Grid 12) := box27686_21_gram1312_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1312_run0_eq : (box27686_21_gram1311_left.bind (run row27686Orientation.signs 8 0x807387a3a34140315073437197317031)) = box27686_21_gram1312_run0 := by decide +kernel

private theorem box27686_21_gram1312_run : box27686_21_gram1311_left.bind (run row27686Orientation.signs 8 0x807387a3a34140315073437197317031) = box27686_21_gram1312_run0 :=
  box27686_21_gram1312_run0_eq

private def box27686_21_gram1312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1312_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1312_left : Option (Grid 12) := box27686_21_gram1312_leftRows.map Grid.ofRows
private theorem box27686_21_gram1312_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1312_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1312_left := by decide +kernel

private def box27686_21_gram1312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1312_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1312_right : Option (Grid 12) := box27686_21_gram1312_rightRows.map Grid.ofRows
private theorem box27686_21_gram1312_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1312_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1312_right := by decide +kernel

private def box27686_21_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1312_left.bind (run row27686Orientation.signs 14 0x984097a390a380a3a983a341a940984084a7a675a07375a1a471a051))).map Grid.toRows)
private def box27686_21_gram1313_run0 : Option (Grid 12) := box27686_21_gram1313_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1313_run0_eq : (box27686_21_gram1312_left.bind (run row27686Orientation.signs 14 0x984097a390a380a3a983a341a940984084a7a675a07375a1a471a051)) = box27686_21_gram1313_run0 := by decide +kernel

private theorem box27686_21_gram1313_run : box27686_21_gram1312_left.bind (run row27686Orientation.signs 14 0x984097a390a380a3a983a341a940984084a7a675a07375a1a471a051) = box27686_21_gram1313_run0 :=
  box27686_21_gram1313_run0_eq

private def box27686_21_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1313_run0 0 0 3 7 (47668099006672) false).map Grid.toRows)
private def box27686_21_gram1313_left : Option (Grid 12) := box27686_21_gram1313_leftRows.map Grid.ofRows
private theorem box27686_21_gram1313_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1313_run0 0 0 3 7 (47668099006672) false = box27686_21_gram1313_left := by decide +kernel

private def box27686_21_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1313_run0 0 0 3 7 (47668099006672) true).map Grid.toRows)
private def box27686_21_gram1313_right : Option (Grid 12) := box27686_21_gram1313_rightRows.map Grid.ofRows
private theorem box27686_21_gram1313_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1313_run0 0 0 3 7 (47668099006672) true = box27686_21_gram1313_right := by decide +kernel

private def box27686_21_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1313_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b573ba81b781b398b198b7938793b1938193978398739140b39887a39873a2735273a3413270974087a39143537143717031))).map Grid.toRows)
private def box27686_21_gram1314_run0 : Option (Grid 12) := box27686_21_gram1314_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1314_run0_eq : (box27686_21_gram1313_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b573ba81b781b398b198b7938793b1938193978398739140b39887a39873a2735273a3413270974087a39143537143717031)) = box27686_21_gram1314_run0 := by decide +kernel

private theorem box27686_21_gram1314_run : box27686_21_gram1313_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b573ba81b781b398b198b7938793b1938193978398739140b39887a39873a2735273a3413270974087a39143537143717031) = box27686_21_gram1314_run0 :=
  box27686_21_gram1314_run0_eq

def box27686_21_gram1314 : Tree 12 := .close 27 0x52b6b2a3b573ba81b781b398b198b7938793b1938193978398739140b39887a39873a2735273a3413270974087a39143537143717031
private theorem box27686_21_gram1314_checked : box27686_21_gram1314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1313_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1314_run (by decide +kernel)

private def box27686_21_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1313_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a563759571a6218621762186b982a761a598a396a38793819398739573a2738273a65376929672635292a032a0a9409740914097a387a392a390a3a9839873a27352732173a0737692a341403192a032a03270a940974087a392a3a273a0739143637263715371437170313270))).map Grid.toRows)
private def box27686_21_gram1315_run0 : Option (Grid 12) := box27686_21_gram1315_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1315_run0_eq : (box27686_21_gram1313_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a563759571a6218621762186b982a761a598a396a38793819398739573a2738273a65376929672635292a032a0a9409740914097a387a392a390a3a9839873a27352732173a0737692a341403192a032a03270a940974087a392a3a273a0739143637263715371437170313270)) = box27686_21_gram1315_run0 := by decide +kernel

private def box27686_21_gram1315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1315_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b696a563759571a6218621762186b982a761a598a396a38793819398739573a2738273a65376929672635292a032a0))).map Grid.toRows)
private def box27686_21_gram1315_run32 : Option (Grid 12) := box27686_21_gram1315_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1315_run32_eq : (box27686_21_gram1315_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b696a563759571a6218621762186b982a761a598a396a38793819398739573a2738273a65376929672635292a032a0)) = box27686_21_gram1315_run32 := by decide +kernel

private theorem box27686_21_gram1315_run : box27686_21_gram1313_right.bind (run row27686Orientation.signs 59 0x63b996b8b39898b696a563759571a6218621762186b982a761a598a396a38793819398739573a2738273a65376929672635292a032a0a9409740914097a387a392a390a3a9839873a27352732173a0737692a341403192a032a03270a940974087a392a3a273a0739143637263715371437170313270) = box27686_21_gram1315_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b696a563759571a6218621762186b982a761a598a396a38793819398739573a2738273a65376929672635292a032a0a9409740914097a387a392a390a3a9839873a27352732173a0737692a341403192a032a03270a940974087a392a3a273a0739143637263715371437170313270 box27686_21_gram1315_run0_eq (box27686_21_gram1315_run32_eq)

def box27686_21_gram1315 : Tree 12 := .close 59 0x63b996b8b39898b696a563759571a6218621762186b982a761a598a396a38793819398739573a2738273a65376929672635292a032a0a9409740914097a387a392a390a3a9839873a27352732173a0737692a341403192a032a03270a940974087a392a3a273a0739143637263715371437170313270
private theorem box27686_21_gram1315_checked : box27686_21_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1313_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1315_run (by decide +kernel)

def box27686_21_gram1313 : Tree 12 := .split 14 0x984097a390a380a3a983a341a940984084a7a675a07375a1a471a051 3 7 (47668099006672) box27686_21_gram1314 box27686_21_gram1315
private theorem box27686_21_gram1313_checked : box27686_21_gram1313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1312_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1313_run box27686_21_gram1313_left_eq box27686_21_gram1313_right_eq box27686_21_gram1314_checked box27686_21_gram1315_checked

private def box27686_21_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1312_right.bind (run row27686Orientation.signs 28 0x32a0a2735273637232a0a27332a090a3a27332a0a940a273a341403132a043a75371a341984084a7a67587a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram1316_run0 : Option (Grid 12) := box27686_21_gram1316_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1316_run0_eq : (box27686_21_gram1312_right.bind (run row27686Orientation.signs 28 0x32a0a2735273637232a0a27332a090a3a27332a0a940a273a341403132a043a75371a341984084a7a67587a3a273a07375a1a471a051a341)) = box27686_21_gram1316_run0 := by decide +kernel

private theorem box27686_21_gram1316_run : box27686_21_gram1312_right.bind (run row27686Orientation.signs 28 0x32a0a2735273637232a0a27332a090a3a27332a0a940a273a341403132a043a75371a341984084a7a67587a3a273a07375a1a471a051a341) = box27686_21_gram1316_run0 :=
  box27686_21_gram1316_run0_eq

private def box27686_21_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1316_run0 0 0 3 7 (47668099006672) false).map Grid.toRows)
private def box27686_21_gram1316_left : Option (Grid 12) := box27686_21_gram1316_leftRows.map Grid.ofRows
private theorem box27686_21_gram1316_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1316_run0 0 0 3 7 (47668099006672) false = box27686_21_gram1316_left := by decide +kernel

private def box27686_21_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1316_run0 0 0 3 7 (47668099006672) true).map Grid.toRows)
private def box27686_21_gram1316_right : Option (Grid 12) := box27686_21_gram1316_rightRows.map Grid.ofRows
private theorem box27686_21_gram1316_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1316_run0 0 0 3 7 (47668099006672) true = box27686_21_gram1316_right := by decide +kernel

private def box27686_21_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1316_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69671862176216321974086b996a561a590a38193987395738273914396729571a621a9409740914043a761a587a392a390a3a2732173a073a65376536352a34140313270a94043a752737031))).map Grid.toRows)
private def box27686_21_gram1317_run0 : Option (Grid 12) := box27686_21_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1317_run0_eq : (box27686_21_gram1316_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69671862176216321974086b996a561a590a38193987395738273914396729571a621a9409740914043a761a587a392a390a3a2732173a073a65376536352a34140313270a94043a752737031)) = box27686_21_gram1317_run0 := by decide +kernel

private def box27686_21_gram1317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1317_run0.bind (run row27686Orientation.signs 9 0x63b8b39898b69671862176216321974086b9))).map Grid.toRows)
private def box27686_21_gram1317_run32 : Option (Grid 12) := box27686_21_gram1317_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1317_run32_eq : (box27686_21_gram1317_run0.bind (run row27686Orientation.signs 9 0x63b8b39898b69671862176216321974086b9)) = box27686_21_gram1317_run32 := by decide +kernel

private theorem box27686_21_gram1317_run : box27686_21_gram1316_left.bind (run row27686Orientation.signs 41 0x63b8b39898b69671862176216321974086b996a561a590a38193987395738273914396729571a621a9409740914043a761a587a392a390a3a2732173a073a65376536352a34140313270a94043a752737031) = box27686_21_gram1317_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b8b39898b69671862176216321974086b996a561a590a38193987395738273914396729571a621a9409740914043a761a587a392a390a3a2732173a073a65376536352a34140313270a94043a752737031 box27686_21_gram1317_run0_eq (box27686_21_gram1317_run32_eq)

def box27686_21_gram1317 : Tree 12 := .close 41 0x63b8b39898b69671862176216321974086b996a561a590a38193987395738273914396729571a621a9409740914043a761a587a392a390a3a2732173a073a65376536352a34140313270a94043a752737031
private theorem box27686_21_gram1317_checked : box27686_21_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1316_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1317_run (by decide +kernel)

private def box27686_21_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1316_right.bind (run row27686Orientation.signs 32 0x9873986363727691967197618621762132a09740914086b996b8639798b661a590a381939873a27391439671a3414031a6218621762132a0a9409740914043a761a587a390a381939873a27382732173914376a2a3414031a62132a0a940974043a761a587a3a2732173a073a6536352637153717031))).map Grid.toRows)
private def box27686_21_gram1318_run0 : Option (Grid 12) := box27686_21_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1318_run0_eq : (box27686_21_gram1316_right.bind (run row27686Orientation.signs 32 0x9873986363727691967197618621762132a09740914086b996b8639798b661a590a381939873a27391439671a3414031a6218621762132a0a9409740914043a761a587a390a381939873a27382732173914376a2a3414031a62132a0a940974043a761a587a3a2732173a073a6536352637153717031)) = box27686_21_gram1318_run0 := by decide +kernel

private def box27686_21_gram1318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1318_run0.bind (run row27686Orientation.signs 27 0x9873986363727691967197618621762132a09740914086b996b8639798b661a590a381939873a27391439671a3414031a62186217621))).map Grid.toRows)
private def box27686_21_gram1318_run32 : Option (Grid 12) := box27686_21_gram1318_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1318_run32_eq : (box27686_21_gram1318_run0.bind (run row27686Orientation.signs 27 0x9873986363727691967197618621762132a09740914086b996b8639798b661a590a381939873a27391439671a3414031a62186217621)) = box27686_21_gram1318_run32 := by decide +kernel

private theorem box27686_21_gram1318_run : box27686_21_gram1316_right.bind (run row27686Orientation.signs 59 0x9873986363727691967197618621762132a09740914086b996b8639798b661a590a381939873a27391439671a3414031a6218621762132a0a9409740914043a761a587a390a381939873a27382732173914376a2a3414031a62132a0a940974043a761a587a3a2732173a073a6536352637153717031) = box27686_21_gram1318_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x9873986363727691967197618621762132a09740914086b996b8639798b661a590a381939873a27391439671a3414031a6218621762132a0a9409740914043a761a587a390a381939873a27382732173914376a2a3414031a62132a0a940974043a761a587a3a2732173a073a6536352637153717031 box27686_21_gram1318_run0_eq (box27686_21_gram1318_run32_eq)

def box27686_21_gram1318 : Tree 12 := .close 59 0x9873986363727691967197618621762132a09740914086b996b8639798b661a590a381939873a27391439671a3414031a6218621762132a0a9409740914043a761a587a390a381939873a27382732173914376a2a3414031a62132a0a940974043a761a587a3a2732173a073a6536352637153717031
private theorem box27686_21_gram1318_checked : box27686_21_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1316_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1318_run (by decide +kernel)

def box27686_21_gram1316 : Tree 12 := .split 28 0x32a0a2735273637232a0a27332a090a3a27332a0a940a273a341403132a043a75371a341984084a7a67587a3a273a07375a1a471a051a341 3 7 (47668099006672) box27686_21_gram1317 box27686_21_gram1318
private theorem box27686_21_gram1316_checked : box27686_21_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1312_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1316_run box27686_21_gram1316_left_eq box27686_21_gram1316_right_eq box27686_21_gram1317_checked box27686_21_gram1318_checked

def box27686_21_gram1312 : Tree 12 := .split 8 0x807387a3a34140315073437197317031 1 10 (150695091889019) box27686_21_gram1313 box27686_21_gram1316
private theorem box27686_21_gram1312_checked : box27686_21_gram1312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1311_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1312_run box27686_21_gram1312_left_eq box27686_21_gram1312_right_eq box27686_21_gram1313_checked box27686_21_gram1316_checked

private def box27686_21_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1311_right.bind (run row27686Orientation.signs 8 0x217363725371327075a1437197317031))).map Grid.toRows)
private def box27686_21_gram1319_run0 : Option (Grid 12) := box27686_21_gram1319_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1319_run0_eq : (box27686_21_gram1311_right.bind (run row27686Orientation.signs 8 0x217363725371327075a1437197317031)) = box27686_21_gram1319_run0 := by decide +kernel

private theorem box27686_21_gram1319_run : box27686_21_gram1311_right.bind (run row27686Orientation.signs 8 0x217363725371327075a1437197317031) = box27686_21_gram1319_run0 :=
  box27686_21_gram1319_run0_eq

private def box27686_21_gram1319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1319_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1319_left : Option (Grid 12) := box27686_21_gram1319_leftRows.map Grid.ofRows
private theorem box27686_21_gram1319_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1319_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1319_left := by decide +kernel

private def box27686_21_gram1319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1319_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1319_right : Option (Grid 12) := box27686_21_gram1319_rightRows.map Grid.ofRows
private theorem box27686_21_gram1319_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1319_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1319_right := by decide +kernel

private def box27686_21_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1319_left.bind (run row27686Orientation.signs 10 0x984084a787a38073a341403187a375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1320_run0 : Option (Grid 12) := box27686_21_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1320_run0_eq : (box27686_21_gram1319_left.bind (run row27686Orientation.signs 10 0x984084a787a38073a341403187a375a1a471a371)) = box27686_21_gram1320_run0 := by decide +kernel

private theorem box27686_21_gram1320_run : box27686_21_gram1319_left.bind (run row27686Orientation.signs 10 0x984084a787a38073a341403187a375a1a471a371) = box27686_21_gram1320_run0 :=
  box27686_21_gram1320_run0_eq

private def box27686_21_gram1320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1320_run0 0 0 3 7 (47668099006672) false).map Grid.toRows)
private def box27686_21_gram1320_left : Option (Grid 12) := box27686_21_gram1320_leftRows.map Grid.ofRows
private theorem box27686_21_gram1320_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1320_run0 0 0 3 7 (47668099006672) false = box27686_21_gram1320_left := by decide +kernel

private def box27686_21_gram1320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1320_run0 0 0 3 7 (47668099006672) true).map Grid.toRows)
private def box27686_21_gram1320_right : Option (Grid 12) := box27686_21_gram1320_rightRows.map Grid.ofRows
private theorem box27686_21_gram1320_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1320_run0 0 0 3 7 (47668099006672) true = box27686_21_gram1320_right := by decide +kernel

private def box27686_21_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1320_left.bind (run row27686Orientation.signs 32 0x98b6987396719731862176219740914086b996b898b661a598739143967197319031a621862176219740914061a58193987382734031a6219740914043a761a587a3a2732173a6537653635282a1a34197319031403132709840914084a787a3849352732173807391439043a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1321_run0 : Option (Grid 12) := box27686_21_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1321_run0_eq : (box27686_21_gram1320_left.bind (run row27686Orientation.signs 32 0x98b6987396719731862176219740914086b996b898b661a598739143967197319031a621862176219740914061a58193987382734031a6219740914043a761a587a3a2732173a6537653635282a1a34197319031403132709840914084a787a3849352732173807391439043a3715371437170313270)) = box27686_21_gram1321_run0 := by decide +kernel

private def box27686_21_gram1321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1321_run0.bind (run row27686Orientation.signs 27 0x98b6987396719731862176219740914086b996b898b661a598739143967197319031a621862176219740914061a58193987382734031))).map Grid.toRows)
private def box27686_21_gram1321_run32 : Option (Grid 12) := box27686_21_gram1321_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1321_run32_eq : (box27686_21_gram1321_run0.bind (run row27686Orientation.signs 27 0x98b6987396719731862176219740914086b996b898b661a598739143967197319031a621862176219740914061a58193987382734031)) = box27686_21_gram1321_run32 := by decide +kernel

private theorem box27686_21_gram1321_run : box27686_21_gram1320_left.bind (run row27686Orientation.signs 59 0x98b6987396719731862176219740914086b996b898b661a598739143967197319031a621862176219740914061a58193987382734031a6219740914043a761a587a3a2732173a6537653635282a1a34197319031403132709840914084a787a3849352732173807391439043a3715371437170313270) = box27686_21_gram1321_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b6987396719731862176219740914086b996b898b661a598739143967197319031a621862176219740914061a58193987382734031a6219740914043a761a587a3a2732173a6537653635282a1a34197319031403132709840914084a787a3849352732173807391439043a3715371437170313270 box27686_21_gram1321_run0_eq (box27686_21_gram1321_run32_eq)

def box27686_21_gram1321 : Tree 12 := .close 59 0x98b6987396719731862176219740914086b996b898b661a598739143967197319031a621862176219740914061a58193987382734031a6219740914043a761a587a3a2732173a6537653635282a1a34197319031403132709840914084a787a3849352732173807391439043a3715371437170313270
private theorem box27686_21_gram1321_checked : box27686_21_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1320_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1321_run (by decide +kernel)

private def box27686_21_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1320_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a6218621762161a58193987382739143a6219740914061a587a3a2732173a653765390436352a34140313270984043a7849352738073537170313270))).map Grid.toRows)
private def box27686_21_gram1322_run0 : Option (Grid 12) := box27686_21_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1322_run0_eq : (box27686_21_gram1320_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a6218621762161a58193987382739143a6219740914061a587a3a2732173a653765390436352a34140313270984043a7849352738073537170313270)) = box27686_21_gram1322_run0 := by decide +kernel

private def box27686_21_gram1322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1322_run0.bind (run row27686Orientation.signs 4 0x862186b996b898b6))).map Grid.toRows)
private def box27686_21_gram1322_run32 : Option (Grid 12) := box27686_21_gram1322_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1322_run32_eq : (box27686_21_gram1322_run0.bind (run row27686Orientation.signs 4 0x862186b996b898b6)) = box27686_21_gram1322_run32 := by decide +kernel

private theorem box27686_21_gram1322_run : box27686_21_gram1320_right.bind (run row27686Orientation.signs 36 0x862186b996b898b661a59671a6218621762161a58193987382739143a6219740914061a587a3a2732173a653765390436352a34140313270984043a7849352738073537170313270) = box27686_21_gram1322_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x862186b996b898b661a59671a6218621762161a58193987382739143a6219740914061a587a3a2732173a653765390436352a34140313270984043a7849352738073537170313270 box27686_21_gram1322_run0_eq (box27686_21_gram1322_run32_eq)

def box27686_21_gram1322 : Tree 12 := .close 36 0x862186b996b898b661a59671a6218621762161a58193987382739143a6219740914061a587a3a2732173a653765390436352a34140313270984043a7849352738073537170313270
private theorem box27686_21_gram1322_checked : box27686_21_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1320_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1322_run (by decide +kernel)

def box27686_21_gram1320 : Tree 12 := .split 10 0x984084a787a38073a341403187a375a1a471a371 3 7 (47668099006672) box27686_21_gram1321 box27686_21_gram1322
private theorem box27686_21_gram1320_checked : box27686_21_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1319_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1320_run box27686_21_gram1320_left_eq box27686_21_gram1320_right_eq box27686_21_gram1321_checked box27686_21_gram1322_checked

private def box27686_21_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1319_right.bind (run row27686Orientation.signs 32 0x869186b996b898b6862186b996b898b661a58193987382739671a621862176219740914086b961a587a38193987396719741a3419031a62176219740914061a5a2738273914390314031a62143a761a587a376929671a62192a0a9409740914061a592a34031a62161a5a0519741a3415031a621a9409840914084a743a761a587a38493a273a65376539143904363525371a34150414031984084a743a7a67587a380a35273a073807387a175a1a471a341))).map Grid.toRows)
private def box27686_21_gram1323_run0 : Option (Grid 12) := box27686_21_gram1323_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1323_run0_eq : (box27686_21_gram1319_right.bind (run row27686Orientation.signs 32 0x869186b996b898b6862186b996b898b661a58193987382739671a621862176219740914086b961a587a38193987396719741a3419031a62176219740914061a5a2738273914390314031a62143a761a587a376929671a62192a0a9409740914061a592a34031a62161a5a0519741a3415031a621a9409840914084a743a761a587a38493a273a65376539143904363525371a34150414031984084a743a7a67587a380a35273a073807387a175a1a471a341)) = box27686_21_gram1323_run0 := by decide +kernel

private def box27686_21_gram1323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1323_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b6862186b996b898b661a58193987382739671a621862176219740914086b961a587a38193987396719741a3419031a62176219740914061a5a2738273914390314031a62143a761a587a376929671a62192a0a9409740914061a592a34031a62161a5a0519741a3415031))).map Grid.toRows)
private def box27686_21_gram1323_run32 : Option (Grid 12) := box27686_21_gram1323_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1323_run32_eq : (box27686_21_gram1323_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b6862186b996b898b661a58193987382739671a621862176219740914086b961a587a38193987396719741a3419031a62176219740914061a5a2738273914390314031a62143a761a587a376929671a62192a0a9409740914061a592a34031a62161a5a0519741a3415031)) = box27686_21_gram1323_run32 := by decide +kernel

private def box27686_21_gram1323_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1323_run32.bind (run row27686Orientation.signs 25 0x869186b996b898b6862186b996b898b661a58193987382739671a621862176219740914086b961a587a38193987396719741))).map Grid.toRows)
private def box27686_21_gram1323_run64 : Option (Grid 12) := box27686_21_gram1323_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1323_run64_eq : (box27686_21_gram1323_run32.bind (run row27686Orientation.signs 25 0x869186b996b898b6862186b996b898b661a58193987382739671a621862176219740914086b961a587a38193987396719741)) = box27686_21_gram1323_run64 := by decide +kernel

private theorem box27686_21_gram1323_run : box27686_21_gram1319_right.bind (run row27686Orientation.signs 89 0x869186b996b898b6862186b996b898b661a58193987382739671a621862176219740914086b961a587a38193987396719741a3419031a62176219740914061a5a2738273914390314031a62143a761a587a376929671a62192a0a9409740914061a592a34031a62161a5a0519741a3415031a621a9409840914084a743a761a587a38493a273a65376539143904363525371a34150414031984084a743a7a67587a380a35273a073807387a175a1a471a341) = box27686_21_gram1323_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x869186b996b898b6862186b996b898b661a58193987382739671a621862176219740914086b961a587a38193987396719741a3419031a62176219740914061a5a2738273914390314031a62143a761a587a376929671a62192a0a9409740914061a592a34031a62161a5a0519741a3415031a621a9409840914084a743a761a587a38493a273a65376539143904363525371a34150414031984084a743a7a67587a380a35273a073807387a175a1a471a341 box27686_21_gram1323_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x869186b996b898b6862186b996b898b661a58193987382739671a621862176219740914086b961a587a38193987396719741a3419031a62176219740914061a5a2738273914390314031a62143a761a587a376929671a62192a0a9409740914061a592a34031a62161a5a0519741a3415031 box27686_21_gram1323_run32_eq (box27686_21_gram1323_run64_eq))

def box27686_21_gram1323 : Tree 12 := .close 89 0x869186b996b898b6862186b996b898b661a58193987382739671a621862176219740914086b961a587a38193987396719741a3419031a62176219740914061a5a2738273914390314031a62143a761a587a376929671a62192a0a9409740914061a592a34031a62161a5a0519741a3415031a621a9409840914084a743a761a587a38493a273a65376539143904363525371a34150414031984084a743a7a67587a380a35273a073807387a175a1a471a341
private theorem box27686_21_gram1323_checked : box27686_21_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1319_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1323_run (by decide +kernel)

def box27686_21_gram1319 : Tree 12 := .split 8 0x217363725371327075a1437197317031 1 10 (150695091889019) box27686_21_gram1320 box27686_21_gram1323
private theorem box27686_21_gram1319_checked : box27686_21_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1311_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1319_run box27686_21_gram1319_left_eq box27686_21_gram1319_right_eq box27686_21_gram1320_checked box27686_21_gram1323_checked

def box27686_21_gram1311 : Tree 12 := .split 2 0x92303270 1 7 (-82107188418115) box27686_21_gram1312 box27686_21_gram1319
theorem box27686_21_gram1311_checked : box27686_21_gram1311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1310_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1311_run box27686_21_gram1311_left_eq box27686_21_gram1311_right_eq box27686_21_gram1312_checked box27686_21_gram1319_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
