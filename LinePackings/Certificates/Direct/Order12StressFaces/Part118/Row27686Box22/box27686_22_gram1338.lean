module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1337_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_22_gram1338_run0 : Option (Grid 12) := box27686_22_gram1338_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1338_run0_eq : (box27686_22_gram1337_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_22_gram1338_run0 := by decide +kernel

private theorem box27686_22_gram1338_run : box27686_22_gram1337_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_22_gram1338_run0 :=
  box27686_22_gram1338_run0_eq

private def box27686_22_gram1338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1338_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram1338_left : Option (Grid 12) := box27686_22_gram1338_leftRows.map Grid.ofRows
private theorem box27686_22_gram1338_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1338_run0 0 0 3 7 (30273693016142) false = box27686_22_gram1338_left := by decide +kernel

private def box27686_22_gram1338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1338_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram1338_right : Option (Grid 12) := box27686_22_gram1338_rightRows.map Grid.ofRows
private theorem box27686_22_gram1338_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1338_run0 0 0 3 7 (30273693016142) true = box27686_22_gram1338_right := by decide +kernel

private theorem box27686_22_gram1339_run : box27686_22_gram1338_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1338_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1338_left

private def box27686_22_gram1339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1338_left 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1339_left : Option (Grid 12) := box27686_22_gram1339_leftRows.map Grid.ofRows
private theorem box27686_22_gram1339_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1338_left 0 0 1 7 (-82539853424831) false = box27686_22_gram1339_left := by decide +kernel

private def box27686_22_gram1339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1338_left 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1339_right : Option (Grid 12) := box27686_22_gram1339_rightRows.map Grid.ofRows
private theorem box27686_22_gram1339_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1338_left 0 0 1 7 (-82539853424831) true = box27686_22_gram1339_right := by decide +kernel

private def box27686_22_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1339_left.bind (run row27686Orientation.signs 21 0x984084a7879384939871a9409740914087a3a0738073a34197314031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_22_gram1340_run0 : Option (Grid 12) := box27686_22_gram1340_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1340_run0_eq : (box27686_22_gram1339_left.bind (run row27686Orientation.signs 21 0x984084a7879384939871a9409740914087a3a0738073a34197314031327087a39143a471a37143717031)) = box27686_22_gram1340_run0 := by decide +kernel

private theorem box27686_22_gram1340_run : box27686_22_gram1339_left.bind (run row27686Orientation.signs 21 0x984084a7879384939871a9409740914087a3a0738073a34197314031327087a39143a471a37143717031) = box27686_22_gram1340_run0 :=
  box27686_22_gram1340_run0_eq

private def box27686_22_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1340_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1340_left : Option (Grid 12) := box27686_22_gram1340_leftRows.map Grid.ofRows
private theorem box27686_22_gram1340_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1340_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1340_left := by decide +kernel

private def box27686_22_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1340_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1340_right : Option (Grid 12) := box27686_22_gram1340_rightRows.map Grid.ofRows
private theorem box27686_22_gram1340_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1340_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1340_right := by decide +kernel

private def box27686_22_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1340_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b792973192a032a0b398b794a094917498a390a3a983978398735371a341a041a490a94087a390a3a983a273a07375a1a471a371a341))).map Grid.toRows)
private def box27686_22_gram1341_run0 : Option (Grid 12) := box27686_22_gram1341_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1341_run0_eq : (box27686_22_gram1340_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b792973192a032a0b398b794a094917498a390a3a983978398735371a341a041a490a94087a390a3a983a273a07375a1a471a371a341)) = box27686_22_gram1341_run0 := by decide +kernel

private theorem box27686_22_gram1341_run : box27686_22_gram1340_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b792973192a032a0b398b794a094917498a390a3a983978398735371a341a041a490a94087a390a3a983a273a07375a1a471a371a341) = box27686_22_gram1341_run0 :=
  box27686_22_gram1341_run0_eq

def box27686_22_gram1341 : Tree 12 := .close 32 0x52b6b2a3b573a2735273b792973192a032a0b398b794a094917498a390a3a983978398735371a341a041a490a94087a390a3a983a273a07375a1a471a371a341
private theorem box27686_22_gram1341_checked : box27686_22_gram1341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1340_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1341_run (by decide +kernel)

private def box27686_22_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1340_right.bind (run row27686Orientation.signs 24 0x9140b39898738741a940974090a38471a0515031a94087a390a38193a9839873a0735371a34187a3507375a1a471a341))).map Grid.toRows)
private def box27686_22_gram1342_run0 : Option (Grid 12) := box27686_22_gram1342_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1342_run0_eq : (box27686_22_gram1340_right.bind (run row27686Orientation.signs 24 0x9140b39898738741a940974090a38471a0515031a94087a390a38193a9839873a0735371a34187a3507375a1a471a341)) = box27686_22_gram1342_run0 := by decide +kernel

private theorem box27686_22_gram1342_run : box27686_22_gram1340_right.bind (run row27686Orientation.signs 24 0x9140b39898738741a940974090a38471a0515031a94087a390a38193a9839873a0735371a34187a3507375a1a471a341) = box27686_22_gram1342_run0 :=
  box27686_22_gram1342_run0_eq

private def box27686_22_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1342_run0 0 0 3 7 (24348269581072) false).map Grid.toRows)
private def box27686_22_gram1342_left : Option (Grid 12) := box27686_22_gram1342_leftRows.map Grid.ofRows
private theorem box27686_22_gram1342_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1342_run0 0 0 3 7 (24348269581072) false = box27686_22_gram1342_left := by decide +kernel

private def box27686_22_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1342_run0 0 0 3 7 (24348269581072) true).map Grid.toRows)
private def box27686_22_gram1342_right : Option (Grid 12) := box27686_22_gram1342_rightRows.map Grid.ofRows
private theorem box27686_22_gram1342_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1342_run0 0 0 3 7 (24348269581072) true = box27686_22_gram1342_right := by decide +kernel

private def box27686_22_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1342_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273ba81b78187413270b398b198b794917498a397a38493b193a983987381739143a37153714371))).map Grid.toRows)
private def box27686_22_gram1343_run0 : Option (Grid 12) := box27686_22_gram1343_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1343_run0_eq : (box27686_22_gram1342_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273ba81b78187413270b398b198b794917498a397a38493b193a983987381739143a37153714371)) = box27686_22_gram1343_run0 := by decide +kernel

private theorem box27686_22_gram1343_run : box27686_22_gram1342_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273ba81b78187413270b398b198b794917498a397a38493b193a983987381739143a37153714371) = box27686_22_gram1343_run0 :=
  box27686_22_gram1343_run0_eq

def box27686_22_gram1343 : Tree 12 := .close 24 0x52b6b2a3b573a2735273ba81b78187413270b398b198b794917498a397a38493b193a983987381739143a37153714371
private theorem box27686_22_gram1343_checked : box27686_22_gram1343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1342_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1343_run (by decide +kernel)

private def box27686_22_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1342_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273ba81b7818741b398b198b794917498a397a38493b193a9839143a3714371))).map Grid.toRows)
private def box27686_22_gram1344_run0 : Option (Grid 12) := box27686_22_gram1344_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1344_run0_eq : (box27686_22_gram1342_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273ba81b7818741b398b198b794917498a397a38493b193a9839143a3714371)) = box27686_22_gram1344_run0 := by decide +kernel

private theorem box27686_22_gram1344_run : box27686_22_gram1342_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273ba81b7818741b398b198b794917498a397a38493b193a9839143a3714371) = box27686_22_gram1344_run0 :=
  box27686_22_gram1344_run0_eq

def box27686_22_gram1344 : Tree 12 := .close 20 0x52b6b2a3b573a2735273ba81b7818741b398b198b794917498a397a38493b193a9839143a3714371
private theorem box27686_22_gram1344_checked : box27686_22_gram1344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1342_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1344_run (by decide +kernel)

def box27686_22_gram1342 : Tree 12 := .split 24 0x9140b39898738741a940974090a38471a0515031a94087a390a38193a9839873a0735371a34187a3507375a1a471a341 3 7 (24348269581072) box27686_22_gram1343 box27686_22_gram1344
private theorem box27686_22_gram1342_checked : box27686_22_gram1342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1340_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1342_run box27686_22_gram1342_left_eq box27686_22_gram1342_right_eq box27686_22_gram1343_checked box27686_22_gram1344_checked

def box27686_22_gram1340 : Tree 12 := .split 21 0x984084a7879384939871a9409740914087a3a0738073a34197314031327087a39143a471a37143717031 1 10 (128174959840615) box27686_22_gram1341 box27686_22_gram1342
private theorem box27686_22_gram1340_checked : box27686_22_gram1340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1339_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1340_run box27686_22_gram1340_left_eq box27686_22_gram1340_right_eq box27686_22_gram1341_checked box27686_22_gram1342_checked

private def box27686_22_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1339_right.bind (run row27686Orientation.signs 22 0xa9409840849384732173a07380739853954363728571547150314031327087a3a471a3716371537143717031))).map Grid.toRows)
private def box27686_22_gram1345_run0 : Option (Grid 12) := box27686_22_gram1345_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1345_run0_eq : (box27686_22_gram1339_right.bind (run row27686Orientation.signs 22 0xa9409840849384732173a07380739853954363728571547150314031327087a3a471a3716371537143717031)) = box27686_22_gram1345_run0 := by decide +kernel

private theorem box27686_22_gram1345_run : box27686_22_gram1339_right.bind (run row27686Orientation.signs 22 0xa9409840849384732173a07380739853954363728571547150314031327087a3a471a3716371537143717031) = box27686_22_gram1345_run0 :=
  box27686_22_gram1345_run0_eq

private def box27686_22_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1345_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1345_left : Option (Grid 12) := box27686_22_gram1345_leftRows.map Grid.ofRows
private theorem box27686_22_gram1345_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1345_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1345_left := by decide +kernel

private def box27686_22_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1345_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1345_right : Option (Grid 12) := box27686_22_gram1345_rightRows.map Grid.ofRows
private theorem box27686_22_gram1345_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1345_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1345_right := by decide +kernel

private def box27686_22_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1345_left.bind (run row27686Orientation.signs 32 0xa96596a3a693a65395626352a94063b996b8b39898a392a390a35273a05186213270a94061a590a3a273827381732173a0735073a6536352a05170518741504150313270a9409840957487a390a38493a983978352738173a0738471547153717051a341a940984084a787a390a380a3a983a0738073507387a175a1a471a371a341))).map Grid.toRows)
private def box27686_22_gram1346_run0 : Option (Grid 12) := box27686_22_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1346_run0_eq : (box27686_22_gram1345_left.bind (run row27686Orientation.signs 32 0xa96596a3a693a65395626352a94063b996b8b39898a392a390a35273a05186213270a94061a590a3a273827381732173a0735073a6536352a05170518741504150313270a9409840957487a390a38493a983978352738173a0738471547153717051a341a940984084a787a390a380a3a983a0738073507387a175a1a471a371a341)) = box27686_22_gram1346_run0 := by decide +kernel

private def box27686_22_gram1346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1346_run0.bind (run row27686Orientation.signs 32 0xa96596a3a693a65395626352a94063b996b8b39898a392a390a35273a05186213270a94061a590a3a273827381732173a0735073a6536352a0517051874150415031))).map Grid.toRows)
private def box27686_22_gram1346_run32 : Option (Grid 12) := box27686_22_gram1346_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1346_run32_eq : (box27686_22_gram1346_run0.bind (run row27686Orientation.signs 32 0xa96596a3a693a65395626352a94063b996b8b39898a392a390a35273a05186213270a94061a590a3a273827381732173a0735073a6536352a0517051874150415031)) = box27686_22_gram1346_run32 := by decide +kernel

private def box27686_22_gram1346_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1346_run32.bind (run row27686Orientation.signs 1 0xa965))).map Grid.toRows)
private def box27686_22_gram1346_run64 : Option (Grid 12) := box27686_22_gram1346_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1346_run64_eq : (box27686_22_gram1346_run32.bind (run row27686Orientation.signs 1 0xa965)) = box27686_22_gram1346_run64 := by decide +kernel

private theorem box27686_22_gram1346_run : box27686_22_gram1345_left.bind (run row27686Orientation.signs 65 0xa96596a3a693a65395626352a94063b996b8b39898a392a390a35273a05186213270a94061a590a3a273827381732173a0735073a6536352a05170518741504150313270a9409840957487a390a38493a983978352738173a0738471547153717051a341a940984084a787a390a380a3a983a0738073507387a175a1a471a371a341) = box27686_22_gram1346_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xa96596a3a693a65395626352a94063b996b8b39898a392a390a35273a05186213270a94061a590a3a273827381732173a0735073a6536352a05170518741504150313270a9409840957487a390a38493a983978352738173a0738471547153717051a341a940984084a787a390a380a3a983a0738073507387a175a1a471a371a341 box27686_22_gram1346_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xa96596a3a693a65395626352a94063b996b8b39898a392a390a35273a05186213270a94061a590a3a273827381732173a0735073a6536352a0517051874150415031 box27686_22_gram1346_run32_eq (box27686_22_gram1346_run64_eq))

def box27686_22_gram1346 : Tree 12 := .close 65 0xa96596a3a693a65395626352a94063b996b8b39898a392a390a35273a05186213270a94061a590a3a273827381732173a0735073a6536352a05170518741504150313270a9409840957487a390a38493a983978352738173a0738471547153717051a341a940984084a787a390a380a3a983a0738073507387a175a1a471a371a341
private theorem box27686_22_gram1346_checked : box27686_22_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1345_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1346_run (by decide +kernel)

private def box27686_22_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1345_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a621a940984061a58471a62161a5a62161a587a1a62161a581738073a65363526320605287a3a2735273a0735371a34184a7a67587a175a1a471))).map Grid.toRows)
private def box27686_22_gram1347_run0 : Option (Grid 12) := box27686_22_gram1347_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1347_run0_eq : (box27686_22_gram1345_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a621a940984061a58471a62161a5a62161a587a1a62161a581738073a65363526320605287a3a2735273a0735371a34184a7a67587a175a1a471)) = box27686_22_gram1347_run0 := by decide +kernel

private def box27686_22_gram1347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1347_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a62161a5a621))).map Grid.toRows)
private def box27686_22_gram1347_run32 : Option (Grid 12) := box27686_22_gram1347_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1347_run32_eq : (box27686_22_gram1347_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a62161a5a621)) = box27686_22_gram1347_run32 := by decide +kernel

private theorem box27686_22_gram1347_run : box27686_22_gram1345_right.bind (run row27686Orientation.signs 38 0x61a5a62161a5a62161a5a62161a5a62161a5a621a940984061a58471a62161a5a62161a587a1a62161a581738073a65363526320605287a3a2735273a0735371a34184a7a67587a175a1a471) = box27686_22_gram1347_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a62161a5a62161a5a62161a5a62161a5a621a940984061a58471a62161a5a62161a587a1a62161a581738073a65363526320605287a3a2735273a0735371a34184a7a67587a175a1a471 box27686_22_gram1347_run0_eq (box27686_22_gram1347_run32_eq)

private def box27686_22_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1347_run32 0 0 3 7 (24348269581072) false).map Grid.toRows)
private def box27686_22_gram1347_left : Option (Grid 12) := box27686_22_gram1347_leftRows.map Grid.ofRows
private theorem box27686_22_gram1347_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1347_run32 0 0 3 7 (24348269581072) false = box27686_22_gram1347_left := by decide +kernel

private def box27686_22_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1347_run32 0 0 3 7 (24348269581072) true).map Grid.toRows)
private def box27686_22_gram1347_right : Option (Grid 12) := box27686_22_gram1347_rightRows.map Grid.ofRows
private theorem box27686_22_gram1347_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1347_run32 0 0 3 7 (24348269581072) true = box27686_22_gram1347_right := by decide +kernel

private def box27686_22_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1347_left.bind (run row27686Orientation.signs 32 0x409898b69671847186217621914086b996b861a596a398738273817321738073769263529671a621862192a03270a940974097a387a392a390a3a983a2738273527381732173a07376539143a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1348_run0 : Option (Grid 12) := box27686_22_gram1348_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1348_run0_eq : (box27686_22_gram1347_left.bind (run row27686Orientation.signs 32 0x409898b69671847186217621914086b996b861a596a398738273817321738073769263529671a621862192a03270a940974097a387a392a390a3a983a2738273527381732173a07376539143a3715371437170313270)) = box27686_22_gram1348_run0 := by decide +kernel

private def box27686_22_gram1348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1348_run0.bind (run row27686Orientation.signs 11 0x409898b69671847186217621914086b996b861a596a3))).map Grid.toRows)
private def box27686_22_gram1348_run32 : Option (Grid 12) := box27686_22_gram1348_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1348_run32_eq : (box27686_22_gram1348_run0.bind (run row27686Orientation.signs 11 0x409898b69671847186217621914086b996b861a596a3)) = box27686_22_gram1348_run32 := by decide +kernel

private theorem box27686_22_gram1348_run : box27686_22_gram1347_left.bind (run row27686Orientation.signs 43 0x409898b69671847186217621914086b996b861a596a398738273817321738073769263529671a621862192a03270a940974097a387a392a390a3a983a2738273527381732173a07376539143a3715371437170313270) = box27686_22_gram1348_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409898b69671847186217621914086b996b861a596a398738273817321738073769263529671a621862192a03270a940974097a387a392a390a3a983a2738273527381732173a07376539143a3715371437170313270 box27686_22_gram1348_run0_eq (box27686_22_gram1348_run32_eq)

def box27686_22_gram1348 : Tree 12 := .close 43 0x409898b69671847186217621914086b996b861a596a398738273817321738073769263529671a621862192a03270a940974097a387a392a390a3a983a2738273527381732173a07376539143a3715371437170313270
private theorem box27686_22_gram1348_checked : box27686_22_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1347_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1348_run (by decide +kernel)

private def box27686_22_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1347_right.bind (run row27686Orientation.signs 32 0x529696a5a693a983a38295629671957182617621632192a0a9409740914086b996b861a596a392a39873a27382735273817321736352967187414031a62186213270a940974061a597a387a382a390a38493a983a2738273527381732173a07376539143a3716371537143717031a6213270))).map Grid.toRows)
private def box27686_22_gram1349_run0 : Option (Grid 12) := box27686_22_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1349_run0_eq : (box27686_22_gram1347_right.bind (run row27686Orientation.signs 32 0x529696a5a693a983a38295629671957182617621632192a0a9409740914086b996b861a596a392a39873a27382735273817321736352967187414031a62186213270a940974061a597a387a382a390a38493a983a2738273527381732173a07376539143a3716371537143717031a6213270)) = box27686_22_gram1349_run0 := by decide +kernel

private def box27686_22_gram1349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1349_run0.bind (run row27686Orientation.signs 25 0x529696a5a693a983a38295629671957182617621632192a0a9409740914086b996b861a596a392a39873a273827352738173))).map Grid.toRows)
private def box27686_22_gram1349_run32 : Option (Grid 12) := box27686_22_gram1349_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1349_run32_eq : (box27686_22_gram1349_run0.bind (run row27686Orientation.signs 25 0x529696a5a693a983a38295629671957182617621632192a0a9409740914086b996b861a596a392a39873a273827352738173)) = box27686_22_gram1349_run32 := by decide +kernel

private theorem box27686_22_gram1349_run : box27686_22_gram1347_right.bind (run row27686Orientation.signs 57 0x529696a5a693a983a38295629671957182617621632192a0a9409740914086b996b861a596a392a39873a27382735273817321736352967187414031a62186213270a940974061a597a387a382a390a38493a983a2738273527381732173a07376539143a3716371537143717031a6213270) = box27686_22_gram1349_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x529696a5a693a983a38295629671957182617621632192a0a9409740914086b996b861a596a392a39873a27382735273817321736352967187414031a62186213270a940974061a597a387a382a390a38493a983a2738273527381732173a07376539143a3716371537143717031a6213270 box27686_22_gram1349_run0_eq (box27686_22_gram1349_run32_eq)

def box27686_22_gram1349 : Tree 12 := .close 57 0x529696a5a693a983a38295629671957182617621632192a0a9409740914086b996b861a596a392a39873a27382735273817321736352967187414031a62186213270a940974061a597a387a382a390a38493a983a2738273527381732173a07376539143a3716371537143717031a6213270
private theorem box27686_22_gram1349_checked : box27686_22_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1347_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1349_run (by decide +kernel)

def box27686_22_gram1347 : Tree 12 := .split 38 0x61a5a62161a5a62161a5a62161a5a62161a5a621a940984061a58471a62161a5a62161a587a1a62161a581738073a65363526320605287a3a2735273a0735371a34184a7a67587a175a1a471 3 7 (24348269581072) box27686_22_gram1348 box27686_22_gram1349
private theorem box27686_22_gram1347_checked : box27686_22_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1345_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1347_run box27686_22_gram1347_left_eq box27686_22_gram1347_right_eq box27686_22_gram1348_checked box27686_22_gram1349_checked

def box27686_22_gram1345 : Tree 12 := .split 22 0xa9409840849384732173a07380739853954363728571547150314031327087a3a471a3716371537143717031 1 10 (128174959840615) box27686_22_gram1346 box27686_22_gram1347
private theorem box27686_22_gram1345_checked : box27686_22_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1339_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1345_run box27686_22_gram1345_left_eq box27686_22_gram1345_right_eq box27686_22_gram1346_checked box27686_22_gram1347_checked

def box27686_22_gram1339 : Tree 12 := .split 0 0x0 1 7 (-82539853424831) box27686_22_gram1340 box27686_22_gram1345
private theorem box27686_22_gram1339_checked : box27686_22_gram1339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1338_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1339_run box27686_22_gram1339_left_eq box27686_22_gram1339_right_eq box27686_22_gram1340_checked box27686_22_gram1345_checked

private def box27686_22_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1338_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_22_gram1350_run0 : Option (Grid 12) := box27686_22_gram1350_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1350_run0_eq : (box27686_22_gram1338_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_22_gram1350_run0 := by decide +kernel

private theorem box27686_22_gram1350_run : box27686_22_gram1338_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_22_gram1350_run0 :=
  box27686_22_gram1350_run0_eq

private def box27686_22_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1350_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1350_left : Option (Grid 12) := box27686_22_gram1350_leftRows.map Grid.ofRows
private theorem box27686_22_gram1350_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1350_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1350_left := by decide +kernel

private def box27686_22_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1350_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1350_right : Option (Grid 12) := box27686_22_gram1350_rightRows.map Grid.ofRows
private theorem box27686_22_gram1350_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1350_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1350_right := by decide +kernel

private def box27686_22_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1350_left.bind (run row27686Orientation.signs 18 0x84939873987150419740914087a32173a341403132709143a4715471a371437197317031))).map Grid.toRows)
private def box27686_22_gram1351_run0 : Option (Grid 12) := box27686_22_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1351_run0_eq : (box27686_22_gram1350_left.bind (run row27686Orientation.signs 18 0x84939873987150419740914087a32173a341403132709143a4715471a371437197317031)) = box27686_22_gram1351_run0 := by decide +kernel

private theorem box27686_22_gram1351_run : box27686_22_gram1350_left.bind (run row27686Orientation.signs 18 0x84939873987150419740914087a32173a341403132709143a4715471a371437197317031) = box27686_22_gram1351_run0 :=
  box27686_22_gram1351_run0_eq

private def box27686_22_gram1351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1351_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1351_left : Option (Grid 12) := box27686_22_gram1351_leftRows.map Grid.ofRows
private theorem box27686_22_gram1351_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1351_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1351_left := by decide +kernel

private def box27686_22_gram1351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1351_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1351_right : Option (Grid 12) := box27686_22_gram1351_rightRows.map Grid.ofRows
private theorem box27686_22_gram1351_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1351_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1351_right := by decide +kernel

private def box27686_22_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1351_left.bind (run row27686Orientation.signs 10 0xa094a084a98380738741a34187a3a073a471a371))).map Grid.toRows)
private def box27686_22_gram1352_run0 : Option (Grid 12) := box27686_22_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1352_run0_eq : (box27686_22_gram1351_left.bind (run row27686Orientation.signs 10 0xa094a084a98380738741a34187a3a073a471a371)) = box27686_22_gram1352_run0 := by decide +kernel

private theorem box27686_22_gram1352_run : box27686_22_gram1351_left.bind (run row27686Orientation.signs 10 0xa094a084a98380738741a34187a3a073a471a371) = box27686_22_gram1352_run0 :=
  box27686_22_gram1352_run0_eq

def box27686_22_gram1352 : Tree 12 := .close 10 0xa094a084a98380738741a34187a3a073a471a371
private theorem box27686_22_gram1352_checked : box27686_22_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1351_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1352_run (by decide +kernel)

private def box27686_22_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1351_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a273ba81b7818741b398b198917498a3b793b19381939783a940b398917498a387a390a3a9839783987352738471a341a94087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram1353_run0 : Option (Grid 12) := box27686_22_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1353_run0_eq : (box27686_22_gram1351_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a273ba81b7818741b398b198917498a3b793b19381939783a940b398917498a387a390a3a9839783987352738471a341a94087a3a07375a1a471a051a341)) = box27686_22_gram1353_run0 := by decide +kernel

private def box27686_22_gram1353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1353_run0.bind (run row27686Orientation.signs 3 0xa15252b6b2a3))).map Grid.toRows)
private def box27686_22_gram1353_run32 : Option (Grid 12) := box27686_22_gram1353_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1353_run32_eq : (box27686_22_gram1353_run0.bind (run row27686Orientation.signs 3 0xa15252b6b2a3)) = box27686_22_gram1353_run32 := by decide +kernel

private theorem box27686_22_gram1353_run : box27686_22_gram1351_right.bind (run row27686Orientation.signs 35 0xa15252b6b2a3b573a273ba81b7818741b398b198917498a3b793b19381939783a940b398917498a387a390a3a9839783987352738471a341a94087a3a07375a1a471a051a341) = box27686_22_gram1353_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa15252b6b2a3b573a273ba81b7818741b398b198917498a3b793b19381939783a940b398917498a387a390a3a9839783987352738471a341a94087a3a07375a1a471a051a341 box27686_22_gram1353_run0_eq (box27686_22_gram1353_run32_eq)

def box27686_22_gram1353 : Tree 12 := .close 35 0xa15252b6b2a3b573a273ba81b7818741b398b198917498a3b793b19381939783a940b398917498a387a390a3a9839783987352738471a341a94087a3a07375a1a471a051a341
private theorem box27686_22_gram1353_checked : box27686_22_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1351_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1353_run (by decide +kernel)

def box27686_22_gram1351 : Tree 12 := .split 18 0x84939873987150419740914087a32173a341403132709143a4715471a371437197317031 1 10 (128174959840615) box27686_22_gram1352 box27686_22_gram1353
private theorem box27686_22_gram1351_checked : box27686_22_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1350_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1351_run box27686_22_gram1351_left_eq box27686_22_gram1351_right_eq box27686_22_gram1352_checked box27686_22_gram1353_checked

private def box27686_22_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1350_right.bind (run row27686Orientation.signs 11 0x9740849398719731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_22_gram1354_run0 : Option (Grid 12) := box27686_22_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1354_run0_eq : (box27686_22_gram1350_right.bind (run row27686Orientation.signs 11 0x9740849398719731403187a39143a471a37143717031)) = box27686_22_gram1354_run0 := by decide +kernel

private theorem box27686_22_gram1354_run : box27686_22_gram1350_right.bind (run row27686Orientation.signs 11 0x9740849398719731403187a39143a471a37143717031) = box27686_22_gram1354_run0 :=
  box27686_22_gram1354_run0_eq

private def box27686_22_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1354_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1354_left : Option (Grid 12) := box27686_22_gram1354_leftRows.map Grid.ofRows
private theorem box27686_22_gram1354_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1354_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1354_left := by decide +kernel

private def box27686_22_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1354_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1354_right : Option (Grid 12) := box27686_22_gram1354_rightRows.map Grid.ofRows
private theorem box27686_22_gram1354_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1354_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1354_right := by decide +kernel

private def box27686_22_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1354_left.bind (run row27686Orientation.signs 32 0xb562b532b28182b9b3a8b2a8b19852b6b1a5b265b2a38193b57382739173b792ba3287a1b39852b6b265917498a3b2a392a381939783b573a2735273217387a1ba81b781874192a03270a94097409140b398b198b794917498a390a3b19381939783a0738471a051705150415031a9409140b398917498a387a390a38493a98397839873a0735371a341a940984084a787a380a3a07387a175a154a1a471a371a341))).map Grid.toRows)
private def box27686_22_gram1355_run0 : Option (Grid 12) := box27686_22_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1355_run0_eq : (box27686_22_gram1354_left.bind (run row27686Orientation.signs 32 0xb562b532b28182b9b3a8b2a8b19852b6b1a5b265b2a38193b57382739173b792ba3287a1b39852b6b265917498a3b2a392a381939783b573a2735273217387a1ba81b781874192a03270a94097409140b398b198b794917498a390a3b19381939783a0738471a051705150415031a9409140b398917498a387a390a38493a98397839873a0735371a341a940984084a787a380a3a07387a175a154a1a471a371a341)) = box27686_22_gram1355_run0 := by decide +kernel

private def box27686_22_gram1355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1355_run0.bind (run row27686Orientation.signs 32 0xb562b532b28182b9b3a8b2a8b19852b6b1a5b265b2a38193b57382739173b792ba3287a1b39852b6b265917498a3b2a392a381939783b573a2735273217387a1ba81b781874192a03270a94097409140b398b198b794917498a390a3b19381939783))).map Grid.toRows)
private def box27686_22_gram1355_run32 : Option (Grid 12) := box27686_22_gram1355_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1355_run32_eq : (box27686_22_gram1355_run0.bind (run row27686Orientation.signs 32 0xb562b532b28182b9b3a8b2a8b19852b6b1a5b265b2a38193b57382739173b792ba3287a1b39852b6b265917498a3b2a392a381939783b573a2735273217387a1ba81b781874192a03270a94097409140b398b198b794917498a390a3b19381939783)) = box27686_22_gram1355_run32 := by decide +kernel

private def box27686_22_gram1355_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1355_run32.bind (run row27686Orientation.signs 17 0xb562b532b28182b9b3a8b2a8b19852b6b1a5b265b2a38193b57382739173b792ba32))).map Grid.toRows)
private def box27686_22_gram1355_run64 : Option (Grid 12) := box27686_22_gram1355_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1355_run64_eq : (box27686_22_gram1355_run32.bind (run row27686Orientation.signs 17 0xb562b532b28182b9b3a8b2a8b19852b6b1a5b265b2a38193b57382739173b792ba32)) = box27686_22_gram1355_run64 := by decide +kernel

private theorem box27686_22_gram1355_run : box27686_22_gram1354_left.bind (run row27686Orientation.signs 81 0xb562b532b28182b9b3a8b2a8b19852b6b1a5b265b2a38193b57382739173b792ba3287a1b39852b6b265917498a3b2a392a381939783b573a2735273217387a1ba81b781874192a03270a94097409140b398b198b794917498a390a3b19381939783a0738471a051705150415031a9409140b398917498a387a390a38493a98397839873a0735371a341a940984084a787a380a3a07387a175a154a1a471a371a341) = box27686_22_gram1355_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xb562b532b28182b9b3a8b2a8b19852b6b1a5b265b2a38193b57382739173b792ba3287a1b39852b6b265917498a3b2a392a381939783b573a2735273217387a1ba81b781874192a03270a94097409140b398b198b794917498a390a3b19381939783a0738471a051705150415031a9409140b398917498a387a390a38493a98397839873a0735371a341a940984084a787a380a3a07387a175a154a1a471a371a341 box27686_22_gram1355_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xb562b532b28182b9b3a8b2a8b19852b6b1a5b265b2a38193b57382739173b792ba3287a1b39852b6b265917498a3b2a392a381939783b573a2735273217387a1ba81b781874192a03270a94097409140b398b198b794917498a390a3b19381939783 box27686_22_gram1355_run32_eq (box27686_22_gram1355_run64_eq))

def box27686_22_gram1355 : Tree 12 := .close 81 0xb562b532b28182b9b3a8b2a8b19852b6b1a5b265b2a38193b57382739173b792ba3287a1b39852b6b265917498a3b2a392a381939783b573a2735273217387a1ba81b781874192a03270a94097409140b398b198b794917498a390a3b19381939783a0738471a051705150415031a9409140b398917498a387a390a38493a98397839873a0735371a341a940984084a787a380a3a07387a175a154a1a471a371a341
private theorem box27686_22_gram1355_checked : box27686_22_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1354_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1355_run (by decide +kernel)

private def box27686_22_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1354_right.bind (run row27686Orientation.signs 10 0x80738471a341a94084a787a3a07375a1a471a341))).map Grid.toRows)
private def box27686_22_gram1356_run0 : Option (Grid 12) := box27686_22_gram1356_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1356_run0_eq : (box27686_22_gram1354_right.bind (run row27686Orientation.signs 10 0x80738471a341a94084a787a3a07375a1a471a341)) = box27686_22_gram1356_run0 := by decide +kernel

private theorem box27686_22_gram1356_run : box27686_22_gram1354_right.bind (run row27686Orientation.signs 10 0x80738471a341a94084a787a3a07375a1a471a341) = box27686_22_gram1356_run0 :=
  box27686_22_gram1356_run0_eq

private def box27686_22_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1356_run0 0 0 3 7 (36199116451212) false).map Grid.toRows)
private def box27686_22_gram1356_left : Option (Grid 12) := box27686_22_gram1356_leftRows.map Grid.ofRows
private theorem box27686_22_gram1356_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1356_run0 0 0 3 7 (36199116451212) false = box27686_22_gram1356_left := by decide +kernel

private def box27686_22_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1356_run0 0 0 3 7 (36199116451212) true).map Grid.toRows)
private def box27686_22_gram1356_right : Option (Grid 12) := box27686_22_gram1356_rightRows.map Grid.ofRows
private theorem box27686_22_gram1356_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1356_run0 0 0 3 7 (36199116451212) true = box27686_22_gram1356_right := by decide +kernel

private def box27686_22_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1356_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a598a39873827396719571a6218621a9409740914061a587a390a38193a9839873a27382732173a073a65376926352a34192a03270914097a387a392a3a983a273527391436372a37153714371703132709840))).map Grid.toRows)
private def box27686_22_gram1357_run0 : Option (Grid 12) := box27686_22_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1357_run0_eq : (box27686_22_gram1356_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a598a39873827396719571a6218621a9409740914061a587a390a38193a9839873a27382732173a073a65376926352a34192a03270914097a387a392a3a983a273527391436372a37153714371703132709840)) = box27686_22_gram1357_run0 := by decide +kernel

private def box27686_22_gram1357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1357_run0.bind (run row27686Orientation.signs 14 0x826186b996b896a561a598a39873827396719571a6218621a9409740))).map Grid.toRows)
private def box27686_22_gram1357_run32 : Option (Grid 12) := box27686_22_gram1357_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1357_run32_eq : (box27686_22_gram1357_run0.bind (run row27686Orientation.signs 14 0x826186b996b896a561a598a39873827396719571a6218621a9409740)) = box27686_22_gram1357_run32 := by decide +kernel

private theorem box27686_22_gram1357_run : box27686_22_gram1356_left.bind (run row27686Orientation.signs 46 0x826186b996b896a561a598a39873827396719571a6218621a9409740914061a587a390a38193a9839873a27382732173a073a65376926352a34192a03270914097a387a392a3a983a273527391436372a37153714371703132709840) = box27686_22_gram1357_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x826186b996b896a561a598a39873827396719571a6218621a9409740914061a587a390a38193a9839873a27382732173a073a65376926352a34192a03270914097a387a392a3a983a273527391436372a37153714371703132709840 box27686_22_gram1357_run0_eq (box27686_22_gram1357_run32_eq)

def box27686_22_gram1357 : Tree 12 := .close 46 0x826186b996b896a561a598a39873827396719571a6218621a9409740914061a587a390a38193a9839873a27382732173a073a65376926352a34192a03270914097a387a392a3a983a273527391436372a37153714371703132709840
private theorem box27686_22_gram1357_checked : box27686_22_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1356_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1357_run (by decide +kernel)

private def box27686_22_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1356_right.bind (run row27686Orientation.signs 32 0x826186b996b861a598a381939671a62186217621a9409740914061a590a3819397839873a27382732173a6537692967263528741403192a03270a9409740914097a387a392a390a38493a983a2735273a0736372a37153714371703132709840))).map Grid.toRows)
private def box27686_22_gram1358_run0 : Option (Grid 12) := box27686_22_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1358_run0_eq : (box27686_22_gram1356_right.bind (run row27686Orientation.signs 32 0x826186b996b861a598a381939671a62186217621a9409740914061a590a3819397839873a27382732173a6537692967263528741403192a03270a9409740914097a387a392a390a38493a983a2735273a0736372a37153714371703132709840)) = box27686_22_gram1358_run0 := by decide +kernel

private def box27686_22_gram1358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1358_run0.bind (run row27686Orientation.signs 16 0x826186b996b861a598a381939671a62186217621a9409740914061a590a38193))).map Grid.toRows)
private def box27686_22_gram1358_run32 : Option (Grid 12) := box27686_22_gram1358_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1358_run32_eq : (box27686_22_gram1358_run0.bind (run row27686Orientation.signs 16 0x826186b996b861a598a381939671a62186217621a9409740914061a590a38193)) = box27686_22_gram1358_run32 := by decide +kernel

private theorem box27686_22_gram1358_run : box27686_22_gram1356_right.bind (run row27686Orientation.signs 48 0x826186b996b861a598a381939671a62186217621a9409740914061a590a3819397839873a27382732173a6537692967263528741403192a03270a9409740914097a387a392a390a38493a983a2735273a0736372a37153714371703132709840) = box27686_22_gram1358_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x826186b996b861a598a381939671a62186217621a9409740914061a590a3819397839873a27382732173a6537692967263528741403192a03270a9409740914097a387a392a390a38493a983a2735273a0736372a37153714371703132709840 box27686_22_gram1358_run0_eq (box27686_22_gram1358_run32_eq)

def box27686_22_gram1358 : Tree 12 := .close 48 0x826186b996b861a598a381939671a62186217621a9409740914061a590a3819397839873a27382732173a6537692967263528741403192a03270a9409740914097a387a392a390a38493a983a2735273a0736372a37153714371703132709840
private theorem box27686_22_gram1358_checked : box27686_22_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1356_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1358_run (by decide +kernel)

def box27686_22_gram1356 : Tree 12 := .split 10 0x80738471a341a94084a787a3a07375a1a471a341 3 7 (36199116451212) box27686_22_gram1357 box27686_22_gram1358
private theorem box27686_22_gram1356_checked : box27686_22_gram1356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1354_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1356_run box27686_22_gram1356_left_eq box27686_22_gram1356_right_eq box27686_22_gram1357_checked box27686_22_gram1358_checked

def box27686_22_gram1354 : Tree 12 := .split 11 0x9740849398719731403187a39143a471a37143717031 1 10 (128174959840615) box27686_22_gram1355 box27686_22_gram1356
private theorem box27686_22_gram1354_checked : box27686_22_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1350_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1354_run box27686_22_gram1354_left_eq box27686_22_gram1354_right_eq box27686_22_gram1355_checked box27686_22_gram1356_checked

def box27686_22_gram1350 : Tree 12 := .split 2 0x91434371 1 7 (-82539853424831) box27686_22_gram1351 box27686_22_gram1354
private theorem box27686_22_gram1350_checked : box27686_22_gram1350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1338_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1350_run box27686_22_gram1350_left_eq box27686_22_gram1350_right_eq box27686_22_gram1351_checked box27686_22_gram1354_checked

def box27686_22_gram1338 : Tree 12 := .split 2 0x75a1a941 3 7 (30273693016142) box27686_22_gram1339 box27686_22_gram1350
theorem box27686_22_gram1338_checked : box27686_22_gram1338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1337_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1338_run box27686_22_gram1338_left_eq box27686_22_gram1338_right_eq box27686_22_gram1339_checked box27686_22_gram1350_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
