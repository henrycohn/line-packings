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
private theorem box27686_22_gram1454_run : box27686_22_gram1453_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1453_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1453_left

private def box27686_22_gram1454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1453_left 0 0 1 10 (185218842860347) false).map Grid.toRows)
private def box27686_22_gram1454_left : Option (Grid 12) := box27686_22_gram1454_leftRows.map Grid.ofRows
private theorem box27686_22_gram1454_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1453_left 0 0 1 10 (185218842860347) false = box27686_22_gram1454_left := by decide +kernel

private def box27686_22_gram1454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1453_left 0 0 1 10 (185218842860347) true).map Grid.toRows)
private def box27686_22_gram1454_right : Option (Grid 12) := box27686_22_gram1454_rightRows.map Grid.ofRows
private theorem box27686_22_gram1454_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1453_left 0 0 1 10 (185218842860347) true = box27686_22_gram1454_right := by decide +kernel

private def box27686_22_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1454_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_22_gram1455_run0 : Option (Grid 12) := box27686_22_gram1455_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1455_run0_eq : (box27686_22_gram1454_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_22_gram1455_run0 := by decide +kernel

private theorem box27686_22_gram1455_run : box27686_22_gram1454_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_22_gram1455_run0 :=
  box27686_22_gram1455_run0_eq

private def box27686_22_gram1455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1455_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram1455_left : Option (Grid 12) := box27686_22_gram1455_leftRows.map Grid.ofRows
private theorem box27686_22_gram1455_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1455_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram1455_left := by decide +kernel

private def box27686_22_gram1455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1455_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram1455_right : Option (Grid 12) := box27686_22_gram1455_rightRows.map Grid.ofRows
private theorem box27686_22_gram1455_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1455_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram1455_right := by decide +kernel

private def box27686_22_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1455_left.bind (run row27686Orientation.signs 19 0x8471984087a381a380a3a341a031403184a743a787a3974132709173507375a1a47143717031))).map Grid.toRows)
private def box27686_22_gram1456_run0 : Option (Grid 12) := box27686_22_gram1456_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1456_run0_eq : (box27686_22_gram1455_left.bind (run row27686Orientation.signs 19 0x8471984087a381a380a3a341a031403184a743a787a3974132709173507375a1a47143717031)) = box27686_22_gram1456_run0 := by decide +kernel

private theorem box27686_22_gram1456_run : box27686_22_gram1455_left.bind (run row27686Orientation.signs 19 0x8471984087a381a380a3a341a031403184a743a787a3974132709173507375a1a47143717031) = box27686_22_gram1456_run0 :=
  box27686_22_gram1456_run0_eq

private def box27686_22_gram1456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1456_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram1456_left : Option (Grid 12) := box27686_22_gram1456_leftRows.map Grid.ofRows
private theorem box27686_22_gram1456_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1456_run0 0 0 3 7 (30273693016142) false = box27686_22_gram1456_left := by decide +kernel

private def box27686_22_gram1456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1456_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram1456_right : Option (Grid 12) := box27686_22_gram1456_rightRows.map Grid.ofRows
private theorem box27686_22_gram1456_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1456_run0 0 0 3 7 (30273693016142) true = box27686_22_gram1456_right := by decide +kernel

private def box27686_22_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1456_left.bind (run row27686Orientation.signs 3 0x984084934371))).map Grid.toRows)
private def box27686_22_gram1457_run0 : Option (Grid 12) := box27686_22_gram1457_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1457_run0_eq : (box27686_22_gram1456_left.bind (run row27686Orientation.signs 3 0x984084934371)) = box27686_22_gram1457_run0 := by decide +kernel

private theorem box27686_22_gram1457_run : box27686_22_gram1456_left.bind (run row27686Orientation.signs 3 0x984084934371) = box27686_22_gram1457_run0 :=
  box27686_22_gram1457_run0_eq

private def box27686_22_gram1457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1457_run0 0 0 1 10 (173810066256400) false).map Grid.toRows)
private def box27686_22_gram1457_left : Option (Grid 12) := box27686_22_gram1457_leftRows.map Grid.ofRows
private theorem box27686_22_gram1457_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1457_run0 0 0 1 10 (173810066256400) false = box27686_22_gram1457_left := by decide +kernel

private def box27686_22_gram1457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1457_run0 0 0 1 10 (173810066256400) true).map Grid.toRows)
private def box27686_22_gram1457_right : Option (Grid 12) := box27686_22_gram1457_rightRows.map Grid.ofRows
private theorem box27686_22_gram1457_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1457_run0 0 0 1 10 (173810066256400) true = box27686_22_gram1457_right := by decide +kernel

private def box27686_22_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1457_left.bind (run row27686Orientation.signs 23 0xa27332a0a27332a0a27332a0a27332a0a34143a787a375a3a273a341a031403132a043a7a27382a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram1458_run0 : Option (Grid 12) := box27686_22_gram1458_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1458_run0_eq : (box27686_22_gram1457_left.bind (run row27686Orientation.signs 23 0xa27332a0a27332a0a27332a0a27332a0a34143a787a375a3a273a341a031403132a043a7a27382a1a471a051a341)) = box27686_22_gram1458_run0 := by decide +kernel

private theorem box27686_22_gram1458_run : box27686_22_gram1457_left.bind (run row27686Orientation.signs 23 0xa27332a0a27332a0a27332a0a27332a0a34143a787a375a3a273a341a031403132a043a7a27382a1a471a051a341) = box27686_22_gram1458_run0 :=
  box27686_22_gram1458_run0_eq

private def box27686_22_gram1458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1458_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram1458_left : Option (Grid 12) := box27686_22_gram1458_leftRows.map Grid.ofRows
private theorem box27686_22_gram1458_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1458_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram1458_left := by decide +kernel

private def box27686_22_gram1458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1458_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram1458_right : Option (Grid 12) := box27686_22_gram1458_rightRows.map Grid.ofRows
private theorem box27686_22_gram1458_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1458_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram1458_right := by decide +kernel

private def box27686_22_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1458_left.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b2a8b398b198b1a561a5b375b2659873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a590a38793b193ba839873a273917321735371a0515031a62132a0a9409740b3a8b39861a5a67587a375a381a390a3a9839873a2735371a051a34150314031a62132a0a9409840974061a5a67575a3a2732173a073a47153714371703132a0))).map Grid.toRows)
private def box27686_22_gram1459_run0 : Option (Grid 12) := box27686_22_gram1459_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1459_run0_eq : (box27686_22_gram1458_left.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b2a8b398b198b1a561a5b375b2659873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a590a38793b193ba839873a273917321735371a0515031a62132a0a9409740b3a8b39861a5a67587a375a381a390a3a9839873a2735371a051a34150314031a62132a0a9409840974061a5a67575a3a2732173a073a47153714371703132a0)) = box27686_22_gram1459_run0 := by decide +kernel

private def box27686_22_gram1459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1459_run0.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b2a8b398b198b1a561a5b375b2659873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a590a38793b193ba839873a273917321735371a0515031a62132a0a9409740))).map Grid.toRows)
private def box27686_22_gram1459_run32 : Option (Grid 12) := box27686_22_gram1459_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1459_run32_eq : (box27686_22_gram1459_run0.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b2a8b398b198b1a561a5b375b2659873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a590a38793b193ba839873a273917321735371a0515031a62132a0a9409740)) = box27686_22_gram1459_run32 := by decide +kernel

private def box27686_22_gram1459_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1459_run32.bind (run row27686Orientation.signs 12 0xb253b3a2b562ba32b26132a0b2a8b398b198b1a561a5b375))).map Grid.toRows)
private def box27686_22_gram1459_run64 : Option (Grid 12) := box27686_22_gram1459_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1459_run64_eq : (box27686_22_gram1459_run32.bind (run row27686Orientation.signs 12 0xb253b3a2b562ba32b26132a0b2a8b398b198b1a561a5b375)) = box27686_22_gram1459_run64 := by decide +kernel

private theorem box27686_22_gram1459_run : box27686_22_gram1458_left.bind (run row27686Orientation.signs 76 0xb253b3a2b562ba32b26132a0b2a8b398b198b1a561a5b375b2659873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a590a38793b193ba839873a273917321735371a0515031a62132a0a9409740b3a8b39861a5a67587a375a381a390a3a9839873a2735371a051a34150314031a62132a0a9409840974061a5a67575a3a2732173a073a47153714371703132a0) = box27686_22_gram1459_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb253b3a2b562ba32b26132a0b2a8b398b198b1a561a5b375b2659873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a590a38793b193ba839873a273917321735371a0515031a62132a0a9409740b3a8b39861a5a67587a375a381a390a3a9839873a2735371a051a34150314031a62132a0a9409840974061a5a67575a3a2732173a073a47153714371703132a0 box27686_22_gram1459_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb253b3a2b562ba32b26132a0b2a8b398b198b1a561a5b375b2659873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a590a38793b193ba839873a273917321735371a0515031a62132a0a9409740 box27686_22_gram1459_run32_eq (box27686_22_gram1459_run64_eq))

def box27686_22_gram1459 : Tree 12 := .close 76 0xb253b3a2b562ba32b26132a0b2a8b398b198b1a561a5b375b2659873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a590a38793b193ba839873a273917321735371a0515031a62132a0a9409740b3a8b39861a5a67587a375a381a390a3a9839873a2735371a051a34150314031a62132a0a9409840974061a5a67575a3a2732173a073a47153714371703132a0
private theorem box27686_22_gram1459_checked : box27686_22_gram1459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1458_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1459_run (by decide +kernel)

private def box27686_22_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1458_right.bind (run row27686Orientation.signs 32 0x52b6b5735273b7815371b7a8b2a8b398b198ba93b1939873a2738273ba8132a0a9409740b3a8b398b1939873a273914387a1a341403132a09740b3a843a787a375a381a390a3a3414031a94043a7a47153717031))).map Grid.toRows)
private def box27686_22_gram1460_run0 : Option (Grid 12) := box27686_22_gram1460_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1460_run0_eq : (box27686_22_gram1458_right.bind (run row27686Orientation.signs 32 0x52b6b5735273b7815371b7a8b2a8b398b198ba93b1939873a2738273ba8132a0a9409740b3a8b398b1939873a273914387a1a341403132a09740b3a843a787a375a381a390a3a3414031a94043a7a47153717031)) = box27686_22_gram1460_run0 := by decide +kernel

private def box27686_22_gram1460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1460_run0.bind (run row27686Orientation.signs 10 0x52b6b5735273b7815371b7a8b2a8b398b198ba93))).map Grid.toRows)
private def box27686_22_gram1460_run32 : Option (Grid 12) := box27686_22_gram1460_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1460_run32_eq : (box27686_22_gram1460_run0.bind (run row27686Orientation.signs 10 0x52b6b5735273b7815371b7a8b2a8b398b198ba93)) = box27686_22_gram1460_run32 := by decide +kernel

private theorem box27686_22_gram1460_run : box27686_22_gram1458_right.bind (run row27686Orientation.signs 42 0x52b6b5735273b7815371b7a8b2a8b398b198ba93b1939873a2738273ba8132a0a9409740b3a8b398b1939873a273914387a1a341403132a09740b3a843a787a375a381a390a3a3414031a94043a7a47153717031) = box27686_22_gram1460_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b5735273b7815371b7a8b2a8b398b198ba93b1939873a2738273ba8132a0a9409740b3a8b398b1939873a273914387a1a341403132a09740b3a843a787a375a381a390a3a3414031a94043a7a47153717031 box27686_22_gram1460_run0_eq (box27686_22_gram1460_run32_eq)

def box27686_22_gram1460 : Tree 12 := .close 42 0x52b6b5735273b7815371b7a8b2a8b398b198ba93b1939873a2738273ba8132a0a9409740b3a8b398b1939873a273914387a1a341403132a09740b3a843a787a375a381a390a3a3414031a94043a7a47153717031
private theorem box27686_22_gram1460_checked : box27686_22_gram1460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1458_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1460_run (by decide +kernel)

def box27686_22_gram1458 : Tree 12 := .split 23 0xa27332a0a27332a0a27332a0a27332a0a34143a787a375a3a273a341a031403132a043a7a27382a1a471a051a341 1 7 (-105357406632723) box27686_22_gram1459 box27686_22_gram1460
private theorem box27686_22_gram1458_checked : box27686_22_gram1458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1457_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1458_run box27686_22_gram1458_left_eq box27686_22_gram1458_right_eq box27686_22_gram1459_checked box27686_22_gram1460_checked

private def box27686_22_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1457_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram1461_run0 : Option (Grid 12) := box27686_22_gram1461_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1461_run0_eq : (box27686_22_gram1457_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram1461_run0 := by decide +kernel

private theorem box27686_22_gram1461_run : box27686_22_gram1457_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram1461_run0 :=
  box27686_22_gram1461_run0_eq

def box27686_22_gram1461 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram1461_checked : box27686_22_gram1461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1457_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1461_run (by decide +kernel)

def box27686_22_gram1457 : Tree 12 := .split 3 0x984084934371 1 10 (173810066256400) box27686_22_gram1458 box27686_22_gram1461
private theorem box27686_22_gram1457_checked : box27686_22_gram1457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1456_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1457_run box27686_22_gram1457_left_eq box27686_22_gram1457_right_eq box27686_22_gram1458_checked box27686_22_gram1461_checked

private def box27686_22_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1456_right.bind (run row27686Orientation.signs 10 0x5371a051a341984043a78493a273807363717031))).map Grid.toRows)
private def box27686_22_gram1462_run0 : Option (Grid 12) := box27686_22_gram1462_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1462_run0_eq : (box27686_22_gram1456_right.bind (run row27686Orientation.signs 10 0x5371a051a341984043a78493a273807363717031)) = box27686_22_gram1462_run0 := by decide +kernel

private theorem box27686_22_gram1462_run : box27686_22_gram1456_right.bind (run row27686Orientation.signs 10 0x5371a051a341984043a78493a273807363717031) = box27686_22_gram1462_run0 :=
  box27686_22_gram1462_run0_eq

private def box27686_22_gram1462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1462_run0 0 0 1 10 (173810066256400) false).map Grid.toRows)
private def box27686_22_gram1462_left : Option (Grid 12) := box27686_22_gram1462_leftRows.map Grid.ofRows
private theorem box27686_22_gram1462_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1462_run0 0 0 1 10 (173810066256400) false = box27686_22_gram1462_left := by decide +kernel

private def box27686_22_gram1462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1462_run0 0 0 1 10 (173810066256400) true).map Grid.toRows)
private def box27686_22_gram1462_right : Option (Grid 12) := box27686_22_gram1462_rightRows.map Grid.ofRows
private theorem box27686_22_gram1462_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1462_run0 0 0 1 10 (173810066256400) true = box27686_22_gram1462_right := by decide +kernel

private def box27686_22_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1462_left.bind (run row27686Orientation.signs 32 0x98b6968398738621632132a0974086b996b861a596a390a39873a273827321739671a651a6218621632132a0a940974061a5a67587a375a381a390a370a3a983a27382732173914376a2a051a34150314031a62132a0a94043a761a5a675a2732173a65363525371a34132a043a787a375a390a3a983a27352736372537132a0a94075a3a273a073a341403132a043a7a273a471a05132a0))).map Grid.toRows)
private def box27686_22_gram1463_run0 : Option (Grid 12) := box27686_22_gram1463_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1463_run0_eq : (box27686_22_gram1462_left.bind (run row27686Orientation.signs 32 0x98b6968398738621632132a0974086b996b861a596a390a39873a273827321739671a651a6218621632132a0a940974061a5a67587a375a381a390a370a3a983a27382732173914376a2a051a34150314031a62132a0a94043a761a5a675a2732173a65363525371a34132a043a787a375a390a3a983a27352736372537132a0a94075a3a273a073a341403132a043a7a273a471a05132a0)) = box27686_22_gram1463_run0 := by decide +kernel

private def box27686_22_gram1463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1463_run0.bind (run row27686Orientation.signs 32 0x98b6968398738621632132a0974086b996b861a596a390a39873a273827321739671a651a6218621632132a0a940974061a5a67587a375a381a390a370a3a983a27382732173914376a2a051a34150314031a62132a0a940))).map Grid.toRows)
private def box27686_22_gram1463_run32 : Option (Grid 12) := box27686_22_gram1463_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1463_run32_eq : (box27686_22_gram1463_run0.bind (run row27686Orientation.signs 32 0x98b6968398738621632132a0974086b996b861a596a390a39873a273827321739671a651a6218621632132a0a940974061a5a67587a375a381a390a370a3a983a27382732173914376a2a051a34150314031a62132a0a940)) = box27686_22_gram1463_run32 := by decide +kernel

private def box27686_22_gram1463_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1463_run32.bind (run row27686Orientation.signs 12 0x98b6968398738621632132a0974086b996b861a596a390a3))).map Grid.toRows)
private def box27686_22_gram1463_run64 : Option (Grid 12) := box27686_22_gram1463_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1463_run64_eq : (box27686_22_gram1463_run32.bind (run row27686Orientation.signs 12 0x98b6968398738621632132a0974086b996b861a596a390a3)) = box27686_22_gram1463_run64 := by decide +kernel

private theorem box27686_22_gram1463_run : box27686_22_gram1462_left.bind (run row27686Orientation.signs 76 0x98b6968398738621632132a0974086b996b861a596a390a39873a273827321739671a651a6218621632132a0a940974061a5a67587a375a381a390a370a3a983a27382732173914376a2a051a34150314031a62132a0a94043a761a5a675a2732173a65363525371a34132a043a787a375a390a3a983a27352736372537132a0a94075a3a273a073a341403132a043a7a273a471a05132a0) = box27686_22_gram1463_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x98b6968398738621632132a0974086b996b861a596a390a39873a273827321739671a651a6218621632132a0a940974061a5a67587a375a381a390a370a3a983a27382732173914376a2a051a34150314031a62132a0a94043a761a5a675a2732173a65363525371a34132a043a787a375a390a3a983a27352736372537132a0a94075a3a273a073a341403132a043a7a273a471a05132a0 box27686_22_gram1463_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x98b6968398738621632132a0974086b996b861a596a390a39873a273827321739671a651a6218621632132a0a940974061a5a67587a375a381a390a370a3a983a27382732173914376a2a051a34150314031a62132a0a940 box27686_22_gram1463_run32_eq (box27686_22_gram1463_run64_eq))

def box27686_22_gram1463 : Tree 12 := .close 76 0x98b6968398738621632132a0974086b996b861a596a390a39873a273827321739671a651a6218621632132a0a940974061a5a67587a375a381a390a370a3a983a27382732173914376a2a051a34150314031a62132a0a94043a761a5a675a2732173a65363525371a34132a043a787a375a390a3a983a27352736372537132a0a94075a3a273a073a341403132a043a7a273a471a05132a0
private theorem box27686_22_gram1463_checked : box27686_22_gram1463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1462_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1463_run (by decide +kernel)

private def box27686_22_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1462_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram1464_run0 : Option (Grid 12) := box27686_22_gram1464_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1464_run0_eq : (box27686_22_gram1462_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram1464_run0 := by decide +kernel

private theorem box27686_22_gram1464_run : box27686_22_gram1462_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram1464_run0 :=
  box27686_22_gram1464_run0_eq

def box27686_22_gram1464 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram1464_checked : box27686_22_gram1464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1462_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1464_run (by decide +kernel)

def box27686_22_gram1462 : Tree 12 := .split 10 0x5371a051a341984043a78493a273807363717031 1 10 (173810066256400) box27686_22_gram1463 box27686_22_gram1464
private theorem box27686_22_gram1462_checked : box27686_22_gram1462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1456_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1462_run box27686_22_gram1462_left_eq box27686_22_gram1462_right_eq box27686_22_gram1463_checked box27686_22_gram1464_checked

def box27686_22_gram1456 : Tree 12 := .split 19 0x8471984087a381a380a3a341a031403184a743a787a3974132709173507375a1a47143717031 3 7 (30273693016142) box27686_22_gram1457 box27686_22_gram1462
private theorem box27686_22_gram1456_checked : box27686_22_gram1456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1455_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1456_run box27686_22_gram1456_left_eq box27686_22_gram1456_right_eq box27686_22_gram1457_checked box27686_22_gram1462_checked

private def box27686_22_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1455_right.bind (run row27686Orientation.signs 12 0x928382739541a341327084a743a787a387a1a47154717031))).map Grid.toRows)
private def box27686_22_gram1465_run0 : Option (Grid 12) := box27686_22_gram1465_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1465_run0_eq : (box27686_22_gram1455_right.bind (run row27686Orientation.signs 12 0x928382739541a341327084a743a787a387a1a47154717031)) = box27686_22_gram1465_run0 := by decide +kernel

private theorem box27686_22_gram1465_run : box27686_22_gram1455_right.bind (run row27686Orientation.signs 12 0x928382739541a341327084a743a787a387a1a47154717031) = box27686_22_gram1465_run0 :=
  box27686_22_gram1465_run0_eq

private def box27686_22_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1465_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram1465_left : Option (Grid 12) := box27686_22_gram1465_leftRows.map Grid.ofRows
private theorem box27686_22_gram1465_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1465_run0 0 0 3 7 (30273693016142) false = box27686_22_gram1465_left := by decide +kernel

private def box27686_22_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1465_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram1465_right : Option (Grid 12) := box27686_22_gram1465_rightRows.map Grid.ofRows
private theorem box27686_22_gram1465_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1465_run0 0 0 3 7 (30273693016142) true = box27686_22_gram1465_right := by decide +kernel

private def box27686_22_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1465_left.bind (run row27686Orientation.signs 32 0xb3a843a761a5a173a65391437692635275a392a371a390a370a3b193a2735273a341403132a0a940974043a7a67597a375a3a273a07391436372a4715371a341a0317031403132a0a94043a775a371a390a3a273a073a4715371a341a03132a0a94043a7a273a173a073a471a341a0317031403132a0b3a843a775a371a3a273a173a471a341327071a3a173a07343717031))).map Grid.toRows)
private def box27686_22_gram1466_run0 : Option (Grid 12) := box27686_22_gram1466_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1466_run0_eq : (box27686_22_gram1465_left.bind (run row27686Orientation.signs 32 0xb3a843a761a5a173a65391437692635275a392a371a390a370a3b193a2735273a341403132a0a940974043a7a67597a375a3a273a07391436372a4715371a341a0317031403132a0a94043a775a371a390a3a273a073a4715371a341a03132a0a94043a7a273a173a073a471a341a0317031403132a0b3a843a775a371a3a273a173a471a341327071a3a173a07343717031)) = box27686_22_gram1466_run0 := by decide +kernel

private def box27686_22_gram1466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1466_run0.bind (run row27686Orientation.signs 32 0xb3a843a761a5a173a65391437692635275a392a371a390a370a3b193a2735273a341403132a0a940974043a7a67597a375a3a273a07391436372a4715371a341a0317031403132a0a94043a775a371a390a3))).map Grid.toRows)
private def box27686_22_gram1466_run32 : Option (Grid 12) := box27686_22_gram1466_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1466_run32_eq : (box27686_22_gram1466_run0.bind (run row27686Orientation.signs 32 0xb3a843a761a5a173a65391437692635275a392a371a390a370a3b193a2735273a341403132a0a940974043a7a67597a375a3a273a07391436372a4715371a341a0317031403132a0a94043a775a371a390a3)) = box27686_22_gram1466_run32 := by decide +kernel

private def box27686_22_gram1466_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1466_run32.bind (run row27686Orientation.signs 9 0xb3a843a761a5a173a65391437692635275a3))).map Grid.toRows)
private def box27686_22_gram1466_run64 : Option (Grid 12) := box27686_22_gram1466_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1466_run64_eq : (box27686_22_gram1466_run32.bind (run row27686Orientation.signs 9 0xb3a843a761a5a173a65391437692635275a3)) = box27686_22_gram1466_run64 := by decide +kernel

private theorem box27686_22_gram1466_run : box27686_22_gram1465_left.bind (run row27686Orientation.signs 73 0xb3a843a761a5a173a65391437692635275a392a371a390a370a3b193a2735273a341403132a0a940974043a7a67597a375a3a273a07391436372a4715371a341a0317031403132a0a94043a775a371a390a3a273a073a4715371a341a03132a0a94043a7a273a173a073a471a341a0317031403132a0b3a843a775a371a3a273a173a471a341327071a3a173a07343717031) = box27686_22_gram1466_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb3a843a761a5a173a65391437692635275a392a371a390a370a3b193a2735273a341403132a0a940974043a7a67597a375a3a273a07391436372a4715371a341a0317031403132a0a94043a775a371a390a3a273a073a4715371a341a03132a0a94043a7a273a173a073a471a341a0317031403132a0b3a843a775a371a3a273a173a471a341327071a3a173a07343717031 box27686_22_gram1466_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb3a843a761a5a173a65391437692635275a392a371a390a370a3b193a2735273a341403132a0a940974043a7a67597a375a3a273a07391436372a4715371a341a0317031403132a0a94043a775a371a390a3 box27686_22_gram1466_run32_eq (box27686_22_gram1466_run64_eq))

private def box27686_22_gram1466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1466_run64 0 0 1 7 (-83748819793086) false).map Grid.toRows)
private def box27686_22_gram1466_left : Option (Grid 12) := box27686_22_gram1466_leftRows.map Grid.ofRows
private theorem box27686_22_gram1466_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1466_run64 0 0 1 7 (-83748819793086) false = box27686_22_gram1466_left := by decide +kernel

private def box27686_22_gram1466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1466_run64 0 0 1 7 (-83748819793086) true).map Grid.toRows)
private def box27686_22_gram1466_right : Option (Grid 12) := box27686_22_gram1466_rightRows.map Grid.ofRows
private theorem box27686_22_gram1466_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1466_run64 0 0 1 7 (-83748819793086) true = box27686_22_gram1466_right := by decide +kernel

private def box27686_22_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1466_left.bind (run row27686Orientation.signs 32 0x97617690762060a996b898b661a560529671a62186217621a94098409740914086b961a5a67597a396a375a352a381a390a380a38493a9739873827352732173807391437692635287a19671a4718471a341a03150314031a62132a0a94098409740914043a761a5a67597a387a375a381a390a380a35273a1732173a0738073a653635287a1a471637153717031403132a0))).map Grid.toRows)
private def box27686_22_gram1467_run0 : Option (Grid 12) := box27686_22_gram1467_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1467_run0_eq : (box27686_22_gram1466_left.bind (run row27686Orientation.signs 32 0x97617690762060a996b898b661a560529671a62186217621a94098409740914086b961a5a67597a396a375a352a381a390a380a38493a9739873827352732173807391437692635287a19671a4718471a341a03150314031a62132a0a94098409740914043a761a5a67597a387a375a381a390a380a35273a1732173a0738073a653635287a1a471637153717031403132a0)) = box27686_22_gram1467_run0 := by decide +kernel

private def box27686_22_gram1467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1467_run0.bind (run row27686Orientation.signs 32 0x97617690762060a996b898b661a560529671a62186217621a94098409740914086b961a5a67597a396a375a352a381a390a380a38493a9739873827352732173807391437692635287a19671a4718471a341))).map Grid.toRows)
private def box27686_22_gram1467_run32 : Option (Grid 12) := box27686_22_gram1467_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1467_run32_eq : (box27686_22_gram1467_run0.bind (run row27686Orientation.signs 32 0x97617690762060a996b898b661a560529671a62186217621a94098409740914086b961a5a67597a396a375a352a381a390a380a38493a9739873827352732173807391437692635287a19671a4718471a341)) = box27686_22_gram1467_run32 := by decide +kernel

private def box27686_22_gram1467_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1467_run32.bind (run row27686Orientation.signs 9 0x97617690762060a996b898b661a560529671))).map Grid.toRows)
private def box27686_22_gram1467_run64 : Option (Grid 12) := box27686_22_gram1467_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1467_run64_eq : (box27686_22_gram1467_run32.bind (run row27686Orientation.signs 9 0x97617690762060a996b898b661a560529671)) = box27686_22_gram1467_run64 := by decide +kernel

private theorem box27686_22_gram1467_run : box27686_22_gram1466_left.bind (run row27686Orientation.signs 73 0x97617690762060a996b898b661a560529671a62186217621a94098409740914086b961a5a67597a396a375a352a381a390a380a38493a9739873827352732173807391437692635287a19671a4718471a341a03150314031a62132a0a94098409740914043a761a5a67597a387a375a381a390a380a35273a1732173a0738073a653635287a1a471637153717031403132a0) = box27686_22_gram1467_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x97617690762060a996b898b661a560529671a62186217621a94098409740914086b961a5a67597a396a375a352a381a390a380a38493a9739873827352732173807391437692635287a19671a4718471a341a03150314031a62132a0a94098409740914043a761a5a67597a387a375a381a390a380a35273a1732173a0738073a653635287a1a471637153717031403132a0 box27686_22_gram1467_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x97617690762060a996b898b661a560529671a62186217621a94098409740914086b961a5a67597a396a375a352a381a390a380a38493a9739873827352732173807391437692635287a19671a4718471a341 box27686_22_gram1467_run32_eq (box27686_22_gram1467_run64_eq))

def box27686_22_gram1467 : Tree 12 := .close 73 0x97617690762060a996b898b661a560529671a62186217621a94098409740914086b961a5a67597a396a375a352a381a390a380a38493a9739873827352732173807391437692635287a19671a4718471a341a03150314031a62132a0a94098409740914043a761a5a67597a387a375a381a390a380a35273a1732173a0738073a653635287a1a471637153717031403132a0
private theorem box27686_22_gram1467_checked : box27686_22_gram1467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1466_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1467_run (by decide +kernel)

private def box27686_22_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1466_right.bind (run row27686Orientation.signs 32 0x81b661a581a3b193b162a341a6218621914086b9b2a843a7a675b3756175b26575a352a381a321a390a3b573a273827321739143ba81b7819671a4715371a3414031762132a0a94098409740b7a884a743a761a5a67587a375a381a321a390a380a3b193a1732173a0738073a65391437692635287a1ba819671a47153714371a3419731a031703132a097409140))).map Grid.toRows)
private def box27686_22_gram1468_run0 : Option (Grid 12) := box27686_22_gram1468_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1468_run0_eq : (box27686_22_gram1466_right.bind (run row27686Orientation.signs 32 0x81b661a581a3b193b162a341a6218621914086b9b2a843a7a675b3756175b26575a352a381a321a390a3b573a273827321739143ba81b7819671a4715371a3414031762132a0a94098409740b7a884a743a761a5a67587a375a381a321a390a380a3b193a1732173a0738073a65391437692635287a1ba819671a47153714371a3419731a031703132a097409140)) = box27686_22_gram1468_run0 := by decide +kernel

private def box27686_22_gram1468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1468_run0.bind (run row27686Orientation.signs 32 0x81b661a581a3b193b162a341a6218621914086b9b2a843a7a675b3756175b26575a352a381a321a390a3b573a273827321739143ba81b7819671a4715371a3414031762132a0a94098409740b7a8))).map Grid.toRows)
private def box27686_22_gram1468_run32 : Option (Grid 12) := box27686_22_gram1468_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1468_run32_eq : (box27686_22_gram1468_run0.bind (run row27686Orientation.signs 32 0x81b661a581a3b193b162a341a6218621914086b9b2a843a7a675b3756175b26575a352a381a321a390a3b573a273827321739143ba81b7819671a4715371a3414031762132a0a94098409740b7a8)) = box27686_22_gram1468_run32 := by decide +kernel

private def box27686_22_gram1468_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1468_run32.bind (run row27686Orientation.signs 7 0x81b661a581a3b193b162a341a621))).map Grid.toRows)
private def box27686_22_gram1468_run64 : Option (Grid 12) := box27686_22_gram1468_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1468_run64_eq : (box27686_22_gram1468_run32.bind (run row27686Orientation.signs 7 0x81b661a581a3b193b162a341a621)) = box27686_22_gram1468_run64 := by decide +kernel

private theorem box27686_22_gram1468_run : box27686_22_gram1466_right.bind (run row27686Orientation.signs 71 0x81b661a581a3b193b162a341a6218621914086b9b2a843a7a675b3756175b26575a352a381a321a390a3b573a273827321739143ba81b7819671a4715371a3414031762132a0a94098409740b7a884a743a761a5a67587a375a381a321a390a380a3b193a1732173a0738073a65391437692635287a1ba819671a47153714371a3419731a031703132a097409140) = box27686_22_gram1468_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x81b661a581a3b193b162a341a6218621914086b9b2a843a7a675b3756175b26575a352a381a321a390a3b573a273827321739143ba81b7819671a4715371a3414031762132a0a94098409740b7a884a743a761a5a67587a375a381a321a390a380a3b193a1732173a0738073a65391437692635287a1ba819671a47153714371a3419731a031703132a097409140 box27686_22_gram1468_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x81b661a581a3b193b162a341a6218621914086b9b2a843a7a675b3756175b26575a352a381a321a390a3b573a273827321739143ba81b7819671a4715371a3414031762132a0a94098409740b7a8 box27686_22_gram1468_run32_eq (box27686_22_gram1468_run64_eq))

def box27686_22_gram1468 : Tree 12 := .close 71 0x81b661a581a3b193b162a341a6218621914086b9b2a843a7a675b3756175b26575a352a381a321a390a3b573a273827321739143ba81b7819671a4715371a3414031762132a0a94098409740b7a884a743a761a5a67587a375a381a321a390a380a3b193a1732173a0738073a65391437692635287a1ba819671a47153714371a3419731a031703132a097409140
private theorem box27686_22_gram1468_checked : box27686_22_gram1468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1466_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1468_run (by decide +kernel)

def box27686_22_gram1466 : Tree 12 := .split 73 0xb3a843a761a5a173a65391437692635275a392a371a390a370a3b193a2735273a341403132a0a940974043a7a67597a375a3a273a07391436372a4715371a341a0317031403132a0a94043a775a371a390a3a273a073a4715371a341a03132a0a94043a7a273a173a073a471a341a0317031403132a0b3a843a775a371a3a273a173a471a341327071a3a173a07343717031 1 7 (-83748819793086) box27686_22_gram1467 box27686_22_gram1468
private theorem box27686_22_gram1466_checked : box27686_22_gram1466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1465_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1466_run box27686_22_gram1466_left_eq box27686_22_gram1466_right_eq box27686_22_gram1467_checked box27686_22_gram1468_checked

private def box27686_22_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1465_right.bind (run row27686Orientation.signs 6 0x9741914075a39143403143a7))).map Grid.toRows)
private def box27686_22_gram1469_run0 : Option (Grid 12) := box27686_22_gram1469_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1469_run0_eq : (box27686_22_gram1465_right.bind (run row27686Orientation.signs 6 0x9741914075a39143403143a7)) = box27686_22_gram1469_run0 := by decide +kernel

private theorem box27686_22_gram1469_run : box27686_22_gram1465_right.bind (run row27686Orientation.signs 6 0x9741914075a39143403143a7) = box27686_22_gram1469_run0 :=
  box27686_22_gram1469_run0_eq

private def box27686_22_gram1469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1469_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1469_left : Option (Grid 12) := box27686_22_gram1469_leftRows.map Grid.ofRows
private theorem box27686_22_gram1469_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1469_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1469_left := by decide +kernel

private def box27686_22_gram1469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1469_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1469_right : Option (Grid 12) := box27686_22_gram1469_rightRows.map Grid.ofRows
private theorem box27686_22_gram1469_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1469_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1469_right := by decide +kernel

private def box27686_22_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1469_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a9739873a2738273527321739671a0515031a621762132a0a9409740617597a387a3a2732173a073914376925371a051a3415031403132a043a761a597a396a375a392a390a3a973a273a073a653967263525371a34132a0a9409740914043a7a67575a392a390a3a973a2735273a073769263725371a051a3415031403132a0a940974043a775a392a390a3a973a273a0735371a341a0314031a940974043a775a3a471a051a3415031403132709840a17380735073a47184716371537143717031))).map Grid.toRows)
private def box27686_22_gram1470_run0 : Option (Grid 12) := box27686_22_gram1470_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1470_run0_eq : (box27686_22_gram1469_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a9739873a2738273527321739671a0515031a621762132a0a9409740617597a387a3a2732173a073914376925371a051a3415031403132a043a761a597a396a375a392a390a3a973a273a073a653967263525371a34132a0a9409740914043a7a67575a392a390a3a973a2735273a073769263725371a051a3415031403132a0a940974043a775a392a390a3a973a273a0735371a341a0314031a940974043a775a3a471a051a3415031403132709840a17380735073a47184716371537143717031)) = box27686_22_gram1470_run0 := by decide +kernel

private def box27686_22_gram1470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1470_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a9739873a2738273527321739671a0515031a621762132a0a9409740617597a387a3a2732173a073914376925371a051a3415031403132a043a761a597a396a375a392a390a3a973a273a073a653967263525371a34132a0a9409740914043a7a67575a392a390a3a973a2735273a073769263725371a051a3415031403132a0a940))).map Grid.toRows)
private def box27686_22_gram1470_run32 : Option (Grid 12) := box27686_22_gram1470_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1470_run32_eq : (box27686_22_gram1470_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a9739873a2738273527321739671a0515031a621762132a0a9409740617597a387a3a2732173a073914376925371a051a3415031403132a043a761a597a396a375a392a390a3a973a273a073a653967263525371a34132a0a9409740914043a7a67575a392a390a3a973a2735273a073769263725371a051a3415031403132a0a940)) = box27686_22_gram1470_run32 := by decide +kernel

private def box27686_22_gram1470_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1470_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a9739873a2738273527321739671a0515031a621762132a0a9409740617597a387a3a2732173a073914376925371a051a3415031403132a043a761a597a396a375a3))).map Grid.toRows)
private def box27686_22_gram1470_run64 : Option (Grid 12) := box27686_22_gram1470_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1470_run64_eq : (box27686_22_gram1470_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a9739873a2738273527321739671a0515031a621762132a0a9409740617597a387a3a2732173a073914376925371a051a3415031403132a043a761a597a396a375a3)) = box27686_22_gram1470_run64 := by decide +kernel

private def box27686_22_gram1470_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1470_run64.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a973))).map Grid.toRows)
private def box27686_22_gram1470_run96 : Option (Grid 12) := box27686_22_gram1470_run96Rows.map Grid.ofRows
private theorem box27686_22_gram1470_run96_eq : (box27686_22_gram1470_run64.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a973)) = box27686_22_gram1470_run96 := by decide +kernel

private def box27686_22_gram1470_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1470_run96.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3))).map Grid.toRows)
private def box27686_22_gram1470_run128 : Option (Grid 12) := box27686_22_gram1470_run128Rows.map Grid.ofRows
private theorem box27686_22_gram1470_run128_eq : (box27686_22_gram1470_run96.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3)) = box27686_22_gram1470_run128 := by decide +kernel

private theorem box27686_22_gram1470_run : box27686_22_gram1469_left.bind (run row27686Orientation.signs 144 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a9739873a2738273527321739671a0515031a621762132a0a9409740617597a387a3a2732173a073914376925371a051a3415031403132a043a761a597a396a375a392a390a3a973a273a073a653967263525371a34132a0a9409740914043a7a67575a392a390a3a973a2735273a073769263725371a051a3415031403132a0a940974043a775a392a390a3a973a273a0735371a341a0314031a940974043a775a3a471a051a3415031403132709840a17380735073a47184716371537143717031) = box27686_22_gram1470_run128 :=
  run_from_eq row27686Orientation.signs 32 112 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a9739873a2738273527321739671a0515031a621762132a0a9409740617597a387a3a2732173a073914376925371a051a3415031403132a043a761a597a396a375a392a390a3a973a273a073a653967263525371a34132a0a9409740914043a7a67575a392a390a3a973a2735273a073769263725371a051a3415031403132a0a940974043a775a392a390a3a973a273a0735371a341a0314031a940974043a775a3a471a051a3415031403132709840a17380735073a47184716371537143717031 box27686_22_gram1470_run0_eq (run_from_eq row27686Orientation.signs 32 80 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a9739873a2738273527321739671a0515031a621762132a0a9409740617597a387a3a2732173a073914376925371a051a3415031403132a043a761a597a396a375a392a390a3a973a273a073a653967263525371a34132a0a9409740914043a7a67575a392a390a3a973a2735273a073769263725371a051a3415031403132a0a940 box27686_22_gram1470_run32_eq (run_from_eq row27686Orientation.signs 32 48 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a9739873a2738273527321739671a0515031a621762132a0a9409740617597a387a3a2732173a073914376925371a051a3415031403132a043a761a597a396a375a3 box27686_22_gram1470_run64_eq (run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a973 box27686_22_gram1470_run96_eq (box27686_22_gram1470_run128_eq))))

def box27686_22_gram1470 : Tree 12 := .close 144 0x63b996b8b39898b69675637598737692956296719571862186b996b8617575a3769296715371a34186217621974086b996b861a597a392a390a3217396714031a6218621762132a0a9409740914086b943a761a5a67597a375a381a390a3a9739873a2738273527321739671a0515031a621762132a0a9409740617597a387a3a2732173a073914376925371a051a3415031403132a043a761a597a396a375a392a390a3a973a273a073a653967263525371a34132a0a9409740914043a7a67575a392a390a3a973a2735273a073769263725371a051a3415031403132a0a940974043a775a392a390a3a973a273a0735371a341a0314031a940974043a775a3a471a051a3415031403132709840a17380735073a47184716371537143717031
private theorem box27686_22_gram1470_checked : box27686_22_gram1470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1469_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1470_run (by decide +kernel)

private def box27686_22_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1469_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996756175769296719571762192a0a94098409740914061a5a67597a375a392a381a321a390a380a3a27382732173a0738073a653914376929672635287a184715371a341a031403192a032a0a940974084a743a797a387a375a392a381a390a3a973a27352736372a4715371a341a03140313270a940974043a775a3a173a073a471a37143717031))).map Grid.toRows)
private def box27686_22_gram1471_run0 : Option (Grid 12) := box27686_22_gram1471_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1471_run0_eq : (box27686_22_gram1469_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996756175769296719571762192a0a94098409740914061a5a67597a375a392a381a321a390a380a3a27382732173a0738073a653914376929672635287a184715371a341a031403192a032a0a940974084a743a797a387a375a392a381a390a3a973a27352736372a4715371a341a03140313270a940974043a775a3a173a073a471a37143717031)) = box27686_22_gram1471_run0 := by decide +kernel

private def box27686_22_gram1471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1471_run0.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996756175769296719571762192a0a94098409740914061a5a67597a375a392a381a321a390a380a3a27382732173a0738073a653914376929672635287a184715371a341a0314031))).map Grid.toRows)
private def box27686_22_gram1471_run32 : Option (Grid 12) := box27686_22_gram1471_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1471_run32_eq : (box27686_22_gram1471_run0.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996756175769296719571762192a0a94098409740914061a5a67597a375a392a381a321a390a380a3a27382732173a0738073a653914376929672635287a184715371a341a0314031)) = box27686_22_gram1471_run32 := by decide +kernel

private def box27686_22_gram1471_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1471_run32.bind (run row27686Orientation.signs 10 0x96b898b696718621762186b99675617576929671))).map Grid.toRows)
private def box27686_22_gram1471_run64 : Option (Grid 12) := box27686_22_gram1471_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1471_run64_eq : (box27686_22_gram1471_run32.bind (run row27686Orientation.signs 10 0x96b898b696718621762186b99675617576929671)) = box27686_22_gram1471_run64 := by decide +kernel

private theorem box27686_22_gram1471_run : box27686_22_gram1469_right.bind (run row27686Orientation.signs 74 0x96b898b696718621762186b996756175769296719571762192a0a94098409740914061a5a67597a375a392a381a321a390a380a3a27382732173a0738073a653914376929672635287a184715371a341a031403192a032a0a940974084a743a797a387a375a392a381a390a3a973a27352736372a4715371a341a03140313270a940974043a775a3a173a073a471a37143717031) = box27686_22_gram1471_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x96b898b696718621762186b996756175769296719571762192a0a94098409740914061a5a67597a375a392a381a321a390a380a3a27382732173a0738073a653914376929672635287a184715371a341a031403192a032a0a940974084a743a797a387a375a392a381a390a3a973a27352736372a4715371a341a03140313270a940974043a775a3a173a073a471a37143717031 box27686_22_gram1471_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x96b898b696718621762186b996756175769296719571762192a0a94098409740914061a5a67597a375a392a381a321a390a380a3a27382732173a0738073a653914376929672635287a184715371a341a0314031 box27686_22_gram1471_run32_eq (box27686_22_gram1471_run64_eq))

def box27686_22_gram1471 : Tree 12 := .close 74 0x96b898b696718621762186b996756175769296719571762192a0a94098409740914061a5a67597a375a392a381a321a390a380a3a27382732173a0738073a653914376929672635287a184715371a341a031403192a032a0a940974084a743a797a387a375a392a381a390a3a973a27352736372a4715371a341a03140313270a940974043a775a3a173a073a471a37143717031
private theorem box27686_22_gram1471_checked : box27686_22_gram1471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1469_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1471_run (by decide +kernel)

def box27686_22_gram1469 : Tree 12 := .split 6 0x9741914075a39143403143a7 1 7 (-82539853424831) box27686_22_gram1470 box27686_22_gram1471
private theorem box27686_22_gram1469_checked : box27686_22_gram1469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1465_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1469_run box27686_22_gram1469_left_eq box27686_22_gram1469_right_eq box27686_22_gram1470_checked box27686_22_gram1471_checked

def box27686_22_gram1465 : Tree 12 := .split 12 0x928382739541a341327084a743a787a387a1a47154717031 3 7 (30273693016142) box27686_22_gram1466 box27686_22_gram1469
private theorem box27686_22_gram1465_checked : box27686_22_gram1465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1455_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1465_run box27686_22_gram1465_left_eq box27686_22_gram1465_right_eq box27686_22_gram1466_checked box27686_22_gram1469_checked

def box27686_22_gram1455 : Tree 12 := .split 1 0x87a1 1 7 (-93948630028777) box27686_22_gram1456 box27686_22_gram1465
private theorem box27686_22_gram1455_checked : box27686_22_gram1455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1454_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1455_run box27686_22_gram1455_left_eq box27686_22_gram1455_right_eq box27686_22_gram1456_checked box27686_22_gram1465_checked

private def box27686_22_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1454_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram1472_run0 : Option (Grid 12) := box27686_22_gram1472_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1472_run0_eq : (box27686_22_gram1454_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram1472_run0 := by decide +kernel

private theorem box27686_22_gram1472_run : box27686_22_gram1454_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram1472_run0 :=
  box27686_22_gram1472_run0_eq

def box27686_22_gram1472 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram1472_checked : box27686_22_gram1472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1454_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1472_run (by decide +kernel)

def box27686_22_gram1454 : Tree 12 := .split 0 0x0 1 10 (185218842860347) box27686_22_gram1455 box27686_22_gram1472
theorem box27686_22_gram1454_checked : box27686_22_gram1454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1453_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1454_run box27686_22_gram1454_left_eq box27686_22_gram1454_right_eq box27686_22_gram1455_checked box27686_22_gram1472_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
