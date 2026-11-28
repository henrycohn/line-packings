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
private theorem box27686_21_gram1338_run : box27686_21_gram1337_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1337_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1337_left

private def box27686_21_gram1338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1337_left 0 0 1 10 (184989043624472) false).map Grid.toRows)
private def box27686_21_gram1338_left : Option (Grid 12) := box27686_21_gram1338_leftRows.map Grid.ofRows
private theorem box27686_21_gram1338_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1337_left 0 0 1 10 (184989043624472) false = box27686_21_gram1338_left := by decide +kernel

private def box27686_21_gram1338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1337_left 0 0 1 10 (184989043624472) true).map Grid.toRows)
private def box27686_21_gram1338_right : Option (Grid 12) := box27686_21_gram1338_rightRows.map Grid.ofRows
private theorem box27686_21_gram1338_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1337_left 0 0 1 10 (184989043624472) true = box27686_21_gram1338_right := by decide +kernel

private def box27686_21_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1338_left.bind (run row27686Orientation.signs 4 0x43a782a1a471a931))).map Grid.toRows)
private def box27686_21_gram1339_run0 : Option (Grid 12) := box27686_21_gram1339_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1339_run0_eq : (box27686_21_gram1338_left.bind (run row27686Orientation.signs 4 0x43a782a1a471a931)) = box27686_21_gram1339_run0 := by decide +kernel

private theorem box27686_21_gram1339_run : box27686_21_gram1338_left.bind (run row27686Orientation.signs 4 0x43a782a1a471a931) = box27686_21_gram1339_run0 :=
  box27686_21_gram1339_run0_eq

private def box27686_21_gram1339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1339_run0 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram1339_left : Option (Grid 12) := box27686_21_gram1339_leftRows.map Grid.ofRows
private theorem box27686_21_gram1339_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1339_run0 0 0 1 7 (-93538505663266) false = box27686_21_gram1339_left := by decide +kernel

private def box27686_21_gram1339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1339_run0 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram1339_right : Option (Grid 12) := box27686_21_gram1339_rightRows.map Grid.ofRows
private theorem box27686_21_gram1339_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1339_run0 0 0 1 7 (-93538505663266) true = box27686_21_gram1339_right := by decide +kernel

private def box27686_21_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1339_left.bind (run row27686Orientation.signs 18 0x847198a397a381a380a3a031a94084a787a3a051a34140313270507375a1a47143717031))).map Grid.toRows)
private def box27686_21_gram1340_run0 : Option (Grid 12) := box27686_21_gram1340_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1340_run0_eq : (box27686_21_gram1339_left.bind (run row27686Orientation.signs 18 0x847198a397a381a380a3a031a94084a787a3a051a34140313270507375a1a47143717031)) = box27686_21_gram1340_run0 := by decide +kernel

private theorem box27686_21_gram1340_run : box27686_21_gram1339_left.bind (run row27686Orientation.signs 18 0x847198a397a381a380a3a031a94084a787a3a051a34140313270507375a1a47143717031) = box27686_21_gram1340_run0 :=
  box27686_21_gram1340_run0_eq

private def box27686_21_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1340_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram1340_left : Option (Grid 12) := box27686_21_gram1340_leftRows.map Grid.ofRows
private theorem box27686_21_gram1340_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1340_run0 0 0 3 7 (29869923550216) false = box27686_21_gram1340_left := by decide +kernel

private def box27686_21_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1340_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram1340_right : Option (Grid 12) := box27686_21_gram1340_rightRows.map Grid.ofRows
private theorem box27686_21_gram1340_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1340_run0 0 0 3 7 (29869923550216) true = box27686_21_gram1340_right := by decide +kernel

private def box27686_21_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1340_left.bind (run row27686Orientation.signs 2 0x98408493))).map Grid.toRows)
private def box27686_21_gram1341_run0 : Option (Grid 12) := box27686_21_gram1341_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1341_run0_eq : (box27686_21_gram1340_left.bind (run row27686Orientation.signs 2 0x98408493)) = box27686_21_gram1341_run0 := by decide +kernel

private theorem box27686_21_gram1341_run : box27686_21_gram1340_left.bind (run row27686Orientation.signs 2 0x98408493) = box27686_21_gram1341_run0 :=
  box27686_21_gram1341_run0_eq

private def box27686_21_gram1341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1341_run0 0 0 1 10 (173557726379321) false).map Grid.toRows)
private def box27686_21_gram1341_left : Option (Grid 12) := box27686_21_gram1341_leftRows.map Grid.ofRows
private theorem box27686_21_gram1341_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1341_run0 0 0 1 10 (173557726379321) false = box27686_21_gram1341_left := by decide +kernel

private def box27686_21_gram1341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1341_run0 0 0 1 10 (173557726379321) true).map Grid.toRows)
private def box27686_21_gram1341_right : Option (Grid 12) := box27686_21_gram1341_rightRows.map Grid.ofRows
private theorem box27686_21_gram1341_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1341_run0 0 0 1 10 (173557726379321) true = box27686_21_gram1341_right := by decide +kernel

private def box27686_21_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1341_left.bind (run row27686Orientation.signs 18 0xa273a341403132a043a787a375a3a273a34132a043a7a27332a0a27382a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram1342_run0 : Option (Grid 12) := box27686_21_gram1342_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1342_run0_eq : (box27686_21_gram1341_left.bind (run row27686Orientation.signs 18 0xa273a341403132a043a787a375a3a273a34132a043a7a27332a0a27382a1a471a051a341)) = box27686_21_gram1342_run0 := by decide +kernel

private theorem box27686_21_gram1342_run : box27686_21_gram1341_left.bind (run row27686Orientation.signs 18 0xa273a341403132a043a787a375a3a273a34132a043a7a27332a0a27382a1a471a051a341) = box27686_21_gram1342_run0 :=
  box27686_21_gram1342_run0_eq

private def box27686_21_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1342_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram1342_left : Option (Grid 12) := box27686_21_gram1342_leftRows.map Grid.ofRows
private theorem box27686_21_gram1342_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1342_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram1342_left := by decide +kernel

private def box27686_21_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1342_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram1342_right : Option (Grid 12) := box27686_21_gram1342_rightRows.map Grid.ofRows
private theorem box27686_21_gram1342_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1342_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram1342_right := by decide +kernel

private def box27686_21_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1342_left.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b2a8b398b19852b6b1a561a5b265b2a39873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a5a67575a390a38793b193ba839873a273917321735371a0515031a62132a0a9409740b3a8b39861a5a67587a375a381a390a3a9839873a2732173a0735371a341403132a0a940974075a3a273a073a47153714371703132a0))).map Grid.toRows)
private def box27686_21_gram1343_run0 : Option (Grid 12) := box27686_21_gram1343_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1343_run0_eq : (box27686_21_gram1342_left.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b2a8b398b19852b6b1a561a5b265b2a39873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a5a67575a390a38793b193ba839873a273917321735371a0515031a62132a0a9409740b3a8b39861a5a67587a375a381a390a3a9839873a2732173a0735371a341403132a0a940974075a3a273a073a47153714371703132a0)) = box27686_21_gram1343_run0 := by decide +kernel

private def box27686_21_gram1343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1343_run0.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b2a8b398b19852b6b1a561a5b265b2a39873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a5a67575a390a38793b193ba839873a273917321735371a051))).map Grid.toRows)
private def box27686_21_gram1343_run32 : Option (Grid 12) := box27686_21_gram1343_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1343_run32_eq : (box27686_21_gram1343_run0.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b2a8b398b19852b6b1a561a5b265b2a39873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a5a67575a390a38793b193ba839873a273917321735371a051)) = box27686_21_gram1343_run32 := by decide +kernel

private def box27686_21_gram1343_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1343_run32.bind (run row27686Orientation.signs 10 0xb253b3a2b562ba32b26132a0b2a8b398b19852b6))).map Grid.toRows)
private def box27686_21_gram1343_run64 : Option (Grid 12) := box27686_21_gram1343_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1343_run64_eq : (box27686_21_gram1343_run32.bind (run row27686Orientation.signs 10 0xb253b3a2b562ba32b26132a0b2a8b398b19852b6)) = box27686_21_gram1343_run64 := by decide +kernel

private theorem box27686_21_gram1343_run : box27686_21_gram1342_left.bind (run row27686Orientation.signs 74 0xb253b3a2b562ba32b26132a0b2a8b398b19852b6b1a561a5b265b2a39873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a5a67575a390a38793b193ba839873a273917321735371a0515031a62132a0a9409740b3a8b39861a5a67587a375a381a390a3a9839873a2732173a0735371a341403132a0a940974075a3a273a073a47153714371703132a0) = box27686_21_gram1343_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb253b3a2b562ba32b26132a0b2a8b398b19852b6b1a561a5b265b2a39873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a5a67575a390a38793b193ba839873a273917321735371a0515031a62132a0a9409740b3a8b39861a5a67587a375a381a390a3a9839873a2732173a0735371a341403132a0a940974075a3a273a073a47153714371703132a0 box27686_21_gram1343_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb253b3a2b562ba32b26132a0b2a8b398b19852b6b1a561a5b265b2a39873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a5a67575a390a38793b193ba839873a273917321735371a051 box27686_21_gram1343_run32_eq (box27686_21_gram1343_run64_eq))

def box27686_21_gram1343 : Tree 12 := .close 74 0xb253b3a2b562ba32b26132a0b2a8b398b19852b6b1a561a5b265b2a39873b573a2738273527391732173ba81b781a62132a09740b7a8b398b19861a5a67575a390a38793b193ba839873a273917321735371a0515031a62132a0a9409740b3a8b39861a5a67587a375a381a390a3a9839873a2732173a0735371a341403132a0a940974075a3a273a073a47153714371703132a0
private theorem box27686_21_gram1343_checked : box27686_21_gram1343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1342_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1343_run (by decide +kernel)

private def box27686_21_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1342_right.bind (run row27686Orientation.signs 32 0x52b6b573b781b7a8b2a8b398b1989873a273827387a1ba8132a09740b19881a3b193a27352739143403132a09140b3a8b39843a790a39873a940974087a375a390a3a051a34150314031a940a471537143717031))).map Grid.toRows)
private def box27686_21_gram1344_run0 : Option (Grid 12) := box27686_21_gram1344_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1344_run0_eq : (box27686_21_gram1342_right.bind (run row27686Orientation.signs 32 0x52b6b573b781b7a8b2a8b398b1989873a273827387a1ba8132a09740b19881a3b193a27352739143403132a09140b3a8b39843a790a39873a940974087a375a390a3a051a34150314031a940a471537143717031)) = box27686_21_gram1344_run0 := by decide +kernel

private def box27686_21_gram1344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1344_run0.bind (run row27686Orientation.signs 10 0x52b6b573b781b7a8b2a8b398b1989873a2738273))).map Grid.toRows)
private def box27686_21_gram1344_run32 : Option (Grid 12) := box27686_21_gram1344_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1344_run32_eq : (box27686_21_gram1344_run0.bind (run row27686Orientation.signs 10 0x52b6b573b781b7a8b2a8b398b1989873a2738273)) = box27686_21_gram1344_run32 := by decide +kernel

private theorem box27686_21_gram1344_run : box27686_21_gram1342_right.bind (run row27686Orientation.signs 42 0x52b6b573b781b7a8b2a8b398b1989873a273827387a1ba8132a09740b19881a3b193a27352739143403132a09140b3a8b39843a790a39873a940974087a375a390a3a051a34150314031a940a471537143717031) = box27686_21_gram1344_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b573b781b7a8b2a8b398b1989873a273827387a1ba8132a09740b19881a3b193a27352739143403132a09140b3a8b39843a790a39873a940974087a375a390a3a051a34150314031a940a471537143717031 box27686_21_gram1344_run0_eq (box27686_21_gram1344_run32_eq)

def box27686_21_gram1344 : Tree 12 := .close 42 0x52b6b573b781b7a8b2a8b398b1989873a273827387a1ba8132a09740b19881a3b193a27352739143403132a09140b3a8b39843a790a39873a940974087a375a390a3a051a34150314031a940a471537143717031
private theorem box27686_21_gram1344_checked : box27686_21_gram1344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1342_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1344_run (by decide +kernel)

def box27686_21_gram1342 : Tree 12 := .split 18 0xa273a341403132a043a787a375a3a273a34132a043a7a27332a0a27382a1a471a051a341 1 7 (-104969822908417) box27686_21_gram1343 box27686_21_gram1344
private theorem box27686_21_gram1342_checked : box27686_21_gram1342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1341_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1342_run box27686_21_gram1342_left_eq box27686_21_gram1342_right_eq box27686_21_gram1343_checked box27686_21_gram1344_checked

private def box27686_21_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1341_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram1345_run0 : Option (Grid 12) := box27686_21_gram1345_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1345_run0_eq : (box27686_21_gram1341_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram1345_run0 := by decide +kernel

private theorem box27686_21_gram1345_run : box27686_21_gram1341_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram1345_run0 :=
  box27686_21_gram1345_run0_eq

def box27686_21_gram1345 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram1345_checked : box27686_21_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1341_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1345_run (by decide +kernel)

def box27686_21_gram1341 : Tree 12 := .split 2 0x98408493 1 10 (173557726379321) box27686_21_gram1342 box27686_21_gram1345
private theorem box27686_21_gram1341_checked : box27686_21_gram1341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1340_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1341_run box27686_21_gram1341_left_eq box27686_21_gram1341_right_eq box27686_21_gram1342_checked box27686_21_gram1345_checked

private def box27686_21_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1340_right.bind (run row27686Orientation.signs 6 0xa34198408493a27343717031))).map Grid.toRows)
private def box27686_21_gram1346_run0 : Option (Grid 12) := box27686_21_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1346_run0_eq : (box27686_21_gram1340_right.bind (run row27686Orientation.signs 6 0xa34198408493a27343717031)) = box27686_21_gram1346_run0 := by decide +kernel

private theorem box27686_21_gram1346_run : box27686_21_gram1340_right.bind (run row27686Orientation.signs 6 0xa34198408493a27343717031) = box27686_21_gram1346_run0 :=
  box27686_21_gram1346_run0_eq

private def box27686_21_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1346_run0 0 0 1 10 (173557726379321) false).map Grid.toRows)
private def box27686_21_gram1346_left : Option (Grid 12) := box27686_21_gram1346_leftRows.map Grid.ofRows
private theorem box27686_21_gram1346_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1346_run0 0 0 1 10 (173557726379321) false = box27686_21_gram1346_left := by decide +kernel

private def box27686_21_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1346_run0 0 0 1 10 (173557726379321) true).map Grid.toRows)
private def box27686_21_gram1346_right : Option (Grid 12) := box27686_21_gram1346_rightRows.map Grid.ofRows
private theorem box27686_21_gram1346_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1346_run0 0 0 1 10 (173557726379321) true = box27686_21_gram1346_right := by decide +kernel

private def box27686_21_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1346_left.bind (run row27686Orientation.signs 32 0x98b696838621632132a086b996b861a596a39873a27382739671a651a341a621862176216321a9409740914061a52173914376a24031a62132a043a761a5a675a27382732173a6536352537132a087a375a381a390a3a27352736372537132a0a94075a390a370a3a983a273a073a34132a0a94043a7a273a471a05132a0))).map Grid.toRows)
private def box27686_21_gram1347_run0 : Option (Grid 12) := box27686_21_gram1347_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1347_run0_eq : (box27686_21_gram1346_left.bind (run row27686Orientation.signs 32 0x98b696838621632132a086b996b861a596a39873a27382739671a651a341a621862176216321a9409740914061a52173914376a24031a62132a043a761a5a675a27382732173a6536352537132a087a375a381a390a3a27352736372537132a0a94075a390a370a3a983a273a073a34132a0a94043a7a273a471a05132a0)) = box27686_21_gram1347_run0 := by decide +kernel

private def box27686_21_gram1347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1347_run0.bind (run row27686Orientation.signs 31 0x98b696838621632132a086b996b861a596a39873a27382739671a651a341a621862176216321a9409740914061a52173914376a24031a62132a043a761a5))).map Grid.toRows)
private def box27686_21_gram1347_run32 : Option (Grid 12) := box27686_21_gram1347_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1347_run32_eq : (box27686_21_gram1347_run0.bind (run row27686Orientation.signs 31 0x98b696838621632132a086b996b861a596a39873a27382739671a651a341a621862176216321a9409740914061a52173914376a24031a62132a043a761a5)) = box27686_21_gram1347_run32 := by decide +kernel

private theorem box27686_21_gram1347_run : box27686_21_gram1346_left.bind (run row27686Orientation.signs 63 0x98b696838621632132a086b996b861a596a39873a27382739671a651a341a621862176216321a9409740914061a52173914376a24031a62132a043a761a5a675a27382732173a6536352537132a087a375a381a390a3a27352736372537132a0a94075a390a370a3a983a273a073a34132a0a94043a7a273a471a05132a0) = box27686_21_gram1347_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x98b696838621632132a086b996b861a596a39873a27382739671a651a341a621862176216321a9409740914061a52173914376a24031a62132a043a761a5a675a27382732173a6536352537132a087a375a381a390a3a27352736372537132a0a94075a390a370a3a983a273a073a34132a0a94043a7a273a471a05132a0 box27686_21_gram1347_run0_eq (box27686_21_gram1347_run32_eq)

def box27686_21_gram1347 : Tree 12 := .close 63 0x98b696838621632132a086b996b861a596a39873a27382739671a651a341a621862176216321a9409740914061a52173914376a24031a62132a043a761a5a675a27382732173a6536352537132a087a375a381a390a3a27352736372537132a0a94075a390a370a3a983a273a073a34132a0a94043a7a273a471a05132a0
private theorem box27686_21_gram1347_checked : box27686_21_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1346_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1347_run (by decide +kernel)

private def box27686_21_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1346_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram1348_run0 : Option (Grid 12) := box27686_21_gram1348_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1348_run0_eq : (box27686_21_gram1346_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram1348_run0 := by decide +kernel

private theorem box27686_21_gram1348_run : box27686_21_gram1346_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram1348_run0 :=
  box27686_21_gram1348_run0_eq

def box27686_21_gram1348 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram1348_checked : box27686_21_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1346_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1348_run (by decide +kernel)

def box27686_21_gram1346 : Tree 12 := .split 6 0xa34198408493a27343717031 1 10 (173557726379321) box27686_21_gram1347 box27686_21_gram1348
private theorem box27686_21_gram1346_checked : box27686_21_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1340_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1346_run box27686_21_gram1346_left_eq box27686_21_gram1346_right_eq box27686_21_gram1347_checked box27686_21_gram1348_checked

def box27686_21_gram1340 : Tree 12 := .split 18 0x847198a397a381a380a3a031a94084a787a3a051a34140313270507375a1a47143717031 3 7 (29869923550216) box27686_21_gram1341 box27686_21_gram1346
private theorem box27686_21_gram1340_checked : box27686_21_gram1340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1339_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1340_run box27686_21_gram1340_left_eq box27686_21_gram1340_right_eq box27686_21_gram1341_checked box27686_21_gram1346_checked

private def box27686_21_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1339_right.bind (run row27686Orientation.signs 12 0x928382739541a341327084a787a387a1a471547143717031))).map Grid.toRows)
private def box27686_21_gram1349_run0 : Option (Grid 12) := box27686_21_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1349_run0_eq : (box27686_21_gram1339_right.bind (run row27686Orientation.signs 12 0x928382739541a341327084a787a387a1a471547143717031)) = box27686_21_gram1349_run0 := by decide +kernel

private theorem box27686_21_gram1349_run : box27686_21_gram1339_right.bind (run row27686Orientation.signs 12 0x928382739541a341327084a787a387a1a471547143717031) = box27686_21_gram1349_run0 :=
  box27686_21_gram1349_run0_eq

private def box27686_21_gram1349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1349_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram1349_left : Option (Grid 12) := box27686_21_gram1349_leftRows.map Grid.ofRows
private theorem box27686_21_gram1349_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1349_run0 0 0 3 7 (29869923550216) false = box27686_21_gram1349_left := by decide +kernel

private def box27686_21_gram1349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1349_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram1349_right : Option (Grid 12) := box27686_21_gram1349_rightRows.map Grid.ofRows
private theorem box27686_21_gram1349_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1349_run0 0 0 3 7 (29869923550216) true = box27686_21_gram1349_right := by decide +kernel

private def box27686_21_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1349_left.bind (run row27686Orientation.signs 32 0x81a371a390a3b193a273a0739143a341403132a0b3a843a775a3a273a073a4715371a341a03132a0a94043a775a3a273a173a073a471a341a0317031403132a043a771a3a273a471a34132a0a273a173a073437170313270))).map Grid.toRows)
private def box27686_21_gram1350_run0 : Option (Grid 12) := box27686_21_gram1350_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1350_run0_eq : (box27686_21_gram1349_left.bind (run row27686Orientation.signs 32 0x81a371a390a3b193a273a0739143a341403132a0b3a843a775a3a273a073a4715371a341a03132a0a94043a775a3a273a173a073a471a341a0317031403132a043a771a3a273a471a34132a0a273a173a073437170313270)) = box27686_21_gram1350_run0 := by decide +kernel

private def box27686_21_gram1350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1350_run0.bind (run row27686Orientation.signs 12 0x81a371a390a3b193a273a0739143a341403132a0b3a843a7))).map Grid.toRows)
private def box27686_21_gram1350_run32 : Option (Grid 12) := box27686_21_gram1350_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1350_run32_eq : (box27686_21_gram1350_run0.bind (run row27686Orientation.signs 12 0x81a371a390a3b193a273a0739143a341403132a0b3a843a7)) = box27686_21_gram1350_run32 := by decide +kernel

private theorem box27686_21_gram1350_run : box27686_21_gram1349_left.bind (run row27686Orientation.signs 44 0x81a371a390a3b193a273a0739143a341403132a0b3a843a775a3a273a073a4715371a341a03132a0a94043a775a3a273a173a073a471a341a0317031403132a043a771a3a273a471a34132a0a273a173a073437170313270) = box27686_21_gram1350_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x81a371a390a3b193a273a0739143a341403132a0b3a843a775a3a273a073a4715371a341a03132a0a94043a775a3a273a173a073a471a341a0317031403132a043a771a3a273a471a34132a0a273a173a073437170313270 box27686_21_gram1350_run0_eq (box27686_21_gram1350_run32_eq)

private def box27686_21_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1350_run32 0 0 1 7 (-82214395316448) false).map Grid.toRows)
private def box27686_21_gram1350_left : Option (Grid 12) := box27686_21_gram1350_leftRows.map Grid.ofRows
private theorem box27686_21_gram1350_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1350_run32 0 0 1 7 (-82214395316448) false = box27686_21_gram1350_left := by decide +kernel

private def box27686_21_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1350_run32 0 0 1 7 (-82214395316448) true).map Grid.toRows)
private def box27686_21_gram1350_right : Option (Grid 12) := box27686_21_gram1350_rightRows.map Grid.ofRows
private theorem box27686_21_gram1350_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1350_run32 0 0 1 7 (-82214395316448) true = box27686_21_gram1350_right := by decide +kernel

private def box27686_21_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1350_left.bind (run row27686Orientation.signs 32 0x763276919671976132a063a996b863b8b3a8b39898b661a5914376929671a62186217621a94098409740914086b943a761a5a67597a396a375a392a381a390a380a384939873a273827321738073914376926352967184715371a341a0314031a62192a032a0a9409840974043a761a5a67587a375a381a390a380a3a973a27352732173a073a6539143769296726352a47184715371a341a031403192a032a0a940974097a375a392a35273a173a0736372a4716371537143717031))).map Grid.toRows)
private def box27686_21_gram1351_run0 : Option (Grid 12) := box27686_21_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1351_run0_eq : (box27686_21_gram1350_left.bind (run row27686Orientation.signs 32 0x763276919671976132a063a996b863b8b3a8b39898b661a5914376929671a62186217621a94098409740914086b943a761a5a67597a396a375a392a381a390a380a384939873a273827321738073914376926352967184715371a341a0314031a62192a032a0a9409840974043a761a5a67587a375a381a390a380a3a973a27352732173a073a6539143769296726352a47184715371a341a031403192a032a0a940974097a375a392a35273a173a0736372a4716371537143717031)) = box27686_21_gram1351_run0 := by decide +kernel

private def box27686_21_gram1351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1351_run0.bind (run row27686Orientation.signs 32 0x763276919671976132a063a996b863b8b3a8b39898b661a5914376929671a62186217621a94098409740914086b943a761a5a67597a396a375a392a381a390a380a384939873a273827321738073914376926352967184715371a341a0314031a62192a032a0a9409840974043a761a5a67587a375a381a390a380a3))).map Grid.toRows)
private def box27686_21_gram1351_run32 : Option (Grid 12) := box27686_21_gram1351_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1351_run32_eq : (box27686_21_gram1351_run0.bind (run row27686Orientation.signs 32 0x763276919671976132a063a996b863b8b3a8b39898b661a5914376929671a62186217621a94098409740914086b943a761a5a67597a396a375a392a381a390a380a384939873a273827321738073914376926352967184715371a341a0314031a62192a032a0a9409840974043a761a5a67587a375a381a390a380a3)) = box27686_21_gram1351_run32 := by decide +kernel

private def box27686_21_gram1351_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1351_run32.bind (run row27686Orientation.signs 30 0x763276919671976132a063a996b863b8b3a8b39898b661a5914376929671a62186217621a94098409740914086b943a761a5a67597a396a375a392a3))).map Grid.toRows)
private def box27686_21_gram1351_run64 : Option (Grid 12) := box27686_21_gram1351_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1351_run64_eq : (box27686_21_gram1351_run32.bind (run row27686Orientation.signs 30 0x763276919671976132a063a996b863b8b3a8b39898b661a5914376929671a62186217621a94098409740914086b943a761a5a67597a396a375a392a3)) = box27686_21_gram1351_run64 := by decide +kernel

private theorem box27686_21_gram1351_run : box27686_21_gram1350_left.bind (run row27686Orientation.signs 94 0x763276919671976132a063a996b863b8b3a8b39898b661a5914376929671a62186217621a94098409740914086b943a761a5a67597a396a375a392a381a390a380a384939873a273827321738073914376926352967184715371a341a0314031a62192a032a0a9409840974043a761a5a67587a375a381a390a380a3a973a27352732173a073a6539143769296726352a47184715371a341a031403192a032a0a940974097a375a392a35273a173a0736372a4716371537143717031) = box27686_21_gram1351_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x763276919671976132a063a996b863b8b3a8b39898b661a5914376929671a62186217621a94098409740914086b943a761a5a67597a396a375a392a381a390a380a384939873a273827321738073914376926352967184715371a341a0314031a62192a032a0a9409840974043a761a5a67587a375a381a390a380a3a973a27352732173a073a6539143769296726352a47184715371a341a031403192a032a0a940974097a375a392a35273a173a0736372a4716371537143717031 box27686_21_gram1351_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x763276919671976132a063a996b863b8b3a8b39898b661a5914376929671a62186217621a94098409740914086b943a761a5a67597a396a375a392a381a390a380a384939873a273827321738073914376926352967184715371a341a0314031a62192a032a0a9409840974043a761a5a67587a375a381a390a380a3 box27686_21_gram1351_run32_eq (box27686_21_gram1351_run64_eq))

def box27686_21_gram1351 : Tree 12 := .close 94 0x763276919671976132a063a996b863b8b3a8b39898b661a5914376929671a62186217621a94098409740914086b943a761a5a67597a396a375a392a381a390a380a384939873a273827321738073914376926352967184715371a341a0314031a62192a032a0a9409840974043a761a5a67587a375a381a390a380a3a973a27352732173a073a6539143769296726352a47184715371a341a031403192a032a0a940974097a375a392a35273a173a0736372a4716371537143717031
private theorem box27686_21_gram1351_checked : box27686_21_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1350_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1351_run (by decide +kernel)

private def box27686_21_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1350_right.bind (run row27686Orientation.signs 32 0x63a9a6b896b898b6a675637575a3ba9396715371a34186217621a94098409740914084a743a761a5a675b37597a375a381a371a321a390a380a370a3a2738273a1732173a0738073a6539143635287a1b781a471847153714371a341a0317031403132a0a940b7a843a787a375a352a381a371a390a3b193a2735273a173a073914376a2637287a1ba81a471a37153714371a031703132a0a9409140))).map Grid.toRows)
private def box27686_21_gram1352_run0 : Option (Grid 12) := box27686_21_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1352_run0_eq : (box27686_21_gram1350_right.bind (run row27686Orientation.signs 32 0x63a9a6b896b898b6a675637575a3ba9396715371a34186217621a94098409740914084a743a761a5a675b37597a375a381a371a321a390a380a370a3a2738273a1732173a0738073a6539143635287a1b781a471847153714371a341a0317031403132a0a940b7a843a787a375a352a381a371a390a3b193a2735273a173a073914376a2637287a1ba81a471a37153714371a031703132a0a9409140)) = box27686_21_gram1352_run0 := by decide +kernel

private def box27686_21_gram1352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1352_run0.bind (run row27686Orientation.signs 32 0x63a9a6b896b898b6a675637575a3ba9396715371a34186217621a94098409740914084a743a761a5a675b37597a375a381a371a321a390a380a370a3a2738273a1732173a0738073a6539143635287a1b781a471847153714371a341))).map Grid.toRows)
private def box27686_21_gram1352_run32 : Option (Grid 12) := box27686_21_gram1352_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1352_run32_eq : (box27686_21_gram1352_run0.bind (run row27686Orientation.signs 32 0x63a9a6b896b898b6a675637575a3ba9396715371a34186217621a94098409740914084a743a761a5a675b37597a375a381a371a321a390a380a370a3a2738273a1732173a0738073a6539143635287a1b781a471847153714371a341)) = box27686_21_gram1352_run32 := by decide +kernel

private def box27686_21_gram1352_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1352_run32.bind (run row27686Orientation.signs 14 0x63a9a6b896b898b6a675637575a3ba9396715371a34186217621a940))).map Grid.toRows)
private def box27686_21_gram1352_run64 : Option (Grid 12) := box27686_21_gram1352_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1352_run64_eq : (box27686_21_gram1352_run32.bind (run row27686Orientation.signs 14 0x63a9a6b896b898b6a675637575a3ba9396715371a34186217621a940)) = box27686_21_gram1352_run64 := by decide +kernel

private theorem box27686_21_gram1352_run : box27686_21_gram1350_right.bind (run row27686Orientation.signs 78 0x63a9a6b896b898b6a675637575a3ba9396715371a34186217621a94098409740914084a743a761a5a675b37597a375a381a371a321a390a380a370a3a2738273a1732173a0738073a6539143635287a1b781a471847153714371a341a0317031403132a0a940b7a843a787a375a352a381a371a390a3b193a2735273a173a073914376a2637287a1ba81a471a37153714371a031703132a0a9409140) = box27686_21_gram1352_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x63a9a6b896b898b6a675637575a3ba9396715371a34186217621a94098409740914084a743a761a5a675b37597a375a381a371a321a390a380a370a3a2738273a1732173a0738073a6539143635287a1b781a471847153714371a341a0317031403132a0a940b7a843a787a375a352a381a371a390a3b193a2735273a173a073914376a2637287a1ba81a471a37153714371a031703132a0a9409140 box27686_21_gram1352_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x63a9a6b896b898b6a675637575a3ba9396715371a34186217621a94098409740914084a743a761a5a675b37597a375a381a371a321a390a380a370a3a2738273a1732173a0738073a6539143635287a1b781a471847153714371a341 box27686_21_gram1352_run32_eq (box27686_21_gram1352_run64_eq))

def box27686_21_gram1352 : Tree 12 := .close 78 0x63a9a6b896b898b6a675637575a3ba9396715371a34186217621a94098409740914084a743a761a5a675b37597a375a381a371a321a390a380a370a3a2738273a1732173a0738073a6539143635287a1b781a471847153714371a341a0317031403132a0a940b7a843a787a375a352a381a371a390a3b193a2735273a173a073914376a2637287a1ba81a471a37153714371a031703132a0a9409140
private theorem box27686_21_gram1352_checked : box27686_21_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1350_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1352_run (by decide +kernel)

def box27686_21_gram1350 : Tree 12 := .split 44 0x81a371a390a3b193a273a0739143a341403132a0b3a843a775a3a273a073a4715371a341a03132a0a94043a775a3a273a173a073a471a341a0317031403132a043a771a3a273a471a34132a0a273a173a073437170313270 1 7 (-82214395316448) box27686_21_gram1351 box27686_21_gram1352
private theorem box27686_21_gram1350_checked : box27686_21_gram1350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1349_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1350_run box27686_21_gram1350_left_eq box27686_21_gram1350_right_eq box27686_21_gram1351_checked box27686_21_gram1352_checked

private def box27686_21_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1349_right.bind (run row27686Orientation.signs 3 0x403143a775a3))).map Grid.toRows)
private def box27686_21_gram1353_run0 : Option (Grid 12) := box27686_21_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1353_run0_eq : (box27686_21_gram1349_right.bind (run row27686Orientation.signs 3 0x403143a775a3)) = box27686_21_gram1353_run0 := by decide +kernel

private theorem box27686_21_gram1353_run : box27686_21_gram1349_right.bind (run row27686Orientation.signs 3 0x403143a775a3) = box27686_21_gram1353_run0 :=
  box27686_21_gram1353_run0_eq

private def box27686_21_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1353_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1353_left : Option (Grid 12) := box27686_21_gram1353_leftRows.map Grid.ofRows
private theorem box27686_21_gram1353_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1353_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1353_left := by decide +kernel

private def box27686_21_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1353_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1353_right : Option (Grid 12) := box27686_21_gram1353_rightRows.map Grid.ofRows
private theorem box27686_21_gram1353_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1353_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1353_right := by decide +kernel

private def box27686_21_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1353_left.bind (run row27686Orientation.signs 32 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a273827321739143769263525371a051a34150314031a62132a0a940974043a761a5a67587a396a375a392a381a390a3a973a27352732173a07396715371a051a34150314031a62132a0a94043a761a5a67597a375a3a2732173a073a6537692967263525371a051a3415031403132a0a9409740914043a775a392a390a3a973a2735273a073914376a263725371a341403132a0a940974043a797a375a3a273a073a4715371a3413270a940984043a775a3a173a07380735073a4718471637153717031))).map Grid.toRows)
private def box27686_21_gram1354_run0 : Option (Grid 12) := box27686_21_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1354_run0_eq : (box27686_21_gram1353_left.bind (run row27686Orientation.signs 32 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a273827321739143769263525371a051a34150314031a62132a0a940974043a761a5a67587a396a375a392a381a390a3a973a27352732173a07396715371a051a34150314031a62132a0a94043a761a5a67597a375a3a2732173a073a6537692967263525371a051a3415031403132a0a9409740914043a775a392a390a3a973a2735273a073914376a263725371a341403132a0a940974043a797a375a3a273a073a4715371a3413270a940984043a775a3a173a07380735073a4718471637153717031)) = box27686_21_gram1354_run0 := by decide +kernel

private def box27686_21_gram1354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1354_run0.bind (run row27686Orientation.signs 32 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a273827321739143769263525371a051a34150314031a62132a0a940974043a761a5a67587a396a375a392a381a390a3a973a27352732173a07396715371a051a34150314031a62132a0a94043a761a5a67597a375a3a2732173a073a6537692967263525371a051a3415031403132a0a9409740914043a775a392a390a3a973a2735273))).map Grid.toRows)
private def box27686_21_gram1354_run32 : Option (Grid 12) := box27686_21_gram1354_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1354_run32_eq : (box27686_21_gram1354_run0.bind (run row27686Orientation.signs 32 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a273827321739143769263525371a051a34150314031a62132a0a940974043a761a5a67587a396a375a392a381a390a3a973a27352732173a07396715371a051a34150314031a62132a0a94043a761a5a67597a375a3a2732173a073a6537692967263525371a051a3415031403132a0a9409740914043a775a392a390a3a973a2735273)) = box27686_21_gram1354_run32 := by decide +kernel

private def box27686_21_gram1354_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1354_run32.bind (run row27686Orientation.signs 32 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a273827321739143769263525371a051a34150314031a62132a0a940974043a761a5a67587a396a375a392a381a390a3a973a27352732173a07396715371a051a3415031))).map Grid.toRows)
private def box27686_21_gram1354_run64 : Option (Grid 12) := box27686_21_gram1354_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1354_run64_eq : (box27686_21_gram1354_run32.bind (run row27686Orientation.signs 32 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a273827321739143769263525371a051a34150314031a62132a0a940974043a761a5a67587a396a375a392a381a390a3a973a27352732173a07396715371a051a3415031)) = box27686_21_gram1354_run64 := by decide +kernel

private def box27686_21_gram1354_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1354_run64.bind (run row27686Orientation.signs 32 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a2738273))).map Grid.toRows)
private def box27686_21_gram1354_run96 : Option (Grid 12) := box27686_21_gram1354_run96Rows.map Grid.ofRows
private theorem box27686_21_gram1354_run96_eq : (box27686_21_gram1354_run64.bind (run row27686Orientation.signs 32 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a2738273)) = box27686_21_gram1354_run96 := by decide +kernel

private def box27686_21_gram1354_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1354_run96.bind (run row27686Orientation.signs 25 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621))).map Grid.toRows)
private def box27686_21_gram1354_run128 : Option (Grid 12) := box27686_21_gram1354_run128Rows.map Grid.ofRows
private theorem box27686_21_gram1354_run128_eq : (box27686_21_gram1354_run96.bind (run row27686Orientation.signs 25 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621)) = box27686_21_gram1354_run128 := by decide +kernel

private theorem box27686_21_gram1354_run : box27686_21_gram1353_left.bind (run row27686Orientation.signs 153 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a273827321739143769263525371a051a34150314031a62132a0a940974043a761a5a67587a396a375a392a381a390a3a973a27352732173a07396715371a051a34150314031a62132a0a94043a761a5a67597a375a3a2732173a073a6537692967263525371a051a3415031403132a0a9409740914043a775a392a390a3a973a2735273a073914376a263725371a341403132a0a940974043a797a375a3a273a073a4715371a3413270a940984043a775a3a173a07380735073a4718471637153717031) = box27686_21_gram1354_run128 :=
  run_from_eq row27686Orientation.signs 32 121 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a273827321739143769263525371a051a34150314031a62132a0a940974043a761a5a67587a396a375a392a381a390a3a973a27352732173a07396715371a051a34150314031a62132a0a94043a761a5a67597a375a3a2732173a073a6537692967263525371a051a3415031403132a0a9409740914043a775a392a390a3a973a2735273a073914376a263725371a341403132a0a940974043a797a375a3a273a073a4715371a3413270a940984043a775a3a173a07380735073a4718471637153717031 box27686_21_gram1354_run0_eq (run_from_eq row27686Orientation.signs 32 89 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a273827321739143769263525371a051a34150314031a62132a0a940974043a761a5a67587a396a375a392a381a390a3a973a27352732173a07396715371a051a34150314031a62132a0a94043a761a5a67597a375a3a2732173a073a6537692967263525371a051a3415031403132a0a9409740914043a775a392a390a3a973a2735273 box27686_21_gram1354_run32_eq (run_from_eq row27686Orientation.signs 32 57 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a273827321739143769263525371a051a34150314031a62132a0a940974043a761a5a67587a396a375a392a381a390a3a973a27352732173a07396715371a051a3415031 box27686_21_gram1354_run64_eq (run_from_eq row27686Orientation.signs 32 25 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a2738273 box27686_21_gram1354_run96_eq (box27686_21_gram1354_run128_eq))))

def box27686_21_gram1354 : Tree 12 := .close 153 0x80626052869160916081967197618261862186b996b898b652969675617576929571862186b996b861a5a6759671a6218621762186b996b8617597a375a392a381a380a3a9739873a27382735273217396718621762132a0a9409740914086b961a597a387a396a390a3a9739873a273827321739143769263525371a051a34150314031a62132a0a940974043a761a5a67587a396a375a392a381a390a3a973a27352732173a07396715371a051a34150314031a62132a0a94043a761a5a67597a375a3a2732173a073a6537692967263525371a051a3415031403132a0a9409740914043a775a392a390a3a973a2735273a073914376a263725371a341403132a0a940974043a797a375a3a273a073a4715371a3413270a940984043a775a3a173a07380735073a4718471637153717031
private theorem box27686_21_gram1354_checked : box27686_21_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1353_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1354_run (by decide +kernel)

private def box27686_21_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1353_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974086b9617582732173769296529671957184714031762192a032a0a94098409740914084a761a5a67597a392a381a390a380a3a27352732173a0738073a653914376929672635292a032a0a940974043a797a387a375a392a390a3a2735273637287a1a47184715371a341a03140313270a94043a787a375a381a3a173a073a471a371537143717031))).map Grid.toRows)
private def box27686_21_gram1355_run0 : Option (Grid 12) := box27686_21_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1355_run0_eq : (box27686_21_gram1353_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974086b9617582732173769296529671957184714031762192a032a0a94098409740914084a761a5a67597a392a381a390a380a3a27352732173a0738073a653914376929672635292a032a0a940974043a797a387a375a392a390a3a2735273637287a1a47184715371a341a03140313270a94043a787a375a381a3a173a073a471a371537143717031)) = box27686_21_gram1355_run0 := by decide +kernel

private def box27686_21_gram1355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1355_run0.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974086b9617582732173769296529671957184714031762192a032a0a94098409740914084a761a5a67597a392a381a390a380a3a27352732173a0738073a653914376929672635292a0))).map Grid.toRows)
private def box27686_21_gram1355_run32 : Option (Grid 12) := box27686_21_gram1355_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1355_run32_eq : (box27686_21_gram1355_run0.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974086b9617582732173769296529671957184714031762192a032a0a94098409740914084a761a5a67597a392a381a390a380a3a27352732173a0738073a653914376929672635292a0)) = box27686_21_gram1355_run32 := by decide +kernel

private def box27686_21_gram1355_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1355_run32.bind (run row27686Orientation.signs 11 0x96b898b69671862176219840974086b9617582732173))).map Grid.toRows)
private def box27686_21_gram1355_run64 : Option (Grid 12) := box27686_21_gram1355_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1355_run64_eq : (box27686_21_gram1355_run32.bind (run row27686Orientation.signs 11 0x96b898b69671862176219840974086b9617582732173)) = box27686_21_gram1355_run64 := by decide +kernel

private theorem box27686_21_gram1355_run : box27686_21_gram1353_right.bind (run row27686Orientation.signs 75 0x96b898b69671862176219840974086b9617582732173769296529671957184714031762192a032a0a94098409740914084a761a5a67597a392a381a390a380a3a27352732173a0738073a653914376929672635292a032a0a940974043a797a387a375a392a390a3a2735273637287a1a47184715371a341a03140313270a94043a787a375a381a3a173a073a471a371537143717031) = box27686_21_gram1355_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x96b898b69671862176219840974086b9617582732173769296529671957184714031762192a032a0a94098409740914084a761a5a67597a392a381a390a380a3a27352732173a0738073a653914376929672635292a032a0a940974043a797a387a375a392a390a3a2735273637287a1a47184715371a341a03140313270a94043a787a375a381a3a173a073a471a371537143717031 box27686_21_gram1355_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x96b898b69671862176219840974086b9617582732173769296529671957184714031762192a032a0a94098409740914084a761a5a67597a392a381a390a380a3a27352732173a0738073a653914376929672635292a0 box27686_21_gram1355_run32_eq (box27686_21_gram1355_run64_eq))

def box27686_21_gram1355 : Tree 12 := .close 75 0x96b898b69671862176219840974086b9617582732173769296529671957184714031762192a032a0a94098409740914084a761a5a67597a392a381a390a380a3a27352732173a0738073a653914376929672635292a032a0a940974043a797a387a375a392a390a3a2735273637287a1a47184715371a341a03140313270a94043a787a375a381a3a173a073a471a371537143717031
private theorem box27686_21_gram1355_checked : box27686_21_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1353_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1355_run (by decide +kernel)

def box27686_21_gram1353 : Tree 12 := .split 3 0x403143a775a3 1 7 (-82107188418115) box27686_21_gram1354 box27686_21_gram1355
private theorem box27686_21_gram1353_checked : box27686_21_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1349_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1353_run box27686_21_gram1353_left_eq box27686_21_gram1353_right_eq box27686_21_gram1354_checked box27686_21_gram1355_checked

def box27686_21_gram1349 : Tree 12 := .split 12 0x928382739541a341327084a787a387a1a471547143717031 3 7 (29869923550216) box27686_21_gram1350 box27686_21_gram1353
private theorem box27686_21_gram1349_checked : box27686_21_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1339_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1349_run box27686_21_gram1349_left_eq box27686_21_gram1349_right_eq box27686_21_gram1350_checked box27686_21_gram1353_checked

def box27686_21_gram1339 : Tree 12 := .split 4 0x43a782a1a471a931 1 7 (-93538505663266) box27686_21_gram1340 box27686_21_gram1349
private theorem box27686_21_gram1339_checked : box27686_21_gram1339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1338_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1339_run box27686_21_gram1339_left_eq box27686_21_gram1339_right_eq box27686_21_gram1340_checked box27686_21_gram1349_checked

private def box27686_21_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1338_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram1356_run0 : Option (Grid 12) := box27686_21_gram1356_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1356_run0_eq : (box27686_21_gram1338_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram1356_run0 := by decide +kernel

private theorem box27686_21_gram1356_run : box27686_21_gram1338_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram1356_run0 :=
  box27686_21_gram1356_run0_eq

def box27686_21_gram1356 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram1356_checked : box27686_21_gram1356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1338_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1356_run (by decide +kernel)

def box27686_21_gram1338 : Tree 12 := .split 0 0x0 1 10 (184989043624472) box27686_21_gram1339 box27686_21_gram1356
theorem box27686_21_gram1338_checked : box27686_21_gram1338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1337_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1338_run box27686_21_gram1338_left_eq box27686_21_gram1338_right_eq box27686_21_gram1339_checked box27686_21_gram1356_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
