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
private def box27686_22_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram146_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_22_gram240_run0 : Option (Grid 12) := box27686_22_gram240_run0Rows.map Grid.ofRows
private theorem box27686_22_gram240_run0_eq : (box27686_22_gram146_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_22_gram240_run0 := by decide +kernel

private theorem box27686_22_gram240_run : box27686_22_gram146_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_22_gram240_run0 :=
  box27686_22_gram240_run0_eq

private def box27686_22_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram240_run0 0 0 1 7 (-162332380550244) false).map Grid.toRows)
private def box27686_22_gram240_left : Option (Grid 12) := box27686_22_gram240_leftRows.map Grid.ofRows
private theorem box27686_22_gram240_left_eq : splitChild? row27686Orientation.signs box27686_22_gram240_run0 0 0 1 7 (-162332380550244) false = box27686_22_gram240_left := by decide +kernel

private def box27686_22_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram240_run0 0 0 1 7 (-162332380550244) true).map Grid.toRows)
private def box27686_22_gram240_right : Option (Grid 12) := box27686_22_gram240_rightRows.map Grid.ofRows
private theorem box27686_22_gram240_right_eq : splitChild? row27686Orientation.signs box27686_22_gram240_run0 0 0 1 7 (-162332380550244) true = box27686_22_gram240_right := by decide +kernel

private def box27686_22_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram240_left.bind (run row27686Orientation.signs 14 0x73a8a37575a38793a3519870974053a787a380a3a073735170517531))).map Grid.toRows)
private def box27686_22_gram241_run0 : Option (Grid 12) := box27686_22_gram241_run0Rows.map Grid.ofRows
private theorem box27686_22_gram241_run0_eq : (box27686_22_gram240_left.bind (run row27686Orientation.signs 14 0x73a8a37575a38793a3519870974053a787a380a3a073735170517531)) = box27686_22_gram241_run0 := by decide +kernel

private theorem box27686_22_gram241_run : box27686_22_gram240_left.bind (run row27686Orientation.signs 14 0x73a8a37575a38793a3519870974053a787a380a3a073735170517531) = box27686_22_gram241_run0 :=
  box27686_22_gram241_run0_eq

def box27686_22_gram241 : Tree 12 := .close 14 0x73a8a37575a38793a3519870974053a787a380a3a073735170517531
private theorem box27686_22_gram241_checked : box27686_22_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram240_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram241_run (by decide +kernel)

private def box27686_22_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram240_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_22_gram242_run0 : Option (Grid 12) := box27686_22_gram242_run0Rows.map Grid.ofRows
private theorem box27686_22_gram242_run0_eq : (box27686_22_gram240_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_22_gram242_run0 := by decide +kernel

private theorem box27686_22_gram242_run : box27686_22_gram240_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_22_gram242_run0 :=
  box27686_22_gram242_run0_eq

private def box27686_22_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram242_run0 0 0 3 7 (-5278847594277) false).map Grid.toRows)
private def box27686_22_gram242_left : Option (Grid 12) := box27686_22_gram242_leftRows.map Grid.ofRows
private theorem box27686_22_gram242_left_eq : splitChild? row27686Orientation.signs box27686_22_gram242_run0 0 0 3 7 (-5278847594277) false = box27686_22_gram242_left := by decide +kernel

private def box27686_22_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram242_run0 0 0 3 7 (-5278847594277) true).map Grid.toRows)
private def box27686_22_gram242_right : Option (Grid 12) := box27686_22_gram242_rightRows.map Grid.ofRows
private theorem box27686_22_gram242_right_eq : splitChild? row27686Orientation.signs box27686_22_gram242_run0 0 0 3 7 (-5278847594277) true = box27686_22_gram242_right := by decide +kernel

private theorem box27686_22_gram243_run : box27686_22_gram242_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram242_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram242_left

private def box27686_22_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram242_left 0 0 1 10 (185218842860347) false).map Grid.toRows)
private def box27686_22_gram243_left : Option (Grid 12) := box27686_22_gram243_leftRows.map Grid.ofRows
private theorem box27686_22_gram243_left_eq : splitChild? row27686Orientation.signs box27686_22_gram242_left 0 0 1 10 (185218842860347) false = box27686_22_gram243_left := by decide +kernel

private def box27686_22_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram242_left 0 0 1 10 (185218842860347) true).map Grid.toRows)
private def box27686_22_gram243_right : Option (Grid 12) := box27686_22_gram243_rightRows.map Grid.ofRows
private theorem box27686_22_gram243_right_eq : splitChild? row27686Orientation.signs box27686_22_gram242_left 0 0 1 10 (185218842860347) true = box27686_22_gram243_right := by decide +kernel

private def box27686_22_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram243_left.bind (run row27686Orientation.signs 3 0x80a3a03187a3))).map Grid.toRows)
private def box27686_22_gram244_run0 : Option (Grid 12) := box27686_22_gram244_run0Rows.map Grid.ofRows
private theorem box27686_22_gram244_run0_eq : (box27686_22_gram243_left.bind (run row27686Orientation.signs 3 0x80a3a03187a3)) = box27686_22_gram244_run0 := by decide +kernel

private theorem box27686_22_gram244_run : box27686_22_gram243_left.bind (run row27686Orientation.signs 3 0x80a3a03187a3) = box27686_22_gram244_run0 :=
  box27686_22_gram244_run0_eq

private def box27686_22_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram244_run0 0 0 1 7 (-139549281893457) false).map Grid.toRows)
private def box27686_22_gram244_left : Option (Grid 12) := box27686_22_gram244_leftRows.map Grid.ofRows
private theorem box27686_22_gram244_left_eq : splitChild? row27686Orientation.signs box27686_22_gram244_run0 0 0 1 7 (-139549281893457) false = box27686_22_gram244_left := by decide +kernel

private def box27686_22_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram244_run0 0 0 1 7 (-139549281893457) true).map Grid.toRows)
private def box27686_22_gram244_right : Option (Grid 12) := box27686_22_gram244_rightRows.map Grid.ofRows
private theorem box27686_22_gram244_right_eq : splitChild? row27686Orientation.signs box27686_22_gram244_run0 0 0 1 7 (-139549281893457) true = box27686_22_gram244_right := by decide +kernel

private def box27686_22_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram244_left.bind (run row27686Orientation.signs 19 0xb39898739870974080a38793907380a1a051a041403198709740507375a1a471437197417031))).map Grid.toRows)
private def box27686_22_gram245_run0 : Option (Grid 12) := box27686_22_gram245_run0Rows.map Grid.ofRows
private theorem box27686_22_gram245_run0_eq : (box27686_22_gram244_left.bind (run row27686Orientation.signs 19 0xb39898739870974080a38793907380a1a051a041403198709740507375a1a471437197417031)) = box27686_22_gram245_run0 := by decide +kernel

private theorem box27686_22_gram245_run : box27686_22_gram244_left.bind (run row27686Orientation.signs 19 0xb39898739870974080a38793907380a1a051a041403198709740507375a1a471437197417031) = box27686_22_gram245_run0 :=
  box27686_22_gram245_run0_eq

private def box27686_22_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram245_run0 0 0 3 7 (-17129694464417) false).map Grid.toRows)
private def box27686_22_gram245_left : Option (Grid 12) := box27686_22_gram245_leftRows.map Grid.ofRows
private theorem box27686_22_gram245_left_eq : splitChild? row27686Orientation.signs box27686_22_gram245_run0 0 0 3 7 (-17129694464417) false = box27686_22_gram245_left := by decide +kernel

private def box27686_22_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram245_run0 0 0 3 7 (-17129694464417) true).map Grid.toRows)
private def box27686_22_gram245_right : Option (Grid 12) := box27686_22_gram245_rightRows.map Grid.ofRows
private theorem box27686_22_gram245_right_eq : splitChild? row27686Orientation.signs box27686_22_gram245_run0 0 0 3 7 (-17129694464417) true = box27686_22_gram245_right := by decide +kernel

private def box27686_22_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram245_left.bind (run row27686Orientation.signs 31 0xb793b753b3a973a9a9b8b375b7a3b783a973b573ba81b7a8b398b1988793b193a983b7839873ba819740b39881a787a375a38793b1939873917390737031))).map Grid.toRows)
private def box27686_22_gram246_run0 : Option (Grid 12) := box27686_22_gram246_run0Rows.map Grid.ofRows
private theorem box27686_22_gram246_run0_eq : (box27686_22_gram245_left.bind (run row27686Orientation.signs 31 0xb793b753b3a973a9a9b8b375b7a3b783a973b573ba81b7a8b398b1988793b193a983b7839873ba819740b39881a787a375a38793b1939873917390737031)) = box27686_22_gram246_run0 := by decide +kernel

private theorem box27686_22_gram246_run : box27686_22_gram245_left.bind (run row27686Orientation.signs 31 0xb793b753b3a973a9a9b8b375b7a3b783a973b573ba81b7a8b398b1988793b193a983b7839873ba819740b39881a787a375a38793b1939873917390737031) = box27686_22_gram246_run0 :=
  box27686_22_gram246_run0_eq

def box27686_22_gram246 : Tree 12 := .close 31 0xb793b753b3a973a9a9b8b375b7a3b783a973b573ba81b7a8b398b1988793b193a983b7839873ba819740b39881a787a375a38793b1939873917390737031
private theorem box27686_22_gram246_checked : box27686_22_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram245_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram246_run (by decide +kernel)

private def box27686_22_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram245_right.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b37575a3b783a973ba81a351b7a8b398b1988793b193ba83a983987353719740b39887a375a398739173907375317031))).map Grid.toRows)
private def box27686_22_gram247_run0 : Option (Grid 12) := box27686_22_gram247_run0Rows.map Grid.ofRows
private theorem box27686_22_gram247_run0_eq : (box27686_22_gram245_right.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b37575a3b783a973ba81a351b7a8b398b1988793b193ba83a983987353719740b39887a375a398739173907375317031)) = box27686_22_gram247_run0 := by decide +kernel

private theorem box27686_22_gram247_run : box27686_22_gram245_right.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b37575a3b783a973ba81a351b7a8b398b1988793b193ba83a983987353719740b39887a375a398739173907375317031) = box27686_22_gram247_run0 :=
  box27686_22_gram247_run0_eq

def box27686_22_gram247 : Tree 12 := .close 29 0xb793b753b3a9a9b8b7a8b37575a3b783a973ba81a351b7a8b398b1988793b193ba83a983987353719740b39887a375a398739173907375317031
private theorem box27686_22_gram247_checked : box27686_22_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram245_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram247_run (by decide +kernel)

def box27686_22_gram245 : Tree 12 := .split 19 0xb39898739870974080a38793907380a1a051a041403198709740507375a1a471437197417031 3 7 (-17129694464417) box27686_22_gram246 box27686_22_gram247
private theorem box27686_22_gram245_checked : box27686_22_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram244_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram245_run box27686_22_gram245_left_eq box27686_22_gram245_right_eq box27686_22_gram246_checked box27686_22_gram247_checked

private def box27686_22_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram244_right.bind (run row27686Orientation.signs 12 0x98408493847197414031981084a7914387a175a1a4714371))).map Grid.toRows)
private def box27686_22_gram248_run0 : Option (Grid 12) := box27686_22_gram248_run0Rows.map Grid.ofRows
private theorem box27686_22_gram248_run0_eq : (box27686_22_gram244_right.bind (run row27686Orientation.signs 12 0x98408493847197414031981084a7914387a175a1a4714371)) = box27686_22_gram248_run0 := by decide +kernel

private theorem box27686_22_gram248_run : box27686_22_gram244_right.bind (run row27686Orientation.signs 12 0x98408493847197414031981084a7914387a175a1a4714371) = box27686_22_gram248_run0 :=
  box27686_22_gram248_run0_eq

private def box27686_22_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram248_run0 0 0 3 7 (-17129694464417) false).map Grid.toRows)
private def box27686_22_gram248_left : Option (Grid 12) := box27686_22_gram248_leftRows.map Grid.ofRows
private theorem box27686_22_gram248_left_eq : splitChild? row27686Orientation.signs box27686_22_gram248_run0 0 0 3 7 (-17129694464417) false = box27686_22_gram248_left := by decide +kernel

private def box27686_22_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram248_run0 0 0 3 7 (-17129694464417) true).map Grid.toRows)
private def box27686_22_gram248_right : Option (Grid 12) := box27686_22_gram248_rightRows.map Grid.ofRows
private theorem box27686_22_gram248_right_eq : splitChild? row27686Orientation.signs box27686_22_gram248_run0 0 0 3 7 (-17129694464417) true = box27686_22_gram248_right := by decide +kernel

private def box27686_22_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram248_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b73275323270b3a9a9b8b7a852b6b375b265709497a387a38793b7839873b573b273a341a931a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a38793b78390839873b5735273a0738091a341a931a031a49032709740b3a9b7a87094917497a387a391a390a3a973a341a490a9b89873ba81b7819740b1988793b19390838091a031b39887a381a380a398739173a341a0314031974087a375a3a073a37143717031))).map Grid.toRows)
private def box27686_22_gram249_run0 : Option (Grid 12) := box27686_22_gram249_run0Rows.map Grid.ofRows
private theorem box27686_22_gram249_run0_eq : (box27686_22_gram248_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b73275323270b3a9a9b8b7a852b6b375b265709497a387a38793b7839873b573b273a341a931a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a38793b78390839873b5735273a0738091a341a931a031a49032709740b3a9b7a87094917497a387a391a390a3a973a341a490a9b89873ba81b7819740b1988793b19390838091a031b39887a381a380a398739173a341a0314031974087a375a3a073a37143717031)) = box27686_22_gram249_run0 := by decide +kernel

private def box27686_22_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram249_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b73275323270b3a9a9b8b7a852b6b375b265709497a387a38793b7839873b573b273a341a931a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a38793b78390839873b5735273a0738091a341a931a031a49032709740b3a9b7a87094917497a387a3))).map Grid.toRows)
private def box27686_22_gram249_run32 : Option (Grid 12) := box27686_22_gram249_run32Rows.map Grid.ofRows
private theorem box27686_22_gram249_run32_eq : (box27686_22_gram249_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b73275323270b3a9a9b8b7a852b6b375b265709497a387a38793b7839873b573b273a341a931a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a38793b78390839873b5735273a0738091a341a931a031a49032709740b3a9b7a87094917497a387a3)) = box27686_22_gram249_run32 := by decide +kernel

private def box27686_22_gram249_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram249_run32.bind (run row27686Orientation.signs 25 0xb265b573b273b753b73275323270b3a9a9b8b7a852b6b375b265709497a387a38793b7839873b573b273a341a931a4903270))).map Grid.toRows)
private def box27686_22_gram249_run64 : Option (Grid 12) := box27686_22_gram249_run64Rows.map Grid.ofRows
private theorem box27686_22_gram249_run64_eq : (box27686_22_gram249_run32.bind (run row27686Orientation.signs 25 0xb265b573b273b753b73275323270b3a9a9b8b7a852b6b375b265709497a387a38793b7839873b573b273a341a931a4903270)) = box27686_22_gram249_run64 := by decide +kernel

private theorem box27686_22_gram249_run : box27686_22_gram248_left.bind (run row27686Orientation.signs 89 0xb265b573b273b753b73275323270b3a9a9b8b7a852b6b375b265709497a387a38793b7839873b573b273a341a931a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a38793b78390839873b5735273a0738091a341a931a031a49032709740b3a9b7a87094917497a387a391a390a3a973a341a490a9b89873ba81b7819740b1988793b19390838091a031b39887a381a380a398739173a341a0314031974087a375a3a073a37143717031) = box27686_22_gram249_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0xb265b573b273b753b73275323270b3a9a9b8b7a852b6b375b265709497a387a38793b7839873b573b273a341a931a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a38793b78390839873b5735273a0738091a341a931a031a49032709740b3a9b7a87094917497a387a391a390a3a973a341a490a9b89873ba81b7819740b1988793b19390838091a031b39887a381a380a398739173a341a0314031974087a375a3a073a37143717031 box27686_22_gram249_run0_eq (run_from_eq row27686Orientation.signs 32 25 0xb265b573b273b753b73275323270b3a9a9b8b7a852b6b375b265709497a387a38793b7839873b573b273a341a931a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a38793b78390839873b5735273a0738091a341a931a031a49032709740b3a9b7a87094917497a387a3 box27686_22_gram249_run32_eq (box27686_22_gram249_run64_eq))

def box27686_22_gram249 : Tree 12 := .close 89 0xb265b573b273b753b73275323270b3a9a9b8b7a852b6b375b265709497a387a38793b7839873b573b273a341a931a49032709740b3a9a9b8b7a8ba9852b6b375b2657094917497a387a38793b78390839873b5735273a0738091a341a931a031a49032709740b3a9b7a87094917497a387a391a390a3a973a341a490a9b89873ba81b7819740b1988793b19390838091a031b39887a381a380a398739173a341a0314031974087a375a3a073a37143717031
private theorem box27686_22_gram249_checked : box27686_22_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram248_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram249_run (by decide +kernel)

private def box27686_22_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram248_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_22_gram250_run0 : Option (Grid 12) := box27686_22_gram250_run0Rows.map Grid.ofRows
private theorem box27686_22_gram250_run0_eq : (box27686_22_gram248_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_22_gram250_run0 := by decide +kernel

private theorem box27686_22_gram250_run : box27686_22_gram248_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_22_gram250_run0 :=
  box27686_22_gram250_run0_eq

private def box27686_22_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram250_run0 0 0 1 10 (173810066256400) false).map Grid.toRows)
private def box27686_22_gram250_left : Option (Grid 12) := box27686_22_gram250_leftRows.map Grid.ofRows
private theorem box27686_22_gram250_left_eq : splitChild? row27686Orientation.signs box27686_22_gram250_run0 0 0 1 10 (173810066256400) false = box27686_22_gram250_left := by decide +kernel

private def box27686_22_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram250_run0 0 0 1 10 (173810066256400) true).map Grid.toRows)
private def box27686_22_gram250_right : Option (Grid 12) := box27686_22_gram250_rightRows.map Grid.ofRows
private theorem box27686_22_gram250_right_eq : splitChild? row27686Orientation.signs box27686_22_gram250_run0 0 0 1 10 (173810066256400) true = box27686_22_gram250_right := by decide +kernel

private def box27686_22_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram250_left.bind (run row27686Orientation.signs 24 0x95b8b783b573ba81b7a8b3988793b193b783987385739173ba819740b193b3988793987391739073974087a381a3a341))).map Grid.toRows)
private def box27686_22_gram251_run0 : Option (Grid 12) := box27686_22_gram251_run0Rows.map Grid.ofRows
private theorem box27686_22_gram251_run0_eq : (box27686_22_gram250_left.bind (run row27686Orientation.signs 24 0x95b8b783b573ba81b7a8b3988793b193b783987385739173ba819740b193b3988793987391739073974087a381a3a341)) = box27686_22_gram251_run0 := by decide +kernel

private theorem box27686_22_gram251_run : box27686_22_gram250_left.bind (run row27686Orientation.signs 24 0x95b8b783b573ba81b7a8b3988793b193b783987385739173ba819740b193b3988793987391739073974087a381a3a341) = box27686_22_gram251_run0 :=
  box27686_22_gram251_run0_eq

private def box27686_22_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram251_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram251_left : Option (Grid 12) := box27686_22_gram251_leftRows.map Grid.ofRows
private theorem box27686_22_gram251_left_eq : splitChild? row27686Orientation.signs box27686_22_gram251_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram251_left := by decide +kernel

private def box27686_22_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram251_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram251_right : Option (Grid 12) := box27686_22_gram251_rightRows.map Grid.ofRows
private theorem box27686_22_gram251_right_eq : splitChild? row27686Orientation.signs box27686_22_gram251_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram251_right := by decide +kernel

private def box27686_22_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram251_left.bind (run row27686Orientation.signs 32 0xb873b753875385b975b9b3a9a9b895b8b7a8ba98b3758573ba81b78185b995b8b19875a387939783a9739873b57395738573917385a15371a9409740b7a887a375a381a3907375a1a37153717031))).map Grid.toRows)
private def box27686_22_gram252_run0 : Option (Grid 12) := box27686_22_gram252_run0Rows.map Grid.ofRows
private theorem box27686_22_gram252_run0_eq : (box27686_22_gram251_left.bind (run row27686Orientation.signs 32 0xb873b753875385b975b9b3a9a9b895b8b7a8ba98b3758573ba81b78185b995b8b19875a387939783a9739873b57395738573917385a15371a9409740b7a887a375a381a3907375a1a37153717031)) = box27686_22_gram252_run0 := by decide +kernel

private def box27686_22_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram252_run0.bind (run row27686Orientation.signs 7 0xb873b753875385b975b9b3a9a9b8))).map Grid.toRows)
private def box27686_22_gram252_run32 : Option (Grid 12) := box27686_22_gram252_run32Rows.map Grid.ofRows
private theorem box27686_22_gram252_run32_eq : (box27686_22_gram252_run0.bind (run row27686Orientation.signs 7 0xb873b753875385b975b9b3a9a9b8)) = box27686_22_gram252_run32 := by decide +kernel

private theorem box27686_22_gram252_run : box27686_22_gram251_left.bind (run row27686Orientation.signs 39 0xb873b753875385b975b9b3a9a9b895b8b7a8ba98b3758573ba81b78185b995b8b19875a387939783a9739873b57395738573917385a15371a9409740b7a887a375a381a3907375a1a37153717031) = box27686_22_gram252_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb873b753875385b975b9b3a9a9b895b8b7a8ba98b3758573ba81b78185b995b8b19875a387939783a9739873b57395738573917385a15371a9409740b7a887a375a381a3907375a1a37153717031 box27686_22_gram252_run0_eq (box27686_22_gram252_run32_eq)

def box27686_22_gram252 : Tree 12 := .close 39 0xb873b753875385b975b9b3a9a9b895b8b7a8ba98b3758573ba81b78185b995b8b19875a387939783a9739873b57395738573917385a15371a9409740b7a887a375a381a3907375a1a37153717031
private theorem box27686_22_gram252_checked : box27686_22_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram251_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram252_run (by decide +kernel)

private def box27686_22_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram251_right.bind (run row27686Orientation.signs 24 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b19875a3b193a97398739173a3413270a9409740a47143717031))).map Grid.toRows)
private def box27686_22_gram253_run0 : Option (Grid 12) := box27686_22_gram253_run0Rows.map Grid.ofRows
private theorem box27686_22_gram253_run0_eq : (box27686_22_gram251_right.bind (run row27686Orientation.signs 24 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b19875a3b193a97398739173a3413270a9409740a47143717031)) = box27686_22_gram253_run0 := by decide +kernel

private theorem box27686_22_gram253_run : box27686_22_gram251_right.bind (run row27686Orientation.signs 24 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b19875a3b193a97398739173a3413270a9409740a47143717031) = box27686_22_gram253_run0 :=
  box27686_22_gram253_run0_eq

def box27686_22_gram253 : Tree 12 := .close 24 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b19875a3b193a97398739173a3413270a9409740a47143717031
private theorem box27686_22_gram253_checked : box27686_22_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram251_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram253_run (by decide +kernel)

def box27686_22_gram251 : Tree 12 := .split 24 0x95b8b783b573ba81b7a8b3988793b193b783987385739173ba819740b193b3988793987391739073974087a381a3a341 1 7 (-128157732565063) box27686_22_gram252 box27686_22_gram253
private theorem box27686_22_gram251_checked : box27686_22_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram250_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram251_run box27686_22_gram251_left_eq box27686_22_gram251_right_eq box27686_22_gram252_checked box27686_22_gram253_checked

private def box27686_22_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram250_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram254_run0 : Option (Grid 12) := box27686_22_gram254_run0Rows.map Grid.ofRows
private theorem box27686_22_gram254_run0_eq : (box27686_22_gram250_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram254_run0 := by decide +kernel

private theorem box27686_22_gram254_run : box27686_22_gram250_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram254_run0 :=
  box27686_22_gram254_run0_eq

def box27686_22_gram254 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram254_checked : box27686_22_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram250_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram254_run (by decide +kernel)

def box27686_22_gram250 : Tree 12 := .split 1 0x7031 1 10 (173810066256400) box27686_22_gram251 box27686_22_gram254
private theorem box27686_22_gram250_checked : box27686_22_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram248_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram250_run box27686_22_gram250_left_eq box27686_22_gram250_right_eq box27686_22_gram251_checked box27686_22_gram254_checked

def box27686_22_gram248 : Tree 12 := .split 12 0x98408493847197414031981084a7914387a175a1a4714371 3 7 (-17129694464417) box27686_22_gram249 box27686_22_gram250
private theorem box27686_22_gram248_checked : box27686_22_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram244_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram248_run box27686_22_gram248_left_eq box27686_22_gram248_right_eq box27686_22_gram249_checked box27686_22_gram250_checked

def box27686_22_gram244 : Tree 12 := .split 3 0x80a3a03187a3 1 7 (-139549281893457) box27686_22_gram245 box27686_22_gram248
private theorem box27686_22_gram244_checked : box27686_22_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram243_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram244_run box27686_22_gram244_left_eq box27686_22_gram244_right_eq box27686_22_gram245_checked box27686_22_gram248_checked

private def box27686_22_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram243_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram255_run0 : Option (Grid 12) := box27686_22_gram255_run0Rows.map Grid.ofRows
private theorem box27686_22_gram255_run0_eq : (box27686_22_gram243_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram255_run0 := by decide +kernel

private theorem box27686_22_gram255_run : box27686_22_gram243_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram255_run0 :=
  box27686_22_gram255_run0_eq

def box27686_22_gram255 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram255_checked : box27686_22_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram243_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram255_run (by decide +kernel)

def box27686_22_gram243 : Tree 12 := .split 0 0x0 1 10 (185218842860347) box27686_22_gram244 box27686_22_gram255
private theorem box27686_22_gram243_checked : box27686_22_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram242_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram243_run box27686_22_gram243_left_eq box27686_22_gram243_right_eq box27686_22_gram244_checked box27686_22_gram255_checked

private def box27686_22_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram242_right.bind (run row27686Orientation.signs 3 0x917350737031))).map Grid.toRows)
private def box27686_22_gram256_run0 : Option (Grid 12) := box27686_22_gram256_run0Rows.map Grid.ofRows
private theorem box27686_22_gram256_run0_eq : (box27686_22_gram242_right.bind (run row27686Orientation.signs 3 0x917350737031)) = box27686_22_gram256_run0 := by decide +kernel

private theorem box27686_22_gram256_run : box27686_22_gram242_right.bind (run row27686Orientation.signs 3 0x917350737031) = box27686_22_gram256_run0 :=
  box27686_22_gram256_run0_eq

private def box27686_22_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram256_run0 0 0 1 10 (185218842860347) false).map Grid.toRows)
private def box27686_22_gram256_left : Option (Grid 12) := box27686_22_gram256_leftRows.map Grid.ofRows
private theorem box27686_22_gram256_left_eq : splitChild? row27686Orientation.signs box27686_22_gram256_run0 0 0 1 10 (185218842860347) false = box27686_22_gram256_left := by decide +kernel

private def box27686_22_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram256_run0 0 0 1 10 (185218842860347) true).map Grid.toRows)
private def box27686_22_gram256_right : Option (Grid 12) := box27686_22_gram256_rightRows.map Grid.ofRows
private theorem box27686_22_gram256_right_eq : splitChild? row27686Orientation.signs box27686_22_gram256_run0 0 0 1 10 (185218842860347) true = box27686_22_gram256_right := by decide +kernel

private def box27686_22_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram256_left.bind (run row27686Orientation.signs 6 0x75a3a34180a1a471a451a051))).map Grid.toRows)
private def box27686_22_gram257_run0 : Option (Grid 12) := box27686_22_gram257_run0Rows.map Grid.ofRows
private theorem box27686_22_gram257_run0_eq : (box27686_22_gram256_left.bind (run row27686Orientation.signs 6 0x75a3a34180a1a471a451a051)) = box27686_22_gram257_run0 := by decide +kernel

private theorem box27686_22_gram257_run : box27686_22_gram256_left.bind (run row27686Orientation.signs 6 0x75a3a34180a1a471a451a051) = box27686_22_gram257_run0 :=
  box27686_22_gram257_run0_eq

private def box27686_22_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram257_run0 0 0 1 7 (-139549281893457) false).map Grid.toRows)
private def box27686_22_gram257_left : Option (Grid 12) := box27686_22_gram257_leftRows.map Grid.ofRows
private theorem box27686_22_gram257_left_eq : splitChild? row27686Orientation.signs box27686_22_gram257_run0 0 0 1 7 (-139549281893457) false = box27686_22_gram257_left := by decide +kernel

private def box27686_22_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram257_run0 0 0 1 7 (-139549281893457) true).map Grid.toRows)
private def box27686_22_gram257_right : Option (Grid 12) := box27686_22_gram257_rightRows.map Grid.ofRows
private theorem box27686_22_gram257_right_eq : splitChild? row27686Orientation.signs box27686_22_gram257_run0 0 0 1 7 (-139549281893457) true = box27686_22_gram257_right := by decide +kernel

private def box27686_22_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram257_left.bind (run row27686Orientation.signs 20 0x73a8a37575a387935371a351735175319870974071a5a17587a380a3a07353717351974175317031))).map Grid.toRows)
private def box27686_22_gram258_run0 : Option (Grid 12) := box27686_22_gram258_run0Rows.map Grid.ofRows
private theorem box27686_22_gram258_run0_eq : (box27686_22_gram257_left.bind (run row27686Orientation.signs 20 0x73a8a37575a387935371a351735175319870974071a5a17587a380a3a07353717351974175317031)) = box27686_22_gram258_run0 := by decide +kernel

private theorem box27686_22_gram258_run : box27686_22_gram257_left.bind (run row27686Orientation.signs 20 0x73a8a37575a387935371a351735175319870974071a5a17587a380a3a07353717351974175317031) = box27686_22_gram258_run0 :=
  box27686_22_gram258_run0_eq

def box27686_22_gram258 : Tree 12 := .close 20 0x73a8a37575a387935371a351735175319870974071a5a17587a380a3a07353717351974175317031
private theorem box27686_22_gram258_checked : box27686_22_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram257_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram258_run (by decide +kernel)

private def box27686_22_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram257_right.bind (run row27686Orientation.signs 7 0x98a381a3a341a94087a1a4719741))).map Grid.toRows)
private def box27686_22_gram259_run0 : Option (Grid 12) := box27686_22_gram259_run0Rows.map Grid.ofRows
private theorem box27686_22_gram259_run0_eq : (box27686_22_gram257_right.bind (run row27686Orientation.signs 7 0x98a381a3a341a94087a1a4719741)) = box27686_22_gram259_run0 := by decide +kernel

private theorem box27686_22_gram259_run : box27686_22_gram257_right.bind (run row27686Orientation.signs 7 0x98a381a3a341a94087a1a4719741) = box27686_22_gram259_run0 :=
  box27686_22_gram259_run0_eq

private def box27686_22_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram259_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram259_left : Option (Grid 12) := box27686_22_gram259_leftRows.map Grid.ofRows
private theorem box27686_22_gram259_left_eq : splitChild? row27686Orientation.signs box27686_22_gram259_run0 0 0 3 7 (6571999275863) false = box27686_22_gram259_left := by decide +kernel

private def box27686_22_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram259_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram259_right : Option (Grid 12) := box27686_22_gram259_rightRows.map Grid.ofRows
private theorem box27686_22_gram259_right_eq : splitChild? row27686Orientation.signs box27686_22_gram259_run0 0 0 3 7 (6571999275863) true = box27686_22_gram259_right := by decide +kernel

private def box27686_22_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram259_left.bind (run row27686Orientation.signs 9 0x984080738471403184a787a3849343717031))).map Grid.toRows)
private def box27686_22_gram260_run0 : Option (Grid 12) := box27686_22_gram260_run0Rows.map Grid.ofRows
private theorem box27686_22_gram260_run0_eq : (box27686_22_gram259_left.bind (run row27686Orientation.signs 9 0x984080738471403184a787a3849343717031)) = box27686_22_gram260_run0 := by decide +kernel

private theorem box27686_22_gram260_run : box27686_22_gram259_left.bind (run row27686Orientation.signs 9 0x984080738471403184a787a3849343717031) = box27686_22_gram260_run0 :=
  box27686_22_gram260_run0_eq

private def box27686_22_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram260_run0 0 0 1 10 (173810066256400) false).map Grid.toRows)
private def box27686_22_gram260_left : Option (Grid 12) := box27686_22_gram260_leftRows.map Grid.ofRows
private theorem box27686_22_gram260_left_eq : splitChild? row27686Orientation.signs box27686_22_gram260_run0 0 0 1 10 (173810066256400) false = box27686_22_gram260_left := by decide +kernel

private def box27686_22_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram260_run0 0 0 1 10 (173810066256400) true).map Grid.toRows)
private def box27686_22_gram260_right : Option (Grid 12) := box27686_22_gram260_rightRows.map Grid.ofRows
private theorem box27686_22_gram260_right_eq : splitChild? row27686Orientation.signs box27686_22_gram260_run0 0 0 1 10 (173810066256400) true = box27686_22_gram260_right := by decide +kernel

private def box27686_22_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram260_left.bind (run row27686Orientation.signs 4 0xb39898739740a051))).map Grid.toRows)
private def box27686_22_gram261_run0 : Option (Grid 12) := box27686_22_gram261_run0Rows.map Grid.ofRows
private theorem box27686_22_gram261_run0_eq : (box27686_22_gram260_left.bind (run row27686Orientation.signs 4 0xb39898739740a051)) = box27686_22_gram261_run0 := by decide +kernel

private theorem box27686_22_gram261_run : box27686_22_gram260_left.bind (run row27686Orientation.signs 4 0xb39898739740a051) = box27686_22_gram261_run0 :=
  box27686_22_gram261_run0_eq

private def box27686_22_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram261_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram261_left : Option (Grid 12) := box27686_22_gram261_leftRows.map Grid.ofRows
private theorem box27686_22_gram261_left_eq : splitChild? row27686Orientation.signs box27686_22_gram261_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram261_left := by decide +kernel

private def box27686_22_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram261_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram261_right : Option (Grid 12) := box27686_22_gram261_rightRows.map Grid.ofRows
private theorem box27686_22_gram261_right_eq : splitChild? row27686Orientation.signs box27686_22_gram261_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram261_right := by decide +kernel

private def box27686_22_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram261_left.bind (run row27686Orientation.signs 32 0xb795b7939573b753b3a9a9b895b8b7a8b37587a38793ba83b7839873b5738573a351a9409740b7a8b3988793b7839873907385a1ba8153718741a0414031974087a381a38493b1939073914375a1a471a371437175317031))).map Grid.toRows)
private def box27686_22_gram262_run0 : Option (Grid 12) := box27686_22_gram262_run0Rows.map Grid.ofRows
private theorem box27686_22_gram262_run0_eq : (box27686_22_gram261_left.bind (run row27686Orientation.signs 32 0xb795b7939573b753b3a9a9b895b8b7a8b37587a38793ba83b7839873b5738573a351a9409740b7a8b3988793b7839873907385a1ba8153718741a0414031974087a381a38493b1939073914375a1a471a371437175317031)) = box27686_22_gram262_run0 := by decide +kernel

private def box27686_22_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram262_run0.bind (run row27686Orientation.signs 12 0xb795b7939573b753b3a9a9b895b8b7a8b37587a38793ba83))).map Grid.toRows)
private def box27686_22_gram262_run32 : Option (Grid 12) := box27686_22_gram262_run32Rows.map Grid.ofRows
private theorem box27686_22_gram262_run32_eq : (box27686_22_gram262_run0.bind (run row27686Orientation.signs 12 0xb795b7939573b753b3a9a9b895b8b7a8b37587a38793ba83)) = box27686_22_gram262_run32 := by decide +kernel

private theorem box27686_22_gram262_run : box27686_22_gram261_left.bind (run row27686Orientation.signs 44 0xb795b7939573b753b3a9a9b895b8b7a8b37587a38793ba83b7839873b5738573a351a9409740b7a8b3988793b7839873907385a1ba8153718741a0414031974087a381a38493b1939073914375a1a471a371437175317031) = box27686_22_gram262_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb795b7939573b753b3a9a9b895b8b7a8b37587a38793ba83b7839873b5738573a351a9409740b7a8b3988793b7839873907385a1ba8153718741a0414031974087a381a38493b1939073914375a1a471a371437175317031 box27686_22_gram262_run0_eq (box27686_22_gram262_run32_eq)

def box27686_22_gram262 : Tree 12 := .close 44 0xb795b7939573b753b3a9a9b895b8b7a8b37587a38793ba83b7839873b5738573a351a9409740b7a8b3988793b7839873907385a1ba8153718741a0414031974087a381a38493b1939073914375a1a471a371437175317031
private theorem box27686_22_gram262_checked : box27686_22_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram262_run (by decide +kernel)

private def box27686_22_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram261_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b2658793b5735273ba81b781a9409740b7a8b398b1988793b193ba839873917390739740b39887a375a381a397839873a341a04140313270974087a3a471a37143717031))).map Grid.toRows)
private def box27686_22_gram263_run0 : Option (Grid 12) := box27686_22_gram263_run0Rows.map Grid.ofRows
private theorem box27686_22_gram263_run0_eq : (box27686_22_gram261_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b2658793b5735273ba81b781a9409740b7a8b398b1988793b193ba839873917390739740b39887a375a381a397839873a341a04140313270974087a3a471a37143717031)) = box27686_22_gram263_run0 := by decide +kernel

private def box27686_22_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram263_run0.bind (run row27686Orientation.signs 11 0xb265b573b273b753b732b3a9a9b8b7a852b6b2658793))).map Grid.toRows)
private def box27686_22_gram263_run32 : Option (Grid 12) := box27686_22_gram263_run32Rows.map Grid.ofRows
private theorem box27686_22_gram263_run32_eq : (box27686_22_gram263_run0.bind (run row27686Orientation.signs 11 0xb265b573b273b753b732b3a9a9b8b7a852b6b2658793)) = box27686_22_gram263_run32 := by decide +kernel

private theorem box27686_22_gram263_run : box27686_22_gram261_right.bind (run row27686Orientation.signs 43 0xb265b573b273b753b732b3a9a9b8b7a852b6b2658793b5735273ba81b781a9409740b7a8b398b1988793b193ba839873917390739740b39887a375a381a397839873a341a04140313270974087a3a471a37143717031) = box27686_22_gram263_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb265b573b273b753b732b3a9a9b8b7a852b6b2658793b5735273ba81b781a9409740b7a8b398b1988793b193ba839873917390739740b39887a375a381a397839873a341a04140313270974087a3a471a37143717031 box27686_22_gram263_run0_eq (box27686_22_gram263_run32_eq)

def box27686_22_gram263 : Tree 12 := .close 43 0xb265b573b273b753b732b3a9a9b8b7a852b6b2658793b5735273ba81b781a9409740b7a8b398b1988793b193ba839873917390739740b39887a375a381a397839873a341a04140313270974087a3a471a37143717031
private theorem box27686_22_gram263_checked : box27686_22_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram261_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram263_run (by decide +kernel)

def box27686_22_gram261 : Tree 12 := .split 4 0xb39898739740a051 1 7 (-128157732565063) box27686_22_gram262 box27686_22_gram263
private theorem box27686_22_gram261_checked : box27686_22_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram260_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram261_run box27686_22_gram261_left_eq box27686_22_gram261_right_eq box27686_22_gram262_checked box27686_22_gram263_checked

private def box27686_22_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram260_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram264_run0 : Option (Grid 12) := box27686_22_gram264_run0Rows.map Grid.ofRows
private theorem box27686_22_gram264_run0_eq : (box27686_22_gram260_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram264_run0 := by decide +kernel

private theorem box27686_22_gram264_run : box27686_22_gram260_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram264_run0 :=
  box27686_22_gram264_run0_eq

def box27686_22_gram264 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram264_checked : box27686_22_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram260_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram264_run (by decide +kernel)

def box27686_22_gram260 : Tree 12 := .split 9 0x984080738471403184a787a3849343717031 1 10 (173810066256400) box27686_22_gram261 box27686_22_gram264
private theorem box27686_22_gram260_checked : box27686_22_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram259_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram260_run box27686_22_gram260_left_eq box27686_22_gram260_right_eq box27686_22_gram261_checked box27686_22_gram264_checked

private def box27686_22_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram259_right.bind (run row27686Orientation.signs 10 0x98408073847184a787a381a38493a34143717031))).map Grid.toRows)
private def box27686_22_gram265_run0 : Option (Grid 12) := box27686_22_gram265_run0Rows.map Grid.ofRows
private theorem box27686_22_gram265_run0_eq : (box27686_22_gram259_right.bind (run row27686Orientation.signs 10 0x98408073847184a787a381a38493a34143717031)) = box27686_22_gram265_run0 := by decide +kernel

private theorem box27686_22_gram265_run : box27686_22_gram259_right.bind (run row27686Orientation.signs 10 0x98408073847184a787a381a38493a34143717031) = box27686_22_gram265_run0 :=
  box27686_22_gram265_run0_eq

private def box27686_22_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram265_run0 0 0 1 10 (173810066256400) false).map Grid.toRows)
private def box27686_22_gram265_left : Option (Grid 12) := box27686_22_gram265_leftRows.map Grid.ofRows
private theorem box27686_22_gram265_left_eq : splitChild? row27686Orientation.signs box27686_22_gram265_run0 0 0 1 10 (173810066256400) false = box27686_22_gram265_left := by decide +kernel

private def box27686_22_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram265_run0 0 0 1 10 (173810066256400) true).map Grid.toRows)
private def box27686_22_gram265_right : Option (Grid 12) := box27686_22_gram265_rightRows.map Grid.ofRows
private theorem box27686_22_gram265_right_eq : splitChild? row27686Orientation.signs box27686_22_gram265_run0 0 0 1 10 (173810066256400) true = box27686_22_gram265_right := by decide +kernel

private def box27686_22_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram265_left.bind (run row27686Orientation.signs 3 0x5371403175a3))).map Grid.toRows)
private def box27686_22_gram266_run0 : Option (Grid 12) := box27686_22_gram266_run0Rows.map Grid.ofRows
private theorem box27686_22_gram266_run0_eq : (box27686_22_gram265_left.bind (run row27686Orientation.signs 3 0x5371403175a3)) = box27686_22_gram266_run0 := by decide +kernel

private theorem box27686_22_gram266_run : box27686_22_gram265_left.bind (run row27686Orientation.signs 3 0x5371403175a3) = box27686_22_gram266_run0 :=
  box27686_22_gram266_run0_eq

private def box27686_22_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram266_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram266_left : Option (Grid 12) := box27686_22_gram266_leftRows.map Grid.ofRows
private theorem box27686_22_gram266_left_eq : splitChild? row27686Orientation.signs box27686_22_gram266_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram266_left := by decide +kernel

private def box27686_22_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram266_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram266_right : Option (Grid 12) := box27686_22_gram266_rightRows.map Grid.ofRows
private theorem box27686_22_gram266_right_eq : splitChild? row27686Orientation.signs box27686_22_gram266_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram266_right := by decide +kernel

private def box27686_22_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram266_left.bind (run row27686Orientation.signs 19 0x73a873a5a37575a3879398735371a35173517531974071a575a390735371a351753170319740))).map Grid.toRows)
private def box27686_22_gram267_run0 : Option (Grid 12) := box27686_22_gram267_run0Rows.map Grid.ofRows
private theorem box27686_22_gram267_run0_eq : (box27686_22_gram266_left.bind (run row27686Orientation.signs 19 0x73a873a5a37575a3879398735371a35173517531974071a575a390735371a351753170319740)) = box27686_22_gram267_run0 := by decide +kernel

private theorem box27686_22_gram267_run : box27686_22_gram266_left.bind (run row27686Orientation.signs 19 0x73a873a5a37575a3879398735371a35173517531974071a575a390735371a351753170319740) = box27686_22_gram267_run0 :=
  box27686_22_gram267_run0_eq

def box27686_22_gram267 : Tree 12 := .close 19 0x73a873a5a37575a3879398735371a35173517531974071a575a390735371a351753170319740
private theorem box27686_22_gram267_checked : box27686_22_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram266_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram267_run (by decide +kernel)

private def box27686_22_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram266_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b573a27352732173ba81b78132a0b7a8b398b19875a38793b193ba839873a273917332a09740b3a8b39887a381a390a39873a273a341a04140313270a9409740a983a4714371a0517031))).map Grid.toRows)
private def box27686_22_gram268_run0 : Option (Grid 12) := box27686_22_gram268_run0Rows.map Grid.ofRows
private theorem box27686_22_gram268_run0_eq : (box27686_22_gram266_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b573a27352732173ba81b78132a0b7a8b398b19875a38793b193ba839873a273917332a09740b3a8b39887a381a390a39873a273a341a04140313270a9409740a983a4714371a0517031)) = box27686_22_gram268_run0 := by decide +kernel

private def box27686_22_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram268_run0.bind (run row27686Orientation.signs 9 0xa15252b6b265b2a3b573a27352732173ba81))).map Grid.toRows)
private def box27686_22_gram268_run32 : Option (Grid 12) := box27686_22_gram268_run32Rows.map Grid.ofRows
private theorem box27686_22_gram268_run32_eq : (box27686_22_gram268_run0.bind (run row27686Orientation.signs 9 0xa15252b6b265b2a3b573a27352732173ba81)) = box27686_22_gram268_run32 := by decide +kernel

private theorem box27686_22_gram268_run : box27686_22_gram266_right.bind (run row27686Orientation.signs 41 0xa15252b6b265b2a3b573a27352732173ba81b78132a0b7a8b398b19875a38793b193ba839873a273917332a09740b3a8b39887a381a390a39873a273a341a04140313270a9409740a983a4714371a0517031) = box27686_22_gram268_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa15252b6b265b2a3b573a27352732173ba81b78132a0b7a8b398b19875a38793b193ba839873a273917332a09740b3a8b39887a381a390a39873a273a341a04140313270a9409740a983a4714371a0517031 box27686_22_gram268_run0_eq (box27686_22_gram268_run32_eq)

def box27686_22_gram268 : Tree 12 := .close 41 0xa15252b6b265b2a3b573a27352732173ba81b78132a0b7a8b398b19875a38793b193ba839873a273917332a09740b3a8b39887a381a390a39873a273a341a04140313270a9409740a983a4714371a0517031
private theorem box27686_22_gram268_checked : box27686_22_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram266_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram268_run (by decide +kernel)

def box27686_22_gram266 : Tree 12 := .split 3 0x5371403175a3 1 7 (-128157732565063) box27686_22_gram267 box27686_22_gram268
private theorem box27686_22_gram266_checked : box27686_22_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram265_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram266_run box27686_22_gram266_left_eq box27686_22_gram266_right_eq box27686_22_gram267_checked box27686_22_gram268_checked

private def box27686_22_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram265_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram269_run0 : Option (Grid 12) := box27686_22_gram269_run0Rows.map Grid.ofRows
private theorem box27686_22_gram269_run0_eq : (box27686_22_gram265_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram269_run0 := by decide +kernel

private theorem box27686_22_gram269_run : box27686_22_gram265_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram269_run0 :=
  box27686_22_gram269_run0_eq

def box27686_22_gram269 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram269_checked : box27686_22_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram265_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram269_run (by decide +kernel)

def box27686_22_gram265 : Tree 12 := .split 10 0x98408073847184a787a381a38493a34143717031 1 10 (173810066256400) box27686_22_gram266 box27686_22_gram269
private theorem box27686_22_gram265_checked : box27686_22_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram259_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram265_run box27686_22_gram265_left_eq box27686_22_gram265_right_eq box27686_22_gram266_checked box27686_22_gram269_checked

def box27686_22_gram259 : Tree 12 := .split 7 0x98a381a3a341a94087a1a4719741 3 7 (6571999275863) box27686_22_gram260 box27686_22_gram265
private theorem box27686_22_gram259_checked : box27686_22_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram257_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram259_run box27686_22_gram259_left_eq box27686_22_gram259_right_eq box27686_22_gram260_checked box27686_22_gram265_checked

def box27686_22_gram257 : Tree 12 := .split 6 0x75a3a34180a1a471a451a051 1 7 (-139549281893457) box27686_22_gram258 box27686_22_gram259
private theorem box27686_22_gram257_checked : box27686_22_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram256_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram257_run box27686_22_gram257_left_eq box27686_22_gram257_right_eq box27686_22_gram258_checked box27686_22_gram259_checked

private def box27686_22_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram256_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram270_run0 : Option (Grid 12) := box27686_22_gram270_run0Rows.map Grid.ofRows
private theorem box27686_22_gram270_run0_eq : (box27686_22_gram256_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram270_run0 := by decide +kernel

private theorem box27686_22_gram270_run : box27686_22_gram256_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram270_run0 :=
  box27686_22_gram270_run0_eq

def box27686_22_gram270 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram270_checked : box27686_22_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram256_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram270_run (by decide +kernel)

def box27686_22_gram256 : Tree 12 := .split 3 0x917350737031 1 10 (185218842860347) box27686_22_gram257 box27686_22_gram270
private theorem box27686_22_gram256_checked : box27686_22_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram242_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram256_run box27686_22_gram256_left_eq box27686_22_gram256_right_eq box27686_22_gram257_checked box27686_22_gram270_checked

def box27686_22_gram242 : Tree 12 := .split 2 0x43755471 3 7 (-5278847594277) box27686_22_gram243 box27686_22_gram256
private theorem box27686_22_gram242_checked : box27686_22_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram240_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram242_run box27686_22_gram242_left_eq box27686_22_gram242_right_eq box27686_22_gram243_checked box27686_22_gram256_checked

def box27686_22_gram240 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-162332380550244) box27686_22_gram241 box27686_22_gram242
theorem box27686_22_gram240_checked : box27686_22_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram146_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram240_run box27686_22_gram240_left_eq box27686_22_gram240_right_eq box27686_22_gram241_checked box27686_22_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
