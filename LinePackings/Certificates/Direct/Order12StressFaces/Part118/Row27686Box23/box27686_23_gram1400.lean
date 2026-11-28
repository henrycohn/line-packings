module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1390_right.bind (run row27686Orientation.signs 10 0x98a397a3a940a051a341a073507375a1a471a341))).map Grid.toRows)
private def box27686_23_gram1400_run0 : Option (Grid 12) := box27686_23_gram1400_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1400_run0_eq : (box27686_23_gram1390_right.bind (run row27686Orientation.signs 10 0x98a397a3a940a051a341a073507375a1a471a341)) = box27686_23_gram1400_run0 := by decide +kernel

private theorem box27686_23_gram1400_run : box27686_23_gram1390_right.bind (run row27686Orientation.signs 10 0x98a397a3a940a051a341a073507375a1a471a341) = box27686_23_gram1400_run0 :=
  box27686_23_gram1400_run0_eq

private def box27686_23_gram1400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1400_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
private def box27686_23_gram1400_left : Option (Grid 12) := box27686_23_gram1400_leftRows.map Grid.ofRows
private theorem box27686_23_gram1400_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1400_run0 0 0 3 7 (30678468893283) false = box27686_23_gram1400_left := by decide +kernel

private def box27686_23_gram1400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1400_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
private def box27686_23_gram1400_right : Option (Grid 12) := box27686_23_gram1400_rightRows.map Grid.ofRows
private theorem box27686_23_gram1400_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1400_run0 0 0 3 7 (30678468893283) true = box27686_23_gram1400_right := by decide +kernel

private def box27686_23_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1400_left.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27686_23_gram1401_run0 : Option (Grid 12) := box27686_23_gram1401_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1401_run0_eq : (box27686_23_gram1400_left.bind (run row27686Orientation.signs 1 0x3270)) = box27686_23_gram1401_run0 := by decide +kernel

private theorem box27686_23_gram1401_run : box27686_23_gram1400_left.bind (run row27686Orientation.signs 1 0x3270) = box27686_23_gram1401_run0 :=
  box27686_23_gram1401_run0_eq

private def box27686_23_gram1401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1401_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1401_left : Option (Grid 12) := box27686_23_gram1401_leftRows.map Grid.ofRows
private theorem box27686_23_gram1401_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1401_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1401_left := by decide +kernel

private def box27686_23_gram1401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1401_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1401_right : Option (Grid 12) := box27686_23_gram1401_rightRows.map Grid.ofRows
private theorem box27686_23_gram1401_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1401_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1401_right := by decide +kernel

private def box27686_23_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1401_left.bind (run row27686Orientation.signs 3 0x87a3a051a341))).map Grid.toRows)
private def box27686_23_gram1402_run0 : Option (Grid 12) := box27686_23_gram1402_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1402_run0_eq : (box27686_23_gram1401_left.bind (run row27686Orientation.signs 3 0x87a3a051a341)) = box27686_23_gram1402_run0 := by decide +kernel

private theorem box27686_23_gram1402_run : box27686_23_gram1401_left.bind (run row27686Orientation.signs 3 0x87a3a051a341) = box27686_23_gram1402_run0 :=
  box27686_23_gram1402_run0_eq

private def box27686_23_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1402_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram1402_left : Option (Grid 12) := box27686_23_gram1402_leftRows.map Grid.ofRows
private theorem box27686_23_gram1402_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1402_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram1402_left := by decide +kernel

private def box27686_23_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1402_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram1402_right : Option (Grid 12) := box27686_23_gram1402_rightRows.map Grid.ofRows
private theorem box27686_23_gram1402_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1402_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram1402_right := by decide +kernel

private def box27686_23_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1402_left.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a341a490a940974087a390a3a983a3414031a9409810a07380739143a47143717031))).map Grid.toRows)
private def box27686_23_gram1403_run0 : Option (Grid 12) := box27686_23_gram1403_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1403_run0_eq : (box27686_23_gram1402_left.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a341a490a940974087a390a3a983a3414031a9409810a07380739143a47143717031)) = box27686_23_gram1403_run0 := by decide +kernel

private theorem box27686_23_gram1403_run : box27686_23_gram1402_left.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a341a490a940974087a390a3a983a3414031a9409810a07380739143a47143717031) = box27686_23_gram1403_run0 :=
  box27686_23_gram1403_run0_eq

def box27686_23_gram1403 : Tree 12 := .close 21 0x93a898a3a9839873a341a490a940974087a390a3a983a3414031a9409810a07380739143a47143717031
private theorem box27686_23_gram1403_checked : box27686_23_gram1403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1402_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1403_run (by decide +kernel)

private def box27686_23_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1402_right.bind (run row27686Orientation.signs 28 0x90a3a983a9409840974087a390a38493a9839273a07384715371a34140313270a940984084a787a38493a073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1404_run0 : Option (Grid 12) := box27686_23_gram1404_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1404_run0_eq : (box27686_23_gram1402_right.bind (run row27686Orientation.signs 28 0x90a3a983a9409840974087a390a38493a9839273a07384715371a34140313270a940984084a787a38493a073807375a1a471a37143717031)) = box27686_23_gram1404_run0 := by decide +kernel

private theorem box27686_23_gram1404_run : box27686_23_gram1402_right.bind (run row27686Orientation.signs 28 0x90a3a983a9409840974087a390a38493a9839273a07384715371a34140313270a940984084a787a38493a073807375a1a471a37143717031) = box27686_23_gram1404_run0 :=
  box27686_23_gram1404_run0_eq

private def box27686_23_gram1404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1404_run0 0 0 3 7 (24760380722336) false).map Grid.toRows)
private def box27686_23_gram1404_left : Option (Grid 12) := box27686_23_gram1404_leftRows.map Grid.ofRows
private theorem box27686_23_gram1404_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1404_run0 0 0 3 7 (24760380722336) false = box27686_23_gram1404_left := by decide +kernel

private def box27686_23_gram1404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1404_run0 0 0 3 7 (24760380722336) true).map Grid.toRows)
private def box27686_23_gram1404_right : Option (Grid 12) := box27686_23_gram1404_rightRows.map Grid.ofRows
private theorem box27686_23_gram1404_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1404_run0 0 0 3 7 (24760380722336) true = box27686_23_gram1404_right := by decide +kernel

private def box27686_23_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1404_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265ba73b573b732b2a8b265b573ba92b792b7a8b2a8b265b5738273ba92b792b2658793b573b79292a0a940b398b2659873b573b79292a09740b398b26590a39873b573a9409740b398b79497a387a392a390a3a983b7839873a2735273a073a34140313270a9409740b39887a387939873a07343717031))).map Grid.toRows)
private def box27686_23_gram1405_run0 : Option (Grid 12) := box27686_23_gram1405_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1405_run0_eq : (box27686_23_gram1404_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265ba73b573b732b2a8b265b573ba92b792b7a8b2a8b265b5738273ba92b792b2658793b573b79292a0a940b398b2659873b573b79292a09740b398b26590a39873b573a9409740b398b79497a387a392a390a3a983b7839873a2735273a073a34140313270a9409740b39887a387939873a07343717031)) = box27686_23_gram1405_run0 := by decide +kernel

private def box27686_23_gram1405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1405_run0.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265ba73b573b732b2a8b265b573ba92b792b7a8b2a8b265b5738273ba92b792b2658793b573b79292a0a940b398b2659873b573b79292a0))).map Grid.toRows)
private def box27686_23_gram1405_run32 : Option (Grid 12) := box27686_23_gram1405_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1405_run32_eq : (box27686_23_gram1405_run0.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265ba73b573b732b2a8b265b573ba92b792b7a8b2a8b265b5738273ba92b792b2658793b573b79292a0a940b398b2659873b573b79292a0)) = box27686_23_gram1405_run32 := by decide +kernel

private def box27686_23_gram1405_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1405_run32.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_23_gram1405_run64 : Option (Grid 12) := box27686_23_gram1405_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1405_run64_eq : (box27686_23_gram1405_run32.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_23_gram1405_run64 := by decide +kernel

private theorem box27686_23_gram1405_run : box27686_23_gram1404_left.bind (run row27686Orientation.signs 65 0x52b6b573b732b7a8b2a8b265ba73b573b732b2a8b265b573ba92b792b7a8b2a8b265b5738273ba92b792b2658793b573b79292a0a940b398b2659873b573b79292a09740b398b26590a39873b573a9409740b398b79497a387a392a390a3a983b7839873a2735273a073a34140313270a9409740b39887a387939873a07343717031) = box27686_23_gram1405_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x52b6b573b732b7a8b2a8b265ba73b573b732b2a8b265b573ba92b792b7a8b2a8b265b5738273ba92b792b2658793b573b79292a0a940b398b2659873b573b79292a09740b398b26590a39873b573a9409740b398b79497a387a392a390a3a983b7839873a2735273a073a34140313270a9409740b39887a387939873a07343717031 box27686_23_gram1405_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x52b6b573b732b7a8b2a8b265ba73b573b732b2a8b265b573ba92b792b7a8b2a8b265b5738273ba92b792b2658793b573b79292a0a940b398b2659873b573b79292a0 box27686_23_gram1405_run32_eq (box27686_23_gram1405_run64_eq))

def box27686_23_gram1405 : Tree 12 := .close 65 0x52b6b573b732b7a8b2a8b265ba73b573b732b2a8b265b573ba92b792b7a8b2a8b265b5738273ba92b792b2658793b573b79292a0a940b398b2659873b573b79292a09740b398b26590a39873b573a9409740b398b79497a387a392a390a3a983b7839873a2735273a073a34140313270a9409740b39887a387939873a07343717031
private theorem box27686_23_gram1405_checked : box27686_23_gram1405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1404_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1405_run (by decide +kernel)

private def box27686_23_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1404_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573ba81b781b398b198b19381939873a2735273917397409140b398b79497a387a390a3a9839873a34140313270a940974087a3a07343717031))).map Grid.toRows)
private def box27686_23_gram1406_run0 : Option (Grid 12) := box27686_23_gram1406_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1406_run0_eq : (box27686_23_gram1404_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573ba81b781b398b198b19381939873a2735273917397409140b398b79497a387a390a3a9839873a34140313270a940974087a3a07343717031)) = box27686_23_gram1406_run0 := by decide +kernel

private theorem box27686_23_gram1406_run : box27686_23_gram1404_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573ba81b781b398b198b19381939873a2735273917397409140b398b79497a387a390a3a9839873a34140313270a940974087a3a07343717031) = box27686_23_gram1406_run0 :=
  box27686_23_gram1406_run0_eq

def box27686_23_gram1406 : Tree 12 := .close 31 0x52b6b2a3b573ba81b781b398b198b19381939873a2735273917397409140b398b79497a387a390a3a9839873a34140313270a940974087a3a07343717031
private theorem box27686_23_gram1406_checked : box27686_23_gram1406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1404_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1406_run (by decide +kernel)

def box27686_23_gram1404 : Tree 12 := .split 28 0x90a3a983a9409840974087a390a38493a9839273a07384715371a34140313270a940984084a787a38493a073807375a1a471a37143717031 3 7 (24760380722336) box27686_23_gram1405 box27686_23_gram1406
private theorem box27686_23_gram1404_checked : box27686_23_gram1404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1402_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1404_run box27686_23_gram1404_left_eq box27686_23_gram1404_right_eq box27686_23_gram1405_checked box27686_23_gram1406_checked

def box27686_23_gram1402 : Tree 12 := .split 3 0x87a3a051a341 1 7 (-105745263104633) box27686_23_gram1403 box27686_23_gram1404
private theorem box27686_23_gram1402_checked : box27686_23_gram1402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1401_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1402_run box27686_23_gram1402_left_eq box27686_23_gram1402_right_eq box27686_23_gram1403_checked box27686_23_gram1404_checked

private def box27686_23_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1401_right.bind (run row27686Orientation.signs 5 0x84a798a387a3a051a341))).map Grid.toRows)
private def box27686_23_gram1407_run0 : Option (Grid 12) := box27686_23_gram1407_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1407_run0_eq : (box27686_23_gram1401_right.bind (run row27686Orientation.signs 5 0x84a798a387a3a051a341)) = box27686_23_gram1407_run0 := by decide +kernel

private theorem box27686_23_gram1407_run : box27686_23_gram1401_right.bind (run row27686Orientation.signs 5 0x84a798a387a3a051a341) = box27686_23_gram1407_run0 :=
  box27686_23_gram1407_run0_eq

private def box27686_23_gram1407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1407_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram1407_left : Option (Grid 12) := box27686_23_gram1407_leftRows.map Grid.ofRows
private theorem box27686_23_gram1407_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1407_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram1407_left := by decide +kernel

private def box27686_23_gram1407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1407_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram1407_right : Option (Grid 12) := box27686_23_gram1407_rightRows.map Grid.ofRows
private theorem box27686_23_gram1407_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1407_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram1407_right := by decide +kernel

private def box27686_23_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1407_left.bind (run row27686Orientation.signs 32 0xa27332a0ba83a27332a0b39887939873a27332a09740a273907332a0a27332a0974087a375a3a273a0735371a341403198408493807375a1a471847143717031))).map Grid.toRows)
private def box27686_23_gram1408_run0 : Option (Grid 12) := box27686_23_gram1408_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1408_run0_eq : (box27686_23_gram1407_left.bind (run row27686Orientation.signs 32 0xa27332a0ba83a27332a0b39887939873a27332a09740a273907332a0a27332a0974087a375a3a273a0735371a341403198408493807375a1a471847143717031)) = box27686_23_gram1408_run0 := by decide +kernel

private theorem box27686_23_gram1408_run : box27686_23_gram1407_left.bind (run row27686Orientation.signs 32 0xa27332a0ba83a27332a0b39887939873a27332a09740a273907332a0a27332a0974087a375a3a273a0735371a341403198408493807375a1a471847143717031) = box27686_23_gram1408_run0 :=
  box27686_23_gram1408_run0_eq

private def box27686_23_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1408_run0 0 0 3 7 (24760380722336) false).map Grid.toRows)
private def box27686_23_gram1408_left : Option (Grid 12) := box27686_23_gram1408_leftRows.map Grid.ofRows
private theorem box27686_23_gram1408_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1408_run0 0 0 3 7 (24760380722336) false = box27686_23_gram1408_left := by decide +kernel

private def box27686_23_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1408_run0 0 0 3 7 (24760380722336) true).map Grid.toRows)
private def box27686_23_gram1408_right : Option (Grid 12) := box27686_23_gram1408_rightRows.map Grid.ofRows
private theorem box27686_23_gram1408_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1408_run0 0 0 3 7 (24760380722336) true = box27686_23_gram1408_right := by decide +kernel

private def box27686_23_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1408_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b781b7a8b398b198b1938193ba83987391733270a9409740b39887a3879398737031))).map Grid.toRows)
private def box27686_23_gram1409_run0 : Option (Grid 12) := box27686_23_gram1409_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1409_run0_eq : (box27686_23_gram1408_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b781b7a8b398b198b1938193ba83987391733270a9409740b39887a3879398737031)) = box27686_23_gram1409_run0 := by decide +kernel

private theorem box27686_23_gram1409_run : box27686_23_gram1408_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b781b7a8b398b198b1938193ba83987391733270a9409740b39887a3879398737031) = box27686_23_gram1409_run0 :=
  box27686_23_gram1409_run0_eq

def box27686_23_gram1409 : Tree 12 := .close 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b573a27382735273ba81b781b7a8b398b198b1938193ba83987391733270a9409740b39887a3879398737031
private theorem box27686_23_gram1409_checked : box27686_23_gram1409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1408_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1409_run (by decide +kernel)

private def box27686_23_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1408_right.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a273927352732173a07390735371a3414031a62132a0a9409740b7a8b39861a5a67587a375a38793b7839873a2732173a07390735371437132717531703132a0))).map Grid.toRows)
private def box27686_23_gram1410_run0 : Option (Grid 12) := box27686_23_gram1410_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1410_run0_eq : (box27686_23_gram1408_right.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a273927352732173a07390735371a3414031a62132a0a9409740b7a8b39861a5a67587a375a38793b7839873a2732173a07390735371437132717531703132a0)) = box27686_23_gram1410_run0 := by decide +kernel

private def box27686_23_gram1410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1410_run0.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573))).map Grid.toRows)
private def box27686_23_gram1410_run32 : Option (Grid 12) := box27686_23_gram1410_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1410_run32_eq : (box27686_23_gram1410_run0.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573)) = box27686_23_gram1410_run32 := by decide +kernel

private def box27686_23_gram1410_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1410_run32.bind (run row27686Orientation.signs 6 0xb162b132b26132a0b3a9a9b8))).map Grid.toRows)
private def box27686_23_gram1410_run64 : Option (Grid 12) := box27686_23_gram1410_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1410_run64_eq : (box27686_23_gram1410_run32.bind (run row27686Orientation.signs 6 0xb162b132b26132a0b3a9a9b8)) = box27686_23_gram1410_run64 := by decide +kernel

private theorem box27686_23_gram1410_run : box27686_23_gram1408_right.bind (run row27686Orientation.signs 70 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a273927352732173a07390735371a3414031a62132a0a9409740b7a8b39861a5a67587a375a38793b7839873a2732173a07390735371437132717531703132a0) = box27686_23_gram1410_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a273927352732173a07390735371a3414031a62132a0a9409740b7a8b39861a5a67587a375a38793b7839873a2732173a07390735371437132717531703132a0 box27686_23_gram1410_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573 box27686_23_gram1410_run32_eq (box27686_23_gram1410_run64_eq))

def box27686_23_gram1410 : Tree 12 := .close 70 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5a675ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a273927352732173a07390735371a3414031a62132a0a9409740b7a8b39861a5a67587a375a38793b7839873a2732173a07390735371437132717531703132a0
private theorem box27686_23_gram1410_checked : box27686_23_gram1410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1408_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1410_run (by decide +kernel)

def box27686_23_gram1408 : Tree 12 := .split 32 0xa27332a0ba83a27332a0b39887939873a27332a09740a273907332a0a27332a0974087a375a3a273a0735371a341403198408493807375a1a471847143717031 3 7 (24760380722336) box27686_23_gram1409 box27686_23_gram1410
private theorem box27686_23_gram1408_checked : box27686_23_gram1408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1407_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1408_run box27686_23_gram1408_left_eq box27686_23_gram1408_right_eq box27686_23_gram1409_checked box27686_23_gram1410_checked

private def box27686_23_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1407_right.bind (run row27686Orientation.signs 9 0x984061a5a6758493807375a1a47184714371))).map Grid.toRows)
private def box27686_23_gram1411_run0 : Option (Grid 12) := box27686_23_gram1411_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1411_run0_eq : (box27686_23_gram1407_right.bind (run row27686Orientation.signs 9 0x984061a5a6758493807375a1a47184714371)) = box27686_23_gram1411_run0 := by decide +kernel

private theorem box27686_23_gram1411_run : box27686_23_gram1407_right.bind (run row27686Orientation.signs 9 0x984061a5a6758493807375a1a47184714371) = box27686_23_gram1411_run0 :=
  box27686_23_gram1411_run0_eq

private def box27686_23_gram1411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1411_run0 0 0 3 7 (24760380722336) false).map Grid.toRows)
private def box27686_23_gram1411_left : Option (Grid 12) := box27686_23_gram1411_leftRows.map Grid.ofRows
private theorem box27686_23_gram1411_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1411_run0 0 0 3 7 (24760380722336) false = box27686_23_gram1411_left := by decide +kernel

private def box27686_23_gram1411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1411_run0 0 0 3 7 (24760380722336) true).map Grid.toRows)
private def box27686_23_gram1411_right : Option (Grid 12) := box27686_23_gram1411_rightRows.map Grid.ofRows
private theorem box27686_23_gram1411_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1411_run0 0 0 3 7 (24760380722336) true = box27686_23_gram1411_right := by decide +kernel

private def box27686_23_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1411_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a62186217621974096b861a590a381939873917376a2a6218621a9409740914061a590a38193987382739173a621a9409740914061a5a62187a3a2732173a073a3414031327043717031))).map Grid.toRows)
private def box27686_23_gram1412_run0 : Option (Grid 12) := box27686_23_gram1412_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1412_run0_eq : (box27686_23_gram1411_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a62186217621974096b861a590a381939873917376a2a6218621a9409740914061a590a38193987382739173a621a9409740914061a5a62187a3a2732173a073a3414031327043717031)) = box27686_23_gram1412_run0 := by decide +kernel

private def box27686_23_gram1412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1412_run0.bind (run row27686Orientation.signs 12 0x8691862186b996b898b661a59671a62186217621974096b8))).map Grid.toRows)
private def box27686_23_gram1412_run32 : Option (Grid 12) := box27686_23_gram1412_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1412_run32_eq : (box27686_23_gram1412_run0.bind (run row27686Orientation.signs 12 0x8691862186b996b898b661a59671a62186217621974096b8)) = box27686_23_gram1412_run32 := by decide +kernel

private theorem box27686_23_gram1412_run : box27686_23_gram1411_left.bind (run row27686Orientation.signs 44 0x8691862186b996b898b661a59671a62186217621974096b861a590a381939873917376a2a6218621a9409740914061a590a38193987382739173a621a9409740914061a5a62187a3a2732173a073a3414031327043717031) = box27686_23_gram1412_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x8691862186b996b898b661a59671a62186217621974096b861a590a381939873917376a2a6218621a9409740914061a590a38193987382739173a621a9409740914061a5a62187a3a2732173a073a3414031327043717031 box27686_23_gram1412_run0_eq (box27686_23_gram1412_run32_eq)

def box27686_23_gram1412 : Tree 12 := .close 44 0x8691862186b996b898b661a59671a62186217621974096b861a590a381939873917376a2a6218621a9409740914061a590a38193987382739173a621a9409740914061a5a62187a3a2732173a073a3414031327043717031
private theorem box27686_23_gram1412_checked : box27686_23_gram1412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1411_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1412_run (by decide +kernel)

private def box27686_23_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1411_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a693968395736072769186216321914086b996b895b661a598739673b57391739671a621862163219740b7a8b39861a590a38193ba83b78398738273917376a2a621a94097409140b39861a5a67590a387939873a621a940974087a375a3a2732173a0736372a341403132706371537143717031))).map Grid.toRows)
private def box27686_23_gram1413_run0 : Option (Grid 12) := box27686_23_gram1413_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1413_run0_eq : (box27686_23_gram1411_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a693968395736072769186216321914086b996b895b661a598739673b57391739671a621862163219740b7a8b39861a590a38193ba83b78398738273917376a2a621a94097409140b39861a5a67590a387939873a621a940974087a375a3a2732173a0736372a341403132706371537143717031)) = box27686_23_gram1413_run0 := by decide +kernel

private def box27686_23_gram1413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1413_run0.bind (run row27686Orientation.signs 30 0xa09696a5a695a965a693968395736072769186216321914086b996b895b661a598739673b57391739671a621862163219740b7a8b39861a590a38193))).map Grid.toRows)
private def box27686_23_gram1413_run32 : Option (Grid 12) := box27686_23_gram1413_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1413_run32_eq : (box27686_23_gram1413_run0.bind (run row27686Orientation.signs 30 0xa09696a5a695a965a693968395736072769186216321914086b996b895b661a598739673b57391739671a621862163219740b7a8b39861a590a38193)) = box27686_23_gram1413_run32 := by decide +kernel

private theorem box27686_23_gram1413_run : box27686_23_gram1411_right.bind (run row27686Orientation.signs 62 0xa09696a5a695a965a693968395736072769186216321914086b996b895b661a598739673b57391739671a621862163219740b7a8b39861a590a38193ba83b78398738273917376a2a621a94097409140b39861a5a67590a387939873a621a940974087a375a3a2732173a0736372a341403132706371537143717031) = box27686_23_gram1413_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xa09696a5a695a965a693968395736072769186216321914086b996b895b661a598739673b57391739671a621862163219740b7a8b39861a590a38193ba83b78398738273917376a2a621a94097409140b39861a5a67590a387939873a621a940974087a375a3a2732173a0736372a341403132706371537143717031 box27686_23_gram1413_run0_eq (box27686_23_gram1413_run32_eq)

def box27686_23_gram1413 : Tree 12 := .close 62 0xa09696a5a695a965a693968395736072769186216321914086b996b895b661a598739673b57391739671a621862163219740b7a8b39861a590a38193ba83b78398738273917376a2a621a94097409140b39861a5a67590a387939873a621a940974087a375a3a2732173a0736372a341403132706371537143717031
private theorem box27686_23_gram1413_checked : box27686_23_gram1413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1411_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1413_run (by decide +kernel)

def box27686_23_gram1411 : Tree 12 := .split 9 0x984061a5a6758493807375a1a47184714371 3 7 (24760380722336) box27686_23_gram1412 box27686_23_gram1413
private theorem box27686_23_gram1411_checked : box27686_23_gram1411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1407_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1411_run box27686_23_gram1411_left_eq box27686_23_gram1411_right_eq box27686_23_gram1412_checked box27686_23_gram1413_checked

def box27686_23_gram1407 : Tree 12 := .split 5 0x84a798a387a3a051a341 1 7 (-105745263104633) box27686_23_gram1408 box27686_23_gram1411
private theorem box27686_23_gram1407_checked : box27686_23_gram1407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1401_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1407_run box27686_23_gram1407_left_eq box27686_23_gram1407_right_eq box27686_23_gram1408_checked box27686_23_gram1411_checked

def box27686_23_gram1401 : Tree 12 := .split 1 0x3270 1 10 (151290085734442) box27686_23_gram1402 box27686_23_gram1407
private theorem box27686_23_gram1401_checked : box27686_23_gram1401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1400_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1401_run box27686_23_gram1401_left_eq box27686_23_gram1401_right_eq box27686_23_gram1402_checked box27686_23_gram1407_checked

private def box27686_23_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1400_right.bind (run row27686Orientation.signs 3 0x954140314371))).map Grid.toRows)
private def box27686_23_gram1414_run0 : Option (Grid 12) := box27686_23_gram1414_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1414_run0_eq : (box27686_23_gram1400_right.bind (run row27686Orientation.signs 3 0x954140314371)) = box27686_23_gram1414_run0 := by decide +kernel

private theorem box27686_23_gram1414_run : box27686_23_gram1400_right.bind (run row27686Orientation.signs 3 0x954140314371) = box27686_23_gram1414_run0 :=
  box27686_23_gram1414_run0_eq

private def box27686_23_gram1414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1414_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1414_left : Option (Grid 12) := box27686_23_gram1414_leftRows.map Grid.ofRows
private theorem box27686_23_gram1414_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1414_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1414_left := by decide +kernel

private def box27686_23_gram1414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1414_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1414_right : Option (Grid 12) := box27686_23_gram1414_rightRows.map Grid.ofRows
private theorem box27686_23_gram1414_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1414_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1414_right := by decide +kernel

private def box27686_23_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1414_left.bind (run row27686Orientation.signs 7 0x84a7807387a38493a341a471a051))).map Grid.toRows)
private def box27686_23_gram1415_run0 : Option (Grid 12) := box27686_23_gram1415_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1415_run0_eq : (box27686_23_gram1414_left.bind (run row27686Orientation.signs 7 0x84a7807387a38493a341a471a051)) = box27686_23_gram1415_run0 := by decide +kernel

private theorem box27686_23_gram1415_run : box27686_23_gram1414_left.bind (run row27686Orientation.signs 7 0x84a7807387a38493a341a471a051) = box27686_23_gram1415_run0 :=
  box27686_23_gram1415_run0_eq

private def box27686_23_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1415_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram1415_left : Option (Grid 12) := box27686_23_gram1415_leftRows.map Grid.ofRows
private theorem box27686_23_gram1415_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1415_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram1415_left := by decide +kernel

private def box27686_23_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1415_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram1415_right : Option (Grid 12) := box27686_23_gram1415_rightRows.map Grid.ofRows
private theorem box27686_23_gram1415_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1415_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram1415_right := by decide +kernel

private def box27686_23_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1415_left.bind (run row27686Orientation.signs 14 0xa09490a3a493a983a34198a0a9409840a983a0738073a47143717031))).map Grid.toRows)
private def box27686_23_gram1416_run0 : Option (Grid 12) := box27686_23_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1416_run0_eq : (box27686_23_gram1415_left.bind (run row27686Orientation.signs 14 0xa09490a3a493a983a34198a0a9409840a983a0738073a47143717031)) = box27686_23_gram1416_run0 := by decide +kernel

private theorem box27686_23_gram1416_run : box27686_23_gram1415_left.bind (run row27686Orientation.signs 14 0xa09490a3a493a983a34198a0a9409840a983a0738073a47143717031) = box27686_23_gram1416_run0 :=
  box27686_23_gram1416_run0_eq

def box27686_23_gram1416 : Tree 12 := .close 14 0xa09490a3a493a983a34198a0a9409840a983a0738073a47143717031
private theorem box27686_23_gram1416_checked : box27686_23_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1415_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1416_run (by decide +kernel)

private def box27686_23_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1415_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b78132a0b398b19898a3b7938793b193a9409740b39898a390a381939873a273917332a0a9409740917497a387a390a3a983a273a073a34140313270a94098408493a073807375a1a4715371437170319840))).map Grid.toRows)
private def box27686_23_gram1417_run0 : Option (Grid 12) := box27686_23_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1417_run0_eq : (box27686_23_gram1415_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b78132a0b398b19898a3b7938793b193a9409740b39898a390a381939873a273917332a0a9409740917497a387a390a3a983a273a073a34140313270a94098408493a073807375a1a4715371437170319840)) = box27686_23_gram1417_run0 := by decide +kernel

private def box27686_23_gram1417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1417_run0.bind (run row27686Orientation.signs 16 0x52b6b265b2a3b573a2735273ba81b78132a0b398b19898a3b7938793b193a940))).map Grid.toRows)
private def box27686_23_gram1417_run32 : Option (Grid 12) := box27686_23_gram1417_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1417_run32_eq : (box27686_23_gram1417_run0.bind (run row27686Orientation.signs 16 0x52b6b265b2a3b573a2735273ba81b78132a0b398b19898a3b7938793b193a940)) = box27686_23_gram1417_run32 := by decide +kernel

private theorem box27686_23_gram1417_run : box27686_23_gram1415_right.bind (run row27686Orientation.signs 48 0x52b6b265b2a3b573a2735273ba81b78132a0b398b19898a3b7938793b193a9409740b39898a390a381939873a273917332a0a9409740917497a387a390a3a983a273a073a34140313270a94098408493a073807375a1a4715371437170319840) = box27686_23_gram1417_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b265b2a3b573a2735273ba81b78132a0b398b19898a3b7938793b193a9409740b39898a390a381939873a273917332a0a9409740917497a387a390a3a983a273a073a34140313270a94098408493a073807375a1a4715371437170319840 box27686_23_gram1417_run0_eq (box27686_23_gram1417_run32_eq)

def box27686_23_gram1417 : Tree 12 := .close 48 0x52b6b265b2a3b573a2735273ba81b78132a0b398b19898a3b7938793b193a9409740b39898a390a381939873a273917332a0a9409740917497a387a390a3a983a273a073a34140313270a94098408493a073807375a1a4715371437170319840
private theorem box27686_23_gram1417_checked : box27686_23_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1415_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1417_run (by decide +kernel)

def box27686_23_gram1415 : Tree 12 := .split 7 0x84a7807387a38493a341a471a051 1 7 (-105745263104633) box27686_23_gram1416 box27686_23_gram1417
private theorem box27686_23_gram1415_checked : box27686_23_gram1415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1414_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1415_run box27686_23_gram1415_left_eq box27686_23_gram1415_right_eq box27686_23_gram1416_checked box27686_23_gram1417_checked

private def box27686_23_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1414_right.bind (run row27686Orientation.signs 26 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a098408493a273a3413270984084a743a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_23_gram1418_run0 : Option (Grid 12) := box27686_23_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1418_run0_eq : (box27686_23_gram1414_right.bind (run row27686Orientation.signs 26 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a098408493a273a3413270984084a743a787a380a3a073a471a051a341)) = box27686_23_gram1418_run0 := by decide +kernel

private theorem box27686_23_gram1418_run : box27686_23_gram1414_right.bind (run row27686Orientation.signs 26 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a098408493a273a3413270984084a743a787a380a3a073a471a051a341) = box27686_23_gram1418_run0 :=
  box27686_23_gram1418_run0_eq

private def box27686_23_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1418_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram1418_left : Option (Grid 12) := box27686_23_gram1418_leftRows.map Grid.ofRows
private theorem box27686_23_gram1418_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1418_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram1418_left := by decide +kernel

private def box27686_23_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1418_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram1418_right : Option (Grid 12) := box27686_23_gram1418_rightRows.map Grid.ofRows
private theorem box27686_23_gram1418_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1418_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram1418_right := by decide +kernel

private def box27686_23_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1418_left.bind (run row27686Orientation.signs 32 0x98b696a598739573a62186219740954086b996a561a5819398739573a27382739173217390735031a62132a0a9409740914061a5a67587a375a390a370a3a9835371a34154314031a621a94061a5a67575a3a2732173a4715371437132717531703132a0))).map Grid.toRows)
private def box27686_23_gram1419_run0 : Option (Grid 12) := box27686_23_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1419_run0_eq : (box27686_23_gram1418_left.bind (run row27686Orientation.signs 32 0x98b696a598739573a62186219740954086b996a561a5819398739573a27382739173217390735031a62132a0a9409740914061a5a67587a375a390a370a3a9835371a34154314031a621a94061a5a67575a3a2732173a4715371437132717531703132a0)) = box27686_23_gram1419_run0 := by decide +kernel

private def box27686_23_gram1419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1419_run0.bind (run row27686Orientation.signs 18 0x98b696a598739573a62186219740954086b996a561a5819398739573a273827391732173))).map Grid.toRows)
private def box27686_23_gram1419_run32 : Option (Grid 12) := box27686_23_gram1419_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1419_run32_eq : (box27686_23_gram1419_run0.bind (run row27686Orientation.signs 18 0x98b696a598739573a62186219740954086b996a561a5819398739573a273827391732173)) = box27686_23_gram1419_run32 := by decide +kernel

private theorem box27686_23_gram1419_run : box27686_23_gram1418_left.bind (run row27686Orientation.signs 50 0x98b696a598739573a62186219740954086b996a561a5819398739573a27382739173217390735031a62132a0a9409740914061a5a67587a375a390a370a3a9835371a34154314031a621a94061a5a67575a3a2732173a4715371437132717531703132a0) = box27686_23_gram1419_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b696a598739573a62186219740954086b996a561a5819398739573a27382739173217390735031a62132a0a9409740914061a5a67587a375a390a370a3a9835371a34154314031a621a94061a5a67575a3a2732173a4715371437132717531703132a0 box27686_23_gram1419_run0_eq (box27686_23_gram1419_run32_eq)

def box27686_23_gram1419 : Tree 12 := .close 50 0x98b696a598739573a62186219740954086b996a561a5819398739573a27382739173217390735031a62132a0a9409740914061a5a67587a375a390a370a3a9835371a34154314031a621a94061a5a67575a3a2732173a4715371437132717531703132a0
private theorem box27686_23_gram1419_checked : box27686_23_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1418_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1419_run (by decide +kernel)

private def box27686_23_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1418_right.bind (run row27686Orientation.signs 32 0x869186b996b898b696718621762186b961a596a39671a621632161a5a67575a381939873a27382739173217376a263725371a62132a0a9409740914061a5a67575a390a38793a2732173a62132a0a940974090a3a2732173537132a0a94087a375a390a3a273a0735371a341403132a0a94061a5a675a273a07375a1a47163714371703132a0))).map Grid.toRows)
private def box27686_23_gram1420_run0 : Option (Grid 12) := box27686_23_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1420_run0_eq : (box27686_23_gram1418_right.bind (run row27686Orientation.signs 32 0x869186b996b898b696718621762186b961a596a39671a621632161a5a67575a381939873a27382739173217376a263725371a62132a0a9409740914061a5a67575a390a38793a2732173a62132a0a940974090a3a2732173537132a0a94087a375a390a3a273a0735371a341403132a0a94061a5a675a273a07375a1a47163714371703132a0)) = box27686_23_gram1420_run0 := by decide +kernel

private def box27686_23_gram1420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1420_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b696718621762186b961a596a39671a621632161a5a67575a381939873a27382739173217376a263725371a62132a0a9409740914061a5a67575a390a38793))).map Grid.toRows)
private def box27686_23_gram1420_run32 : Option (Grid 12) := box27686_23_gram1420_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1420_run32_eq : (box27686_23_gram1420_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b696718621762186b961a596a39671a621632161a5a67575a381939873a27382739173217376a263725371a62132a0a9409740914061a5a67575a390a38793)) = box27686_23_gram1420_run32 := by decide +kernel

private def box27686_23_gram1420_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1420_run32.bind (run row27686Orientation.signs 3 0x869186b996b8))).map Grid.toRows)
private def box27686_23_gram1420_run64 : Option (Grid 12) := box27686_23_gram1420_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1420_run64_eq : (box27686_23_gram1420_run32.bind (run row27686Orientation.signs 3 0x869186b996b8)) = box27686_23_gram1420_run64 := by decide +kernel

private theorem box27686_23_gram1420_run : box27686_23_gram1418_right.bind (run row27686Orientation.signs 67 0x869186b996b898b696718621762186b961a596a39671a621632161a5a67575a381939873a27382739173217376a263725371a62132a0a9409740914061a5a67575a390a38793a2732173a62132a0a940974090a3a2732173537132a0a94087a375a390a3a273a0735371a341403132a0a94061a5a675a273a07375a1a47163714371703132a0) = box27686_23_gram1420_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x869186b996b898b696718621762186b961a596a39671a621632161a5a67575a381939873a27382739173217376a263725371a62132a0a9409740914061a5a67575a390a38793a2732173a62132a0a940974090a3a2732173537132a0a94087a375a390a3a273a0735371a341403132a0a94061a5a675a273a07375a1a47163714371703132a0 box27686_23_gram1420_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x869186b996b898b696718621762186b961a596a39671a621632161a5a67575a381939873a27382739173217376a263725371a62132a0a9409740914061a5a67575a390a38793 box27686_23_gram1420_run32_eq (box27686_23_gram1420_run64_eq))

def box27686_23_gram1420 : Tree 12 := .close 67 0x869186b996b898b696718621762186b961a596a39671a621632161a5a67575a381939873a27382739173217376a263725371a62132a0a9409740914061a5a67575a390a38793a2732173a62132a0a940974090a3a2732173537132a0a94087a375a390a3a273a0735371a341403132a0a94061a5a675a273a07375a1a47163714371703132a0
private theorem box27686_23_gram1420_checked : box27686_23_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1418_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1420_run (by decide +kernel)

def box27686_23_gram1418 : Tree 12 := .split 26 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a098408493a273a3413270984084a743a787a380a3a073a471a051a341 1 7 (-105745263104633) box27686_23_gram1419 box27686_23_gram1420
private theorem box27686_23_gram1418_checked : box27686_23_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1414_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1418_run box27686_23_gram1418_left_eq box27686_23_gram1418_right_eq box27686_23_gram1419_checked box27686_23_gram1420_checked

def box27686_23_gram1414 : Tree 12 := .split 3 0x954140314371 1 10 (151290085734442) box27686_23_gram1415 box27686_23_gram1418
private theorem box27686_23_gram1414_checked : box27686_23_gram1414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1400_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1414_run box27686_23_gram1414_left_eq box27686_23_gram1414_right_eq box27686_23_gram1415_checked box27686_23_gram1418_checked

def box27686_23_gram1400 : Tree 12 := .split 10 0x98a397a3a940a051a341a073507375a1a471a341 3 7 (30678468893283) box27686_23_gram1401 box27686_23_gram1414
theorem box27686_23_gram1400_checked : box27686_23_gram1400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1390_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1400_run box27686_23_gram1400_left_eq box27686_23_gram1400_right_eq box27686_23_gram1401_checked box27686_23_gram1414_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
