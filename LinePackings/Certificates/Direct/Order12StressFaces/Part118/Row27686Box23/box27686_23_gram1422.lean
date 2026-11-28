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
private def box27686_23_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1421_left.bind (run row27686Orientation.signs 3 0x954154a1a941))).map Grid.toRows)
private def box27686_23_gram1422_run0 : Option (Grid 12) := box27686_23_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1422_run0_eq : (box27686_23_gram1421_left.bind (run row27686Orientation.signs 3 0x954154a1a941)) = box27686_23_gram1422_run0 := by decide +kernel

private theorem box27686_23_gram1422_run : box27686_23_gram1421_left.bind (run row27686Orientation.signs 3 0x954154a1a941) = box27686_23_gram1422_run0 :=
  box27686_23_gram1422_run0_eq

private def box27686_23_gram1422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1422_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
private def box27686_23_gram1422_left : Option (Grid 12) := box27686_23_gram1422_leftRows.map Grid.ofRows
private theorem box27686_23_gram1422_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1422_run0 0 0 3 7 (30678468893283) false = box27686_23_gram1422_left := by decide +kernel

private def box27686_23_gram1422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1422_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
private def box27686_23_gram1422_right : Option (Grid 12) := box27686_23_gram1422_rightRows.map Grid.ofRows
private theorem box27686_23_gram1422_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1422_run0 0 0 3 7 (30678468893283) true = box27686_23_gram1422_right := by decide +kernel

private theorem box27686_23_gram1423_run : box27686_23_gram1422_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1422_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1422_left

private def box27686_23_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1422_left 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1423_left : Option (Grid 12) := box27686_23_gram1423_leftRows.map Grid.ofRows
private theorem box27686_23_gram1423_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1422_left 0 0 1 7 (-82972851789727) false = box27686_23_gram1423_left := by decide +kernel

private def box27686_23_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1422_left 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1423_right : Option (Grid 12) := box27686_23_gram1423_rightRows.map Grid.ofRows
private theorem box27686_23_gram1423_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1422_left 0 0 1 7 (-82972851789727) true = box27686_23_gram1423_right := by decide +kernel

private def box27686_23_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1423_left.bind (run row27686Orientation.signs 24 0x984084a7879384938073984084a78793849380739871a9409740914087a3a073a341973140319143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1424_run0 : Option (Grid 12) := box27686_23_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1424_run0_eq : (box27686_23_gram1423_left.bind (run row27686Orientation.signs 24 0x984084a7879384938073984084a78793849380739871a9409740914087a3a073a341973140319143a471a37143717031)) = box27686_23_gram1424_run0 := by decide +kernel

private theorem box27686_23_gram1424_run : box27686_23_gram1423_left.bind (run row27686Orientation.signs 24 0x984084a7879384938073984084a78793849380739871a9409740914087a3a073a341973140319143a471a37143717031) = box27686_23_gram1424_run0 :=
  box27686_23_gram1424_run0_eq

private def box27686_23_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1424_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1424_left : Option (Grid 12) := box27686_23_gram1424_leftRows.map Grid.ofRows
private theorem box27686_23_gram1424_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1424_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1424_left := by decide +kernel

private def box27686_23_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1424_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1424_right : Option (Grid 12) := box27686_23_gram1424_rightRows.map Grid.ofRows
private theorem box27686_23_gram1424_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1424_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1424_right := by decide +kernel

private def box27686_23_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1424_left.bind (run row27686Orientation.signs 20 0x93a898a3a940a09490a3a9839873a091a341a490a940917497a387a390a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_23_gram1425_run0 : Option (Grid 12) := box27686_23_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1425_run0_eq : (box27686_23_gram1424_left.bind (run row27686Orientation.signs 20 0x93a898a3a940a09490a3a9839873a091a341a490a940917497a387a390a3a983a073a471a371a341)) = box27686_23_gram1425_run0 := by decide +kernel

private theorem box27686_23_gram1425_run : box27686_23_gram1424_left.bind (run row27686Orientation.signs 20 0x93a898a3a940a09490a3a9839873a091a341a490a940917497a387a390a3a983a073a471a371a341) = box27686_23_gram1425_run0 :=
  box27686_23_gram1425_run0_eq

def box27686_23_gram1425 : Tree 12 := .close 20 0x93a898a3a940a09490a3a9839873a091a341a490a940917497a387a390a3a983a073a471a371a341
private theorem box27686_23_gram1425_checked : box27686_23_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1424_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1425_run (by decide +kernel)

private def box27686_23_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1424_right.bind (run row27686Orientation.signs 18 0xa94090a3a94090a3a0515031a94087a3a9839873a07350735371a34187a375a1a471a341))).map Grid.toRows)
private def box27686_23_gram1426_run0 : Option (Grid 12) := box27686_23_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1426_run0_eq : (box27686_23_gram1424_right.bind (run row27686Orientation.signs 18 0xa94090a3a94090a3a0515031a94087a3a9839873a07350735371a34187a375a1a471a341)) = box27686_23_gram1426_run0 := by decide +kernel

private theorem box27686_23_gram1426_run : box27686_23_gram1424_right.bind (run row27686Orientation.signs 18 0xa94090a3a94090a3a0515031a94087a3a9839873a07350735371a34187a375a1a471a341) = box27686_23_gram1426_run0 :=
  box27686_23_gram1426_run0_eq

private def box27686_23_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1426_run0 0 0 3 7 (24760380722336) false).map Grid.toRows)
private def box27686_23_gram1426_left : Option (Grid 12) := box27686_23_gram1426_leftRows.map Grid.ofRows
private theorem box27686_23_gram1426_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1426_run0 0 0 3 7 (24760380722336) false = box27686_23_gram1426_left := by decide +kernel

private def box27686_23_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1426_run0 0 0 3 7 (24760380722336) true).map Grid.toRows)
private def box27686_23_gram1426_right : Option (Grid 12) := box27686_23_gram1426_rightRows.map Grid.ofRows
private theorem box27686_23_gram1426_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1426_run0 0 0 3 7 (24760380722336) true = box27686_23_gram1426_right := by decide +kernel

private def box27686_23_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1426_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b573ba81b781b398b198b79498a38793b193a9839873a273527381733270a9409740b39897839873a0739143a37143717031))).map Grid.toRows)
private def box27686_23_gram1427_run0 : Option (Grid 12) := box27686_23_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1427_run0_eq : (box27686_23_gram1426_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b573ba81b781b398b198b79498a38793b193a9839873a273527381733270a9409740b39897839873a0739143a37143717031)) = box27686_23_gram1427_run0 := by decide +kernel

private theorem box27686_23_gram1427_run : box27686_23_gram1426_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b573ba81b781b398b198b79498a38793b193a9839873a273527381733270a9409740b39897839873a0739143a37143717031) = box27686_23_gram1427_run0 :=
  box27686_23_gram1427_run0_eq

def box27686_23_gram1427 : Tree 12 := .close 27 0x52b6b2a3b573ba81b781b398b198b79498a38793b193a9839873a273527381733270a9409740b39897839873a0739143a37143717031
private theorem box27686_23_gram1427_checked : box27686_23_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1426_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1427_run (by decide +kernel)

private def box27686_23_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1426_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7818741b398b19852b6b265917498a3b2a3b193ba839783b573a2735273b79292a03270a9409740b398b79498a397a387a392a390a38493a9839873a2738173a073a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1428_run0 : Option (Grid 12) := box27686_23_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1428_run0_eq : (box27686_23_gram1426_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7818741b398b19852b6b265917498a3b2a3b193ba839783b573a2735273b79292a03270a9409740b398b79498a397a387a392a390a38493a9839873a2738173a073a3715371437170313270)) = box27686_23_gram1428_run0 := by decide +kernel

private def box27686_23_gram1428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1428_run0.bind (run row27686Orientation.signs 9 0xb753b562b732b7818741b398b19852b6b265))).map Grid.toRows)
private def box27686_23_gram1428_run32 : Option (Grid 12) := box27686_23_gram1428_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1428_run32_eq : (box27686_23_gram1428_run0.bind (run row27686Orientation.signs 9 0xb753b562b732b7818741b398b19852b6b265)) = box27686_23_gram1428_run32 := by decide +kernel

private theorem box27686_23_gram1428_run : box27686_23_gram1426_right.bind (run row27686Orientation.signs 41 0xb753b562b732b7818741b398b19852b6b265917498a3b2a3b193ba839783b573a2735273b79292a03270a9409740b398b79498a397a387a392a390a38493a9839873a2738173a073a3715371437170313270) = box27686_23_gram1428_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb753b562b732b7818741b398b19852b6b265917498a3b2a3b193ba839783b573a2735273b79292a03270a9409740b398b79498a397a387a392a390a38493a9839873a2738173a073a3715371437170313270 box27686_23_gram1428_run0_eq (box27686_23_gram1428_run32_eq)

def box27686_23_gram1428 : Tree 12 := .close 41 0xb753b562b732b7818741b398b19852b6b265917498a3b2a3b193ba839783b573a2735273b79292a03270a9409740b398b79498a397a387a392a390a38493a9839873a2738173a073a3715371437170313270
private theorem box27686_23_gram1428_checked : box27686_23_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1426_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1428_run (by decide +kernel)

def box27686_23_gram1426 : Tree 12 := .split 18 0xa94090a3a94090a3a0515031a94087a3a9839873a07350735371a34187a375a1a471a341 3 7 (24760380722336) box27686_23_gram1427 box27686_23_gram1428
private theorem box27686_23_gram1426_checked : box27686_23_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1424_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1426_run box27686_23_gram1426_left_eq box27686_23_gram1426_right_eq box27686_23_gram1427_checked box27686_23_gram1428_checked

def box27686_23_gram1424 : Tree 12 := .split 24 0x984084a7879384938073984084a78793849380739871a9409740914087a3a073a341973140319143a471a37143717031 1 10 (128517674419536) box27686_23_gram1425 box27686_23_gram1426
private theorem box27686_23_gram1424_checked : box27686_23_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1423_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1424_run box27686_23_gram1424_left_eq box27686_23_gram1424_right_eq box27686_23_gram1425_checked box27686_23_gram1426_checked

private def box27686_23_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1423_right.bind (run row27686Orientation.signs 17 0x849398408493984084308493807398314031327087a39143a471a371637143717031))).map Grid.toRows)
private def box27686_23_gram1429_run0 : Option (Grid 12) := box27686_23_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1429_run0_eq : (box27686_23_gram1423_right.bind (run row27686Orientation.signs 17 0x849398408493984084308493807398314031327087a39143a471a371637143717031)) = box27686_23_gram1429_run0 := by decide +kernel

private theorem box27686_23_gram1429_run : box27686_23_gram1423_right.bind (run row27686Orientation.signs 17 0x849398408493984084308493807398314031327087a39143a471a371637143717031) = box27686_23_gram1429_run0 :=
  box27686_23_gram1429_run0_eq

private def box27686_23_gram1429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1429_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1429_left : Option (Grid 12) := box27686_23_gram1429_leftRows.map Grid.ofRows
private theorem box27686_23_gram1429_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1429_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1429_left := by decide +kernel

private def box27686_23_gram1429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1429_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1429_right : Option (Grid 12) := box27686_23_gram1429_rightRows.map Grid.ofRows
private theorem box27686_23_gram1429_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1429_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1429_right := by decide +kernel

private def box27686_23_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1429_left.bind (run row27686Orientation.signs 32 0xba8686a5a695ba65a965a693b5738573b7929562635286b963b996b852b6b26598a3b2a392a3b573ba81b7819671957187418621a940b398b19861a598a390a3b193a2738273527381732173a65376926352874192a03270a9409740b398b794917498a392a390a39783a27352738173a0736372a0517051874150415031a940984090a38493a983817380738471547153719741a341a9409840914084a787a380a3a07387a175a1a471a371a341))).map Grid.toRows)
private def box27686_23_gram1430_run0 : Option (Grid 12) := box27686_23_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1430_run0_eq : (box27686_23_gram1429_left.bind (run row27686Orientation.signs 32 0xba8686a5a695ba65a965a693b5738573b7929562635286b963b996b852b6b26598a3b2a392a3b573ba81b7819671957187418621a940b398b19861a598a390a3b193a2738273527381732173a65376926352874192a03270a9409740b398b794917498a392a390a39783a27352738173a0736372a0517051874150415031a940984090a38493a983817380738471547153719741a341a9409840914084a787a380a3a07387a175a1a471a371a341)) = box27686_23_gram1430_run0 := by decide +kernel

private def box27686_23_gram1430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1430_run0.bind (run row27686Orientation.signs 32 0xba8686a5a695ba65a965a693b5738573b7929562635286b963b996b852b6b26598a3b2a392a3b573ba81b7819671957187418621a940b398b19861a598a390a3b193a2738273527381732173a65376926352874192a03270a9409740b398b794917498a392a390a39783a2735273))).map Grid.toRows)
private def box27686_23_gram1430_run32 : Option (Grid 12) := box27686_23_gram1430_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1430_run32_eq : (box27686_23_gram1430_run0.bind (run row27686Orientation.signs 32 0xba8686a5a695ba65a965a693b5738573b7929562635286b963b996b852b6b26598a3b2a392a3b573ba81b7819671957187418621a940b398b19861a598a390a3b193a2738273527381732173a65376926352874192a03270a9409740b398b794917498a392a390a39783a2735273)) = box27686_23_gram1430_run32 := by decide +kernel

private def box27686_23_gram1430_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1430_run32.bind (run row27686Orientation.signs 23 0xba8686a5a695ba65a965a693b5738573b7929562635286b963b996b852b6b26598a3b2a392a3b573ba81b7819671))).map Grid.toRows)
private def box27686_23_gram1430_run64 : Option (Grid 12) := box27686_23_gram1430_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1430_run64_eq : (box27686_23_gram1430_run32.bind (run row27686Orientation.signs 23 0xba8686a5a695ba65a965a693b5738573b7929562635286b963b996b852b6b26598a3b2a392a3b573ba81b7819671)) = box27686_23_gram1430_run64 := by decide +kernel

private theorem box27686_23_gram1430_run : box27686_23_gram1429_left.bind (run row27686Orientation.signs 87 0xba8686a5a695ba65a965a693b5738573b7929562635286b963b996b852b6b26598a3b2a392a3b573ba81b7819671957187418621a940b398b19861a598a390a3b193a2738273527381732173a65376926352874192a03270a9409740b398b794917498a392a390a39783a27352738173a0736372a0517051874150415031a940984090a38493a983817380738471547153719741a341a9409840914084a787a380a3a07387a175a1a471a371a341) = box27686_23_gram1430_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0xba8686a5a695ba65a965a693b5738573b7929562635286b963b996b852b6b26598a3b2a392a3b573ba81b7819671957187418621a940b398b19861a598a390a3b193a2738273527381732173a65376926352874192a03270a9409740b398b794917498a392a390a39783a27352738173a0736372a0517051874150415031a940984090a38493a983817380738471547153719741a341a9409840914084a787a380a3a07387a175a1a471a371a341 box27686_23_gram1430_run0_eq (run_from_eq row27686Orientation.signs 32 23 0xba8686a5a695ba65a965a693b5738573b7929562635286b963b996b852b6b26598a3b2a392a3b573ba81b7819671957187418621a940b398b19861a598a390a3b193a2738273527381732173a65376926352874192a03270a9409740b398b794917498a392a390a39783a2735273 box27686_23_gram1430_run32_eq (box27686_23_gram1430_run64_eq))

def box27686_23_gram1430 : Tree 12 := .close 87 0xba8686a5a695ba65a965a693b5738573b7929562635286b963b996b852b6b26598a3b2a392a3b573ba81b7819671957187418621a940b398b19861a598a390a3b193a2738273527381732173a65376926352874192a03270a9409740b398b794917498a392a390a39783a27352738173a0736372a0517051874150415031a940984090a38493a983817380738471547153719741a341a9409840914084a787a380a3a07387a175a1a471a371a341
private theorem box27686_23_gram1430_checked : box27686_23_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1429_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1430_run (by decide +kernel)

private def box27686_23_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1429_right.bind (run row27686Orientation.signs 20 0x632060525031a940984087a35273a0738073847154715371a34184a7a67587a387a175a1a471a341))).map Grid.toRows)
private def box27686_23_gram1431_run0 : Option (Grid 12) := box27686_23_gram1431_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1431_run0_eq : (box27686_23_gram1429_right.bind (run row27686Orientation.signs 20 0x632060525031a940984087a35273a0738073847154715371a34184a7a67587a387a175a1a471a341)) = box27686_23_gram1431_run0 := by decide +kernel

private theorem box27686_23_gram1431_run : box27686_23_gram1429_right.bind (run row27686Orientation.signs 20 0x632060525031a940984087a35273a0738073847154715371a34184a7a67587a387a175a1a471a341) = box27686_23_gram1431_run0 :=
  box27686_23_gram1431_run0_eq

private def box27686_23_gram1431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1431_run0 0 0 3 7 (24760380722336) false).map Grid.toRows)
private def box27686_23_gram1431_left : Option (Grid 12) := box27686_23_gram1431_leftRows.map Grid.ofRows
private theorem box27686_23_gram1431_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1431_run0 0 0 3 7 (24760380722336) false = box27686_23_gram1431_left := by decide +kernel

private def box27686_23_gram1431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1431_run0 0 0 3 7 (24760380722336) true).map Grid.toRows)
private def box27686_23_gram1431_right : Option (Grid 12) := box27686_23_gram1431_rightRows.map Grid.ofRows
private theorem box27686_23_gram1431_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1431_run0 0 0 3 7 (24760380722336) true = box27686_23_gram1431_right := by decide +kernel

private def box27686_23_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1431_left.bind (run row27686Orientation.signs 32 0x6094605490a36493a98396836492a38263726072769164819671847182616451762186b996b896a561a596a3978398738273817363529671957187414231a6218621a9409740914061a587a392a390a3a9839783a2738273527381732173a07387a1a051a34150314031a6213270a94061a597a387a390a38493a983a27381732173a0735073a653765391436352a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1432_run0 : Option (Grid 12) := box27686_23_gram1432_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1432_run0_eq : (box27686_23_gram1431_left.bind (run row27686Orientation.signs 32 0x6094605490a36493a98396836492a38263726072769164819671847182616451762186b996b896a561a596a3978398738273817363529671957187414231a6218621a9409740914061a587a392a390a3a9839783a2738273527381732173a07387a1a051a34150314031a6213270a94061a597a387a390a38493a983a27381732173a0735073a653765391436352a3715371437170313270)) = box27686_23_gram1432_run0 := by decide +kernel

private def box27686_23_gram1432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1432_run0.bind (run row27686Orientation.signs 32 0x6094605490a36493a98396836492a38263726072769164819671847182616451762186b996b896a561a596a3978398738273817363529671957187414231a6218621a9409740914061a587a392a390a3a9839783a2738273))).map Grid.toRows)
private def box27686_23_gram1432_run32 : Option (Grid 12) := box27686_23_gram1432_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1432_run32_eq : (box27686_23_gram1432_run0.bind (run row27686Orientation.signs 32 0x6094605490a36493a98396836492a38263726072769164819671847182616451762186b996b896a561a596a3978398738273817363529671957187414231a6218621a9409740914061a587a392a390a3a9839783a2738273)) = box27686_23_gram1432_run32 := by decide +kernel

private def box27686_23_gram1432_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1432_run32.bind (run row27686Orientation.signs 12 0x6094605490a36493a98396836492a3826372607276916481))).map Grid.toRows)
private def box27686_23_gram1432_run64 : Option (Grid 12) := box27686_23_gram1432_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1432_run64_eq : (box27686_23_gram1432_run32.bind (run row27686Orientation.signs 12 0x6094605490a36493a98396836492a3826372607276916481)) = box27686_23_gram1432_run64 := by decide +kernel

private theorem box27686_23_gram1432_run : box27686_23_gram1431_left.bind (run row27686Orientation.signs 76 0x6094605490a36493a98396836492a38263726072769164819671847182616451762186b996b896a561a596a3978398738273817363529671957187414231a6218621a9409740914061a587a392a390a3a9839783a2738273527381732173a07387a1a051a34150314031a6213270a94061a597a387a390a38493a983a27381732173a0735073a653765391436352a3715371437170313270) = box27686_23_gram1432_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x6094605490a36493a98396836492a38263726072769164819671847182616451762186b996b896a561a596a3978398738273817363529671957187414231a6218621a9409740914061a587a392a390a3a9839783a2738273527381732173a07387a1a051a34150314031a6213270a94061a597a387a390a38493a983a27381732173a0735073a653765391436352a3715371437170313270 box27686_23_gram1432_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x6094605490a36493a98396836492a38263726072769164819671847182616451762186b996b896a561a596a3978398738273817363529671957187414231a6218621a9409740914061a587a392a390a3a9839783a2738273 box27686_23_gram1432_run32_eq (box27686_23_gram1432_run64_eq))

def box27686_23_gram1432 : Tree 12 := .close 76 0x6094605490a36493a98396836492a38263726072769164819671847182616451762186b996b896a561a596a3978398738273817363529671957187414231a6218621a9409740914061a587a392a390a3a9839783a2738273527381732173a07387a1a051a34150314031a6213270a94061a597a387a390a38493a983a27381732173a0735073a653765391436352a3715371437170313270
private theorem box27686_23_gram1432_checked : box27686_23_gram1432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1431_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1432_run (by decide +kernel)

private def box27686_23_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1431_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598739671a621862176219740914061a5a27382738173217376924031a62192a03270974061a597a387a392a390a3a983a2732173a073a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1433_run0 : Option (Grid 12) := box27686_23_gram1433_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1433_run0_eq : (box27686_23_gram1431_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598739671a621862176219740914061a5a27382738173217376924031a62192a03270974061a597a387a392a390a3a983a2732173a073a65391436352a3715371437170313270)) = box27686_23_gram1433_run0 := by decide +kernel

private def box27686_23_gram1433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1433_run0.bind (run row27686Orientation.signs 8 0x862186b996b898b661a598739671a621))).map Grid.toRows)
private def box27686_23_gram1433_run32 : Option (Grid 12) := box27686_23_gram1433_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1433_run32_eq : (box27686_23_gram1433_run0.bind (run row27686Orientation.signs 8 0x862186b996b898b661a598739671a621)) = box27686_23_gram1433_run32 := by decide +kernel

private theorem box27686_23_gram1433_run : box27686_23_gram1431_right.bind (run row27686Orientation.signs 40 0x862186b996b898b661a598739671a621862176219740914061a5a27382738173217376924031a62192a03270974061a597a387a392a390a3a983a2732173a073a65391436352a3715371437170313270) = box27686_23_gram1433_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x862186b996b898b661a598739671a621862176219740914061a5a27382738173217376924031a62192a03270974061a597a387a392a390a3a983a2732173a073a65391436352a3715371437170313270 box27686_23_gram1433_run0_eq (box27686_23_gram1433_run32_eq)

def box27686_23_gram1433 : Tree 12 := .close 40 0x862186b996b898b661a598739671a621862176219740914061a5a27382738173217376924031a62192a03270974061a597a387a392a390a3a983a2732173a073a65391436352a3715371437170313270
private theorem box27686_23_gram1433_checked : box27686_23_gram1433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1431_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1433_run (by decide +kernel)

def box27686_23_gram1431 : Tree 12 := .split 20 0x632060525031a940984087a35273a0738073847154715371a34184a7a67587a387a175a1a471a341 3 7 (24760380722336) box27686_23_gram1432 box27686_23_gram1433
private theorem box27686_23_gram1431_checked : box27686_23_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1429_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1431_run box27686_23_gram1431_left_eq box27686_23_gram1431_right_eq box27686_23_gram1432_checked box27686_23_gram1433_checked

def box27686_23_gram1429 : Tree 12 := .split 17 0x849398408493984084308493807398314031327087a39143a471a371637143717031 1 10 (128517674419536) box27686_23_gram1430 box27686_23_gram1431
private theorem box27686_23_gram1429_checked : box27686_23_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1423_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1429_run box27686_23_gram1429_left_eq box27686_23_gram1429_right_eq box27686_23_gram1430_checked box27686_23_gram1431_checked

def box27686_23_gram1423 : Tree 12 := .split 0 0x0 1 7 (-82972851789727) box27686_23_gram1424 box27686_23_gram1429
private theorem box27686_23_gram1423_checked : box27686_23_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1422_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1423_run box27686_23_gram1423_left_eq box27686_23_gram1423_right_eq box27686_23_gram1424_checked box27686_23_gram1429_checked

private def box27686_23_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1422_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_23_gram1434_run0 : Option (Grid 12) := box27686_23_gram1434_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1434_run0_eq : (box27686_23_gram1422_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_23_gram1434_run0 := by decide +kernel

private theorem box27686_23_gram1434_run : box27686_23_gram1422_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_23_gram1434_run0 :=
  box27686_23_gram1434_run0_eq

private def box27686_23_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1434_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1434_left : Option (Grid 12) := box27686_23_gram1434_leftRows.map Grid.ofRows
private theorem box27686_23_gram1434_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1434_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1434_left := by decide +kernel

private def box27686_23_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1434_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1434_right : Option (Grid 12) := box27686_23_gram1434_rightRows.map Grid.ofRows
private theorem box27686_23_gram1434_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1434_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1434_right := by decide +kernel

private def box27686_23_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1434_left.bind (run row27686Orientation.signs 19 0x8493984084a78793849380739871974087a3a3415041403132709143a4715471437197317031))).map Grid.toRows)
private def box27686_23_gram1435_run0 : Option (Grid 12) := box27686_23_gram1435_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1435_run0_eq : (box27686_23_gram1434_left.bind (run row27686Orientation.signs 19 0x8493984084a78793849380739871974087a3a3415041403132709143a4715471437197317031)) = box27686_23_gram1435_run0 := by decide +kernel

private theorem box27686_23_gram1435_run : box27686_23_gram1434_left.bind (run row27686Orientation.signs 19 0x8493984084a78793849380739871974087a3a3415041403132709143a4715471437197317031) = box27686_23_gram1435_run0 :=
  box27686_23_gram1435_run0_eq

private def box27686_23_gram1435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1435_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1435_left : Option (Grid 12) := box27686_23_gram1435_leftRows.map Grid.ofRows
private theorem box27686_23_gram1435_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1435_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1435_left := by decide +kernel

private def box27686_23_gram1435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1435_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1435_right : Option (Grid 12) := box27686_23_gram1435_rightRows.map Grid.ofRows
private theorem box27686_23_gram1435_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1435_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1435_right := by decide +kernel

private def box27686_23_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1435_left.bind (run row27686Orientation.signs 15 0xa094a08490a3a493a98398738073a341a94084a787a3a073a471a371a051))).map Grid.toRows)
private def box27686_23_gram1436_run0 : Option (Grid 12) := box27686_23_gram1436_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1436_run0_eq : (box27686_23_gram1435_left.bind (run row27686Orientation.signs 15 0xa094a08490a3a493a98398738073a341a94084a787a3a073a471a371a051)) = box27686_23_gram1436_run0 := by decide +kernel

private theorem box27686_23_gram1436_run : box27686_23_gram1435_left.bind (run row27686Orientation.signs 15 0xa094a08490a3a493a98398738073a341a94084a787a3a073a471a371a051) = box27686_23_gram1436_run0 :=
  box27686_23_gram1436_run0_eq

def box27686_23_gram1436 : Tree 12 := .close 15 0xa094a08490a3a493a98398738073a341a94084a787a3a073a471a371a051
private theorem box27686_23_gram1436_checked : box27686_23_gram1436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1435_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1436_run (by decide +kernel)

private def box27686_23_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1435_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b7a852b6b265b2a3b573ba81b781874192a0b398b198917498a3b193819397838471a9409140b398b794917498a387a392a390a3978398735371a341a94087a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram1437_run0 : Option (Grid 12) := box27686_23_gram1437_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1437_run0_eq : (box27686_23_gram1435_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b7a852b6b265b2a3b573ba81b781874192a0b398b198917498a3b193819397838471a9409140b398b794917498a387a392a390a3978398735371a341a94087a3a983a2735273a07375a1a471a051a341)) = box27686_23_gram1437_run0 := by decide +kernel

private def box27686_23_gram1437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1437_run0.bind (run row27686Orientation.signs 14 0xb265b573b273b753b792b562b7a852b6b265b2a3b573ba81b7818741))).map Grid.toRows)
private def box27686_23_gram1437_run32 : Option (Grid 12) := box27686_23_gram1437_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1437_run32_eq : (box27686_23_gram1437_run0.bind (run row27686Orientation.signs 14 0xb265b573b273b753b792b562b7a852b6b265b2a3b573ba81b7818741)) = box27686_23_gram1437_run32 := by decide +kernel

private theorem box27686_23_gram1437_run : box27686_23_gram1435_right.bind (run row27686Orientation.signs 46 0xb265b573b273b753b792b562b7a852b6b265b2a3b573ba81b781874192a0b398b198917498a3b193819397838471a9409140b398b794917498a387a392a390a3978398735371a341a94087a3a983a2735273a07375a1a471a051a341) = box27686_23_gram1437_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb265b573b273b753b792b562b7a852b6b265b2a3b573ba81b781874192a0b398b198917498a3b193819397838471a9409140b398b794917498a387a392a390a3978398735371a341a94087a3a983a2735273a07375a1a471a051a341 box27686_23_gram1437_run0_eq (box27686_23_gram1437_run32_eq)

def box27686_23_gram1437 : Tree 12 := .close 46 0xb265b573b273b753b792b562b7a852b6b265b2a3b573ba81b781874192a0b398b198917498a3b193819397838471a9409140b398b794917498a387a392a390a3978398735371a341a94087a3a983a2735273a07375a1a471a051a341
private theorem box27686_23_gram1437_checked : box27686_23_gram1437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1435_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1437_run (by decide +kernel)

def box27686_23_gram1435 : Tree 12 := .split 19 0x8493984084a78793849380739871974087a3a3415041403132709143a4715471437197317031 1 10 (128517674419536) box27686_23_gram1436 box27686_23_gram1437
private theorem box27686_23_gram1435_checked : box27686_23_gram1435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1434_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1435_run box27686_23_gram1435_left_eq box27686_23_gram1435_right_eq box27686_23_gram1436_checked box27686_23_gram1437_checked

private def box27686_23_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1434_right.bind (run row27686Orientation.signs 7 0x9740973140319143a47143717031))).map Grid.toRows)
private def box27686_23_gram1438_run0 : Option (Grid 12) := box27686_23_gram1438_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1438_run0_eq : (box27686_23_gram1434_right.bind (run row27686Orientation.signs 7 0x9740973140319143a47143717031)) = box27686_23_gram1438_run0 := by decide +kernel

private theorem box27686_23_gram1438_run : box27686_23_gram1434_right.bind (run row27686Orientation.signs 7 0x9740973140319143a47143717031) = box27686_23_gram1438_run0 :=
  box27686_23_gram1438_run0_eq

private def box27686_23_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1438_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1438_left : Option (Grid 12) := box27686_23_gram1438_leftRows.map Grid.ofRows
private theorem box27686_23_gram1438_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1438_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1438_left := by decide +kernel

private def box27686_23_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1438_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1438_right : Option (Grid 12) := box27686_23_gram1438_rightRows.map Grid.ofRows
private theorem box27686_23_gram1438_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1438_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1438_right := by decide +kernel

private def box27686_23_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1438_left.bind (run row27686Orientation.signs 32 0xb562b532b281b3a852b6b175b265b184b2a3b573b792ba3252b6b265b2a3b573b792ba32b398b26598a392a39783b573a27382735273217387a184a1b781874192a03270a9409740b398b19898a390a3b1938193a0738471a05170515031a9409140b398b794917498a390a38493a98397839873a07398715371a3415041a94087a3a07375a1a471a371a341))).map Grid.toRows)
private def box27686_23_gram1439_run0 : Option (Grid 12) := box27686_23_gram1439_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1439_run0_eq : (box27686_23_gram1438_left.bind (run row27686Orientation.signs 32 0xb562b532b281b3a852b6b175b265b184b2a3b573b792ba3252b6b265b2a3b573b792ba32b398b26598a392a39783b573a27382735273217387a184a1b781874192a03270a9409740b398b19898a390a3b1938193a0738471a05170515031a9409140b398b794917498a390a38493a98397839873a07398715371a3415041a94087a3a07375a1a471a371a341)) = box27686_23_gram1439_run0 := by decide +kernel

private def box27686_23_gram1439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1439_run0.bind (run row27686Orientation.signs 32 0xb562b532b281b3a852b6b175b265b184b2a3b573b792ba3252b6b265b2a3b573b792ba32b398b26598a392a39783b573a27382735273217387a184a1b781874192a03270a9409740b398b198))).map Grid.toRows)
private def box27686_23_gram1439_run32 : Option (Grid 12) := box27686_23_gram1439_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1439_run32_eq : (box27686_23_gram1439_run0.bind (run row27686Orientation.signs 32 0xb562b532b281b3a852b6b175b265b184b2a3b573b792ba3252b6b265b2a3b573b792ba32b398b26598a392a39783b573a27382735273217387a184a1b781874192a03270a9409740b398b198)) = box27686_23_gram1439_run32 := by decide +kernel

private def box27686_23_gram1439_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1439_run32.bind (run row27686Orientation.signs 6 0xb562b532b281b3a852b6b175))).map Grid.toRows)
private def box27686_23_gram1439_run64 : Option (Grid 12) := box27686_23_gram1439_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1439_run64_eq : (box27686_23_gram1439_run32.bind (run row27686Orientation.signs 6 0xb562b532b281b3a852b6b175)) = box27686_23_gram1439_run64 := by decide +kernel

private theorem box27686_23_gram1439_run : box27686_23_gram1438_left.bind (run row27686Orientation.signs 70 0xb562b532b281b3a852b6b175b265b184b2a3b573b792ba3252b6b265b2a3b573b792ba32b398b26598a392a39783b573a27382735273217387a184a1b781874192a03270a9409740b398b19898a390a3b1938193a0738471a05170515031a9409140b398b794917498a390a38493a98397839873a07398715371a3415041a94087a3a07375a1a471a371a341) = box27686_23_gram1439_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb562b532b281b3a852b6b175b265b184b2a3b573b792ba3252b6b265b2a3b573b792ba32b398b26598a392a39783b573a27382735273217387a184a1b781874192a03270a9409740b398b19898a390a3b1938193a0738471a05170515031a9409140b398b794917498a390a38493a98397839873a07398715371a3415041a94087a3a07375a1a471a371a341 box27686_23_gram1439_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb562b532b281b3a852b6b175b265b184b2a3b573b792ba3252b6b265b2a3b573b792ba32b398b26598a392a39783b573a27382735273217387a184a1b781874192a03270a9409740b398b198 box27686_23_gram1439_run32_eq (box27686_23_gram1439_run64_eq))

def box27686_23_gram1439 : Tree 12 := .close 70 0xb562b532b281b3a852b6b175b265b184b2a3b573b792ba3252b6b265b2a3b573b792ba32b398b26598a392a39783b573a27382735273217387a184a1b781874192a03270a9409740b398b19898a390a3b1938193a0738471a05170515031a9409140b398b794917498a390a38493a98397839873a07398715371a3415041a94087a3a07375a1a471a371a341
private theorem box27686_23_gram1439_checked : box27686_23_gram1439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1438_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1439_run (by decide +kernel)

private def box27686_23_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1438_right.bind (run row27686Orientation.signs 14 0x87a384938471a341a940984084a787a380a3a07387a175a1a471a341))).map Grid.toRows)
private def box27686_23_gram1440_run0 : Option (Grid 12) := box27686_23_gram1440_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1440_run0_eq : (box27686_23_gram1438_right.bind (run row27686Orientation.signs 14 0x87a384938471a341a940984084a787a380a3a07387a175a1a471a341)) = box27686_23_gram1440_run0 := by decide +kernel

private theorem box27686_23_gram1440_run : box27686_23_gram1438_right.bind (run row27686Orientation.signs 14 0x87a384938471a341a940984084a787a380a3a07387a175a1a471a341) = box27686_23_gram1440_run0 :=
  box27686_23_gram1440_run0_eq

private def box27686_23_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1440_run0 0 0 3 7 (36596557064230) false).map Grid.toRows)
private def box27686_23_gram1440_left : Option (Grid 12) := box27686_23_gram1440_leftRows.map Grid.ofRows
private theorem box27686_23_gram1440_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1440_run0 0 0 3 7 (36596557064230) false = box27686_23_gram1440_left := by decide +kernel

private def box27686_23_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1440_run0 0 0 3 7 (36596557064230) true).map Grid.toRows)
private def box27686_23_gram1440_right : Option (Grid 12) := box27686_23_gram1440_rightRows.map Grid.ofRows
private theorem box27686_23_gram1440_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1440_run0 0 0 3 7 (36596557064230) true = box27686_23_gram1440_right := by decide +kernel

private def box27686_23_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1440_left.bind (run row27686Orientation.signs 32 0x608280726072769160818261862186b996b896a561a58193987382738073967195718741a6218621a9409740914061a587a390a38193a98397839873a27382732173a073a653769263528741a341403192a03270a9409740914097a387a392a390a38493a983a2735273a073914363728471a37153714371703132709840))).map Grid.toRows)
private def box27686_23_gram1441_run0 : Option (Grid 12) := box27686_23_gram1441_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1441_run0_eq : (box27686_23_gram1440_left.bind (run row27686Orientation.signs 32 0x608280726072769160818261862186b996b896a561a58193987382738073967195718741a6218621a9409740914061a587a390a38193a98397839873a27382732173a073a653769263528741a341403192a03270a9409740914097a387a392a390a38493a983a2735273a073914363728471a37153714371703132709840)) = box27686_23_gram1441_run0 := by decide +kernel

private def box27686_23_gram1441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1441_run0.bind (run row27686Orientation.signs 31 0x608280726072769160818261862186b996b896a561a58193987382738073967195718741a6218621a9409740914061a587a390a38193a98397839873a273))).map Grid.toRows)
private def box27686_23_gram1441_run32 : Option (Grid 12) := box27686_23_gram1441_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1441_run32_eq : (box27686_23_gram1441_run0.bind (run row27686Orientation.signs 31 0x608280726072769160818261862186b996b896a561a58193987382738073967195718741a6218621a9409740914061a587a390a38193a98397839873a273)) = box27686_23_gram1441_run32 := by decide +kernel

private theorem box27686_23_gram1441_run : box27686_23_gram1440_left.bind (run row27686Orientation.signs 63 0x608280726072769160818261862186b996b896a561a58193987382738073967195718741a6218621a9409740914061a587a390a38193a98397839873a27382732173a073a653769263528741a341403192a03270a9409740914097a387a392a390a38493a983a2735273a073914363728471a37153714371703132709840) = box27686_23_gram1441_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x608280726072769160818261862186b996b896a561a58193987382738073967195718741a6218621a9409740914061a587a390a38193a98397839873a27382732173a073a653769263528741a341403192a03270a9409740914097a387a392a390a38493a983a2735273a073914363728471a37153714371703132709840 box27686_23_gram1441_run0_eq (box27686_23_gram1441_run32_eq)

def box27686_23_gram1441 : Tree 12 := .close 63 0x608280726072769160818261862186b996b896a561a58193987382738073967195718741a6218621a9409740914061a587a390a38193a98397839873a27382732173a073a653769263528741a341403192a03270a9409740914097a387a392a390a38493a983a2735273a073914363728471a37153714371703132709840
private theorem box27686_23_gram1441_checked : box27686_23_gram1441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1440_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1441_run (by decide +kernel)

private def box27686_23_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1440_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b896a561a598a381939873807396719571a6218621a9409740914061a590a3819397839873a27382732173a65376926352403192a03270a9409740914097a387a392a390a3a983a2735273a07391436372a37153714371703132709840))).map Grid.toRows)
private def box27686_23_gram1442_run0 : Option (Grid 12) := box27686_23_gram1442_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1442_run0_eq : (box27686_23_gram1440_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b896a561a598a381939873807396719571a6218621a9409740914061a590a3819397839873a27382732173a65376926352403192a03270a9409740914097a387a392a390a3a983a2735273a07391436372a37153714371703132709840)) = box27686_23_gram1442_run0 := by decide +kernel

private def box27686_23_gram1442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1442_run0.bind (run row27686Orientation.signs 23 0x608280726072768160818261862186b996b896a561a598a381939873807396719571a6218621a9409740914061a5))).map Grid.toRows)
private def box27686_23_gram1442_run32 : Option (Grid 12) := box27686_23_gram1442_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1442_run32_eq : (box27686_23_gram1442_run0.bind (run row27686Orientation.signs 23 0x608280726072768160818261862186b996b896a561a598a381939873807396719571a6218621a9409740914061a5)) = box27686_23_gram1442_run32 := by decide +kernel

private theorem box27686_23_gram1442_run : box27686_23_gram1440_right.bind (run row27686Orientation.signs 55 0x608280726072768160818261862186b996b896a561a598a381939873807396719571a6218621a9409740914061a590a3819397839873a27382732173a65376926352403192a03270a9409740914097a387a392a390a3a983a2735273a07391436372a37153714371703132709840) = box27686_23_gram1442_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x608280726072768160818261862186b996b896a561a598a381939873807396719571a6218621a9409740914061a590a3819397839873a27382732173a65376926352403192a03270a9409740914097a387a392a390a3a983a2735273a07391436372a37153714371703132709840 box27686_23_gram1442_run0_eq (box27686_23_gram1442_run32_eq)

def box27686_23_gram1442 : Tree 12 := .close 55 0x608280726072768160818261862186b996b896a561a598a381939873807396719571a6218621a9409740914061a590a3819397839873a27382732173a65376926352403192a03270a9409740914097a387a392a390a3a983a2735273a07391436372a37153714371703132709840
private theorem box27686_23_gram1442_checked : box27686_23_gram1442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1440_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1442_run (by decide +kernel)

def box27686_23_gram1440 : Tree 12 := .split 14 0x87a384938471a341a940984084a787a380a3a07387a175a1a471a341 3 7 (36596557064230) box27686_23_gram1441 box27686_23_gram1442
private theorem box27686_23_gram1440_checked : box27686_23_gram1440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1438_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1440_run box27686_23_gram1440_left_eq box27686_23_gram1440_right_eq box27686_23_gram1441_checked box27686_23_gram1442_checked

def box27686_23_gram1438 : Tree 12 := .split 7 0x9740973140319143a47143717031 1 10 (128517674419536) box27686_23_gram1439 box27686_23_gram1440
private theorem box27686_23_gram1438_checked : box27686_23_gram1438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1434_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1438_run box27686_23_gram1438_left_eq box27686_23_gram1438_right_eq box27686_23_gram1439_checked box27686_23_gram1440_checked

def box27686_23_gram1434 : Tree 12 := .split 2 0x91434371 1 7 (-82972851789727) box27686_23_gram1435 box27686_23_gram1438
private theorem box27686_23_gram1434_checked : box27686_23_gram1434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1422_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1434_run box27686_23_gram1434_left_eq box27686_23_gram1434_right_eq box27686_23_gram1435_checked box27686_23_gram1438_checked

def box27686_23_gram1422 : Tree 12 := .split 3 0x954154a1a941 3 7 (30678468893283) box27686_23_gram1423 box27686_23_gram1434
theorem box27686_23_gram1422_checked : box27686_23_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1421_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1422_run box27686_23_gram1422_left_eq box27686_23_gram1422_right_eq box27686_23_gram1423_checked box27686_23_gram1434_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
