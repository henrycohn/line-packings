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
private def box27686_20_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram474_right.bind (run row27686Orientation.signs 5 0x87a3a341403191434371))).map Grid.toRows)
private def box27686_20_gram490_run0 : Option (Grid 12) := box27686_20_gram490_run0Rows.map Grid.ofRows
private theorem box27686_20_gram490_run0_eq : (box27686_20_gram474_right.bind (run row27686Orientation.signs 5 0x87a3a341403191434371)) = box27686_20_gram490_run0 := by decide +kernel

private theorem box27686_20_gram490_run : box27686_20_gram474_right.bind (run row27686Orientation.signs 5 0x87a3a341403191434371) = box27686_20_gram490_run0 :=
  box27686_20_gram490_run0_eq

private def box27686_20_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram490_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram490_left : Option (Grid 12) := box27686_20_gram490_leftRows.map Grid.ofRows
private theorem box27686_20_gram490_left_eq : splitChild? row27686Orientation.signs box27686_20_gram490_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram490_left := by decide +kernel

private def box27686_20_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram490_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram490_right : Option (Grid 12) := box27686_20_gram490_rightRows.map Grid.ofRows
private theorem box27686_20_gram490_right_eq : splitChild? row27686Orientation.signs box27686_20_gram490_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram490_right := by decide +kernel

private def box27686_20_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram490_left.bind (run row27686Orientation.signs 20 0x879398409740847184a787a387938493a3414031327097409810807350739143a471437197417031))).map Grid.toRows)
private def box27686_20_gram491_run0 : Option (Grid 12) := box27686_20_gram491_run0Rows.map Grid.ofRows
private theorem box27686_20_gram491_run0_eq : (box27686_20_gram490_left.bind (run row27686Orientation.signs 20 0x879398409740847184a787a387938493a3414031327097409810807350739143a471437197417031)) = box27686_20_gram491_run0 := by decide +kernel

private theorem box27686_20_gram491_run : box27686_20_gram490_left.bind (run row27686Orientation.signs 20 0x879398409740847184a787a387938493a3414031327097409810807350739143a471437197417031) = box27686_20_gram491_run0 :=
  box27686_20_gram491_run0_eq

private def box27686_20_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram491_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram491_left : Option (Grid 12) := box27686_20_gram491_leftRows.map Grid.ofRows
private theorem box27686_20_gram491_left_eq : splitChild? row27686Orientation.signs box27686_20_gram491_run0 0 0 1 10 (150397822255976) false = box27686_20_gram491_left := by decide +kernel

private def box27686_20_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram491_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram491_right : Option (Grid 12) := box27686_20_gram491_rightRows.map Grid.ofRows
private theorem box27686_20_gram491_right_eq : splitChild? row27686Orientation.signs box27686_20_gram491_run0 0 0 1 10 (150397822255976) true = box27686_20_gram491_right := by decide +kernel

private def box27686_20_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram491_left.bind (run row27686Orientation.signs 27 0x735252b6b2a3ba83b573b3a9b398b7839873a940b398b79497a387a390a3a9839873a27352735371a341a940a07375a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram492_run0 : Option (Grid 12) := box27686_20_gram492_run0Rows.map Grid.ofRows
private theorem box27686_20_gram492_run0_eq : (box27686_20_gram491_left.bind (run row27686Orientation.signs 27 0x735252b6b2a3ba83b573b3a9b398b7839873a940b398b79497a387a390a3a9839873a27352735371a341a940a07375a1a471a051a341)) = box27686_20_gram492_run0 := by decide +kernel

private theorem box27686_20_gram492_run : box27686_20_gram491_left.bind (run row27686Orientation.signs 27 0x735252b6b2a3ba83b573b3a9b398b7839873a940b398b79497a387a390a3a9839873a27352735371a341a940a07375a1a471a051a341) = box27686_20_gram492_run0 :=
  box27686_20_gram492_run0_eq

def box27686_20_gram492 : Tree 12 := .close 27 0x735252b6b2a3ba83b573b3a9b398b7839873a940b398b79497a387a390a3a9839873a27352735371a341a940a07375a1a471a051a341
private theorem box27686_20_gram492_checked : box27686_20_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram491_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram492_run (by decide +kernel)

private def box27686_20_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram491_right.bind (run row27686Orientation.signs 7 0x5371a34187a375a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram493_run0 : Option (Grid 12) := box27686_20_gram493_run0Rows.map Grid.ofRows
private theorem box27686_20_gram493_run0_eq : (box27686_20_gram491_right.bind (run row27686Orientation.signs 7 0x5371a34187a375a1a471a051a341)) = box27686_20_gram493_run0 := by decide +kernel

private theorem box27686_20_gram493_run : box27686_20_gram491_right.bind (run row27686Orientation.signs 7 0x5371a34187a375a1a471a051a341) = box27686_20_gram493_run0 :=
  box27686_20_gram493_run0_eq

private def box27686_20_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram493_run0 0 0 3 7 (11647179544716) false).map Grid.toRows)
private def box27686_20_gram493_left : Option (Grid 12) := box27686_20_gram493_leftRows.map Grid.ofRows
private theorem box27686_20_gram493_left_eq : splitChild? row27686Orientation.signs box27686_20_gram493_run0 0 0 3 7 (11647179544716) false = box27686_20_gram493_left := by decide +kernel

private def box27686_20_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram493_run0 0 0 3 7 (11647179544716) true).map Grid.toRows)
private def box27686_20_gram493_right : Option (Grid 12) := box27686_20_gram493_rightRows.map Grid.ofRows
private theorem box27686_20_gram493_right_eq : splitChild? row27686Orientation.signs box27686_20_gram493_run0 0 0 3 7 (11647179544716) true = box27686_20_gram493_right := by decide +kernel

private def box27686_20_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram493_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b57382735273ba81b781a940b398b198b79487a375a38793b19397839873a273917381739073a341403132709740b39887a387939873a073907343717031))).map Grid.toRows)
private def box27686_20_gram494_run0 : Option (Grid 12) := box27686_20_gram494_run0Rows.map Grid.ofRows
private theorem box27686_20_gram494_run0_eq : (box27686_20_gram493_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b57382735273ba81b781a940b398b198b79487a375a38793b19397839873a273917381739073a341403132709740b39887a387939873a073907343717031)) = box27686_20_gram494_run0 := by decide +kernel

private def box27686_20_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram494_run0.bind (run row27686Orientation.signs 9 0xb253b562b352b532b3a9a9b8b2a852b6b265))).map Grid.toRows)
private def box27686_20_gram494_run32 : Option (Grid 12) := box27686_20_gram494_run32Rows.map Grid.ofRows
private theorem box27686_20_gram494_run32_eq : (box27686_20_gram494_run0.bind (run row27686Orientation.signs 9 0xb253b562b352b532b3a9a9b8b2a852b6b265)) = box27686_20_gram494_run32 := by decide +kernel

private theorem box27686_20_gram494_run : box27686_20_gram493_left.bind (run row27686Orientation.signs 41 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b57382735273ba81b781a940b398b198b79487a375a38793b19397839873a273917381739073a341403132709740b39887a387939873a073907343717031) = box27686_20_gram494_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b57382735273ba81b781a940b398b198b79487a375a38793b19397839873a273917381739073a341403132709740b39887a387939873a073907343717031 box27686_20_gram494_run0_eq (box27686_20_gram494_run32_eq)

def box27686_20_gram494 : Tree 12 := .close 41 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b57382735273ba81b781a940b398b198b79487a375a38793b19397839873a273917381739073a341403132709740b39887a387939873a073907343717031
private theorem box27686_20_gram494_checked : box27686_20_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram493_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram494_run (by decide +kernel)

private def box27686_20_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram493_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b7a8b398b198b2658793ba739873b573917381739740b7a8b39887a38793b193ba83b7839873a273527391739073a341403132709740b39887a3879398739073537143717031))).map Grid.toRows)
private def box27686_20_gram495_run0 : Option (Grid 12) := box27686_20_gram495_run0Rows.map Grid.ofRows
private theorem box27686_20_gram495_run0_eq : (box27686_20_gram493_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b7a8b398b198b2658793ba739873b573917381739740b7a8b39887a38793b193ba83b7839873a273527391739073a341403132709740b39887a3879398739073537143717031)) = box27686_20_gram495_run0 := by decide +kernel

private def box27686_20_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram495_run0.bind (run row27686Orientation.signs 9 0x52b6b2a3b573ba32b732b781b7a8b398b198))).map Grid.toRows)
private def box27686_20_gram495_run32 : Option (Grid 12) := box27686_20_gram495_run32Rows.map Grid.ofRows
private theorem box27686_20_gram495_run32_eq : (box27686_20_gram495_run0.bind (run row27686Orientation.signs 9 0x52b6b2a3b573ba32b732b781b7a8b398b198)) = box27686_20_gram495_run32 := by decide +kernel

private theorem box27686_20_gram495_run : box27686_20_gram493_right.bind (run row27686Orientation.signs 41 0x52b6b2a3b573ba32b732b781b7a8b398b198b2658793ba739873b573917381739740b7a8b39887a38793b193ba83b7839873a273527391739073a341403132709740b39887a3879398739073537143717031) = box27686_20_gram495_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b2a3b573ba32b732b781b7a8b398b198b2658793ba739873b573917381739740b7a8b39887a38793b193ba83b7839873a273527391739073a341403132709740b39887a3879398739073537143717031 box27686_20_gram495_run0_eq (box27686_20_gram495_run32_eq)

def box27686_20_gram495 : Tree 12 := .close 41 0x52b6b2a3b573ba32b732b781b7a8b398b198b2658793ba739873b573917381739740b7a8b39887a38793b193ba83b7839873a273527391739073a341403132709740b39887a3879398739073537143717031
private theorem box27686_20_gram495_checked : box27686_20_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram493_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram495_run (by decide +kernel)

def box27686_20_gram493 : Tree 12 := .split 7 0x5371a34187a375a1a471a051a341 3 7 (11647179544716) box27686_20_gram494 box27686_20_gram495
private theorem box27686_20_gram493_checked : box27686_20_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram491_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram493_run box27686_20_gram493_left_eq box27686_20_gram493_right_eq box27686_20_gram494_checked box27686_20_gram495_checked

def box27686_20_gram491 : Tree 12 := .split 20 0x879398409740847184a787a387938493a3414031327097409810807350739143a471437197417031 1 10 (150397822255976) box27686_20_gram492 box27686_20_gram493
private theorem box27686_20_gram491_checked : box27686_20_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram490_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram491_run box27686_20_gram491_left_eq box27686_20_gram491_right_eq box27686_20_gram492_checked box27686_20_gram493_checked

private def box27686_20_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram490_right.bind (run row27686Orientation.signs 16 0x98408073847184a78793849398719740914087a3a34197314031a47143717031))).map Grid.toRows)
private def box27686_20_gram496_run0 : Option (Grid 12) := box27686_20_gram496_run0Rows.map Grid.ofRows
private theorem box27686_20_gram496_run0_eq : (box27686_20_gram490_right.bind (run row27686Orientation.signs 16 0x98408073847184a78793849398719740914087a3a34197314031a47143717031)) = box27686_20_gram496_run0 := by decide +kernel

private theorem box27686_20_gram496_run : box27686_20_gram490_right.bind (run row27686Orientation.signs 16 0x98408073847184a78793849398719740914087a3a34197314031a47143717031) = box27686_20_gram496_run0 :=
  box27686_20_gram496_run0_eq

private def box27686_20_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram496_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram496_left : Option (Grid 12) := box27686_20_gram496_leftRows.map Grid.ofRows
private theorem box27686_20_gram496_left_eq : splitChild? row27686Orientation.signs box27686_20_gram496_run0 0 0 1 10 (150397822255976) false = box27686_20_gram496_left := by decide +kernel

private def box27686_20_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram496_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram496_right : Option (Grid 12) := box27686_20_gram496_rightRows.map Grid.ofRows
private theorem box27686_20_gram496_right_eq : splitChild? row27686Orientation.signs box27686_20_gram496_run0 0 0 1 10 (150397822255976) true = box27686_20_gram496_right := by decide +kernel

private def box27686_20_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram496_left.bind (run row27686Orientation.signs 5 0xa940a07375a1a471a341))).map Grid.toRows)
private def box27686_20_gram497_run0 : Option (Grid 12) := box27686_20_gram497_run0Rows.map Grid.ofRows
private theorem box27686_20_gram497_run0_eq : (box27686_20_gram496_left.bind (run row27686Orientation.signs 5 0xa940a07375a1a471a341)) = box27686_20_gram497_run0 := by decide +kernel

private theorem box27686_20_gram497_run : box27686_20_gram496_left.bind (run row27686Orientation.signs 5 0xa940a07375a1a471a341) = box27686_20_gram497_run0 :=
  box27686_20_gram497_run0_eq

private def box27686_20_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram497_run0 0 0 3 7 (11647179544716) false).map Grid.toRows)
private def box27686_20_gram497_left : Option (Grid 12) := box27686_20_gram497_leftRows.map Grid.ofRows
private theorem box27686_20_gram497_left_eq : splitChild? row27686Orientation.signs box27686_20_gram497_run0 0 0 3 7 (11647179544716) false = box27686_20_gram497_left := by decide +kernel

private def box27686_20_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram497_run0 0 0 3 7 (11647179544716) true).map Grid.toRows)
private def box27686_20_gram497_right : Option (Grid 12) := box27686_20_gram497_rightRows.map Grid.ofRows
private theorem box27686_20_gram497_right_eq : splitChild? row27686Orientation.signs box27686_20_gram497_run0 0 0 3 7 (11647179544716) true = box27686_20_gram497_right := by decide +kernel

private def box27686_20_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram497_left.bind (run row27686Orientation.signs 32 0xb5a8ba9898b685b69673b573ba32b7327632b2618621632186b963b996b8b7a8b19861a5b375b193b792ba329671a621862161a5b375b265b184b57382738173b7928571a621b39884a761a5b26587939873b57376929672a62192a0a9409740b398b79497a387a392a390a3a983b7839873a273527391732173a07363726152a341403132709740b39887a390a387938493a983987352732173a073a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram498_run0 : Option (Grid 12) := box27686_20_gram498_run0Rows.map Grid.ofRows
private theorem box27686_20_gram498_run0_eq : (box27686_20_gram497_left.bind (run row27686Orientation.signs 32 0xb5a8ba9898b685b69673b573ba32b7327632b2618621632186b963b996b8b7a8b19861a5b375b193b792ba329671a621862161a5b375b265b184b57382738173b7928571a621b39884a761a5b26587939873b57376929672a62192a0a9409740b398b79497a387a392a390a3a983b7839873a273527391732173a07363726152a341403132709740b39887a390a387938493a983987352732173a073a3715371437170313270)) = box27686_20_gram498_run0 := by decide +kernel

private def box27686_20_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram498_run0.bind (run row27686Orientation.signs 32 0xb5a8ba9898b685b69673b573ba32b7327632b2618621632186b963b996b8b7a8b19861a5b375b193b792ba329671a621862161a5b375b265b184b57382738173b7928571a621b39884a761a5b26587939873b57376929672a62192a0a9409740b398b79497a3))).map Grid.toRows)
private def box27686_20_gram498_run32 : Option (Grid 12) := box27686_20_gram498_run32Rows.map Grid.ofRows
private theorem box27686_20_gram498_run32_eq : (box27686_20_gram498_run0.bind (run row27686Orientation.signs 32 0xb5a8ba9898b685b69673b573ba32b7327632b2618621632186b963b996b8b7a8b19861a5b375b193b792ba329671a621862161a5b375b265b184b57382738173b7928571a621b39884a761a5b26587939873b57376929672a62192a0a9409740b398b79497a3)) = box27686_20_gram498_run32 := by decide +kernel

private def box27686_20_gram498_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram498_run32.bind (run row27686Orientation.signs 19 0xb5a8ba9898b685b69673b573ba32b7327632b2618621632186b963b996b8b7a8b19861a5b375))).map Grid.toRows)
private def box27686_20_gram498_run64 : Option (Grid 12) := box27686_20_gram498_run64Rows.map Grid.ofRows
private theorem box27686_20_gram498_run64_eq : (box27686_20_gram498_run32.bind (run row27686Orientation.signs 19 0xb5a8ba9898b685b69673b573ba32b7327632b2618621632186b963b996b8b7a8b19861a5b375)) = box27686_20_gram498_run64 := by decide +kernel

private theorem box27686_20_gram498_run : box27686_20_gram497_left.bind (run row27686Orientation.signs 83 0xb5a8ba9898b685b69673b573ba32b7327632b2618621632186b963b996b8b7a8b19861a5b375b193b792ba329671a621862161a5b375b265b184b57382738173b7928571a621b39884a761a5b26587939873b57376929672a62192a0a9409740b398b79497a387a392a390a3a983b7839873a273527391732173a07363726152a341403132709740b39887a390a387938493a983987352732173a073a3715371437170313270) = box27686_20_gram498_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb5a8ba9898b685b69673b573ba32b7327632b2618621632186b963b996b8b7a8b19861a5b375b193b792ba329671a621862161a5b375b265b184b57382738173b7928571a621b39884a761a5b26587939873b57376929672a62192a0a9409740b398b79497a387a392a390a3a983b7839873a273527391732173a07363726152a341403132709740b39887a390a387938493a983987352732173a073a3715371437170313270 box27686_20_gram498_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb5a8ba9898b685b69673b573ba32b7327632b2618621632186b963b996b8b7a8b19861a5b375b193b792ba329671a621862161a5b375b265b184b57382738173b7928571a621b39884a761a5b26587939873b57376929672a62192a0a9409740b398b79497a3 box27686_20_gram498_run32_eq (box27686_20_gram498_run64_eq))

def box27686_20_gram498 : Tree 12 := .close 83 0xb5a8ba9898b685b69673b573ba32b7327632b2618621632186b963b996b8b7a8b19861a5b375b193b792ba329671a621862161a5b375b265b184b57382738173b7928571a621b39884a761a5b26587939873b57376929672a62192a0a9409740b398b79497a387a392a390a3a983b7839873a273527391732173a07363726152a341403132709740b39887a390a387938493a983987352732173a073a3715371437170313270
private theorem box27686_20_gram498_checked : box27686_20_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram497_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram498_run (by decide +kernel)

private def box27686_20_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram497_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265b573ba92b792ba32b265b5738273b3988793b783987392a0a9409740b398b79497a387a392a390a38793a9839873a27352732173a073a34140313270a940974087a390a3a983a073a371537143717031))).map Grid.toRows)
private def box27686_20_gram499_run0 : Option (Grid 12) := box27686_20_gram499_run0Rows.map Grid.ofRows
private theorem box27686_20_gram499_run0_eq : (box27686_20_gram497_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265b573ba92b792ba32b265b5738273b3988793b783987392a0a9409740b398b79497a387a392a390a38793a9839873a27352732173a073a34140313270a940974087a390a3a983a073a371537143717031)) = box27686_20_gram499_run0 := by decide +kernel

private def box27686_20_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram499_run0.bind (run row27686Orientation.signs 15 0xa15252b6b573b732b7a8b2a8b265b573ba92b792ba32b265b5738273b398))).map Grid.toRows)
private def box27686_20_gram499_run32 : Option (Grid 12) := box27686_20_gram499_run32Rows.map Grid.ofRows
private theorem box27686_20_gram499_run32_eq : (box27686_20_gram499_run0.bind (run row27686Orientation.signs 15 0xa15252b6b573b732b7a8b2a8b265b573ba92b792ba32b265b5738273b398)) = box27686_20_gram499_run32 := by decide +kernel

private theorem box27686_20_gram499_run : box27686_20_gram497_right.bind (run row27686Orientation.signs 47 0xa15252b6b573b732b7a8b2a8b265b573ba92b792ba32b265b5738273b3988793b783987392a0a9409740b398b79497a387a392a390a38793a9839873a27352732173a073a34140313270a940974087a390a3a983a073a371537143717031) = box27686_20_gram499_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa15252b6b573b732b7a8b2a8b265b573ba92b792ba32b265b5738273b3988793b783987392a0a9409740b398b79497a387a392a390a38793a9839873a27352732173a073a34140313270a940974087a390a3a983a073a371537143717031 box27686_20_gram499_run0_eq (box27686_20_gram499_run32_eq)

def box27686_20_gram499 : Tree 12 := .close 47 0xa15252b6b573b732b7a8b2a8b265b573ba92b792ba32b265b5738273b3988793b783987392a0a9409740b398b79497a387a392a390a38793a9839873a27352732173a073a34140313270a940974087a390a3a983a073a371537143717031
private theorem box27686_20_gram499_checked : box27686_20_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram497_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram499_run (by decide +kernel)

def box27686_20_gram497 : Tree 12 := .split 5 0xa940a07375a1a471a341 3 7 (11647179544716) box27686_20_gram498 box27686_20_gram499
private theorem box27686_20_gram497_checked : box27686_20_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram496_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram497_run box27686_20_gram497_left_eq box27686_20_gram497_right_eq box27686_20_gram498_checked box27686_20_gram499_checked

private def box27686_20_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram496_right.bind (run row27686Orientation.signs 3 0x75a1a471a341))).map Grid.toRows)
private def box27686_20_gram500_run0 : Option (Grid 12) := box27686_20_gram500_run0Rows.map Grid.ofRows
private theorem box27686_20_gram500_run0_eq : (box27686_20_gram496_right.bind (run row27686Orientation.signs 3 0x75a1a471a341)) = box27686_20_gram500_run0 := by decide +kernel

private theorem box27686_20_gram500_run : box27686_20_gram496_right.bind (run row27686Orientation.signs 3 0x75a1a471a341) = box27686_20_gram500_run0 :=
  box27686_20_gram500_run0_eq

private def box27686_20_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram500_run0 0 0 3 7 (11647179544716) false).map Grid.toRows)
private def box27686_20_gram500_left : Option (Grid 12) := box27686_20_gram500_leftRows.map Grid.ofRows
private theorem box27686_20_gram500_left_eq : splitChild? row27686Orientation.signs box27686_20_gram500_run0 0 0 3 7 (11647179544716) false = box27686_20_gram500_left := by decide +kernel

private def box27686_20_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram500_run0 0 0 3 7 (11647179544716) true).map Grid.toRows)
private def box27686_20_gram500_right : Option (Grid 12) := box27686_20_gram500_rightRows.map Grid.ofRows
private theorem box27686_20_gram500_right_eq : splitChild? row27686Orientation.signs box27686_20_gram500_run0 0 0 3 7 (11647179544716) true = box27686_20_gram500_right := by decide +kernel

private def box27686_20_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram500_left.bind (run row27686Orientation.signs 32 0x63a9a9b896b898b6a67596737692ba32769196718621632186b996b861a5b265b5739671a621862192a0b39861a5a675b79492a3b7839873827391738173a65376536352a94097409140b39887a375a390a387939873a27352732173a07363725371a34140313270a940974087a375a3a073537143717031))).map Grid.toRows)
private def box27686_20_gram501_run0 : Option (Grid 12) := box27686_20_gram501_run0Rows.map Grid.ofRows
private theorem box27686_20_gram501_run0_eq : (box27686_20_gram500_left.bind (run row27686Orientation.signs 32 0x63a9a9b896b898b6a67596737692ba32769196718621632186b996b861a5b265b5739671a621862192a0b39861a5a675b79492a3b7839873827391738173a65376536352a94097409140b39887a375a390a387939873a27352732173a07363725371a34140313270a940974087a375a3a073537143717031)) = box27686_20_gram501_run0 := by decide +kernel

private def box27686_20_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram501_run0.bind (run row27686Orientation.signs 28 0x63a9a9b896b898b6a67596737692ba32769196718621632186b996b861a5b265b5739671a621862192a0b39861a5a675b79492a3b7839873))).map Grid.toRows)
private def box27686_20_gram501_run32 : Option (Grid 12) := box27686_20_gram501_run32Rows.map Grid.ofRows
private theorem box27686_20_gram501_run32_eq : (box27686_20_gram501_run0.bind (run row27686Orientation.signs 28 0x63a9a9b896b898b6a67596737692ba32769196718621632186b996b861a5b265b5739671a621862192a0b39861a5a675b79492a3b7839873)) = box27686_20_gram501_run32 := by decide +kernel

private theorem box27686_20_gram501_run : box27686_20_gram500_left.bind (run row27686Orientation.signs 60 0x63a9a9b896b898b6a67596737692ba32769196718621632186b996b861a5b265b5739671a621862192a0b39861a5a675b79492a3b7839873827391738173a65376536352a94097409140b39887a375a390a387939873a27352732173a07363725371a34140313270a940974087a375a3a073537143717031) = box27686_20_gram501_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x63a9a9b896b898b6a67596737692ba32769196718621632186b996b861a5b265b5739671a621862192a0b39861a5a675b79492a3b7839873827391738173a65376536352a94097409140b39887a375a390a387939873a27352732173a07363725371a34140313270a940974087a375a3a073537143717031 box27686_20_gram501_run0_eq (box27686_20_gram501_run32_eq)

def box27686_20_gram501 : Tree 12 := .close 60 0x63a9a9b896b898b6a67596737692ba32769196718621632186b996b861a5b265b5739671a621862192a0b39861a5a675b79492a3b7839873827391738173a65376536352a94097409140b39887a375a390a387939873a27352732173a07363725371a34140313270a940974087a375a3a073537143717031
private theorem box27686_20_gram501_checked : box27686_20_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram500_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram501_run (by decide +kernel)

private def box27686_20_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram500_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598739671a6218621762161a582739173817376a2a6219740914061a590a38793a6536352a9409740a67587a390a3a27352732173a0736372a34140313270a94075a3a073537143717031))).map Grid.toRows)
private def box27686_20_gram502_run0 : Option (Grid 12) := box27686_20_gram502_run0Rows.map Grid.ofRows
private theorem box27686_20_gram502_run0_eq : (box27686_20_gram500_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598739671a6218621762161a582739173817376a2a6219740914061a590a38793a6536352a9409740a67587a390a3a27352732173a0736372a34140313270a94075a3a073537143717031)) = box27686_20_gram502_run0 := by decide +kernel

private def box27686_20_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram502_run0.bind (run row27686Orientation.signs 10 0x862186b996b898b661a598739671a62186217621))).map Grid.toRows)
private def box27686_20_gram502_run32 : Option (Grid 12) := box27686_20_gram502_run32Rows.map Grid.ofRows
private theorem box27686_20_gram502_run32_eq : (box27686_20_gram502_run0.bind (run row27686Orientation.signs 10 0x862186b996b898b661a598739671a62186217621)) = box27686_20_gram502_run32 := by decide +kernel

private theorem box27686_20_gram502_run : box27686_20_gram500_right.bind (run row27686Orientation.signs 42 0x862186b996b898b661a598739671a6218621762161a582739173817376a2a6219740914061a590a38793a6536352a9409740a67587a390a3a27352732173a0736372a34140313270a94075a3a073537143717031) = box27686_20_gram502_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x862186b996b898b661a598739671a6218621762161a582739173817376a2a6219740914061a590a38793a6536352a9409740a67587a390a3a27352732173a0736372a34140313270a94075a3a073537143717031 box27686_20_gram502_run0_eq (box27686_20_gram502_run32_eq)

def box27686_20_gram502 : Tree 12 := .close 42 0x862186b996b898b661a598739671a6218621762161a582739173817376a2a6219740914061a590a38793a6536352a9409740a67587a390a3a27352732173a0736372a34140313270a94075a3a073537143717031
private theorem box27686_20_gram502_checked : box27686_20_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram500_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram502_run (by decide +kernel)

def box27686_20_gram500 : Tree 12 := .split 3 0x75a1a471a341 3 7 (11647179544716) box27686_20_gram501 box27686_20_gram502
private theorem box27686_20_gram500_checked : box27686_20_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram496_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram500_run box27686_20_gram500_left_eq box27686_20_gram500_right_eq box27686_20_gram501_checked box27686_20_gram502_checked

def box27686_20_gram496 : Tree 12 := .split 16 0x98408073847184a78793849398719740914087a3a34197314031a47143717031 1 10 (150397822255976) box27686_20_gram497 box27686_20_gram500
private theorem box27686_20_gram496_checked : box27686_20_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram490_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram496_run box27686_20_gram496_left_eq box27686_20_gram496_right_eq box27686_20_gram497_checked box27686_20_gram500_checked

def box27686_20_gram490 : Tree 12 := .split 5 0x87a3a341403191434371 1 7 (-104582511931713) box27686_20_gram491 box27686_20_gram496
theorem box27686_20_gram490_checked : box27686_20_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram474_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram490_run box27686_20_gram490_left_eq box27686_20_gram490_right_eq box27686_20_gram491_checked box27686_20_gram496_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
