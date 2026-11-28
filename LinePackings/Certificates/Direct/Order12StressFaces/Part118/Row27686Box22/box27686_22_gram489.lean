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
private theorem box27686_22_gram489_run : box27686_22_gram479_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram479_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram479_right

private def box27686_22_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram479_right 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram489_left : Option (Grid 12) := box27686_22_gram489_leftRows.map Grid.ofRows
private theorem box27686_22_gram489_left_eq : splitChild? row27686Orientation.signs box27686_22_gram479_right 0 0 1 10 (150992513048507) false = box27686_22_gram489_left := by decide +kernel

private def box27686_22_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram479_right 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram489_right : Option (Grid 12) := box27686_22_gram489_rightRows.map Grid.ofRows
private theorem box27686_22_gram489_right_eq : splitChild? row27686Orientation.signs box27686_22_gram479_right 0 0 1 10 (150992513048507) true = box27686_22_gram489_right := by decide +kernel

private def box27686_22_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram489_left.bind (run row27686Orientation.signs 5 0x84a787a3a34187a1a471))).map Grid.toRows)
private def box27686_22_gram490_run0 : Option (Grid 12) := box27686_22_gram490_run0Rows.map Grid.ofRows
private theorem box27686_22_gram490_run0_eq : (box27686_22_gram489_left.bind (run row27686Orientation.signs 5 0x84a787a3a34187a1a471)) = box27686_22_gram490_run0 := by decide +kernel

private theorem box27686_22_gram490_run : box27686_22_gram489_left.bind (run row27686Orientation.signs 5 0x84a787a3a34187a1a471) = box27686_22_gram490_run0 :=
  box27686_22_gram490_run0_eq

private def box27686_22_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram490_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram490_left : Option (Grid 12) := box27686_22_gram490_leftRows.map Grid.ofRows
private theorem box27686_22_gram490_left_eq : splitChild? row27686Orientation.signs box27686_22_gram490_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram490_left := by decide +kernel

private def box27686_22_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram490_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram490_right : Option (Grid 12) := box27686_22_gram490_rightRows.map Grid.ofRows
private theorem box27686_22_gram490_right_eq : splitChild? row27686Orientation.signs box27686_22_gram490_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram490_right := by decide +kernel

private def box27686_22_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram490_left.bind (run row27686Orientation.signs 13 0x9840974080a384938073a041403175a1a4718471437197417031))).map Grid.toRows)
private def box27686_22_gram491_run0 : Option (Grid 12) := box27686_22_gram491_run0Rows.map Grid.ofRows
private theorem box27686_22_gram491_run0_eq : (box27686_22_gram490_left.bind (run row27686Orientation.signs 13 0x9840974080a384938073a041403175a1a4718471437197417031)) = box27686_22_gram491_run0 := by decide +kernel

private theorem box27686_22_gram491_run : box27686_22_gram490_left.bind (run row27686Orientation.signs 13 0x9840974080a384938073a041403175a1a4718471437197417031) = box27686_22_gram491_run0 :=
  box27686_22_gram491_run0_eq

private def box27686_22_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram491_run0 0 0 3 7 (-11204271029347) false).map Grid.toRows)
private def box27686_22_gram491_left : Option (Grid 12) := box27686_22_gram491_leftRows.map Grid.ofRows
private theorem box27686_22_gram491_left_eq : splitChild? row27686Orientation.signs box27686_22_gram491_run0 0 0 3 7 (-11204271029347) false = box27686_22_gram491_left := by decide +kernel

private def box27686_22_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram491_run0 0 0 3 7 (-11204271029347) true).map Grid.toRows)
private def box27686_22_gram491_right : Option (Grid 12) := box27686_22_gram491_rightRows.map Grid.ofRows
private theorem box27686_22_gram491_right_eq : splitChild? row27686Orientation.signs box27686_22_gram491_run0 0 0 3 7 (-11204271029347) true = box27686_22_gram491_right := by decide +kernel

private def box27686_22_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram491_left.bind (run row27686Orientation.signs 30 0x52b6b573b273b732b7a8b375b265b573ba81b781b198b375b193b783b398b7948793978398735273917381733270974087a387939073a37153717031))).map Grid.toRows)
private def box27686_22_gram492_run0 : Option (Grid 12) := box27686_22_gram492_run0Rows.map Grid.ofRows
private theorem box27686_22_gram492_run0_eq : (box27686_22_gram491_left.bind (run row27686Orientation.signs 30 0x52b6b573b273b732b7a8b375b265b573ba81b781b198b375b193b783b398b7948793978398735273917381733270974087a387939073a37153717031)) = box27686_22_gram492_run0 := by decide +kernel

private theorem box27686_22_gram492_run : box27686_22_gram491_left.bind (run row27686Orientation.signs 30 0x52b6b573b273b732b7a8b375b265b573ba81b781b198b375b193b783b398b7948793978398735273917381733270974087a387939073a37153717031) = box27686_22_gram492_run0 :=
  box27686_22_gram492_run0_eq

def box27686_22_gram492 : Tree 12 := .close 30 0x52b6b573b273b732b7a8b375b265b573ba81b781b198b375b193b783b398b7948793978398735273917381733270974087a387939073a37153717031
private theorem box27686_22_gram492_checked : box27686_22_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram491_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram492_run (by decide +kernel)

private def box27686_22_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram491_right.bind (run row27686Orientation.signs 32 0xb562b532b3a9a9b8b2a852b6b265ba93b573b352b73252b6b265b573b7a8b2a8ba81b781a940b198b193827381739073b39887939873a27352739173a0513270974087a38793a983a07390735073a37153717031))).map Grid.toRows)
private def box27686_22_gram493_run0 : Option (Grid 12) := box27686_22_gram493_run0Rows.map Grid.ofRows
private theorem box27686_22_gram493_run0_eq : (box27686_22_gram491_right.bind (run row27686Orientation.signs 32 0xb562b532b3a9a9b8b2a852b6b265ba93b573b352b73252b6b265b573b7a8b2a8ba81b781a940b198b193827381739073b39887939873a27352739173a0513270974087a38793a983a07390735073a37153717031)) = box27686_22_gram493_run0 := by decide +kernel

private def box27686_22_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram493_run0.bind (run row27686Orientation.signs 10 0xb562b532b3a9a9b8b2a852b6b265ba93b573b352))).map Grid.toRows)
private def box27686_22_gram493_run32 : Option (Grid 12) := box27686_22_gram493_run32Rows.map Grid.ofRows
private theorem box27686_22_gram493_run32_eq : (box27686_22_gram493_run0.bind (run row27686Orientation.signs 10 0xb562b532b3a9a9b8b2a852b6b265ba93b573b352)) = box27686_22_gram493_run32 := by decide +kernel

private theorem box27686_22_gram493_run : box27686_22_gram491_right.bind (run row27686Orientation.signs 42 0xb562b532b3a9a9b8b2a852b6b265ba93b573b352b73252b6b265b573b7a8b2a8ba81b781a940b198b193827381739073b39887939873a27352739173a0513270974087a38793a983a07390735073a37153717031) = box27686_22_gram493_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb562b532b3a9a9b8b2a852b6b265ba93b573b352b73252b6b265b573b7a8b2a8ba81b781a940b198b193827381739073b39887939873a27352739173a0513270974087a38793a983a07390735073a37153717031 box27686_22_gram493_run0_eq (box27686_22_gram493_run32_eq)

def box27686_22_gram493 : Tree 12 := .close 42 0xb562b532b3a9a9b8b2a852b6b265ba93b573b352b73252b6b265b573b7a8b2a8ba81b781a940b198b193827381739073b39887939873a27352739173a0513270974087a38793a983a07390735073a37153717031
private theorem box27686_22_gram493_checked : box27686_22_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram491_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram493_run (by decide +kernel)

def box27686_22_gram491 : Tree 12 := .split 13 0x9840974080a384938073a041403175a1a4718471437197417031 3 7 (-11204271029347) box27686_22_gram492 box27686_22_gram493
private theorem box27686_22_gram491_checked : box27686_22_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram490_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram491_run box27686_22_gram491_left_eq box27686_22_gram491_right_eq box27686_22_gram492_checked box27686_22_gram493_checked

private def box27686_22_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram490_right.bind (run row27686Orientation.signs 20 0x632060529840849352738073987184715371503140313270974084a775a1a4715371437197417031))).map Grid.toRows)
private def box27686_22_gram494_run0 : Option (Grid 12) := box27686_22_gram494_run0Rows.map Grid.ofRows
private theorem box27686_22_gram494_run0_eq : (box27686_22_gram490_right.bind (run row27686Orientation.signs 20 0x632060529840849352738073987184715371503140313270974084a775a1a4715371437197417031)) = box27686_22_gram494_run0 := by decide +kernel

private theorem box27686_22_gram494_run : box27686_22_gram490_right.bind (run row27686Orientation.signs 20 0x632060529840849352738073987184715371503140313270974084a775a1a4715371437197417031) = box27686_22_gram494_run0 :=
  box27686_22_gram494_run0_eq

private def box27686_22_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram494_run0 0 0 3 7 (-11204271029347) false).map Grid.toRows)
private def box27686_22_gram494_left : Option (Grid 12) := box27686_22_gram494_leftRows.map Grid.ofRows
private theorem box27686_22_gram494_left_eq : splitChild? row27686Orientation.signs box27686_22_gram494_run0 0 0 3 7 (-11204271029347) false = box27686_22_gram494_left := by decide +kernel

private def box27686_22_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram494_run0 0 0 3 7 (-11204271029347) true).map Grid.toRows)
private def box27686_22_gram494_right : Option (Grid 12) := box27686_22_gram494_rightRows.map Grid.ofRows
private theorem box27686_22_gram494_right_eq : splitChild? row27686Orientation.signs box27686_22_gram494_run0 0 0 3 7 (-11204271029347) true = box27686_22_gram494_right := by decide +kernel

private def box27686_22_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram494_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573ba32b7a8b265b573b792ba32b265b573b794b7839283827392a0a9409740b3988793908398738073a0519740879390839873a2735273807350735371a04140313270974087a375a38793a983a37143717031))).map Grid.toRows)
private def box27686_22_gram495_run0 : Option (Grid 12) := box27686_22_gram495_run0Rows.map Grid.ofRows
private theorem box27686_22_gram495_run0_eq : (box27686_22_gram494_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573ba32b7a8b265b573b792ba32b265b573b794b7839283827392a0a9409740b3988793908398738073a0519740879390839873a2735273807350735371a04140313270974087a375a38793a983a37143717031)) = box27686_22_gram495_run0 := by decide +kernel

private def box27686_22_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram495_run0.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573ba32b7a8b265b573b792ba32b265b573b794))).map Grid.toRows)
private def box27686_22_gram495_run32 : Option (Grid 12) := box27686_22_gram495_run32Rows.map Grid.ofRows
private theorem box27686_22_gram495_run32_eq : (box27686_22_gram495_run0.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573ba32b7a8b265b573b792ba32b265b573b794)) = box27686_22_gram495_run32 := by decide +kernel

private theorem box27686_22_gram495_run : box27686_22_gram494_left.bind (run row27686Orientation.signs 64 0x52b6b573b562b732b7a8b2a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573ba32b7a8b265b573b792ba32b265b573b794b7839283827392a0a9409740b3988793908398738073a0519740879390839873a2735273807350735371a04140313270974087a375a38793a983a37143717031) = box27686_22_gram495_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x52b6b573b562b732b7a8b2a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573ba32b7a8b265b573b792ba32b265b573b794b7839283827392a0a9409740b3988793908398738073a0519740879390839873a2735273807350735371a04140313270974087a375a38793a983a37143717031 box27686_22_gram495_run0_eq (box27686_22_gram495_run32_eq)

def box27686_22_gram495 : Tree 12 := .close 64 0x52b6b573b562b732b7a8b2a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573b792ba32b7a8b265b573ba32b7a8b265b573b792ba32b265b573b794b7839283827392a0a9409740b3988793908398738073a0519740879390839873a2735273807350735371a04140313270974087a375a38793a983a37143717031
private theorem box27686_22_gram495_checked : box27686_22_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram494_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram495_run (by decide +kernel)

private def box27686_22_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram494_right.bind (run row27686Orientation.signs 32 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b861a59681a621862186b996b8b39861a59873957381739671a621862192a0a940974086b996b861a58793b78390839173817380739671a62186219740914086b996b861a5879390839173817380739671a62186219740914086b9b39861a5879390839873917381739671a6219740914061a59083987382739173807376536371a62161a57632a62161a587936352a051a621974061a5b79497839873a2735273217390735073a653635253713270974087a375a3a9835273a371537170313270))).map Grid.toRows)
private def box27686_22_gram496_run0 : Option (Grid 12) := box27686_22_gram496_run0Rows.map Grid.ofRows
private theorem box27686_22_gram496_run0_eq : (box27686_22_gram494_right.bind (run row27686Orientation.signs 32 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b861a59681a621862186b996b8b39861a59873957381739671a621862192a0a940974086b996b861a58793b78390839173817380739671a62186219740914086b996b861a5879390839173817380739671a62186219740914086b9b39861a5879390839873917381739671a6219740914061a59083987382739173807376536371a62161a57632a62161a587936352a051a621974061a5b79497839873a2735273217390735073a653635253713270974087a375a3a9835273a371537170313270)) = box27686_22_gram496_run0 := by decide +kernel

private def box27686_22_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram496_run0.bind (run row27686Orientation.signs 32 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b861a59681a621862186b996b8b39861a59873957381739671a621862192a0a940974086b996b861a58793b78390839173817380739671a62186219740914086b996b861a5879390839173817380739671a62186219740914086b9b39861a5879390839873917381739671a6219740914061a59083987382739173807376536371))).map Grid.toRows)
private def box27686_22_gram496_run32 : Option (Grid 12) := box27686_22_gram496_run32Rows.map Grid.ofRows
private theorem box27686_22_gram496_run32_eq : (box27686_22_gram496_run0.bind (run row27686Orientation.signs 32 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b861a59681a621862186b996b8b39861a59873957381739671a621862192a0a940974086b996b861a58793b78390839173817380739671a62186219740914086b996b861a5879390839173817380739671a62186219740914086b9b39861a5879390839873917381739671a6219740914061a59083987382739173807376536371)) = box27686_22_gram496_run32 := by decide +kernel

private def box27686_22_gram496_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram496_run32.bind (run row27686Orientation.signs 32 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b861a59681a621862186b996b8b39861a59873957381739671a621862192a0a940974086b996b861a58793b78390839173817380739671a62186219740914086b9))).map Grid.toRows)
private def box27686_22_gram496_run64 : Option (Grid 12) := box27686_22_gram496_run64Rows.map Grid.ofRows
private theorem box27686_22_gram496_run64_eq : (box27686_22_gram496_run32.bind (run row27686Orientation.signs 32 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b861a59681a621862186b996b8b39861a59873957381739671a621862192a0a940974086b996b861a58793b78390839173817380739671a62186219740914086b9)) = box27686_22_gram496_run64 := by decide +kernel

private def box27686_22_gram496_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram496_run64.bind (run row27686Orientation.signs 17 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b8))).map Grid.toRows)
private def box27686_22_gram496_run96 : Option (Grid 12) := box27686_22_gram496_run96Rows.map Grid.ofRows
private theorem box27686_22_gram496_run96_eq : (box27686_22_gram496_run64.bind (run row27686Orientation.signs 17 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b8)) = box27686_22_gram496_run96 := by decide +kernel

private theorem box27686_22_gram496_run : box27686_22_gram494_right.bind (run row27686Orientation.signs 113 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b861a59681a621862186b996b8b39861a59873957381739671a621862192a0a940974086b996b861a58793b78390839173817380739671a62186219740914086b996b861a5879390839173817380739671a62186219740914086b9b39861a5879390839873917381739671a6219740914061a59083987382739173807376536371a62161a57632a62161a587936352a051a621974061a5b79497839873a2735273217390735073a653635253713270974087a375a3a9835273a371537170313270) = box27686_22_gram496_run96 :=
  run_from_eq row27686Orientation.signs 32 81 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b861a59681a621862186b996b8b39861a59873957381739671a621862192a0a940974086b996b861a58793b78390839173817380739671a62186219740914086b996b861a5879390839173817380739671a62186219740914086b9b39861a5879390839873917381739671a6219740914061a59083987382739173807376536371a62161a57632a62161a587936352a051a621974061a5b79497839873a2735273217390735073a653635253713270974087a375a3a9835273a371537170313270 box27686_22_gram496_run0_eq (run_from_eq row27686Orientation.signs 32 49 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b861a59681a621862186b996b8b39861a59873957381739671a621862192a0a940974086b996b861a58793b78390839173817380739671a62186219740914086b996b861a5879390839173817380739671a62186219740914086b9b39861a5879390839873917381739671a6219740914061a59083987382739173807376536371 box27686_22_gram496_run32_eq (run_from_eq row27686Orientation.signs 32 17 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b861a59681a621862186b996b8b39861a59873957381739671a621862192a0a940974086b996b861a58793b78390839173817380739671a62186219740914086b9 box27686_22_gram496_run64_eq (box27686_22_gram496_run96_eq)))

private def box27686_22_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram496_run96 0 0 1 7 (-99653018330750) false).map Grid.toRows)
private def box27686_22_gram496_left : Option (Grid 12) := box27686_22_gram496_leftRows.map Grid.ofRows
private theorem box27686_22_gram496_left_eq : splitChild? row27686Orientation.signs box27686_22_gram496_run96 0 0 1 7 (-99653018330750) false = box27686_22_gram496_left := by decide +kernel

private def box27686_22_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram496_run96 0 0 1 7 (-99653018330750) true).map Grid.toRows)
private def box27686_22_gram496_right : Option (Grid 12) := box27686_22_gram496_rightRows.map Grid.ofRows
private theorem box27686_22_gram496_right_eq : splitChild? row27686Orientation.signs box27686_22_gram496_run96 0 0 1 7 (-99653018330750) true = box27686_22_gram496_right := by decide +kernel

private def box27686_22_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram496_left.bind (run row27686Orientation.signs 1 0x9562))).map Grid.toRows)
private def box27686_22_gram497_run0 : Option (Grid 12) := box27686_22_gram497_run0Rows.map Grid.ofRows
private theorem box27686_22_gram497_run0_eq : (box27686_22_gram496_left.bind (run row27686Orientation.signs 1 0x9562)) = box27686_22_gram497_run0 := by decide +kernel

private theorem box27686_22_gram497_run : box27686_22_gram496_left.bind (run row27686Orientation.signs 1 0x9562) = box27686_22_gram497_run0 :=
  box27686_22_gram497_run0_eq

def box27686_22_gram497 : Tree 12 := .close 1 0x9562
private theorem box27686_22_gram497_checked : box27686_22_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram496_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram497_run (by decide +kernel)

private def box27686_22_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram496_right.bind (run row27686Orientation.signs 1 0x9562))).map Grid.toRows)
private def box27686_22_gram498_run0 : Option (Grid 12) := box27686_22_gram498_run0Rows.map Grid.ofRows
private theorem box27686_22_gram498_run0_eq : (box27686_22_gram496_right.bind (run row27686Orientation.signs 1 0x9562)) = box27686_22_gram498_run0 := by decide +kernel

private theorem box27686_22_gram498_run : box27686_22_gram496_right.bind (run row27686Orientation.signs 1 0x9562) = box27686_22_gram498_run0 :=
  box27686_22_gram498_run0_eq

def box27686_22_gram498 : Tree 12 := .close 1 0x9562
private theorem box27686_22_gram498_checked : box27686_22_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram496_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram498_run (by decide +kernel)

def box27686_22_gram496 : Tree 12 := .split 113 0x92659683928363718261862186b996b895b661a5b57376919681a621862186b996b861a59681a621862186b996b8b39861a59873957381739671a621862192a0a940974086b996b861a58793b78390839173817380739671a62186219740914086b996b861a5879390839173817380739671a62186219740914086b9b39861a5879390839873917381739671a6219740914061a59083987382739173807376536371a62161a57632a62161a587936352a051a621974061a5b79497839873a2735273217390735073a653635253713270974087a375a3a9835273a371537170313270 1 7 (-99653018330750) box27686_22_gram497 box27686_22_gram498
private theorem box27686_22_gram496_checked : box27686_22_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram494_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram496_run box27686_22_gram496_left_eq box27686_22_gram496_right_eq box27686_22_gram497_checked box27686_22_gram498_checked

def box27686_22_gram494 : Tree 12 := .split 20 0x632060529840849352738073987184715371503140313270974084a775a1a4715371437197417031 3 7 (-11204271029347) box27686_22_gram495 box27686_22_gram496
private theorem box27686_22_gram494_checked : box27686_22_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram490_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram494_run box27686_22_gram494_left_eq box27686_22_gram494_right_eq box27686_22_gram495_checked box27686_22_gram496_checked

def box27686_22_gram490 : Tree 12 := .split 5 0x84a787a3a34187a1a471 1 7 (-105357406632723) box27686_22_gram491 box27686_22_gram494
private theorem box27686_22_gram490_checked : box27686_22_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram489_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram490_run box27686_22_gram490_left_eq box27686_22_gram490_right_eq box27686_22_gram491_checked box27686_22_gram494_checked

private def box27686_22_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram489_right.bind (run row27686Orientation.signs 7 0x87a3a34184a787a387a1a471a341))).map Grid.toRows)
private def box27686_22_gram499_run0 : Option (Grid 12) := box27686_22_gram499_run0Rows.map Grid.ofRows
private theorem box27686_22_gram499_run0_eq : (box27686_22_gram489_right.bind (run row27686Orientation.signs 7 0x87a3a34184a787a387a1a471a341)) = box27686_22_gram499_run0 := by decide +kernel

private theorem box27686_22_gram499_run : box27686_22_gram489_right.bind (run row27686Orientation.signs 7 0x87a3a34184a787a387a1a471a341) = box27686_22_gram499_run0 :=
  box27686_22_gram499_run0_eq

private def box27686_22_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram499_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram499_left : Option (Grid 12) := box27686_22_gram499_leftRows.map Grid.ofRows
private theorem box27686_22_gram499_left_eq : splitChild? row27686Orientation.signs box27686_22_gram499_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram499_left := by decide +kernel

private def box27686_22_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram499_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram499_right : Option (Grid 12) := box27686_22_gram499_rightRows.map Grid.ofRows
private theorem box27686_22_gram499_right_eq : splitChild? row27686Orientation.signs box27686_22_gram499_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram499_right := by decide +kernel

private def box27686_22_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram499_left.bind (run row27686Orientation.signs 20 0xba81b1938173b398879398739173974087a3a341403198408493807375a1a4718471437197417031))).map Grid.toRows)
private def box27686_22_gram500_run0 : Option (Grid 12) := box27686_22_gram500_run0Rows.map Grid.ofRows
private theorem box27686_22_gram500_run0_eq : (box27686_22_gram499_left.bind (run row27686Orientation.signs 20 0xba81b1938173b398879398739173974087a3a341403198408493807375a1a4718471437197417031)) = box27686_22_gram500_run0 := by decide +kernel

private theorem box27686_22_gram500_run : box27686_22_gram499_left.bind (run row27686Orientation.signs 20 0xba81b1938173b398879398739173974087a3a341403198408493807375a1a4718471437197417031) = box27686_22_gram500_run0 :=
  box27686_22_gram500_run0_eq

private def box27686_22_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram500_run0 0 0 3 7 (-11204271029347) false).map Grid.toRows)
private def box27686_22_gram500_left : Option (Grid 12) := box27686_22_gram500_leftRows.map Grid.ofRows
private theorem box27686_22_gram500_left_eq : splitChild? row27686Orientation.signs box27686_22_gram500_run0 0 0 3 7 (-11204271029347) false = box27686_22_gram500_left := by decide +kernel

private def box27686_22_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram500_run0 0 0 3 7 (-11204271029347) true).map Grid.toRows)
private def box27686_22_gram500_right : Option (Grid 12) := box27686_22_gram500_rightRows.map Grid.ofRows
private theorem box27686_22_gram500_right_eq : splitChild? row27686Orientation.signs box27686_22_gram500_run0 0 0 3 7 (-11204271029347) true = box27686_22_gram500_right := by decide +kernel

private def box27686_22_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram500_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b573a2735273917381732173537132709740b7a8b39887a375a38793b783908398738073a37153717031))).map Grid.toRows)
private def box27686_22_gram501_run0 : Option (Grid 12) := box27686_22_gram501_run0Rows.map Grid.ofRows
private theorem box27686_22_gram501_run0_eq : (box27686_22_gram500_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b573a2735273917381732173537132709740b7a8b39887a375a38793b783908398738073a37153717031)) = box27686_22_gram501_run0 := by decide +kernel

private def box27686_22_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram501_run0.bind (run row27686Orientation.signs 4 0xa15252b6b2a3b573))).map Grid.toRows)
private def box27686_22_gram501_run32 : Option (Grid 12) := box27686_22_gram501_run32Rows.map Grid.ofRows
private theorem box27686_22_gram501_run32_eq : (box27686_22_gram501_run0.bind (run row27686Orientation.signs 4 0xa15252b6b2a3b573)) = box27686_22_gram501_run32 := by decide +kernel

private theorem box27686_22_gram501_run : box27686_22_gram500_left.bind (run row27686Orientation.signs 36 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b573a2735273917381732173537132709740b7a8b39887a375a38793b783908398738073a37153717031) = box27686_22_gram501_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b573a2735273917381732173537132709740b7a8b39887a375a38793b783908398738073a37153717031 box27686_22_gram501_run0_eq (box27686_22_gram501_run32_eq)

def box27686_22_gram501 : Tree 12 := .close 36 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b573a2735273917381732173537132709740b7a8b39887a375a38793b783908398738073a37153717031
private theorem box27686_22_gram501_checked : box27686_22_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram500_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram501_run (by decide +kernel)

private def box27686_22_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram500_right.bind (run row27686Orientation.signs 32 0xb753b562b352b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a27352739173817332709740b39887a39873a37153717031))).map Grid.toRows)
private def box27686_22_gram502_run0 : Option (Grid 12) := box27686_22_gram502_run0Rows.map Grid.ofRows
private theorem box27686_22_gram502_run0_eq : (box27686_22_gram500_right.bind (run row27686Orientation.signs 32 0xb753b562b352b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a27352739173817332709740b39887a39873a37153717031)) = box27686_22_gram502_run0 := by decide +kernel

private theorem box27686_22_gram502_run : box27686_22_gram500_right.bind (run row27686Orientation.signs 32 0xb753b562b352b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a27352739173817332709740b39887a39873a37153717031) = box27686_22_gram502_run0 :=
  box27686_22_gram502_run0_eq

def box27686_22_gram502 : Tree 12 := .close 32 0xb753b562b352b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a27352739173817332709740b39887a39873a37153717031
private theorem box27686_22_gram502_checked : box27686_22_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram500_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram502_run (by decide +kernel)

def box27686_22_gram500 : Tree 12 := .split 20 0xba81b1938173b398879398739173974087a3a341403198408493807375a1a4718471437197417031 3 7 (-11204271029347) box27686_22_gram501 box27686_22_gram502
private theorem box27686_22_gram500_checked : box27686_22_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram499_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram500_run box27686_22_gram500_left_eq box27686_22_gram500_right_eq box27686_22_gram501_checked box27686_22_gram502_checked

private def box27686_22_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram499_right.bind (run row27686Orientation.signs 27 0xa940632090a3605287a1a940928382735273a031503140313270984087a380a38493a073807375a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_22_gram503_run0 : Option (Grid 12) := box27686_22_gram503_run0Rows.map Grid.ofRows
private theorem box27686_22_gram503_run0_eq : (box27686_22_gram499_right.bind (run row27686Orientation.signs 27 0xa940632090a3605287a1a940928382735273a031503140313270984087a380a38493a073807375a1a4718471a3715371437197417031)) = box27686_22_gram503_run0 := by decide +kernel

private theorem box27686_22_gram503_run : box27686_22_gram499_right.bind (run row27686Orientation.signs 27 0xa940632090a3605287a1a940928382735273a031503140313270984087a380a38493a073807375a1a4718471a3715371437197417031) = box27686_22_gram503_run0 :=
  box27686_22_gram503_run0_eq

private def box27686_22_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram503_run0 0 0 3 7 (-11204271029347) false).map Grid.toRows)
private def box27686_22_gram503_left : Option (Grid 12) := box27686_22_gram503_leftRows.map Grid.ofRows
private theorem box27686_22_gram503_left_eq : splitChild? row27686Orientation.signs box27686_22_gram503_run0 0 0 3 7 (-11204271029347) false = box27686_22_gram503_left := by decide +kernel

private def box27686_22_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram503_run0 0 0 3 7 (-11204271029347) true).map Grid.toRows)
private def box27686_22_gram503_right : Option (Grid 12) := box27686_22_gram503_rightRows.map Grid.ofRows
private theorem box27686_22_gram503_right_eq : splitChild? row27686Orientation.signs box27686_22_gram503_run0 0 0 3 7 (-11204271029347) true = box27686_22_gram503_right := by decide +kernel

private def box27686_22_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram503_left.bind (run row27686Orientation.signs 32 0x975454939753956296529681862192a086b996b895b661a592a3b5739573a2738273527381732173a621862132a0a9409610b39861a5a675b79490a38793b7839873a2738273917381732173a6536352605254715371a031503132a0a940974087a375a390a3a2735273a0735073a371537170313270))).map Grid.toRows)
private def box27686_22_gram504_run0 : Option (Grid 12) := box27686_22_gram504_run0Rows.map Grid.ofRows
private theorem box27686_22_gram504_run0_eq : (box27686_22_gram503_left.bind (run row27686Orientation.signs 32 0x975454939753956296529681862192a086b996b895b661a592a3b5739573a2738273527381732173a621862132a0a9409610b39861a5a675b79490a38793b7839873a2738273917381732173a6536352605254715371a031503132a0a940974087a375a390a3a2735273a0735073a371537170313270)) = box27686_22_gram504_run0 := by decide +kernel

private def box27686_22_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram504_run0.bind (run row27686Orientation.signs 27 0x975454939753956296529681862192a086b996b895b661a592a3b5739573a2738273527381732173a621862132a0a9409610b39861a5))).map Grid.toRows)
private def box27686_22_gram504_run32 : Option (Grid 12) := box27686_22_gram504_run32Rows.map Grid.ofRows
private theorem box27686_22_gram504_run32_eq : (box27686_22_gram504_run0.bind (run row27686Orientation.signs 27 0x975454939753956296529681862192a086b996b895b661a592a3b5739573a2738273527381732173a621862132a0a9409610b39861a5)) = box27686_22_gram504_run32 := by decide +kernel

private theorem box27686_22_gram504_run : box27686_22_gram503_left.bind (run row27686Orientation.signs 59 0x975454939753956296529681862192a086b996b895b661a592a3b5739573a2738273527381732173a621862132a0a9409610b39861a5a675b79490a38793b7839873a2738273917381732173a6536352605254715371a031503132a0a940974087a375a390a3a2735273a0735073a371537170313270) = box27686_22_gram504_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x975454939753956296529681862192a086b996b895b661a592a3b5739573a2738273527381732173a621862132a0a9409610b39861a5a675b79490a38793b7839873a2738273917381732173a6536352605254715371a031503132a0a940974087a375a390a3a2735273a0735073a371537170313270 box27686_22_gram504_run0_eq (box27686_22_gram504_run32_eq)

def box27686_22_gram504 : Tree 12 := .close 59 0x975454939753956296529681862192a086b996b895b661a592a3b5739573a2738273527381732173a621862132a0a9409610b39861a5a675b79490a38793b7839873a2738273917381732173a6536352605254715371a031503132a0a940974087a375a390a3a2735273a0735073a371537170313270
private theorem box27686_22_gram504_checked : box27686_22_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram503_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram504_run (by decide +kernel)

private def box27686_22_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram503_right.bind (run row27686Orientation.signs 32 0x52969673527376929562635276329671637132a0914096b861a592a39573a2735273769263527632a621862192a032a0a940974061a592a390a39873a27382735273917381732173a653635287a15371a0513270a9409740a67587a375a390a352738173a0735073a371537170313270))).map Grid.toRows)
private def box27686_22_gram505_run0 : Option (Grid 12) := box27686_22_gram505_run0Rows.map Grid.ofRows
private theorem box27686_22_gram505_run0_eq : (box27686_22_gram503_right.bind (run row27686Orientation.signs 32 0x52969673527376929562635276329671637132a0914096b861a592a39573a2735273769263527632a621862192a032a0a940974061a592a390a39873a27382735273917381732173a653635287a15371a0513270a9409740a67587a375a390a352738173a0735073a371537170313270)) = box27686_22_gram505_run0 := by decide +kernel

private def box27686_22_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram505_run0.bind (run row27686Orientation.signs 24 0x52969673527376929562635276329671637132a0914096b861a592a39573a2735273769263527632a621862192a032a0))).map Grid.toRows)
private def box27686_22_gram505_run32 : Option (Grid 12) := box27686_22_gram505_run32Rows.map Grid.ofRows
private theorem box27686_22_gram505_run32_eq : (box27686_22_gram505_run0.bind (run row27686Orientation.signs 24 0x52969673527376929562635276329671637132a0914096b861a592a39573a2735273769263527632a621862192a032a0)) = box27686_22_gram505_run32 := by decide +kernel

private theorem box27686_22_gram505_run : box27686_22_gram503_right.bind (run row27686Orientation.signs 56 0x52969673527376929562635276329671637132a0914096b861a592a39573a2735273769263527632a621862192a032a0a940974061a592a390a39873a27382735273917381732173a653635287a15371a0513270a9409740a67587a375a390a352738173a0735073a371537170313270) = box27686_22_gram505_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x52969673527376929562635276329671637132a0914096b861a592a39573a2735273769263527632a621862192a032a0a940974061a592a390a39873a27382735273917381732173a653635287a15371a0513270a9409740a67587a375a390a352738173a0735073a371537170313270 box27686_22_gram505_run0_eq (box27686_22_gram505_run32_eq)

def box27686_22_gram505 : Tree 12 := .close 56 0x52969673527376929562635276329671637132a0914096b861a592a39573a2735273769263527632a621862192a032a0a940974061a592a390a39873a27382735273917381732173a653635287a15371a0513270a9409740a67587a375a390a352738173a0735073a371537170313270
private theorem box27686_22_gram505_checked : box27686_22_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram503_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram505_run (by decide +kernel)

def box27686_22_gram503 : Tree 12 := .split 27 0xa940632090a3605287a1a940928382735273a031503140313270984087a380a38493a073807375a1a4718471a3715371437197417031 3 7 (-11204271029347) box27686_22_gram504 box27686_22_gram505
private theorem box27686_22_gram503_checked : box27686_22_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram499_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram503_run box27686_22_gram503_left_eq box27686_22_gram503_right_eq box27686_22_gram504_checked box27686_22_gram505_checked

def box27686_22_gram499 : Tree 12 := .split 7 0x87a3a34184a787a387a1a471a341 1 7 (-105357406632723) box27686_22_gram500 box27686_22_gram503
private theorem box27686_22_gram499_checked : box27686_22_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram489_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram499_run box27686_22_gram499_left_eq box27686_22_gram499_right_eq box27686_22_gram500_checked box27686_22_gram503_checked

def box27686_22_gram489 : Tree 12 := .split 0 0x0 1 10 (150992513048507) box27686_22_gram490 box27686_22_gram499
theorem box27686_22_gram489_checked : box27686_22_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram479_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram489_run box27686_22_gram489_left_eq box27686_22_gram489_right_eq box27686_22_gram490_checked box27686_22_gram499_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
