module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram831_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941))).map Grid.toRows)
private def box27686_12_gram832_run0 : Option (Grid 12) := box27686_12_gram832_run0Rows.map Grid.ofRows
private theorem box27686_12_gram832_run0_eq : (box27686_12_gram831_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941)) = box27686_12_gram832_run0 := by decide +kernel

private theorem box27686_12_gram832_run : box27686_12_gram831_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941) = box27686_12_gram832_run0 :=
  box27686_12_gram832_run0_eq

private def box27686_12_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram832_run0 0 0 3 7 (26281139228100) false).map Grid.toRows)
private def box27686_12_gram832_left : Option (Grid 12) := box27686_12_gram832_leftRows.map Grid.ofRows
private theorem box27686_12_gram832_left_eq : splitChild? row27686Orientation.signs box27686_12_gram832_run0 0 0 3 7 (26281139228100) false = box27686_12_gram832_left := by decide +kernel

private def box27686_12_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram832_run0 0 0 3 7 (26281139228100) true).map Grid.toRows)
private def box27686_12_gram832_right : Option (Grid 12) := box27686_12_gram832_rightRows.map Grid.ofRows
private theorem box27686_12_gram832_right_eq : splitChild? row27686Orientation.signs box27686_12_gram832_run0 0 0 3 7 (26281139228100) true = box27686_12_gram832_right := by decide +kernel

private theorem box27686_12_gram833_run : box27686_12_gram832_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram832_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram832_left

private def box27686_12_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram832_left 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram833_left : Option (Grid 12) := box27686_12_gram833_leftRows.map Grid.ofRows
private theorem box27686_12_gram833_left_eq : splitChild? row27686Orientation.signs box27686_12_gram832_left 0 0 1 7 (-78228204475853) false = box27686_12_gram833_left := by decide +kernel

private def box27686_12_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram832_left 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram833_right : Option (Grid 12) := box27686_12_gram833_rightRows.map Grid.ofRows
private theorem box27686_12_gram833_right_eq : splitChild? row27686Orientation.signs box27686_12_gram832_left 0 0 1 7 (-78228204475853) true = box27686_12_gram833_right := by decide +kernel

private def box27686_12_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram833_left.bind (run row27686Orientation.signs 32 0xb1626152b281b19852b6b1a5b265917497839873b573b27382738173ba3287a1b78187419740b7a8b398b198b2659174978390839873b573817387a18091ba81b7818471b398b198b794917497839873817387a187419740b19391738173907384718741b398917484939783987381738471874184a09740981087a38493a27352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_12_gram834_run0 : Option (Grid 12) := box27686_12_gram834_run0Rows.map Grid.ofRows
private theorem box27686_12_gram834_run0_eq : (box27686_12_gram833_left.bind (run row27686Orientation.signs 32 0xb1626152b281b19852b6b1a5b265917497839873b573b27382738173ba3287a1b78187419740b7a8b398b198b2659174978390839873b573817387a18091ba81b7818471b398b198b794917497839873817387a187419740b19391738173907384718741b398917484939783987381738471874184a09740981087a38493a27352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031)) = box27686_12_gram834_run0 := by decide +kernel

private def box27686_12_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram834_run0.bind (run row27686Orientation.signs 32 0xb1626152b281b19852b6b1a5b265917497839873b573b27382738173ba3287a1b78187419740b7a8b398b198b2659174978390839873b573817387a18091ba81b7818471b398b198b794917497839873817387a187419740b19391738173907384718741))).map Grid.toRows)
private def box27686_12_gram834_run32 : Option (Grid 12) := box27686_12_gram834_run32Rows.map Grid.ofRows
private theorem box27686_12_gram834_run32_eq : (box27686_12_gram834_run0.bind (run row27686Orientation.signs 32 0xb1626152b281b19852b6b1a5b265917497839873b573b27382738173ba3287a1b78187419740b7a8b398b198b2659174978390839873b573817387a18091ba81b7818471b398b198b794917497839873817387a187419740b19391738173907384718741)) = box27686_12_gram834_run32 := by decide +kernel

private def box27686_12_gram834_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram834_run32.bind (run row27686Orientation.signs 18 0xb1626152b281b19852b6b1a5b265917497839873b573b27382738173ba3287a1b7818741))).map Grid.toRows)
private def box27686_12_gram834_run64 : Option (Grid 12) := box27686_12_gram834_run64Rows.map Grid.ofRows
private theorem box27686_12_gram834_run64_eq : (box27686_12_gram834_run32.bind (run row27686Orientation.signs 18 0xb1626152b281b19852b6b1a5b265917497839873b573b27382738173ba3287a1b7818741)) = box27686_12_gram834_run64 := by decide +kernel

private theorem box27686_12_gram834_run : box27686_12_gram833_left.bind (run row27686Orientation.signs 82 0xb1626152b281b19852b6b1a5b265917497839873b573b27382738173ba3287a1b78187419740b7a8b398b198b2659174978390839873b573817387a18091ba81b7818471b398b198b794917497839873817387a187419740b19391738173907384718741b398917484939783987381738471874184a09740981087a38493a27352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031) = box27686_12_gram834_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0xb1626152b281b19852b6b1a5b265917497839873b573b27382738173ba3287a1b78187419740b7a8b398b198b2659174978390839873b573817387a18091ba81b7818471b398b198b794917497839873817387a187419740b19391738173907384718741b398917484939783987381738471874184a09740981087a38493a27352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031 box27686_12_gram834_run0_eq (run_from_eq row27686Orientation.signs 32 18 0xb1626152b281b19852b6b1a5b265917497839873b573b27382738173ba3287a1b78187419740b7a8b398b198b2659174978390839873b573817387a18091ba81b7818471b398b198b794917497839873817387a187419740b19391738173907384718741 box27686_12_gram834_run32_eq (box27686_12_gram834_run64_eq))

def box27686_12_gram834 : Tree 12 := .close 82 0xb1626152b281b19852b6b1a5b265917497839873b573b27382738173ba3287a1b78187419740b7a8b398b198b2659174978390839873b573817387a18091ba81b7818471b398b198b794917497839873817387a187419740b19391738173907384718741b398917484939783987381738471874184a09740981087a38493a27352732173a0738073809198715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_12_gram834_checked : box27686_12_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram833_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram834_run (by decide +kernel)

private def box27686_12_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram833_right.bind (run row27686Orientation.signs 32 0x409898b696a5a693956296718621632186b996b861a5817376929671a6218621984096b861a592a382a3a2738273217376536352847187418041a62186219840321061a5a27382735273817321738741a621321061a58493a9839783a27321738073a653635295718471984032108493847352738173217363729741a94091409810321087a32173a0738073a3414031327087a3914387a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_12_gram835_run0 : Option (Grid 12) := box27686_12_gram835_run0Rows.map Grid.ofRows
private theorem box27686_12_gram835_run0_eq : (box27686_12_gram833_right.bind (run row27686Orientation.signs 32 0x409898b696a5a693956296718621632186b996b861a5817376929671a6218621984096b861a592a382a3a2738273217376536352847187418041a62186219840321061a5a27382735273817321738741a621321061a58493a9839783a27321738073a653635295718471984032108493847352738173217363729741a94091409810321087a32173a0738073a3414031327087a3914387a175a1a471a3716371537143717031)) = box27686_12_gram835_run0 := by decide +kernel

private def box27686_12_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram835_run0.bind (run row27686Orientation.signs 32 0x409898b696a5a693956296718621632186b996b861a5817376929671a6218621984096b861a592a382a3a2738273217376536352847187418041a62186219840321061a5a27382735273817321738741a621321061a58493a9839783a27321738073a6536352))).map Grid.toRows)
private def box27686_12_gram835_run32 : Option (Grid 12) := box27686_12_gram835_run32Rows.map Grid.ofRows
private theorem box27686_12_gram835_run32_eq : (box27686_12_gram835_run0.bind (run row27686Orientation.signs 32 0x409898b696a5a693956296718621632186b996b861a5817376929671a6218621984096b861a592a382a3a2738273217376536352847187418041a62186219840321061a5a27382735273817321738741a621321061a58493a9839783a27321738073a6536352)) = box27686_12_gram835_run32 := by decide +kernel

private def box27686_12_gram835_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram835_run32.bind (run row27686Orientation.signs 19 0x409898b696a5a693956296718621632186b996b861a5817376929671a6218621984096b861a5))).map Grid.toRows)
private def box27686_12_gram835_run64 : Option (Grid 12) := box27686_12_gram835_run64Rows.map Grid.ofRows
private theorem box27686_12_gram835_run64_eq : (box27686_12_gram835_run32.bind (run row27686Orientation.signs 19 0x409898b696a5a693956296718621632186b996b861a5817376929671a6218621984096b861a5)) = box27686_12_gram835_run64 := by decide +kernel

private theorem box27686_12_gram835_run : box27686_12_gram833_right.bind (run row27686Orientation.signs 83 0x409898b696a5a693956296718621632186b996b861a5817376929671a6218621984096b861a592a382a3a2738273217376536352847187418041a62186219840321061a5a27382735273817321738741a621321061a58493a9839783a27321738073a653635295718471984032108493847352738173217363729741a94091409810321087a32173a0738073a3414031327087a3914387a175a1a471a3716371537143717031) = box27686_12_gram835_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x409898b696a5a693956296718621632186b996b861a5817376929671a6218621984096b861a592a382a3a2738273217376536352847187418041a62186219840321061a5a27382735273817321738741a621321061a58493a9839783a27321738073a653635295718471984032108493847352738173217363729741a94091409810321087a32173a0738073a3414031327087a3914387a175a1a471a3716371537143717031 box27686_12_gram835_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x409898b696a5a693956296718621632186b996b861a5817376929671a6218621984096b861a592a382a3a2738273217376536352847187418041a62186219840321061a5a27382735273817321738741a621321061a58493a9839783a27321738073a6536352 box27686_12_gram835_run32_eq (box27686_12_gram835_run64_eq))

def box27686_12_gram835 : Tree 12 := .close 83 0x409898b696a5a693956296718621632186b996b861a5817376929671a6218621984096b861a592a382a3a2738273217376536352847187418041a62186219840321061a5a27382735273817321738741a621321061a58493a9839783a27321738073a653635295718471984032108493847352738173217363729741a94091409810321087a32173a0738073a3414031327087a3914387a175a1a471a3716371537143717031
private theorem box27686_12_gram835_checked : box27686_12_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram833_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram835_run (by decide +kernel)

def box27686_12_gram833 : Tree 12 := .split 0 0x0 1 7 (-78228204475853) box27686_12_gram834 box27686_12_gram835
private theorem box27686_12_gram833_checked : box27686_12_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram832_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram833_run box27686_12_gram833_left_eq box27686_12_gram833_right_eq box27686_12_gram834_checked box27686_12_gram835_checked

private theorem box27686_12_gram836_run : box27686_12_gram832_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram832_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram832_right

private def box27686_12_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram832_right 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram836_left : Option (Grid 12) := box27686_12_gram836_leftRows.map Grid.ofRows
private theorem box27686_12_gram836_left_eq : splitChild? row27686Orientation.signs box27686_12_gram832_right 0 0 1 7 (-78228204475853) false = box27686_12_gram836_left := by decide +kernel

private def box27686_12_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram832_right 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram836_right : Option (Grid 12) := box27686_12_gram836_rightRows.map Grid.ofRows
private theorem box27686_12_gram836_right_eq : splitChild? row27686Orientation.signs box27686_12_gram832_right 0 0 1 7 (-78228204475853) true = box27686_12_gram836_right := by decide +kernel

private def box27686_12_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram836_left.bind (run row27686Orientation.signs 32 0x735252b6b2a3b573a273ba81b7818741b398b19884a7b794917498a3b193a983978381738741a341a490a940b39884a787a3879384938193a9839873a07390738741a341a490a940974091408493a98397835273a0739871a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_12_gram837_run0 : Option (Grid 12) := box27686_12_gram837_run0Rows.map Grid.ofRows
private theorem box27686_12_gram837_run0_eq : (box27686_12_gram836_left.bind (run row27686Orientation.signs 32 0x735252b6b2a3b573a273ba81b7818741b398b19884a7b794917498a3b193a983978381738741a341a490a940b39884a787a3879384938193a9839873a07390738741a341a490a940974091408493a98397835273a0739871a34197314031327087a3914375a1a471a37143717031)) = box27686_12_gram837_run0 := by decide +kernel

private def box27686_12_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram837_run0.bind (run row27686Orientation.signs 23 0x735252b6b2a3b573a273ba81b7818741b398b19884a7b794917498a3b193a983978381738741a341a490a940b398))).map Grid.toRows)
private def box27686_12_gram837_run32 : Option (Grid 12) := box27686_12_gram837_run32Rows.map Grid.ofRows
private theorem box27686_12_gram837_run32_eq : (box27686_12_gram837_run0.bind (run row27686Orientation.signs 23 0x735252b6b2a3b573a273ba81b7818741b398b19884a7b794917498a3b193a983978381738741a341a490a940b398)) = box27686_12_gram837_run32 := by decide +kernel

private theorem box27686_12_gram837_run : box27686_12_gram836_left.bind (run row27686Orientation.signs 55 0x735252b6b2a3b573a273ba81b7818741b398b19884a7b794917498a3b193a983978381738741a341a490a940b39884a787a3879384938193a9839873a07390738741a341a490a940974091408493a98397835273a0739871a34197314031327087a3914375a1a471a37143717031) = box27686_12_gram837_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x735252b6b2a3b573a273ba81b7818741b398b19884a7b794917498a3b193a983978381738741a341a490a940b39884a787a3879384938193a9839873a07390738741a341a490a940974091408493a98397835273a0739871a34197314031327087a3914375a1a471a37143717031 box27686_12_gram837_run0_eq (box27686_12_gram837_run32_eq)

def box27686_12_gram837 : Tree 12 := .close 55 0x735252b6b2a3b573a273ba81b7818741b398b19884a7b794917498a3b193a983978381738741a341a490a940b39884a787a3879384938193a9839873a07390738741a341a490a940974091408493a98397835273a0739871a34197314031327087a3914375a1a471a37143717031
private theorem box27686_12_gram837_checked : box27686_12_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram836_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram837_run (by decide +kernel)

private def box27686_12_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram836_right.bind (run row27686Orientation.signs 26 0xb3989840817387418173807384718741849398739871a9409740914087a3a073a341973140313270914387a1a471a37143717031))).map Grid.toRows)
private def box27686_12_gram838_run0 : Option (Grid 12) := box27686_12_gram838_run0Rows.map Grid.ofRows
private theorem box27686_12_gram838_run0_eq : (box27686_12_gram836_right.bind (run row27686Orientation.signs 26 0xb3989840817387418173807384718741849398739871a9409740914087a3a073a341973140313270914387a1a471a37143717031)) = box27686_12_gram838_run0 := by decide +kernel

private theorem box27686_12_gram838_run : box27686_12_gram836_right.bind (run row27686Orientation.signs 26 0xb3989840817387418173807384718741849398739871a9409740914087a3a073a341973140313270914387a1a471a37143717031) = box27686_12_gram838_run0 :=
  box27686_12_gram838_run0_eq

private def box27686_12_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram838_run0 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram838_left : Option (Grid 12) := box27686_12_gram838_leftRows.map Grid.ofRows
private theorem box27686_12_gram838_left_eq : splitChild? row27686Orientation.signs box27686_12_gram838_run0 0 0 1 10 (124759481587751) false = box27686_12_gram838_left := by decide +kernel

private def box27686_12_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram838_run0 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram838_right : Option (Grid 12) := box27686_12_gram838_rightRows.map Grid.ofRows
private theorem box27686_12_gram838_right_eq : splitChild? row27686Orientation.signs box27686_12_gram838_run0 0 0 1 10 (124759481587751) true = box27686_12_gram838_right := by decide +kernel

private def box27686_12_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram838_left.bind (run row27686Orientation.signs 24 0xa084a073807387a184a180917051a3415041a49050a990a4a09495749174a9839783817387a175a154a1a471a371a341))).map Grid.toRows)
private def box27686_12_gram839_run0 : Option (Grid 12) := box27686_12_gram839_run0Rows.map Grid.ofRows
private theorem box27686_12_gram839_run0_eq : (box27686_12_gram838_left.bind (run row27686Orientation.signs 24 0xa084a073807387a184a180917051a3415041a49050a990a4a09495749174a9839783817387a175a154a1a471a371a341)) = box27686_12_gram839_run0 := by decide +kernel

private theorem box27686_12_gram839_run : box27686_12_gram838_left.bind (run row27686Orientation.signs 24 0xa084a073807387a184a180917051a3415041a49050a990a4a09495749174a9839783817387a175a154a1a471a371a341) = box27686_12_gram839_run0 :=
  box27686_12_gram839_run0_eq

def box27686_12_gram839 : Tree 12 := .close 24 0xa084a073807387a184a180917051a3415041a49050a990a4a09495749174a9839783817387a175a154a1a471a371a341
private theorem box27686_12_gram839_checked : box27686_12_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram838_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram839_run (by decide +kernel)

private def box27686_12_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram838_right.bind (run row27686Orientation.signs 32 0xb273b753b792b562b352b53292a0b39852b6b265b79498a3b2a392a39783b573a2735273a0735371a341a940b398b79498a387a390a3a983b783a07375a1a471a341))).map Grid.toRows)
private def box27686_12_gram840_run0 : Option (Grid 12) := box27686_12_gram840_run0Rows.map Grid.ofRows
private theorem box27686_12_gram840_run0_eq : (box27686_12_gram838_right.bind (run row27686Orientation.signs 32 0xb273b753b792b562b352b53292a0b39852b6b265b79498a3b2a392a39783b573a2735273a0735371a341a940b398b79498a387a390a3a983b783a07375a1a471a341)) = box27686_12_gram840_run0 := by decide +kernel

private def box27686_12_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram840_run0.bind (run row27686Orientation.signs 1 0xb273))).map Grid.toRows)
private def box27686_12_gram840_run32 : Option (Grid 12) := box27686_12_gram840_run32Rows.map Grid.ofRows
private theorem box27686_12_gram840_run32_eq : (box27686_12_gram840_run0.bind (run row27686Orientation.signs 1 0xb273)) = box27686_12_gram840_run32 := by decide +kernel

private theorem box27686_12_gram840_run : box27686_12_gram838_right.bind (run row27686Orientation.signs 33 0xb273b753b792b562b352b53292a0b39852b6b265b79498a3b2a392a39783b573a2735273a0735371a341a940b398b79498a387a390a3a983b783a07375a1a471a341) = box27686_12_gram840_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb273b753b792b562b352b53292a0b39852b6b265b79498a3b2a392a39783b573a2735273a0735371a341a940b398b79498a387a390a3a983b783a07375a1a471a341 box27686_12_gram840_run0_eq (box27686_12_gram840_run32_eq)

def box27686_12_gram840 : Tree 12 := .close 33 0xb273b753b792b562b352b53292a0b39852b6b265b79498a3b2a392a39783b573a2735273a0735371a341a940b398b79498a387a390a3a983b783a07375a1a471a341
private theorem box27686_12_gram840_checked : box27686_12_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram838_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram840_run (by decide +kernel)

def box27686_12_gram838 : Tree 12 := .split 26 0xb3989840817387418173807384718741849398739871a9409740914087a3a073a341973140313270914387a1a471a37143717031 1 10 (124759481587751) box27686_12_gram839 box27686_12_gram840
private theorem box27686_12_gram838_checked : box27686_12_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram836_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram838_run box27686_12_gram838_left_eq box27686_12_gram838_right_eq box27686_12_gram839_checked box27686_12_gram840_checked

def box27686_12_gram836 : Tree 12 := .split 0 0x0 1 7 (-78228204475853) box27686_12_gram837 box27686_12_gram838
private theorem box27686_12_gram836_checked : box27686_12_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram832_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram836_run box27686_12_gram836_left_eq box27686_12_gram836_right_eq box27686_12_gram837_checked box27686_12_gram838_checked

def box27686_12_gram832 : Tree 12 := .split 4 0xa34175a1a471a941 3 7 (26281139228100) box27686_12_gram833 box27686_12_gram836
theorem box27686_12_gram832_checked : box27686_12_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram831_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram832_run box27686_12_gram832_left_eq box27686_12_gram832_right_eq box27686_12_gram833_checked box27686_12_gram836_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
