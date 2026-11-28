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
private theorem box27686_22_gram1407_run : box27686_22_gram1406_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1406_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1406_left

private def box27686_22_gram1407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1406_left 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram1407_left : Option (Grid 12) := box27686_22_gram1407_leftRows.map Grid.ofRows
private theorem box27686_22_gram1407_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1406_left 0 0 3 7 (53975386756422) false = box27686_22_gram1407_left := by decide +kernel

private def box27686_22_gram1407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1406_left 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram1407_right : Option (Grid 12) := box27686_22_gram1407_rightRows.map Grid.ofRows
private theorem box27686_22_gram1407_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1406_left 0 0 3 7 (53975386756422) true = box27686_22_gram1407_right := by decide +kernel

private def box27686_22_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1407_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_22_gram1408_run0 : Option (Grid 12) := box27686_22_gram1408_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1408_run0_eq : (box27686_22_gram1407_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_22_gram1408_run0 := by decide +kernel

private theorem box27686_22_gram1408_run : box27686_22_gram1407_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_22_gram1408_run0 :=
  box27686_22_gram1408_run0_eq

private def box27686_22_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1408_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1408_left : Option (Grid 12) := box27686_22_gram1408_leftRows.map Grid.ofRows
private theorem box27686_22_gram1408_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1408_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1408_left := by decide +kernel

private def box27686_22_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1408_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1408_right : Option (Grid 12) := box27686_22_gram1408_rightRows.map Grid.ofRows
private theorem box27686_22_gram1408_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1408_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1408_right := by decide +kernel

private def box27686_22_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1408_left.bind (run row27686Orientation.signs 29 0x90738193978387a1914081939873907387a184938193a9839783987398719740914087a32173a073a3414031327050739143a471437197317031))).map Grid.toRows)
private def box27686_22_gram1409_run0 : Option (Grid 12) := box27686_22_gram1409_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1409_run0_eq : (box27686_22_gram1408_left.bind (run row27686Orientation.signs 29 0x90738193978387a1914081939873907387a184938193a9839783987398719740914087a32173a073a3414031327050739143a471437197317031)) = box27686_22_gram1409_run0 := by decide +kernel

private theorem box27686_22_gram1409_run : box27686_22_gram1408_left.bind (run row27686Orientation.signs 29 0x90738193978387a1914081939873907387a184938193a9839783987398719740914087a32173a073a3414031327050739143a471437197317031) = box27686_22_gram1409_run0 :=
  box27686_22_gram1409_run0_eq

private def box27686_22_gram1409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1409_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1409_left : Option (Grid 12) := box27686_22_gram1409_leftRows.map Grid.ofRows
private theorem box27686_22_gram1409_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1409_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1409_left := by decide +kernel

private def box27686_22_gram1409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1409_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1409_right : Option (Grid 12) := box27686_22_gram1409_rightRows.map Grid.ofRows
private theorem box27686_22_gram1409_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1409_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1409_right := by decide +kernel

private def box27686_22_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1409_left.bind (run row27686Orientation.signs 18 0xa09797a490a4a0947094a084a9749074a9839783807387a1a481a4718471a051a3419740))).map Grid.toRows)
private def box27686_22_gram1410_run0 : Option (Grid 12) := box27686_22_gram1410_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1410_run0_eq : (box27686_22_gram1409_left.bind (run row27686Orientation.signs 18 0xa09797a490a4a0947094a084a9749074a9839783807387a1a481a4718471a051a3419740)) = box27686_22_gram1410_run0 := by decide +kernel

private theorem box27686_22_gram1410_run : box27686_22_gram1409_left.bind (run row27686Orientation.signs 18 0xa09797a490a4a0947094a084a9749074a9839783807387a1a481a4718471a051a3419740) = box27686_22_gram1410_run0 :=
  box27686_22_gram1410_run0_eq

def box27686_22_gram1410 : Tree 12 := .close 18 0xa09797a490a4a0947094a084a9749074a9839783807387a1a481a4718471a051a3419740
private theorem box27686_22_gram1410_checked : box27686_22_gram1410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1409_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1410_run (by decide +kernel)

private def box27686_22_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1409_right.bind (run row27686Orientation.signs 32 0x7152753252b6b265b2a3b573a273ba81b7818741b398b198b184917498a3b793b1938193978352739173a341a940b39897a387a390a3a9839873a07387a175a1a4718471a051a341a940))).map Grid.toRows)
private def box27686_22_gram1411_run0 : Option (Grid 12) := box27686_22_gram1411_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1411_run0_eq : (box27686_22_gram1409_right.bind (run row27686Orientation.signs 32 0x7152753252b6b265b2a3b573a273ba81b7818741b398b198b184917498a3b793b1938193978352739173a341a940b39897a387a390a3a9839873a07387a175a1a4718471a051a341a940)) = box27686_22_gram1411_run0 := by decide +kernel

private def box27686_22_gram1411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1411_run0.bind (run row27686Orientation.signs 5 0x7152753252b6b265b2a3))).map Grid.toRows)
private def box27686_22_gram1411_run32 : Option (Grid 12) := box27686_22_gram1411_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1411_run32_eq : (box27686_22_gram1411_run0.bind (run row27686Orientation.signs 5 0x7152753252b6b265b2a3)) = box27686_22_gram1411_run32 := by decide +kernel

private theorem box27686_22_gram1411_run : box27686_22_gram1409_right.bind (run row27686Orientation.signs 37 0x7152753252b6b265b2a3b573a273ba81b7818741b398b198b184917498a3b793b1938193978352739173a341a940b39897a387a390a3a9839873a07387a175a1a4718471a051a341a940) = box27686_22_gram1411_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x7152753252b6b265b2a3b573a273ba81b7818741b398b198b184917498a3b793b1938193978352739173a341a940b39897a387a390a3a9839873a07387a175a1a4718471a051a341a940 box27686_22_gram1411_run0_eq (box27686_22_gram1411_run32_eq)

def box27686_22_gram1411 : Tree 12 := .close 37 0x7152753252b6b265b2a3b573a273ba81b7818741b398b198b184917498a3b793b1938193978352739173a341a940b39897a387a390a3a9839873a07387a175a1a4718471a051a341a940
private theorem box27686_22_gram1411_checked : box27686_22_gram1411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1409_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1411_run (by decide +kernel)

def box27686_22_gram1409 : Tree 12 := .split 29 0x90738193978387a1914081939873907387a184938193a9839783987398719740914087a32173a073a3414031327050739143a471437197317031 1 10 (128174959840615) box27686_22_gram1410 box27686_22_gram1411
private theorem box27686_22_gram1409_checked : box27686_22_gram1409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1408_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1409_run box27686_22_gram1409_left_eq box27686_22_gram1409_right_eq box27686_22_gram1410_checked box27686_22_gram1411_checked

private def box27686_22_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1408_right.bind (run row27686Orientation.signs 14 0x987197409140217397314031327087a39143a471a371637143717031))).map Grid.toRows)
private def box27686_22_gram1412_run0 : Option (Grid 12) := box27686_22_gram1412_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1412_run0_eq : (box27686_22_gram1408_right.bind (run row27686Orientation.signs 14 0x987197409140217397314031327087a39143a471a371637143717031)) = box27686_22_gram1412_run0 := by decide +kernel

private theorem box27686_22_gram1412_run : box27686_22_gram1408_right.bind (run row27686Orientation.signs 14 0x987197409140217397314031327087a39143a471a371637143717031) = box27686_22_gram1412_run0 :=
  box27686_22_gram1412_run0_eq

private def box27686_22_gram1412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1412_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1412_left : Option (Grid 12) := box27686_22_gram1412_leftRows.map Grid.ofRows
private theorem box27686_22_gram1412_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1412_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1412_left := by decide +kernel

private def box27686_22_gram1412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1412_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1412_right : Option (Grid 12) := box27686_22_gram1412_rightRows.map Grid.ofRows
private theorem box27686_22_gram1412_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1412_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1412_right := by decide +kernel

private def box27686_22_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1412_left.bind (run row27686Orientation.signs 32 0xb062605250a1a091b281b198b09852b6b265b0849174819397839873b573b273827391738073b79287a184a18091b781b4819731903192a0a940b2a8b398b198b265b184917481939783b5738273917387a1a091ba81b7818471874190319840b1989174b793b19381939783807387a184a1b398917498a3879384938193a9839783b0839873a2735273a0738073987184715371a3415041a94084a787a3a983a07375a154a1a471a371a341))).map Grid.toRows)
private def box27686_22_gram1413_run0 : Option (Grid 12) := box27686_22_gram1413_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1413_run0_eq : (box27686_22_gram1412_left.bind (run row27686Orientation.signs 32 0xb062605250a1a091b281b198b09852b6b265b0849174819397839873b573b273827391738073b79287a184a18091b781b4819731903192a0a940b2a8b398b198b265b184917481939783b5738273917387a1a091ba81b7818471874190319840b1989174b793b19381939783807387a184a1b398917498a3879384938193a9839783b0839873a2735273a0738073987184715371a3415041a94084a787a3a983a07375a154a1a471a371a341)) = box27686_22_gram1413_run0 := by decide +kernel

private def box27686_22_gram1413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1413_run0.bind (run row27686Orientation.signs 32 0xb062605250a1a091b281b198b09852b6b265b0849174819397839873b573b273827391738073b79287a184a18091b781b4819731903192a0a940b2a8b398b198b265b184917481939783b5738273917387a1a091ba81b7818471874190319840b1989174b793b19381939783))).map Grid.toRows)
private def box27686_22_gram1413_run32 : Option (Grid 12) := box27686_22_gram1413_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1413_run32_eq : (box27686_22_gram1413_run0.bind (run row27686Orientation.signs 32 0xb062605250a1a091b281b198b09852b6b265b0849174819397839873b573b273827391738073b79287a184a18091b781b4819731903192a0a940b2a8b398b198b265b184917481939783b5738273917387a1a091ba81b7818471874190319840b1989174b793b19381939783)) = box27686_22_gram1413_run32 := by decide +kernel

private def box27686_22_gram1413_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1413_run32.bind (run row27686Orientation.signs 22 0xb062605250a1a091b281b198b09852b6b265b0849174819397839873b573b273827391738073b79287a184a1))).map Grid.toRows)
private def box27686_22_gram1413_run64 : Option (Grid 12) := box27686_22_gram1413_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1413_run64_eq : (box27686_22_gram1413_run32.bind (run row27686Orientation.signs 22 0xb062605250a1a091b281b198b09852b6b265b0849174819397839873b573b273827391738073b79287a184a1)) = box27686_22_gram1413_run64 := by decide +kernel

private theorem box27686_22_gram1413_run : box27686_22_gram1412_left.bind (run row27686Orientation.signs 86 0xb062605250a1a091b281b198b09852b6b265b0849174819397839873b573b273827391738073b79287a184a18091b781b4819731903192a0a940b2a8b398b198b265b184917481939783b5738273917387a1a091ba81b7818471874190319840b1989174b793b19381939783807387a184a1b398917498a3879384938193a9839783b0839873a2735273a0738073987184715371a3415041a94084a787a3a983a07375a154a1a471a371a341) = box27686_22_gram1413_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0xb062605250a1a091b281b198b09852b6b265b0849174819397839873b573b273827391738073b79287a184a18091b781b4819731903192a0a940b2a8b398b198b265b184917481939783b5738273917387a1a091ba81b7818471874190319840b1989174b793b19381939783807387a184a1b398917498a3879384938193a9839783b0839873a2735273a0738073987184715371a3415041a94084a787a3a983a07375a154a1a471a371a341 box27686_22_gram1413_run0_eq (run_from_eq row27686Orientation.signs 32 22 0xb062605250a1a091b281b198b09852b6b265b0849174819397839873b573b273827391738073b79287a184a18091b781b4819731903192a0a940b2a8b398b198b265b184917481939783b5738273917387a1a091ba81b7818471874190319840b1989174b793b19381939783 box27686_22_gram1413_run32_eq (box27686_22_gram1413_run64_eq))

def box27686_22_gram1413 : Tree 12 := .close 86 0xb062605250a1a091b281b198b09852b6b265b0849174819397839873b573b273827391738073b79287a184a18091b781b4819731903192a0a940b2a8b398b198b265b184917481939783b5738273917387a1a091ba81b7818471874190319840b1989174b793b19381939783807387a184a1b398917498a3879384938193a9839783b0839873a2735273a0738073987184715371a3415041a94084a787a3a983a07375a154a1a471a371a341
private theorem box27686_22_gram1413_checked : box27686_22_gram1413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1412_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1413_run (by decide +kernel)

private def box27686_22_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1412_right.bind (run row27686Orientation.signs 9 0xa94084a7a67587a380a3a07375a1a471a341))).map Grid.toRows)
private def box27686_22_gram1414_run0 : Option (Grid 12) := box27686_22_gram1414_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1414_run0_eq : (box27686_22_gram1412_right.bind (run row27686Orientation.signs 9 0xa94084a7a67587a380a3a07375a1a471a341)) = box27686_22_gram1414_run0 := by decide +kernel

private theorem box27686_22_gram1414_run : box27686_22_gram1412_right.bind (run row27686Orientation.signs 9 0xa94084a7a67587a380a3a07375a1a471a341) = box27686_22_gram1414_run0 :=
  box27686_22_gram1414_run0_eq

private def box27686_22_gram1414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1414_run0 0 0 3 7 (48049963321352) false).map Grid.toRows)
private def box27686_22_gram1414_left : Option (Grid 12) := box27686_22_gram1414_leftRows.map Grid.ofRows
private theorem box27686_22_gram1414_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1414_run0 0 0 3 7 (48049963321352) false = box27686_22_gram1414_left := by decide +kernel

private def box27686_22_gram1414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1414_run0 0 0 3 7 (48049963321352) true).map Grid.toRows)
private def box27686_22_gram1414_right : Option (Grid 12) := box27686_22_gram1414_rightRows.map Grid.ofRows
private theorem box27686_22_gram1414_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1414_run0 0 0 3 7 (48049963321352) true = box27686_22_gram1414_right := by decide +kernel

private def box27686_22_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1414_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b896a561a598a396a3819398738273807396729571a6218621a9409740914061a587a392a390a38193a98397839873a27382732173a073a6536352a34140313270a9409840974087a35273a073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1415_run0 : Option (Grid 12) := box27686_22_gram1415_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1415_run0_eq : (box27686_22_gram1414_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b896a561a598a396a3819398738273807396729571a6218621a9409740914061a587a392a390a38193a98397839873a27382732173a073a6536352a34140313270a9409840974087a35273a073914390436372a3715371437170313270)) = box27686_22_gram1415_run0 := by decide +kernel

private def box27686_22_gram1415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1415_run0.bind (run row27686Orientation.signs 23 0x608280726072768160818261862186b996b896a561a598a396a3819398738273807396729571a6218621a9409740))).map Grid.toRows)
private def box27686_22_gram1415_run32 : Option (Grid 12) := box27686_22_gram1415_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1415_run32_eq : (box27686_22_gram1415_run0.bind (run row27686Orientation.signs 23 0x608280726072768160818261862186b996b896a561a598a396a3819398738273807396729571a6218621a9409740)) = box27686_22_gram1415_run32 := by decide +kernel

private theorem box27686_22_gram1415_run : box27686_22_gram1414_left.bind (run row27686Orientation.signs 55 0x608280726072768160818261862186b996b896a561a598a396a3819398738273807396729571a6218621a9409740914061a587a392a390a38193a98397839873a27382732173a073a6536352a34140313270a9409840974087a35273a073914390436372a3715371437170313270) = box27686_22_gram1415_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x608280726072768160818261862186b996b896a561a598a396a3819398738273807396729571a6218621a9409740914061a587a392a390a38193a98397839873a27382732173a073a6536352a34140313270a9409840974087a35273a073914390436372a3715371437170313270 box27686_22_gram1415_run0_eq (box27686_22_gram1415_run32_eq)

def box27686_22_gram1415 : Tree 12 := .close 55 0x608280726072768160818261862186b996b896a561a598a396a3819398738273807396729571a6218621a9409740914061a587a392a390a38193a98397839873a27382732173a073a6536352a34140313270a9409840974087a35273a073914390436372a3715371437170313270
private theorem box27686_22_gram1415_checked : box27686_22_gram1415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1414_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1415_run (by decide +kernel)

private def box27686_22_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1414_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a598a396a381938273769263528741a6218621a9409740914061a58193a98397839873a273827352732173a073a653904396726352403192a032709840974087a392a38493a9839783a273527363728471a371637153714371703132709840))).map Grid.toRows)
private def box27686_22_gram1416_run0 : Option (Grid 12) := box27686_22_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1416_run0_eq : (box27686_22_gram1414_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a598a396a381938273769263528741a6218621a9409740914061a58193a98397839873a273827352732173a073a653904396726352403192a032709840974087a392a38493a9839783a273527363728471a371637153714371703132709840)) = box27686_22_gram1416_run0 := by decide +kernel

private def box27686_22_gram1416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1416_run0.bind (run row27686Orientation.signs 22 0x98b696718621762186b996b861a598a396a381938273769263528741a6218621a9409740914061a58193a983))).map Grid.toRows)
private def box27686_22_gram1416_run32 : Option (Grid 12) := box27686_22_gram1416_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1416_run32_eq : (box27686_22_gram1416_run0.bind (run row27686Orientation.signs 22 0x98b696718621762186b996b861a598a396a381938273769263528741a6218621a9409740914061a58193a983)) = box27686_22_gram1416_run32 := by decide +kernel

private theorem box27686_22_gram1416_run : box27686_22_gram1414_right.bind (run row27686Orientation.signs 54 0x98b696718621762186b996b861a598a396a381938273769263528741a6218621a9409740914061a58193a98397839873a273827352732173a073a653904396726352403192a032709840974087a392a38493a9839783a273527363728471a371637153714371703132709840) = box27686_22_gram1416_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b696718621762186b996b861a598a396a381938273769263528741a6218621a9409740914061a58193a98397839873a273827352732173a073a653904396726352403192a032709840974087a392a38493a9839783a273527363728471a371637153714371703132709840 box27686_22_gram1416_run0_eq (box27686_22_gram1416_run32_eq)

def box27686_22_gram1416 : Tree 12 := .close 54 0x98b696718621762186b996b861a598a396a381938273769263528741a6218621a9409740914061a58193a98397839873a273827352732173a073a653904396726352403192a032709840974087a392a38493a9839783a273527363728471a371637153714371703132709840
private theorem box27686_22_gram1416_checked : box27686_22_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1414_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1416_run (by decide +kernel)

def box27686_22_gram1414 : Tree 12 := .split 9 0xa94084a7a67587a380a3a07375a1a471a341 3 7 (48049963321352) box27686_22_gram1415 box27686_22_gram1416
private theorem box27686_22_gram1414_checked : box27686_22_gram1414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1412_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1414_run box27686_22_gram1414_left_eq box27686_22_gram1414_right_eq box27686_22_gram1415_checked box27686_22_gram1416_checked

def box27686_22_gram1412 : Tree 12 := .split 14 0x987197409140217397314031327087a39143a471a371637143717031 1 10 (128174959840615) box27686_22_gram1413 box27686_22_gram1414
private theorem box27686_22_gram1412_checked : box27686_22_gram1412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1408_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1412_run box27686_22_gram1412_left_eq box27686_22_gram1412_right_eq box27686_22_gram1413_checked box27686_22_gram1414_checked

def box27686_22_gram1408 : Tree 12 := .split 2 0x92303270 1 7 (-82539853424831) box27686_22_gram1409 box27686_22_gram1412
private theorem box27686_22_gram1408_checked : box27686_22_gram1408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1407_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1408_run box27686_22_gram1408_left_eq box27686_22_gram1408_right_eq box27686_22_gram1409_checked box27686_22_gram1412_checked

private def box27686_22_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1407_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_22_gram1417_run0 : Option (Grid 12) := box27686_22_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1417_run0_eq : (box27686_22_gram1407_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_22_gram1417_run0 := by decide +kernel

private theorem box27686_22_gram1417_run : box27686_22_gram1407_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_22_gram1417_run0 :=
  box27686_22_gram1417_run0_eq

private def box27686_22_gram1417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1417_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1417_left : Option (Grid 12) := box27686_22_gram1417_leftRows.map Grid.ofRows
private theorem box27686_22_gram1417_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1417_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1417_left := by decide +kernel

private def box27686_22_gram1417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1417_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1417_right : Option (Grid 12) := box27686_22_gram1417_rightRows.map Grid.ofRows
private theorem box27686_22_gram1417_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1417_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1417_right := by decide +kernel

private def box27686_22_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1417_left.bind (run row27686Orientation.signs 24 0x849381939873984084a787938493987150319740914087a380a35371a3414031a0735073914375a1a471437197317031))).map Grid.toRows)
private def box27686_22_gram1418_run0 : Option (Grid 12) := box27686_22_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1418_run0_eq : (box27686_22_gram1417_left.bind (run row27686Orientation.signs 24 0x849381939873984084a787938493987150319740914087a380a35371a3414031a0735073914375a1a471437197317031)) = box27686_22_gram1418_run0 := by decide +kernel

private theorem box27686_22_gram1418_run : box27686_22_gram1417_left.bind (run row27686Orientation.signs 24 0x849381939873984084a787938493987150319740914087a380a35371a3414031a0735073914375a1a471437197317031) = box27686_22_gram1418_run0 :=
  box27686_22_gram1418_run0_eq

private def box27686_22_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1418_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1418_left : Option (Grid 12) := box27686_22_gram1418_leftRows.map Grid.ofRows
private theorem box27686_22_gram1418_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1418_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1418_left := by decide +kernel

private def box27686_22_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1418_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1418_right : Option (Grid 12) := box27686_22_gram1418_rightRows.map Grid.ofRows
private theorem box27686_22_gram1418_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1418_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1418_right := by decide +kernel

private def box27686_22_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1418_left.bind (run row27686Orientation.signs 13 0x981091a490a4a084a9749174a9839783807387a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram1419_run0 : Option (Grid 12) := box27686_22_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1419_run0_eq : (box27686_22_gram1418_left.bind (run row27686Orientation.signs 13 0x981091a490a4a084a9749174a9839783807387a1a471a051a341)) = box27686_22_gram1419_run0 := by decide +kernel

private theorem box27686_22_gram1419_run : box27686_22_gram1418_left.bind (run row27686Orientation.signs 13 0x981091a490a4a084a9749174a9839783807387a1a471a051a341) = box27686_22_gram1419_run0 :=
  box27686_22_gram1419_run0_eq

def box27686_22_gram1419 : Tree 12 := .close 13 0x981091a490a4a084a9749174a9839783807387a1a471a051a341
private theorem box27686_22_gram1419_checked : box27686_22_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1418_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1419_run (by decide +kernel)

private def box27686_22_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1418_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b792b562b28182718741b7a8b398b19852b6b265b184917498a3b2a381939783b5738273917387a1ba81b7818741a34184a092a021a0a490a940b398b198917498a390a3b79381939783b183a2735273917321738073a0518741a3415031a4903270a940b39884a7917498a397a387a390a3a983987353717051a341a94087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram1420_run0 : Option (Grid 12) := box27686_22_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1420_run0_eq : (box27686_22_gram1418_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b792b562b28182718741b7a8b398b19852b6b265b184917498a3b2a381939783b5738273917387a1ba81b7818741a34184a092a021a0a490a940b398b198917498a390a3b79381939783b183a2735273917321738073a0518741a3415031a4903270a940b39884a7917498a397a387a390a3a983987353717051a341a94087a3a07375a1a471a051a341)) = box27686_22_gram1420_run0 := by decide +kernel

private def box27686_22_gram1420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1420_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b792b562b28182718741b7a8b398b19852b6b265b184917498a3b2a381939783b5738273917387a1ba81b7818741a34184a092a021a0a490a940b398b198917498a390a3b79381939783))).map Grid.toRows)
private def box27686_22_gram1420_run32 : Option (Grid 12) := box27686_22_gram1420_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1420_run32_eq : (box27686_22_gram1420_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b792b562b28182718741b7a8b398b19852b6b265b184917498a3b2a381939783b5738273917387a1ba81b7818741a34184a092a021a0a490a940b398b198917498a390a3b79381939783)) = box27686_22_gram1420_run32 := by decide +kernel

private def box27686_22_gram1420_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1420_run32.bind (run row27686Orientation.signs 9 0x52b6b573b273b753b792b562b28182718741))).map Grid.toRows)
private def box27686_22_gram1420_run64 : Option (Grid 12) := box27686_22_gram1420_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1420_run64_eq : (box27686_22_gram1420_run32.bind (run row27686Orientation.signs 9 0x52b6b573b273b753b792b562b28182718741)) = box27686_22_gram1420_run64 := by decide +kernel

private theorem box27686_22_gram1420_run : box27686_22_gram1418_right.bind (run row27686Orientation.signs 73 0x52b6b573b273b753b792b562b28182718741b7a8b398b19852b6b265b184917498a3b2a381939783b5738273917387a1ba81b7818741a34184a092a021a0a490a940b398b198917498a390a3b79381939783b183a2735273917321738073a0518741a3415031a4903270a940b39884a7917498a397a387a390a3a983987353717051a341a94087a3a07375a1a471a051a341) = box27686_22_gram1420_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x52b6b573b273b753b792b562b28182718741b7a8b398b19852b6b265b184917498a3b2a381939783b5738273917387a1ba81b7818741a34184a092a021a0a490a940b398b198917498a390a3b79381939783b183a2735273917321738073a0518741a3415031a4903270a940b39884a7917498a397a387a390a3a983987353717051a341a94087a3a07375a1a471a051a341 box27686_22_gram1420_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x52b6b573b273b753b792b562b28182718741b7a8b398b19852b6b265b184917498a3b2a381939783b5738273917387a1ba81b7818741a34184a092a021a0a490a940b398b198917498a390a3b79381939783 box27686_22_gram1420_run32_eq (box27686_22_gram1420_run64_eq))

def box27686_22_gram1420 : Tree 12 := .close 73 0x52b6b573b273b753b792b562b28182718741b7a8b398b19852b6b265b184917498a3b2a381939783b5738273917387a1ba81b7818741a34184a092a021a0a490a940b398b198917498a390a3b79381939783b183a2735273917321738073a0518741a3415031a4903270a940b39884a7917498a397a387a390a3a983987353717051a341a94087a3a07375a1a471a051a341
private theorem box27686_22_gram1420_checked : box27686_22_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1418_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1420_run (by decide +kernel)

def box27686_22_gram1418 : Tree 12 := .split 24 0x849381939873984084a787938493987150319740914087a380a35371a3414031a0735073914375a1a471437197317031 1 10 (128174959840615) box27686_22_gram1419 box27686_22_gram1420
private theorem box27686_22_gram1418_checked : box27686_22_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1417_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1418_run box27686_22_gram1418_left_eq box27686_22_gram1418_right_eq box27686_22_gram1419_checked box27686_22_gram1420_checked

private def box27686_22_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1417_right.bind (run row27686Orientation.signs 10 0x97409140403132709143a4716371437197317031))).map Grid.toRows)
private def box27686_22_gram1421_run0 : Option (Grid 12) := box27686_22_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1421_run0_eq : (box27686_22_gram1417_right.bind (run row27686Orientation.signs 10 0x97409140403132709143a4716371437197317031)) = box27686_22_gram1421_run0 := by decide +kernel

private theorem box27686_22_gram1421_run : box27686_22_gram1417_right.bind (run row27686Orientation.signs 10 0x97409140403132709143a4716371437197317031) = box27686_22_gram1421_run0 :=
  box27686_22_gram1421_run0_eq

private def box27686_22_gram1421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1421_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1421_left : Option (Grid 12) := box27686_22_gram1421_leftRows.map Grid.ofRows
private theorem box27686_22_gram1421_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1421_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1421_left := by decide +kernel

private def box27686_22_gram1421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1421_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1421_right : Option (Grid 12) := box27686_22_gram1421_rightRows.map Grid.ofRows
private theorem box27686_22_gram1421_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1421_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1421_right := by decide +kernel

private def box27686_22_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1421_left.bind (run row27686Orientation.signs 22 0x97319174978387a181939173984091749783807387a184a184718793849381939873987187a3a471a371a341))).map Grid.toRows)
private def box27686_22_gram1422_run0 : Option (Grid 12) := box27686_22_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1422_run0_eq : (box27686_22_gram1421_left.bind (run row27686Orientation.signs 22 0x97319174978387a181939173984091749783807387a184a184718793849381939873987187a3a471a371a341)) = box27686_22_gram1422_run0 := by decide +kernel

private theorem box27686_22_gram1422_run : box27686_22_gram1421_left.bind (run row27686Orientation.signs 22 0x97319174978387a181939173984091749783807387a184a184718793849381939873987187a3a471a371a341) = box27686_22_gram1422_run0 :=
  box27686_22_gram1422_run0_eq

def box27686_22_gram1422 : Tree 12 := .close 22 0x97319174978387a181939173984091749783807387a184a184718793849381939873987187a3a471a371a341
private theorem box27686_22_gram1422_checked : box27686_22_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1421_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1422_run (by decide +kernel)

private def box27686_22_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1421_right.bind (run row27686Orientation.signs 13 0x9840a0738073507376536372537184a7a67587a375a1a471a341))).map Grid.toRows)
private def box27686_22_gram1423_run0 : Option (Grid 12) := box27686_22_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1423_run0_eq : (box27686_22_gram1421_right.bind (run row27686Orientation.signs 13 0x9840a0738073507376536372537184a7a67587a375a1a471a341)) = box27686_22_gram1423_run0 := by decide +kernel

private theorem box27686_22_gram1423_run : box27686_22_gram1421_right.bind (run row27686Orientation.signs 13 0x9840a0738073507376536372537184a7a67587a375a1a471a341) = box27686_22_gram1423_run0 :=
  box27686_22_gram1423_run0_eq

private def box27686_22_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1423_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1423_left : Option (Grid 12) := box27686_22_gram1423_leftRows.map Grid.ofRows
private theorem box27686_22_gram1423_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1423_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1423_left := by decide +kernel

private def box27686_22_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1423_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1423_right : Option (Grid 12) := box27686_22_gram1423_rightRows.map Grid.ofRows
private theorem box27686_22_gram1423_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1423_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1423_right := by decide +kernel

private def box27686_22_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1423_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a19671957184718621762186b996b861a598a396a381938273769263528741a621862192a0a9409740914061a587a392a38193a98397839873a273827352732173a653904363528471a0518741a341503140313270a940974084a787a38493527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1424_run0 : Option (Grid 12) := box27686_22_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1424_run0_eq : (box27686_22_gram1423_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a19671957184718621762186b996b861a598a396a381938273769263528741a621862192a0a9409740914061a587a392a38193a98397839873a273827352732173a653904363528471a0518741a341503140313270a940974084a787a38493527391436372a3715371437170313270)) = box27686_22_gram1424_run0 := by decide +kernel

private def box27686_22_gram1424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1424_run0.bind (run row27686Orientation.signs 29 0x409898b696759783807387a19671957184718621762186b996b861a598a396a381938273769263528741a621862192a0a9409740914061a587a3))).map Grid.toRows)
private def box27686_22_gram1424_run32 : Option (Grid 12) := box27686_22_gram1424_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1424_run32_eq : (box27686_22_gram1424_run0.bind (run row27686Orientation.signs 29 0x409898b696759783807387a19671957184718621762186b996b861a598a396a381938273769263528741a621862192a0a9409740914061a587a3)) = box27686_22_gram1424_run32 := by decide +kernel

private theorem box27686_22_gram1424_run : box27686_22_gram1423_left.bind (run row27686Orientation.signs 61 0x409898b696759783807387a19671957184718621762186b996b861a598a396a381938273769263528741a621862192a0a9409740914061a587a392a38193a98397839873a273827352732173a653904363528471a0518741a341503140313270a940974084a787a38493527391436372a3715371437170313270) = box27686_22_gram1424_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x409898b696759783807387a19671957184718621762186b996b861a598a396a381938273769263528741a621862192a0a9409740914061a587a392a38193a98397839873a273827352732173a653904363528471a0518741a341503140313270a940974084a787a38493527391436372a3715371437170313270 box27686_22_gram1424_run0_eq (box27686_22_gram1424_run32_eq)

def box27686_22_gram1424 : Tree 12 := .close 61 0x409898b696759783807387a19671957184718621762186b996b861a598a396a381938273769263528741a621862192a0a9409740914061a587a392a38193a98397839873a273827352732173a653904363528471a0518741a341503140313270a940974084a787a38493527391436372a3715371437170313270
private theorem box27686_22_gram1424_checked : box27686_22_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1423_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1424_run (by decide +kernel)

private def box27686_22_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1423_right.bind (run row27686Orientation.signs 32 0x98b696759783967195718621762186b996b861a582739173769287a1a621862186b961a598a396a392a381939783a2738273a653635287a1874184a092a032a0a940974091408193a9839873527321738073a051a341503140313270974087a38493914390436372a3716371537143717031))).map Grid.toRows)
private def box27686_22_gram1425_run0 : Option (Grid 12) := box27686_22_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1425_run0_eq : (box27686_22_gram1423_right.bind (run row27686Orientation.signs 32 0x98b696759783967195718621762186b996b861a582739173769287a1a621862186b961a598a396a392a381939783a2738273a653635287a1874184a092a032a0a940974091408193a9839873527321738073a051a341503140313270974087a38493914390436372a3716371537143717031)) = box27686_22_gram1425_run0 := by decide +kernel

private def box27686_22_gram1425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1425_run0.bind (run row27686Orientation.signs 25 0x98b696759783967195718621762186b996b861a582739173769287a1a621862186b961a598a396a392a381939783a2738273))).map Grid.toRows)
private def box27686_22_gram1425_run32 : Option (Grid 12) := box27686_22_gram1425_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1425_run32_eq : (box27686_22_gram1425_run0.bind (run row27686Orientation.signs 25 0x98b696759783967195718621762186b996b861a582739173769287a1a621862186b961a598a396a392a381939783a2738273)) = box27686_22_gram1425_run32 := by decide +kernel

private theorem box27686_22_gram1425_run : box27686_22_gram1423_right.bind (run row27686Orientation.signs 57 0x98b696759783967195718621762186b996b861a582739173769287a1a621862186b961a598a396a392a381939783a2738273a653635287a1874184a092a032a0a940974091408193a9839873527321738073a051a341503140313270974087a38493914390436372a3716371537143717031) = box27686_22_gram1425_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b696759783967195718621762186b996b861a582739173769287a1a621862186b961a598a396a392a381939783a2738273a653635287a1874184a092a032a0a940974091408193a9839873527321738073a051a341503140313270974087a38493914390436372a3716371537143717031 box27686_22_gram1425_run0_eq (box27686_22_gram1425_run32_eq)

def box27686_22_gram1425 : Tree 12 := .close 57 0x98b696759783967195718621762186b996b861a582739173769287a1a621862186b961a598a396a392a381939783a2738273a653635287a1874184a092a032a0a940974091408193a9839873527321738073a051a341503140313270974087a38493914390436372a3716371537143717031
private theorem box27686_22_gram1425_checked : box27686_22_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1423_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1425_run (by decide +kernel)

def box27686_22_gram1423 : Tree 12 := .split 13 0x9840a0738073507376536372537184a7a67587a375a1a471a341 3 7 (59900810191492) box27686_22_gram1424 box27686_22_gram1425
private theorem box27686_22_gram1423_checked : box27686_22_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1421_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1423_run box27686_22_gram1423_left_eq box27686_22_gram1423_right_eq box27686_22_gram1424_checked box27686_22_gram1425_checked

def box27686_22_gram1421 : Tree 12 := .split 10 0x97409140403132709143a4716371437197317031 1 10 (128174959840615) box27686_22_gram1422 box27686_22_gram1423
private theorem box27686_22_gram1421_checked : box27686_22_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1417_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1421_run box27686_22_gram1421_left_eq box27686_22_gram1421_right_eq box27686_22_gram1422_checked box27686_22_gram1423_checked

def box27686_22_gram1417 : Tree 12 := .split 2 0x92303270 1 7 (-82539853424831) box27686_22_gram1418 box27686_22_gram1421
private theorem box27686_22_gram1417_checked : box27686_22_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1407_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1417_run box27686_22_gram1417_left_eq box27686_22_gram1417_right_eq box27686_22_gram1418_checked box27686_22_gram1421_checked

def box27686_22_gram1407 : Tree 12 := .split 0 0x0 3 7 (53975386756422) box27686_22_gram1408 box27686_22_gram1417
theorem box27686_22_gram1407_checked : box27686_22_gram1407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1406_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1407_run box27686_22_gram1407_left_eq box27686_22_gram1407_right_eq box27686_22_gram1408_checked box27686_22_gram1417_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
