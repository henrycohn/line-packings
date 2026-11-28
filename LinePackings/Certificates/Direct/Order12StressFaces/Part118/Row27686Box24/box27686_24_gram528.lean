module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram527_left.bind (run row27686Orientation.signs 5 0x97419831403191434371))).map Grid.toRows)
private def box27686_24_gram528_run0 : Option (Grid 12) := box27686_24_gram528_run0Rows.map Grid.ofRows
private theorem box27686_24_gram528_run0_eq : (box27686_24_gram527_left.bind (run row27686Orientation.signs 5 0x97419831403191434371)) = box27686_24_gram528_run0 := by decide +kernel

private theorem box27686_24_gram528_run : box27686_24_gram527_left.bind (run row27686Orientation.signs 5 0x97419831403191434371) = box27686_24_gram528_run0 :=
  box27686_24_gram528_run0_eq

private def box27686_24_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram528_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram528_left : Option (Grid 12) := box27686_24_gram528_leftRows.map Grid.ofRows
private theorem box27686_24_gram528_left_eq : splitChild? row27686Orientation.signs box27686_24_gram528_run0 0 0 1 10 (151587809946824) false = box27686_24_gram528_left := by decide +kernel

private def box27686_24_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram528_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram528_right : Option (Grid 12) := box27686_24_gram528_rightRows.map Grid.ofRows
private theorem box27686_24_gram528_right_eq : splitChild? row27686Orientation.signs box27686_24_gram528_run0 0 0 1 10 (151587809946824) true = box27686_24_gram528_right := by decide +kernel

private def box27686_24_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram528_left.bind (run row27686Orientation.signs 11 0x87a380a38493a341a04184a787a3807387a1a471a341))).map Grid.toRows)
private def box27686_24_gram529_run0 : Option (Grid 12) := box27686_24_gram529_run0Rows.map Grid.ofRows
private theorem box27686_24_gram529_run0_eq : (box27686_24_gram528_left.bind (run row27686Orientation.signs 11 0x87a380a38493a341a04184a787a3807387a1a471a341)) = box27686_24_gram529_run0 := by decide +kernel

private theorem box27686_24_gram529_run : box27686_24_gram528_left.bind (run row27686Orientation.signs 11 0x87a380a38493a341a04184a787a3807387a1a471a341) = box27686_24_gram529_run0 :=
  box27686_24_gram529_run0_eq

private def box27686_24_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram529_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram529_left : Option (Grid 12) := box27686_24_gram529_leftRows.map Grid.ofRows
private theorem box27686_24_gram529_left_eq : splitChild? row27686Orientation.signs box27686_24_gram529_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram529_left := by decide +kernel

private def box27686_24_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram529_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram529_right : Option (Grid 12) := box27686_24_gram529_rightRows.map Grid.ofRows
private theorem box27686_24_gram529_right_eq : splitChild? row27686Orientation.signs box27686_24_gram529_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram529_right := by decide +kernel

private def box27686_24_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram529_left.bind (run row27686Orientation.signs 18 0x9140b398987387939783a0419840974087a38493807375a1a4718471a371437170319840))).map Grid.toRows)
private def box27686_24_gram530_run0 : Option (Grid 12) := box27686_24_gram530_run0Rows.map Grid.ofRows
private theorem box27686_24_gram530_run0_eq : (box27686_24_gram529_left.bind (run row27686Orientation.signs 18 0x9140b398987387939783a0419840974087a38493807375a1a4718471a371437170319840)) = box27686_24_gram530_run0 := by decide +kernel

private theorem box27686_24_gram530_run : box27686_24_gram529_left.bind (run row27686Orientation.signs 18 0x9140b398987387939783a0419840974087a38493807375a1a4718471a371437170319840) = box27686_24_gram530_run0 :=
  box27686_24_gram530_run0_eq

private def box27686_24_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram530_run0 0 0 3 7 (-22112221893231) false).map Grid.toRows)
private def box27686_24_gram530_left : Option (Grid 12) := box27686_24_gram530_leftRows.map Grid.ofRows
private theorem box27686_24_gram530_left_eq : splitChild? row27686Orientation.signs box27686_24_gram530_run0 0 0 3 7 (-22112221893231) false = box27686_24_gram530_left := by decide +kernel

private def box27686_24_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram530_run0 0 0 3 7 (-22112221893231) true).map Grid.toRows)
private def box27686_24_gram530_right : Option (Grid 12) := box27686_24_gram530_rightRows.map Grid.ofRows
private theorem box27686_24_gram530_right_eq : splitChild? row27686Orientation.signs box27686_24_gram530_run0 0 0 3 7 (-22112221893231) true = box27686_24_gram530_right := by decide +kernel

private def box27686_24_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram530_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b398b1988793987391738173ba813270a9409740b19887a3b1939873527391738173a073a371537170313270))).map Grid.toRows)
private def box27686_24_gram531_run0 : Option (Grid 12) := box27686_24_gram531_run0Rows.map Grid.ofRows
private theorem box27686_24_gram531_run0_eq : (box27686_24_gram530_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b398b1988793987391738173ba813270a9409740b19887a3b1939873527391738173a073a371537170313270)) = box27686_24_gram531_run0 := by decide +kernel

private theorem box27686_24_gram531_run : box27686_24_gram530_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b398b1988793987391738173ba813270a9409740b19887a3b1939873527391738173a073a371537170313270) = box27686_24_gram531_run0 :=
  box27686_24_gram531_run0_eq

def box27686_24_gram531 : Tree 12 := .close 30 0x52b6b265b573b273b781b3a9a9b8b7a8b398b1988793987391738173ba813270a9409740b19887a3b1939873527391738173a073a371537170313270
private theorem box27686_24_gram531_checked : box27686_24_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram530_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram531_run (by decide +kernel)

private def box27686_24_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram530_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b781b3a9a9b8b7a8b398b198b26587939873b573527391738173ba81b78153713270a9409740b398b198b79487a3b19397839083987391738173a07380737031))).map Grid.toRows)
private def box27686_24_gram532_run0 : Option (Grid 12) := box27686_24_gram532_run0Rows.map Grid.ofRows
private theorem box27686_24_gram532_run0_eq : (box27686_24_gram530_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b781b3a9a9b8b7a8b398b198b26587939873b573527391738173ba81b78153713270a9409740b398b198b79487a3b19397839083987391738173a07380737031)) = box27686_24_gram532_run0 := by decide +kernel

private def box27686_24_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram532_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b732))).map Grid.toRows)
private def box27686_24_gram532_run32 : Option (Grid 12) := box27686_24_gram532_run32Rows.map Grid.ofRows
private theorem box27686_24_gram532_run32_eq : (box27686_24_gram532_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b732)) = box27686_24_gram532_run32 := by decide +kernel

private theorem box27686_24_gram532_run : box27686_24_gram530_right.bind (run row27686Orientation.signs 37 0x52b6b265b573b273b732b781b3a9a9b8b7a8b398b198b26587939873b573527391738173ba81b78153713270a9409740b398b198b79487a3b19397839083987391738173a07380737031) = box27686_24_gram532_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b273b732b781b3a9a9b8b7a8b398b198b26587939873b573527391738173ba81b78153713270a9409740b398b198b79487a3b19397839083987391738173a07380737031 box27686_24_gram532_run0_eq (box27686_24_gram532_run32_eq)

def box27686_24_gram532 : Tree 12 := .close 37 0x52b6b265b573b273b732b781b3a9a9b8b7a8b398b198b26587939873b573527391738173ba81b78153713270a9409740b398b198b79487a3b19397839083987391738173a07380737031
private theorem box27686_24_gram532_checked : box27686_24_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram530_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram532_run (by decide +kernel)

def box27686_24_gram530 : Tree 12 := .split 18 0x9140b398987387939783a0419840974087a38493807375a1a4718471a371437170319840 3 7 (-22112221893231) box27686_24_gram531 box27686_24_gram532
private theorem box27686_24_gram530_checked : box27686_24_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram529_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram530_run box27686_24_gram530_left_eq box27686_24_gram530_right_eq box27686_24_gram531_checked box27686_24_gram532_checked

private def box27686_24_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram529_right.bind (run row27686Orientation.signs 30 0x6320b3988793987360529740914090a35273a041503140313270a940984087a380a38493a9838073a07287a175a1a4718471a3715371437170319840))).map Grid.toRows)
private def box27686_24_gram533_run0 : Option (Grid 12) := box27686_24_gram533_run0Rows.map Grid.ofRows
private theorem box27686_24_gram533_run0_eq : (box27686_24_gram529_right.bind (run row27686Orientation.signs 30 0x6320b3988793987360529740914090a35273a041503140313270a940984087a380a38493a9838073a07287a175a1a4718471a3715371437170319840)) = box27686_24_gram533_run0 := by decide +kernel

private theorem box27686_24_gram533_run : box27686_24_gram529_right.bind (run row27686Orientation.signs 30 0x6320b3988793987360529740914090a35273a041503140313270a940984087a380a38493a9838073a07287a175a1a4718471a3715371437170319840) = box27686_24_gram533_run0 :=
  box27686_24_gram533_run0_eq

private def box27686_24_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram533_run0 0 0 3 7 (-22112221893231) false).map Grid.toRows)
private def box27686_24_gram533_left : Option (Grid 12) := box27686_24_gram533_leftRows.map Grid.ofRows
private theorem box27686_24_gram533_left_eq : splitChild? row27686Orientation.signs box27686_24_gram533_run0 0 0 3 7 (-22112221893231) false = box27686_24_gram533_left := by decide +kernel

private def box27686_24_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram533_run0 0 0 3 7 (-22112221893231) true).map Grid.toRows)
private def box27686_24_gram533_right : Option (Grid 12) := box27686_24_gram533_rightRows.map Grid.ofRows
private theorem box27686_24_gram533_right_eq : splitChild? row27686Orientation.signs box27686_24_gram533_run0 0 0 3 7 (-22112221893231) true = box27686_24_gram533_right := by decide +kernel

private def box27686_24_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram533_left.bind (run row27686Orientation.signs 32 0x85b995b685b6b573b352b732b78185719621862191409610b7a8b398b19861a5b26592a38793b1939873b57395738173a653b79263526052ba3292a0a9409740b398b2658793928390839873b573a27382735273917321735371a0418041973150314031327097409140b398b79487a375a390a380a38493a983b7839873a3715371437197317031))).map Grid.toRows)
private def box27686_24_gram534_run0 : Option (Grid 12) := box27686_24_gram534_run0Rows.map Grid.ofRows
private theorem box27686_24_gram534_run0_eq : (box27686_24_gram533_left.bind (run row27686Orientation.signs 32 0x85b995b685b6b573b352b732b78185719621862191409610b7a8b398b19861a5b26592a38793b1939873b57395738173a653b79263526052ba3292a0a9409740b398b2658793928390839873b573a27382735273917321735371a0418041973150314031327097409140b398b79487a375a390a380a38493a983b7839873a3715371437197317031)) = box27686_24_gram534_run0 := by decide +kernel

private def box27686_24_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram534_run0.bind (run row27686Orientation.signs 32 0x85b995b685b6b573b352b732b78185719621862191409610b7a8b398b19861a5b26592a38793b1939873b57395738173a653b79263526052ba3292a0a9409740b398b26587939283))).map Grid.toRows)
private def box27686_24_gram534_run32 : Option (Grid 12) := box27686_24_gram534_run32Rows.map Grid.ofRows
private theorem box27686_24_gram534_run32_eq : (box27686_24_gram534_run0.bind (run row27686Orientation.signs 32 0x85b995b685b6b573b352b732b78185719621862191409610b7a8b398b19861a5b26592a38793b1939873b57395738173a653b79263526052ba3292a0a9409740b398b26587939283)) = box27686_24_gram534_run32 := by decide +kernel

private def box27686_24_gram534_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram534_run32.bind (run row27686Orientation.signs 4 0x85b995b685b6b573))).map Grid.toRows)
private def box27686_24_gram534_run64 : Option (Grid 12) := box27686_24_gram534_run64Rows.map Grid.ofRows
private theorem box27686_24_gram534_run64_eq : (box27686_24_gram534_run32.bind (run row27686Orientation.signs 4 0x85b995b685b6b573)) = box27686_24_gram534_run64 := by decide +kernel

private theorem box27686_24_gram534_run : box27686_24_gram533_left.bind (run row27686Orientation.signs 68 0x85b995b685b6b573b352b732b78185719621862191409610b7a8b398b19861a5b26592a38793b1939873b57395738173a653b79263526052ba3292a0a9409740b398b2658793928390839873b573a27382735273917321735371a0418041973150314031327097409140b398b79487a375a390a380a38493a983b7839873a3715371437197317031) = box27686_24_gram534_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x85b995b685b6b573b352b732b78185719621862191409610b7a8b398b19861a5b26592a38793b1939873b57395738173a653b79263526052ba3292a0a9409740b398b2658793928390839873b573a27382735273917321735371a0418041973150314031327097409140b398b79487a375a390a380a38493a983b7839873a3715371437197317031 box27686_24_gram534_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x85b995b685b6b573b352b732b78185719621862191409610b7a8b398b19861a5b26592a38793b1939873b57395738173a653b79263526052ba3292a0a9409740b398b26587939283 box27686_24_gram534_run32_eq (box27686_24_gram534_run64_eq))

def box27686_24_gram534 : Tree 12 := .close 68 0x85b995b685b6b573b352b732b78185719621862191409610b7a8b398b19861a5b26592a38793b1939873b57395738173a653b79263526052ba3292a0a9409740b398b2658793928390839873b573a27382735273917321735371a0418041973150314031327097409140b398b79487a375a390a380a38493a983b7839873a3715371437197317031
private theorem box27686_24_gram534_checked : box27686_24_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram533_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram534_run (by decide +kernel)

private def box27686_24_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram533_right.bind (run row27686Orientation.signs 32 0x536263b996b8b3759673b732763286b996b863b8b7a8b375b265b5737653b792ba3286b9b7a8b26592a3b573b792ba32862192a0a9409740961061a5b2659083b57381738073a653635260525031b398b79492a38793b7839873a273827352739173217353713270a9409740b39887a375a3879390839873a0738073a37153717031))).map Grid.toRows)
private def box27686_24_gram535_run0 : Option (Grid 12) := box27686_24_gram535_run0Rows.map Grid.ofRows
private theorem box27686_24_gram535_run0_eq : (box27686_24_gram533_right.bind (run row27686Orientation.signs 32 0x536263b996b8b3759673b732763286b996b863b8b7a8b375b265b5737653b792ba3286b9b7a8b26592a3b573b792ba32862192a0a9409740961061a5b2659083b57381738073a653635260525031b398b79492a38793b7839873a273827352739173217353713270a9409740b39887a375a3879390839873a0738073a37153717031)) = box27686_24_gram535_run0 := by decide +kernel

private def box27686_24_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram535_run0.bind (run row27686Orientation.signs 32 0x536263b996b8b3759673b732763286b996b863b8b7a8b375b265b5737653b792ba3286b9b7a8b26592a3b573b792ba32862192a0a9409740961061a5b2659083b573))).map Grid.toRows)
private def box27686_24_gram535_run32 : Option (Grid 12) := box27686_24_gram535_run32Rows.map Grid.ofRows
private theorem box27686_24_gram535_run32_eq : (box27686_24_gram535_run0.bind (run row27686Orientation.signs 32 0x536263b996b8b3759673b732763286b996b863b8b7a8b375b265b5737653b792ba3286b9b7a8b26592a3b573b792ba32862192a0a9409740961061a5b2659083b573)) = box27686_24_gram535_run32 := by decide +kernel

private def box27686_24_gram535_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram535_run32.bind (run row27686Orientation.signs 1 0x5362))).map Grid.toRows)
private def box27686_24_gram535_run64 : Option (Grid 12) := box27686_24_gram535_run64Rows.map Grid.ofRows
private theorem box27686_24_gram535_run64_eq : (box27686_24_gram535_run32.bind (run row27686Orientation.signs 1 0x5362)) = box27686_24_gram535_run64 := by decide +kernel

private theorem box27686_24_gram535_run : box27686_24_gram533_right.bind (run row27686Orientation.signs 65 0x536263b996b8b3759673b732763286b996b863b8b7a8b375b265b5737653b792ba3286b9b7a8b26592a3b573b792ba32862192a0a9409740961061a5b2659083b57381738073a653635260525031b398b79492a38793b7839873a273827352739173217353713270a9409740b39887a375a3879390839873a0738073a37153717031) = box27686_24_gram535_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x536263b996b8b3759673b732763286b996b863b8b7a8b375b265b5737653b792ba3286b9b7a8b26592a3b573b792ba32862192a0a9409740961061a5b2659083b57381738073a653635260525031b398b79492a38793b7839873a273827352739173217353713270a9409740b39887a375a3879390839873a0738073a37153717031 box27686_24_gram535_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x536263b996b8b3759673b732763286b996b863b8b7a8b375b265b5737653b792ba3286b9b7a8b26592a3b573b792ba32862192a0a9409740961061a5b2659083b573 box27686_24_gram535_run32_eq (box27686_24_gram535_run64_eq))

def box27686_24_gram535 : Tree 12 := .close 65 0x536263b996b8b3759673b732763286b996b863b8b7a8b375b265b5737653b792ba3286b9b7a8b26592a3b573b792ba32862192a0a9409740961061a5b2659083b57381738073a653635260525031b398b79492a38793b7839873a273827352739173217353713270a9409740b39887a375a3879390839873a0738073a37153717031
private theorem box27686_24_gram535_checked : box27686_24_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram533_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram535_run (by decide +kernel)

def box27686_24_gram533 : Tree 12 := .split 30 0x6320b3988793987360529740914090a35273a041503140313270a940984087a380a38493a9838073a07287a175a1a4718471a3715371437170319840 3 7 (-22112221893231) box27686_24_gram534 box27686_24_gram535
private theorem box27686_24_gram533_checked : box27686_24_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram529_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram533_run box27686_24_gram533_left_eq box27686_24_gram533_right_eq box27686_24_gram534_checked box27686_24_gram535_checked

def box27686_24_gram529 : Tree 12 := .split 11 0x87a380a38493a341a04184a787a3807387a1a471a341 1 7 (-106133392324147) box27686_24_gram530 box27686_24_gram533
private theorem box27686_24_gram529_checked : box27686_24_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram528_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram529_run box27686_24_gram529_left_eq box27686_24_gram529_right_eq box27686_24_gram530_checked box27686_24_gram533_checked

private def box27686_24_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram528_right.bind (run row27686Orientation.signs 12 0xa9409783984080a384938471a03184a787a3807387a1a371))).map Grid.toRows)
private def box27686_24_gram536_run0 : Option (Grid 12) := box27686_24_gram536_run0Rows.map Grid.ofRows
private theorem box27686_24_gram536_run0_eq : (box27686_24_gram528_right.bind (run row27686Orientation.signs 12 0xa9409783984080a384938471a03184a787a3807387a1a371)) = box27686_24_gram536_run0 := by decide +kernel

private theorem box27686_24_gram536_run : box27686_24_gram528_right.bind (run row27686Orientation.signs 12 0xa9409783984080a384938471a03184a787a3807387a1a371) = box27686_24_gram536_run0 :=
  box27686_24_gram536_run0_eq

private def box27686_24_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram536_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram536_left : Option (Grid 12) := box27686_24_gram536_leftRows.map Grid.ofRows
private theorem box27686_24_gram536_left_eq : splitChild? row27686Orientation.signs box27686_24_gram536_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram536_left := by decide +kernel

private def box27686_24_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram536_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram536_right : Option (Grid 12) := box27686_24_gram536_rightRows.map Grid.ofRows
private theorem box27686_24_gram536_right_eq : splitChild? row27686Orientation.signs box27686_24_gram536_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram536_right := by decide +kernel

private def box27686_24_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram536_left.bind (run row27686Orientation.signs 32 0xba93ba83a983a973a3417341a3b943b9b397b375b793b573b732a940b7a8b397b375b26597a390a3b573b792ba8192a0a9b8b7a8b198b265b5738173ba81b781b7a8b398b1988793b193ba8398735273917381735371a9409740b39875a390a38793a9739873a2735371a04140313270974087a390a3a983a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram537_run0 : Option (Grid 12) := box27686_24_gram537_run0Rows.map Grid.ofRows
private theorem box27686_24_gram537_run0_eq : (box27686_24_gram536_left.bind (run row27686Orientation.signs 32 0xba93ba83a983a973a3417341a3b943b9b397b375b793b573b732a940b7a8b397b375b26597a390a3b573b792ba8192a0a9b8b7a8b198b265b5738173ba81b781b7a8b398b1988793b193ba8398735273917381735371a9409740b39875a390a38793a9739873a2735371a04140313270974087a390a3a983a07375a1a471a37143717031)) = box27686_24_gram537_run0 := by decide +kernel

private def box27686_24_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram537_run0.bind (run row27686Orientation.signs 32 0xba93ba83a983a973a3417341a3b943b9b397b375b793b573b732a940b7a8b397b375b26597a390a3b573b792ba8192a0a9b8b7a8b198b265b5738173ba81b781b7a8b398))).map Grid.toRows)
private def box27686_24_gram537_run32 : Option (Grid 12) := box27686_24_gram537_run32Rows.map Grid.ofRows
private theorem box27686_24_gram537_run32_eq : (box27686_24_gram537_run0.bind (run row27686Orientation.signs 32 0xba93ba83a983a973a3417341a3b943b9b397b375b793b573b732a940b7a8b397b375b26597a390a3b573b792ba8192a0a9b8b7a8b198b265b5738173ba81b781b7a8b398)) = box27686_24_gram537_run32 := by decide +kernel

private def box27686_24_gram537_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram537_run32.bind (run row27686Orientation.signs 2 0xba93ba83))).map Grid.toRows)
private def box27686_24_gram537_run64 : Option (Grid 12) := box27686_24_gram537_run64Rows.map Grid.ofRows
private theorem box27686_24_gram537_run64_eq : (box27686_24_gram537_run32.bind (run row27686Orientation.signs 2 0xba93ba83)) = box27686_24_gram537_run64 := by decide +kernel

private theorem box27686_24_gram537_run : box27686_24_gram536_left.bind (run row27686Orientation.signs 66 0xba93ba83a983a973a3417341a3b943b9b397b375b793b573b732a940b7a8b397b375b26597a390a3b573b792ba8192a0a9b8b7a8b198b265b5738173ba81b781b7a8b398b1988793b193ba8398735273917381735371a9409740b39875a390a38793a9739873a2735371a04140313270974087a390a3a983a07375a1a471a37143717031) = box27686_24_gram537_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xba93ba83a983a973a3417341a3b943b9b397b375b793b573b732a940b7a8b397b375b26597a390a3b573b792ba8192a0a9b8b7a8b198b265b5738173ba81b781b7a8b398b1988793b193ba8398735273917381735371a9409740b39875a390a38793a9739873a2735371a04140313270974087a390a3a983a07375a1a471a37143717031 box27686_24_gram537_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xba93ba83a983a973a3417341a3b943b9b397b375b793b573b732a940b7a8b397b375b26597a390a3b573b792ba8192a0a9b8b7a8b198b265b5738173ba81b781b7a8b398 box27686_24_gram537_run32_eq (box27686_24_gram537_run64_eq))

def box27686_24_gram537 : Tree 12 := .close 66 0xba93ba83a983a973a3417341a3b943b9b397b375b793b573b732a940b7a8b397b375b26597a390a3b573b792ba8192a0a9b8b7a8b198b265b5738173ba81b781b7a8b398b1988793b193ba8398735273917381735371a9409740b39875a390a38793a9739873a2735371a04140313270974087a390a3a983a07375a1a471a37143717031
private theorem box27686_24_gram537_checked : box27686_24_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram536_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram537_run (by decide +kernel)

private def box27686_24_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram536_right.bind (run row27686Orientation.signs 32 0x7053537250727052753252b6b573b7929740b7a8b2a8b26592a390a3b573a2738273527382a1ba81b7815041503192a032a0a940b7a8b398b198b193ba839873a273917321735471537132a097409140b39875a390a39873a27387a15371a03140313270a9409740b3a887a381a390a3a983a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram538_run0 : Option (Grid 12) := box27686_24_gram538_run0Rows.map Grid.ofRows
private theorem box27686_24_gram538_run0_eq : (box27686_24_gram536_right.bind (run row27686Orientation.signs 32 0x7053537250727052753252b6b573b7929740b7a8b2a8b26592a390a3b573a2738273527382a1ba81b7815041503192a032a0a940b7a8b398b198b193ba839873a273917321735471537132a097409140b39875a390a39873a27387a15371a03140313270a9409740b3a887a381a390a3a983a07375a1a471a37143717031)) = box27686_24_gram538_run0 := by decide +kernel

private def box27686_24_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram538_run0.bind (run row27686Orientation.signs 31 0x7053537250727052753252b6b573b7929740b7a8b2a8b26592a390a3b573a2738273527382a1ba81b7815041503192a032a0a940b7a8b398b198b193ba83))).map Grid.toRows)
private def box27686_24_gram538_run32 : Option (Grid 12) := box27686_24_gram538_run32Rows.map Grid.ofRows
private theorem box27686_24_gram538_run32_eq : (box27686_24_gram538_run0.bind (run row27686Orientation.signs 31 0x7053537250727052753252b6b573b7929740b7a8b2a8b26592a390a3b573a2738273527382a1ba81b7815041503192a032a0a940b7a8b398b198b193ba83)) = box27686_24_gram538_run32 := by decide +kernel

private theorem box27686_24_gram538_run : box27686_24_gram536_right.bind (run row27686Orientation.signs 63 0x7053537250727052753252b6b573b7929740b7a8b2a8b26592a390a3b573a2738273527382a1ba81b7815041503192a032a0a940b7a8b398b198b193ba839873a273917321735471537132a097409140b39875a390a39873a27387a15371a03140313270a9409740b3a887a381a390a3a983a07375a1a471a37143717031) = box27686_24_gram538_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x7053537250727052753252b6b573b7929740b7a8b2a8b26592a390a3b573a2738273527382a1ba81b7815041503192a032a0a940b7a8b398b198b193ba839873a273917321735471537132a097409140b39875a390a39873a27387a15371a03140313270a9409740b3a887a381a390a3a983a07375a1a471a37143717031 box27686_24_gram538_run0_eq (box27686_24_gram538_run32_eq)

def box27686_24_gram538 : Tree 12 := .close 63 0x7053537250727052753252b6b573b7929740b7a8b2a8b26592a390a3b573a2738273527382a1ba81b7815041503192a032a0a940b7a8b398b198b193ba839873a273917321735471537132a097409140b39875a390a39873a27387a15371a03140313270a9409740b3a887a381a390a3a983a07375a1a471a37143717031
private theorem box27686_24_gram538_checked : box27686_24_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram536_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram538_run (by decide +kernel)

def box27686_24_gram536 : Tree 12 := .split 12 0xa9409783984080a384938471a03184a787a3807387a1a371 1 7 (-106133392324147) box27686_24_gram537 box27686_24_gram538
private theorem box27686_24_gram536_checked : box27686_24_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram528_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram536_run box27686_24_gram536_left_eq box27686_24_gram536_right_eq box27686_24_gram537_checked box27686_24_gram538_checked

def box27686_24_gram528 : Tree 12 := .split 5 0x97419831403191434371 1 10 (151587809946824) box27686_24_gram529 box27686_24_gram536
theorem box27686_24_gram528_checked : box27686_24_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram527_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram528_run box27686_24_gram528_left_eq box27686_24_gram528_right_eq box27686_24_gram529_checked box27686_24_gram536_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
