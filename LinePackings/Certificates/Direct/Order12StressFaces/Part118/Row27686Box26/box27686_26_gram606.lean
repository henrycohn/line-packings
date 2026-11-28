module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram606_run : box27686_26_gram605_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram605_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram605_left

private def box27686_26_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram605_left 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram606_left : Option (Grid 12) := box27686_26_gram606_leftRows.map Grid.ofRows
private theorem box27686_26_gram606_left_eq : splitChild? row27686Orientation.signs box27686_26_gram605_left 0 0 1 7 (-106910469005981) false = box27686_26_gram606_left := by decide +kernel

private def box27686_26_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram605_left 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram606_right : Option (Grid 12) := box27686_26_gram606_rightRows.map Grid.ofRows
private theorem box27686_26_gram606_right_eq : splitChild? row27686Orientation.signs box27686_26_gram605_left 0 0 1 7 (-106910469005981) true = box27686_26_gram606_right := by decide +kernel

private def box27686_26_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram606_left.bind (run row27686Orientation.signs 22 0x879398409740917380738091847140313270974087a38493a0739853954391435471a3715371437197417031))).map Grid.toRows)
private def box27686_26_gram607_run0 : Option (Grid 12) := box27686_26_gram607_run0Rows.map Grid.ofRows
private theorem box27686_26_gram607_run0_eq : (box27686_26_gram606_left.bind (run row27686Orientation.signs 22 0x879398409740917380738091847140313270974087a38493a0739853954391435471a3715371437197417031)) = box27686_26_gram607_run0 := by decide +kernel

private theorem box27686_26_gram607_run : box27686_26_gram606_left.bind (run row27686Orientation.signs 22 0x879398409740917380738091847140313270974087a38493a0739853954391435471a3715371437197417031) = box27686_26_gram607_run0 :=
  box27686_26_gram607_run0_eq

private def box27686_26_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram607_run0 0 0 1 10 (151863933498162) false).map Grid.toRows)
private def box27686_26_gram607_left : Option (Grid 12) := box27686_26_gram607_leftRows.map Grid.ofRows
private theorem box27686_26_gram607_left_eq : splitChild? row27686Orientation.signs box27686_26_gram607_run0 0 0 1 10 (151863933498162) false = box27686_26_gram607_left := by decide +kernel

private def box27686_26_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram607_run0 0 0 1 10 (151863933498162) true).map Grid.toRows)
private def box27686_26_gram607_right : Option (Grid 12) := box27686_26_gram607_rightRows.map Grid.ofRows
private theorem box27686_26_gram607_right_eq : splitChild? row27686Orientation.signs box27686_26_gram607_run0 0 0 1 10 (151863933498162) true = box27686_26_gram607_right := by decide +kernel

private def box27686_26_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram607_left.bind (run row27686Orientation.signs 3 0xa04175a1a471))).map Grid.toRows)
private def box27686_26_gram608_run0 : Option (Grid 12) := box27686_26_gram608_run0Rows.map Grid.ofRows
private theorem box27686_26_gram608_run0_eq : (box27686_26_gram607_left.bind (run row27686Orientation.signs 3 0xa04175a1a471)) = box27686_26_gram608_run0 := by decide +kernel

private theorem box27686_26_gram608_run : box27686_26_gram607_left.bind (run row27686Orientation.signs 3 0xa04175a1a471) = box27686_26_gram608_run0 :=
  box27686_26_gram608_run0_eq

private def box27686_26_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram608_run0 0 0 3 7 (-21164083243294) false).map Grid.toRows)
private def box27686_26_gram608_left : Option (Grid 12) := box27686_26_gram608_leftRows.map Grid.ofRows
private theorem box27686_26_gram608_left_eq : splitChild? row27686Orientation.signs box27686_26_gram608_run0 0 0 3 7 (-21164083243294) false = box27686_26_gram608_left := by decide +kernel

private def box27686_26_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram608_run0 0 0 3 7 (-21164083243294) true).map Grid.toRows)
private def box27686_26_gram608_right : Option (Grid 12) := box27686_26_gram608_rightRows.map Grid.ofRows
private theorem box27686_26_gram608_right_eq : splitChild? row27686Orientation.signs box27686_26_gram608_run0 0 0 3 7 (-21164083243294) true = box27686_26_gram608_right := by decide +kernel

private def box27686_26_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram608_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8b198879391738173ba81a940b398b198b1939083987332709740b39887a380a38793a98390839873527391738173a0738073a371537170313270))).map Grid.toRows)
private def box27686_26_gram609_run0 : Option (Grid 12) := box27686_26_gram609_run0Rows.map Grid.ofRows
private theorem box27686_26_gram609_run0_eq : (box27686_26_gram608_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8b198879391738173ba81a940b398b198b1939083987332709740b39887a380a38793a98390839873527391738173a0738073a371537170313270)) = box27686_26_gram609_run0 := by decide +kernel

private def box27686_26_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram609_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b781))).map Grid.toRows)
private def box27686_26_gram609_run32 : Option (Grid 12) := box27686_26_gram609_run32Rows.map Grid.ofRows
private theorem box27686_26_gram609_run32_eq : (box27686_26_gram609_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b781)) = box27686_26_gram609_run32 := by decide +kernel

private theorem box27686_26_gram609_run : box27686_26_gram608_left.bind (run row27686Orientation.signs 37 0x52b6b265b573b273b781b3a9a9b8b7a8b198879391738173ba81a940b398b198b1939083987332709740b39887a380a38793a98390839873527391738173a0738073a371537170313270) = box27686_26_gram609_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b273b781b3a9a9b8b7a8b198879391738173ba81a940b398b198b1939083987332709740b39887a380a38793a98390839873527391738173a0738073a371537170313270 box27686_26_gram609_run0_eq (box27686_26_gram609_run32_eq)

def box27686_26_gram609 : Tree 12 := .close 37 0x52b6b265b573b273b781b3a9a9b8b7a8b198879391738173ba81a940b398b198b1939083987332709740b39887a380a38793a98390839873527391738173a0738073a371537170313270
private theorem box27686_26_gram609_checked : box27686_26_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram608_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram609_run (by decide +kernel)

private def box27686_26_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram608_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273b732b3a9a9b8b7a8b265b573ba81b781a940b398b198b7948793b193978390839873a273527391738173217332709740b39887a38793a9839873a0738073a37153717031))).map Grid.toRows)
private def box27686_26_gram610_run0 : Option (Grid 12) := box27686_26_gram610_run0Rows.map Grid.ofRows
private theorem box27686_26_gram610_run0_eq : (box27686_26_gram608_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273b732b3a9a9b8b7a8b265b573ba81b781a940b398b198b7948793b193978390839873a273527391738173217332709740b39887a38793a9839873a0738073a37153717031)) = box27686_26_gram610_run0 := by decide +kernel

private def box27686_26_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram610_run0.bind (run row27686Orientation.signs 7 0xa15252b6b265b573b273b732b3a9))).map Grid.toRows)
private def box27686_26_gram610_run32 : Option (Grid 12) := box27686_26_gram610_run32Rows.map Grid.ofRows
private theorem box27686_26_gram610_run32_eq : (box27686_26_gram610_run0.bind (run row27686Orientation.signs 7 0xa15252b6b265b573b273b732b3a9)) = box27686_26_gram610_run32 := by decide +kernel

private theorem box27686_26_gram610_run : box27686_26_gram608_right.bind (run row27686Orientation.signs 39 0xa15252b6b265b573b273b732b3a9a9b8b7a8b265b573ba81b781a940b398b198b7948793b193978390839873a273527391738173217332709740b39887a38793a9839873a0738073a37153717031) = box27686_26_gram610_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa15252b6b265b573b273b732b3a9a9b8b7a8b265b573ba81b781a940b398b198b7948793b193978390839873a273527391738173217332709740b39887a38793a9839873a0738073a37153717031 box27686_26_gram610_run0_eq (box27686_26_gram610_run32_eq)

def box27686_26_gram610 : Tree 12 := .close 39 0xa15252b6b265b573b273b732b3a9a9b8b7a8b265b573ba81b781a940b398b198b7948793b193978390839873a273527391738173217332709740b39887a38793a9839873a0738073a37153717031
private theorem box27686_26_gram610_checked : box27686_26_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram608_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram610_run (by decide +kernel)

def box27686_26_gram608 : Tree 12 := .split 3 0xa04175a1a471 3 7 (-21164083243294) box27686_26_gram609 box27686_26_gram610
private theorem box27686_26_gram608_checked : box27686_26_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram607_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram608_run box27686_26_gram608_left_eq box27686_26_gram608_right_eq box27686_26_gram609_checked box27686_26_gram610_checked

private def box27686_26_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram607_right.bind (run row27686Orientation.signs 32 0x4173734143b9b375b793b375b573b792b26597a392a3b573b79292a0a9b8b7a8b265b573a2735273ba81b781b7a8b398b198b193ba83987381735371a94097409140b39875a390a398735371a041a94087a3a98375a1a471a371))).map Grid.toRows)
private def box27686_26_gram611_run0 : Option (Grid 12) := box27686_26_gram611_run0Rows.map Grid.ofRows
private theorem box27686_26_gram611_run0_eq : (box27686_26_gram607_right.bind (run row27686Orientation.signs 32 0x4173734143b9b375b793b375b573b792b26597a392a3b573b79292a0a9b8b7a8b265b573a2735273ba81b781b7a8b398b198b193ba83987381735371a94097409140b39875a390a398735371a041a94087a3a98375a1a471a371)) = box27686_26_gram611_run0 := by decide +kernel

private def box27686_26_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram611_run0.bind (run row27686Orientation.signs 13 0x4173734143b9b375b793b375b573b792b26597a392a3b573b792))).map Grid.toRows)
private def box27686_26_gram611_run32 : Option (Grid 12) := box27686_26_gram611_run32Rows.map Grid.ofRows
private theorem box27686_26_gram611_run32_eq : (box27686_26_gram611_run0.bind (run row27686Orientation.signs 13 0x4173734143b9b375b793b375b573b792b26597a392a3b573b792)) = box27686_26_gram611_run32 := by decide +kernel

private theorem box27686_26_gram611_run : box27686_26_gram607_right.bind (run row27686Orientation.signs 45 0x4173734143b9b375b793b375b573b792b26597a392a3b573b79292a0a9b8b7a8b265b573a2735273ba81b781b7a8b398b198b193ba83987381735371a94097409140b39875a390a398735371a041a94087a3a98375a1a471a371) = box27686_26_gram611_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x4173734143b9b375b793b375b573b792b26597a392a3b573b79292a0a9b8b7a8b265b573a2735273ba81b781b7a8b398b198b193ba83987381735371a94097409140b39875a390a398735371a041a94087a3a98375a1a471a371 box27686_26_gram611_run0_eq (box27686_26_gram611_run32_eq)

def box27686_26_gram611 : Tree 12 := .close 45 0x4173734143b9b375b793b375b573b792b26597a392a3b573b79292a0a9b8b7a8b265b573a2735273ba81b781b7a8b398b198b193ba83987381735371a94097409140b39875a390a398735371a041a94087a3a98375a1a471a371
private theorem box27686_26_gram611_checked : box27686_26_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram607_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram611_run (by decide +kernel)

def box27686_26_gram607 : Tree 12 := .split 22 0x879398409740917380738091847140313270974087a38493a0739853954391435471a3715371437197417031 1 10 (151863933498162) box27686_26_gram608 box27686_26_gram611
private theorem box27686_26_gram607_checked : box27686_26_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram606_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram607_run box27686_26_gram607_left_eq box27686_26_gram607_right_eq box27686_26_gram608_checked box27686_26_gram611_checked

private def box27686_26_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram606_right.bind (run row27686Orientation.signs 27 0x9173b398a97398739840974080a384719741a0414031327087a38493a0738073507398539543914387a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_26_gram612_run0 : Option (Grid 12) := box27686_26_gram612_run0Rows.map Grid.ofRows
private theorem box27686_26_gram612_run0_eq : (box27686_26_gram606_right.bind (run row27686Orientation.signs 27 0x9173b398a97398739840974080a384719741a0414031327087a38493a0738073507398539543914387a1a4715471a371537143717031)) = box27686_26_gram612_run0 := by decide +kernel

private theorem box27686_26_gram612_run : box27686_26_gram606_right.bind (run row27686Orientation.signs 27 0x9173b398a97398739840974080a384719741a0414031327087a38493a0738073507398539543914387a1a4715471a371537143717031) = box27686_26_gram612_run0 :=
  box27686_26_gram612_run0_eq

private def box27686_26_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram612_run0 0 0 1 10 (151863933498162) false).map Grid.toRows)
private def box27686_26_gram612_left : Option (Grid 12) := box27686_26_gram612_leftRows.map Grid.ofRows
private theorem box27686_26_gram612_left_eq : splitChild? row27686Orientation.signs box27686_26_gram612_run0 0 0 1 10 (151863933498162) false = box27686_26_gram612_left := by decide +kernel

private def box27686_26_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram612_run0 0 0 1 10 (151863933498162) true).map Grid.toRows)
private def box27686_26_gram612_right : Option (Grid 12) := box27686_26_gram612_rightRows.map Grid.ofRows
private theorem box27686_26_gram612_right_eq : splitChild? row27686Orientation.signs box27686_26_gram612_run0 0 0 1 10 (151863933498162) true = box27686_26_gram612_right := by decide +kernel

private def box27686_26_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram612_left.bind (run row27686Orientation.signs 6 0xa94063206052527375a1a471))).map Grid.toRows)
private def box27686_26_gram613_run0 : Option (Grid 12) := box27686_26_gram613_run0Rows.map Grid.ofRows
private theorem box27686_26_gram613_run0_eq : (box27686_26_gram612_left.bind (run row27686Orientation.signs 6 0xa94063206052527375a1a471)) = box27686_26_gram613_run0 := by decide +kernel

private theorem box27686_26_gram613_run : box27686_26_gram612_left.bind (run row27686Orientation.signs 6 0xa94063206052527375a1a471) = box27686_26_gram613_run0 :=
  box27686_26_gram613_run0_eq

private def box27686_26_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram613_run0 0 0 3 7 (-21164083243294) false).map Grid.toRows)
private def box27686_26_gram613_left : Option (Grid 12) := box27686_26_gram613_leftRows.map Grid.ofRows
private theorem box27686_26_gram613_left_eq : splitChild? row27686Orientation.signs box27686_26_gram613_run0 0 0 3 7 (-21164083243294) false = box27686_26_gram613_left := by decide +kernel

private def box27686_26_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram613_run0 0 0 3 7 (-21164083243294) true).map Grid.toRows)
private def box27686_26_gram613_right : Option (Grid 12) := box27686_26_gram613_rightRows.map Grid.ofRows
private theorem box27686_26_gram613_right_eq : splitChild? row27686Orientation.signs box27686_26_gram613_run0 0 0 3 7 (-21164083243294) true = box27686_26_gram613_right := by decide +kernel

private def box27686_26_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram613_left.bind (run row27686Orientation.signs 32 0x85b995b685b6b59696a3b573a653b732862163b9a9b8b7a8b375b265b5738173b792ba818571973192a091409610b7a8b398b19861a5b26592a390a38793b193ba839873b5739573827391738173a653635260525031a9409740b398b794b78390839873a273527321735371a041804197314031327097409140b39887a375a390a387938493a9839873a073a37143717031))).map Grid.toRows)
private def box27686_26_gram614_run0 : Option (Grid 12) := box27686_26_gram614_run0Rows.map Grid.ofRows
private theorem box27686_26_gram614_run0_eq : (box27686_26_gram613_left.bind (run row27686Orientation.signs 32 0x85b995b685b6b59696a3b573a653b732862163b9a9b8b7a8b375b265b5738173b792ba818571973192a091409610b7a8b398b19861a5b26592a390a38793b193ba839873b5739573827391738173a653635260525031a9409740b398b794b78390839873a273527321735371a041804197314031327097409140b39887a375a390a387938493a9839873a073a37143717031)) = box27686_26_gram614_run0 := by decide +kernel

private def box27686_26_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram614_run0.bind (run row27686Orientation.signs 32 0x85b995b685b6b59696a3b573a653b732862163b9a9b8b7a8b375b265b5738173b792ba818571973192a091409610b7a8b398b19861a5b26592a390a38793b193ba839873b5739573827391738173a6536352))).map Grid.toRows)
private def box27686_26_gram614_run32 : Option (Grid 12) := box27686_26_gram614_run32Rows.map Grid.ofRows
private theorem box27686_26_gram614_run32_eq : (box27686_26_gram614_run0.bind (run row27686Orientation.signs 32 0x85b995b685b6b59696a3b573a653b732862163b9a9b8b7a8b375b265b5738173b792ba818571973192a091409610b7a8b398b19861a5b26592a390a38793b193ba839873b5739573827391738173a6536352)) = box27686_26_gram614_run32 := by decide +kernel

private def box27686_26_gram614_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram614_run32.bind (run row27686Orientation.signs 9 0x85b995b685b6b59696a3b573a653b7328621))).map Grid.toRows)
private def box27686_26_gram614_run64 : Option (Grid 12) := box27686_26_gram614_run64Rows.map Grid.ofRows
private theorem box27686_26_gram614_run64_eq : (box27686_26_gram614_run32.bind (run row27686Orientation.signs 9 0x85b995b685b6b59696a3b573a653b7328621)) = box27686_26_gram614_run64 := by decide +kernel

private theorem box27686_26_gram614_run : box27686_26_gram613_left.bind (run row27686Orientation.signs 73 0x85b995b685b6b59696a3b573a653b732862163b9a9b8b7a8b375b265b5738173b792ba818571973192a091409610b7a8b398b19861a5b26592a390a38793b193ba839873b5739573827391738173a653635260525031a9409740b398b794b78390839873a273527321735371a041804197314031327097409140b39887a375a390a387938493a9839873a073a37143717031) = box27686_26_gram614_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x85b995b685b6b59696a3b573a653b732862163b9a9b8b7a8b375b265b5738173b792ba818571973192a091409610b7a8b398b19861a5b26592a390a38793b193ba839873b5739573827391738173a653635260525031a9409740b398b794b78390839873a273527321735371a041804197314031327097409140b39887a375a390a387938493a9839873a073a37143717031 box27686_26_gram614_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x85b995b685b6b59696a3b573a653b732862163b9a9b8b7a8b375b265b5738173b792ba818571973192a091409610b7a8b398b19861a5b26592a390a38793b193ba839873b5739573827391738173a6536352 box27686_26_gram614_run32_eq (box27686_26_gram614_run64_eq))

def box27686_26_gram614 : Tree 12 := .close 73 0x85b995b685b6b59696a3b573a653b732862163b9a9b8b7a8b375b265b5738173b792ba818571973192a091409610b7a8b398b19861a5b26592a390a38793b193ba839873b5739573827391738173a653635260525031a9409740b398b794b78390839873a273527321735371a041804197314031327097409140b39887a375a390a387938493a9839873a073a37143717031
private theorem box27686_26_gram614_checked : box27686_26_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram613_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram614_run (by decide +kernel)

private def box27686_26_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram613_right.bind (run row27686Orientation.signs 20 0xb7949740b7839083807360525031b39887939873527353713270974087a375a390a3a37153717031))).map Grid.toRows)
private def box27686_26_gram615_run0 : Option (Grid 12) := box27686_26_gram615_run0Rows.map Grid.ofRows
private theorem box27686_26_gram615_run0_eq : (box27686_26_gram613_right.bind (run row27686Orientation.signs 20 0xb7949740b7839083807360525031b39887939873527353713270974087a375a390a3a37153717031)) = box27686_26_gram615_run0 := by decide +kernel

private theorem box27686_26_gram615_run : box27686_26_gram613_right.bind (run row27686Orientation.signs 20 0xb7949740b7839083807360525031b39887939873527353713270974087a375a390a3a37153717031) = box27686_26_gram615_run0 :=
  box27686_26_gram615_run0_eq

private def box27686_26_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram615_run0 0 0 1 7 (-101251313512863) false).map Grid.toRows)
private def box27686_26_gram615_left : Option (Grid 12) := box27686_26_gram615_leftRows.map Grid.ofRows
private theorem box27686_26_gram615_left_eq : splitChild? row27686Orientation.signs box27686_26_gram615_run0 0 0 1 7 (-101251313512863) false = box27686_26_gram615_left := by decide +kernel

private def box27686_26_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram615_run0 0 0 1 7 (-101251313512863) true).map Grid.toRows)
private def box27686_26_gram615_right : Option (Grid 12) := box27686_26_gram615_rightRows.map Grid.ofRows
private theorem box27686_26_gram615_right_eq : splitChild? row27686Orientation.signs box27686_26_gram615_run0 0 0 1 7 (-101251313512863) true = box27686_26_gram615_right := by decide +kernel

private def box27686_26_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram615_left.bind (run row27686Orientation.signs 32 0x715353827532825185b9b59895b6529698739673b573957382735273817321737653b7926352763285715371962192a03270a9409740961061a5b26587a375a39083b5738573a27352732173a0738073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram616_run0 : Option (Grid 12) := box27686_26_gram616_run0Rows.map Grid.ofRows
private theorem box27686_26_gram616_run0_eq : (box27686_26_gram615_left.bind (run row27686Orientation.signs 32 0x715353827532825185b9b59895b6529698739673b573957382735273817321737653b7926352763285715371962192a03270a9409740961061a5b26587a375a39083b5738573a27352732173a0738073a6539143635275a1a471a3716371537143717031)) = box27686_26_gram616_run0 := by decide +kernel

private def box27686_26_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram616_run0.bind (run row27686Orientation.signs 18 0x715353827532825185b9b59895b6529698739673b573957382735273817321737653b792))).map Grid.toRows)
private def box27686_26_gram616_run32 : Option (Grid 12) := box27686_26_gram616_run32Rows.map Grid.ofRows
private theorem box27686_26_gram616_run32_eq : (box27686_26_gram616_run0.bind (run row27686Orientation.signs 18 0x715353827532825185b9b59895b6529698739673b573957382735273817321737653b792)) = box27686_26_gram616_run32 := by decide +kernel

private theorem box27686_26_gram616_run : box27686_26_gram615_left.bind (run row27686Orientation.signs 50 0x715353827532825185b9b59895b6529698739673b573957382735273817321737653b7926352763285715371962192a03270a9409740961061a5b26587a375a39083b5738573a27352732173a0738073a6539143635275a1a471a3716371537143717031) = box27686_26_gram616_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x715353827532825185b9b59895b6529698739673b573957382735273817321737653b7926352763285715371962192a03270a9409740961061a5b26587a375a39083b5738573a27352732173a0738073a6539143635275a1a471a3716371537143717031 box27686_26_gram616_run0_eq (box27686_26_gram616_run32_eq)

def box27686_26_gram616 : Tree 12 := .close 50 0x715353827532825185b9b59895b6529698739673b573957382735273817321737653b7926352763285715371962192a03270a9409740961061a5b26587a375a39083b5738573a27352732173a0738073a6539143635275a1a471a3716371537143717031
private theorem box27686_26_gram616_checked : box27686_26_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram615_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram616_run (by decide +kernel)

private def box27686_26_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram615_right.bind (run row27686Orientation.signs 32 0x75b3b7a3ba73b573b763b562b35263527632b5715371b261b790974063b9b7a8b2a8b398b19861a5b375b165b065b79475a390a38793b193b0839873b573a27382735273917381732173a653b792b35263526052967153715031403192a0ba903270a9409740914061a5b265b06587a375a390a3ba83a983b083b573a2735273a07380735073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram617_run0 : Option (Grid 12) := box27686_26_gram617_run0Rows.map Grid.ofRows
private theorem box27686_26_gram617_run0_eq : (box27686_26_gram615_right.bind (run row27686Orientation.signs 32 0x75b3b7a3ba73b573b763b562b35263527632b5715371b261b790974063b9b7a8b2a8b398b19861a5b375b165b065b79475a390a38793b193b0839873b573a27382735273917381732173a653b792b35263526052967153715031403192a0ba903270a9409740914061a5b265b06587a375a390a3ba83a983b083b573a2735273a07380735073a65376539143635275a1a471a3716371537143717031)) = box27686_26_gram617_run0 := by decide +kernel

private def box27686_26_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram617_run0.bind (run row27686Orientation.signs 32 0x75b3b7a3ba73b573b763b562b35263527632b5715371b261b790974063b9b7a8b2a8b398b19861a5b375b165b065b79475a390a38793b193b0839873b573a27382735273917381732173a653b792b352635260529671537150314031))).map Grid.toRows)
private def box27686_26_gram617_run32 : Option (Grid 12) := box27686_26_gram617_run32Rows.map Grid.ofRows
private theorem box27686_26_gram617_run32_eq : (box27686_26_gram617_run0.bind (run row27686Orientation.signs 32 0x75b3b7a3ba73b573b763b562b35263527632b5715371b261b790974063b9b7a8b2a8b398b19861a5b375b165b065b79475a390a38793b193b0839873b573a27382735273917381732173a653b792b352635260529671537150314031)) = box27686_26_gram617_run32 := by decide +kernel

private def box27686_26_gram617_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram617_run32.bind (run row27686Orientation.signs 14 0x75b3b7a3ba73b573b763b562b35263527632b5715371b261b7909740))).map Grid.toRows)
private def box27686_26_gram617_run64 : Option (Grid 12) := box27686_26_gram617_run64Rows.map Grid.ofRows
private theorem box27686_26_gram617_run64_eq : (box27686_26_gram617_run32.bind (run row27686Orientation.signs 14 0x75b3b7a3ba73b573b763b562b35263527632b5715371b261b7909740)) = box27686_26_gram617_run64 := by decide +kernel

private theorem box27686_26_gram617_run : box27686_26_gram615_right.bind (run row27686Orientation.signs 78 0x75b3b7a3ba73b573b763b562b35263527632b5715371b261b790974063b9b7a8b2a8b398b19861a5b375b165b065b79475a390a38793b193b0839873b573a27382735273917381732173a653b792b35263526052967153715031403192a0ba903270a9409740914061a5b265b06587a375a390a3ba83a983b083b573a2735273a07380735073a65376539143635275a1a471a3716371537143717031) = box27686_26_gram617_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x75b3b7a3ba73b573b763b562b35263527632b5715371b261b790974063b9b7a8b2a8b398b19861a5b375b165b065b79475a390a38793b193b0839873b573a27382735273917381732173a653b792b35263526052967153715031403192a0ba903270a9409740914061a5b265b06587a375a390a3ba83a983b083b573a2735273a07380735073a65376539143635275a1a471a3716371537143717031 box27686_26_gram617_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x75b3b7a3ba73b573b763b562b35263527632b5715371b261b790974063b9b7a8b2a8b398b19861a5b375b165b065b79475a390a38793b193b0839873b573a27382735273917381732173a653b792b352635260529671537150314031 box27686_26_gram617_run32_eq (box27686_26_gram617_run64_eq))

def box27686_26_gram617 : Tree 12 := .close 78 0x75b3b7a3ba73b573b763b562b35263527632b5715371b261b790974063b9b7a8b2a8b398b19861a5b375b165b065b79475a390a38793b193b0839873b573a27382735273917381732173a653b792b35263526052967153715031403192a0ba903270a9409740914061a5b265b06587a375a390a3ba83a983b083b573a2735273a07380735073a65376539143635275a1a471a3716371537143717031
private theorem box27686_26_gram617_checked : box27686_26_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram615_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram617_run (by decide +kernel)

def box27686_26_gram615 : Tree 12 := .split 20 0xb7949740b7839083807360525031b39887939873527353713270974087a375a390a3a37153717031 1 7 (-101251313512863) box27686_26_gram616 box27686_26_gram617
private theorem box27686_26_gram615_checked : box27686_26_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram613_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram615_run box27686_26_gram615_left_eq box27686_26_gram615_right_eq box27686_26_gram616_checked box27686_26_gram617_checked

def box27686_26_gram613 : Tree 12 := .split 6 0xa94063206052527375a1a471 3 7 (-21164083243294) box27686_26_gram614 box27686_26_gram615
private theorem box27686_26_gram613_checked : box27686_26_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram612_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram613_run box27686_26_gram613_left_eq box27686_26_gram613_right_eq box27686_26_gram614_checked box27686_26_gram615_checked

private def box27686_26_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram612_right.bind (run row27686Orientation.signs 32 0x52969265957496a392a3a9539753a65363b995b6b3759673b573b7927692635276326371962196a092a032a0b7a861a5a675b26592a3b573a27352732173a653635260527632ba81503132a0a9409740b7a890a3b193b783a27352736352ba815471537132a0a94091406320b39875a390a3b1939873a273605287a15371a03132a0a94097409140b3a887a381a39083a2735273807387a175a1a471a371a031))).map Grid.toRows)
private def box27686_26_gram618_run0 : Option (Grid 12) := box27686_26_gram618_run0Rows.map Grid.ofRows
private theorem box27686_26_gram618_run0_eq : (box27686_26_gram612_right.bind (run row27686Orientation.signs 32 0x52969265957496a392a3a9539753a65363b995b6b3759673b573b7927692635276326371962196a092a032a0b7a861a5a675b26592a3b573a27352732173a653635260527632ba81503132a0a9409740b7a890a3b193b783a27352736352ba815471537132a0a94091406320b39875a390a3b1939873a273605287a15371a03132a0a94097409140b3a887a381a39083a2735273807387a175a1a471a371a031)) = box27686_26_gram618_run0 := by decide +kernel

private def box27686_26_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram618_run0.bind (run row27686Orientation.signs 32 0x52969265957496a392a3a9539753a65363b995b6b3759673b573b7927692635276326371962196a092a032a0b7a861a5a675b26592a3b573a27352732173a653635260527632ba81503132a0a9409740b7a890a3b193b783a27352736352ba81))).map Grid.toRows)
private def box27686_26_gram618_run32 : Option (Grid 12) := box27686_26_gram618_run32Rows.map Grid.ofRows
private theorem box27686_26_gram618_run32_eq : (box27686_26_gram618_run0.bind (run row27686Orientation.signs 32 0x52969265957496a392a3a9539753a65363b995b6b3759673b573b7927692635276326371962196a092a032a0b7a861a5a675b26592a3b573a27352732173a653635260527632ba81503132a0a9409740b7a890a3b193b783a27352736352ba81)) = box27686_26_gram618_run32 := by decide +kernel

private def box27686_26_gram618_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram618_run32.bind (run row27686Orientation.signs 16 0x52969265957496a392a3a9539753a65363b995b6b3759673b573b79276926352))).map Grid.toRows)
private def box27686_26_gram618_run64 : Option (Grid 12) := box27686_26_gram618_run64Rows.map Grid.ofRows
private theorem box27686_26_gram618_run64_eq : (box27686_26_gram618_run32.bind (run row27686Orientation.signs 16 0x52969265957496a392a3a9539753a65363b995b6b3759673b573b79276926352)) = box27686_26_gram618_run64 := by decide +kernel

private theorem box27686_26_gram618_run : box27686_26_gram612_right.bind (run row27686Orientation.signs 80 0x52969265957496a392a3a9539753a65363b995b6b3759673b573b7927692635276326371962196a092a032a0b7a861a5a675b26592a3b573a27352732173a653635260527632ba81503132a0a9409740b7a890a3b193b783a27352736352ba815471537132a0a94091406320b39875a390a3b1939873a273605287a15371a03132a0a94097409140b3a887a381a39083a2735273807387a175a1a471a371a031) = box27686_26_gram618_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x52969265957496a392a3a9539753a65363b995b6b3759673b573b7927692635276326371962196a092a032a0b7a861a5a675b26592a3b573a27352732173a653635260527632ba81503132a0a9409740b7a890a3b193b783a27352736352ba815471537132a0a94091406320b39875a390a3b1939873a273605287a15371a03132a0a94097409140b3a887a381a39083a2735273807387a175a1a471a371a031 box27686_26_gram618_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x52969265957496a392a3a9539753a65363b995b6b3759673b573b7927692635276326371962196a092a032a0b7a861a5a675b26592a3b573a27352732173a653635260527632ba81503132a0a9409740b7a890a3b193b783a27352736352ba81 box27686_26_gram618_run32_eq (box27686_26_gram618_run64_eq))

def box27686_26_gram618 : Tree 12 := .close 80 0x52969265957496a392a3a9539753a65363b995b6b3759673b573b7927692635276326371962196a092a032a0b7a861a5a675b26592a3b573a27352732173a653635260527632ba81503132a0a9409740b7a890a3b193b783a27352736352ba815471537132a0a94091406320b39875a390a3b1939873a273605287a15371a03132a0a94097409140b3a887a381a39083a2735273807387a175a1a471a371a031
private theorem box27686_26_gram618_checked : box27686_26_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram612_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram618_run (by decide +kernel)

def box27686_26_gram612 : Tree 12 := .split 27 0x9173b398a97398739840974080a384719741a0414031327087a38493a0738073507398539543914387a1a4715471a371537143717031 1 10 (151863933498162) box27686_26_gram613 box27686_26_gram618
private theorem box27686_26_gram612_checked : box27686_26_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram606_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram612_run box27686_26_gram612_left_eq box27686_26_gram612_right_eq box27686_26_gram613_checked box27686_26_gram618_checked

def box27686_26_gram606 : Tree 12 := .split 0 0x0 1 7 (-106910469005981) box27686_26_gram607 box27686_26_gram612
theorem box27686_26_gram606_checked : box27686_26_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram605_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram606_run box27686_26_gram606_left_eq box27686_26_gram606_right_eq box27686_26_gram607_checked box27686_26_gram612_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
