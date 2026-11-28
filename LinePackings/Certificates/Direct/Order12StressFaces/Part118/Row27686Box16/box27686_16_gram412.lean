module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram396_right.bind (run row27686Orientation.signs 1 0x5073))).map Grid.toRows)
private def box27686_16_gram412_run0 : Option (Grid 12) := box27686_16_gram412_run0Rows.map Grid.ofRows
private theorem box27686_16_gram412_run0_eq : (box27686_16_gram396_right.bind (run row27686Orientation.signs 1 0x5073)) = box27686_16_gram412_run0 := by decide +kernel

private theorem box27686_16_gram412_run : box27686_16_gram396_right.bind (run row27686Orientation.signs 1 0x5073) = box27686_16_gram412_run0 :=
  box27686_16_gram412_run0_eq

private def box27686_16_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram412_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram412_left : Option (Grid 12) := box27686_16_gram412_leftRows.map Grid.ofRows
private theorem box27686_16_gram412_left_eq : splitChild? row27686Orientation.signs box27686_16_gram412_run0 0 0 1 10 (149210258988269) false = box27686_16_gram412_left := by decide +kernel

private def box27686_16_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram412_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram412_right : Option (Grid 12) := box27686_16_gram412_rightRows.map Grid.ofRows
private theorem box27686_16_gram412_right_eq : splitChild? row27686Orientation.signs box27686_16_gram412_run0 0 0 1 10 (149210258988269) true = box27686_16_gram412_right := by decide +kernel

private theorem box27686_16_gram413_run : box27686_16_gram412_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram412_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram412_left

private def box27686_16_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram412_left 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram413_left : Option (Grid 12) := box27686_16_gram413_leftRows.map Grid.ofRows
private theorem box27686_16_gram413_left_eq : splitChild? row27686Orientation.signs box27686_16_gram412_left 0 0 1 7 (-103035995500933) false = box27686_16_gram413_left := by decide +kernel

private def box27686_16_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram412_left 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram413_right : Option (Grid 12) := box27686_16_gram413_rightRows.map Grid.ofRows
private theorem box27686_16_gram413_right_eq : splitChild? row27686Orientation.signs box27686_16_gram412_left 0 0 1 7 (-103035995500933) true = box27686_16_gram413_right := by decide +kernel

private def box27686_16_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram413_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a273a341a490b3a9b398b794a983b78398739073a9409840974097a387a390a380a387938493a983527398715371a051a341a04140313270a940974087a39173a0735073914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_16_gram414_run0 : Option (Grid 12) := box27686_16_gram414_run0Rows.map Grid.ofRows
private theorem box27686_16_gram414_run0_eq : (box27686_16_gram413_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a273a341a490b3a9b398b794a983b78398739073a9409840974097a387a390a380a387938493a983527398715371a051a341a04140313270a940974087a39173a0735073914375a1a471a371437197417031)) = box27686_16_gram414_run0 := by decide +kernel

private def box27686_16_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram414_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3ba83b573a273a341a490b3a9b398b794a983b7839873))).map Grid.toRows)
private def box27686_16_gram414_run32 : Option (Grid 12) := box27686_16_gram414_run32Rows.map Grid.ofRows
private theorem box27686_16_gram414_run32_eq : (box27686_16_gram414_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3ba83b573a273a341a490b3a9b398b794a983b7839873)) = box27686_16_gram414_run32 := by decide +kernel

private theorem box27686_16_gram414_run : box27686_16_gram413_left.bind (run row27686Orientation.signs 45 0x52b6b2a3ba83b573a273a341a490b3a9b398b794a983b78398739073a9409840974097a387a390a380a387938493a983527398715371a051a341a04140313270a940974087a39173a0735073914375a1a471a371437197417031) = box27686_16_gram414_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b2a3ba83b573a273a341a490b3a9b398b794a983b78398739073a9409840974097a387a390a380a387938493a983527398715371a051a341a04140313270a940974087a39173a0735073914375a1a471a371437197417031 box27686_16_gram414_run0_eq (box27686_16_gram414_run32_eq)

def box27686_16_gram414 : Tree 12 := .close 45 0x52b6b2a3ba83b573a273a341a490b3a9b398b794a983b78398739073a9409840974097a387a390a380a387938493a983527398715371a051a341a04140313270a940974087a39173a0735073914375a1a471a371437197417031
private theorem box27686_16_gram414_checked : box27686_16_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram413_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram414_run (by decide +kernel)

private def box27686_16_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram413_right.bind (run row27686Orientation.signs 17 0xa94098409810a07380738471a341403184a787a3914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_16_gram415_run0 : Option (Grid 12) := box27686_16_gram415_run0Rows.map Grid.ofRows
private theorem box27686_16_gram415_run0_eq : (box27686_16_gram413_right.bind (run row27686Orientation.signs 17 0xa94098409810a07380738471a341403184a787a3914387a175a1a471a37143717031)) = box27686_16_gram415_run0 := by decide +kernel

private theorem box27686_16_gram415_run : box27686_16_gram413_right.bind (run row27686Orientation.signs 17 0xa94098409810a07380738471a341403184a787a3914387a175a1a471a37143717031) = box27686_16_gram415_run0 :=
  box27686_16_gram415_run0_eq

private def box27686_16_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram415_run0 0 0 3 7 (9959946345271) false).map Grid.toRows)
private def box27686_16_gram415_left : Option (Grid 12) := box27686_16_gram415_leftRows.map Grid.ofRows
private theorem box27686_16_gram415_left_eq : splitChild? row27686Orientation.signs box27686_16_gram415_run0 0 0 3 7 (9959946345271) false = box27686_16_gram415_left := by decide +kernel

private def box27686_16_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram415_run0 0 0 3 7 (9959946345271) true).map Grid.toRows)
private def box27686_16_gram415_right : Option (Grid 12) := box27686_16_gram415_rightRows.map Grid.ofRows
private theorem box27686_16_gram415_right_eq : splitChild? row27686Orientation.signs box27686_16_gram415_run0 0 0 3 7 (9959946345271) true = box27686_16_gram415_right := by decide +kernel

private def box27686_16_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram415_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b792b3a9b398b79492a39873a2735273a34192a03270a940974097a387a390a3a983a073a371537143717031))).map Grid.toRows)
private def box27686_16_gram416_run0 : Option (Grid 12) := box27686_16_gram416_run0Rows.map Grid.ofRows
private theorem box27686_16_gram416_run0_eq : (box27686_16_gram415_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b792b3a9b398b79492a39873a2735273a34192a03270a940974097a387a390a3a983a073a371537143717031)) = box27686_16_gram416_run0 := by decide +kernel

private theorem box27686_16_gram416_run : box27686_16_gram415_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b792b3a9b398b79492a39873a2735273a34192a03270a940974097a387a390a3a983a073a371537143717031) = box27686_16_gram416_run0 :=
  box27686_16_gram416_run0_eq

def box27686_16_gram416 : Tree 12 := .close 25 0x52b6b2a3b573b792b3a9b398b79492a39873a2735273a34192a03270a940974097a387a390a3a983a073a371537143717031
private theorem box27686_16_gram416_checked : box27686_16_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram415_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram416_run (by decide +kernel)

private def box27686_16_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram415_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573b79292a0b398b79492a3a98397839873a2735273a0733270974097a387a3a37153717031))).map Grid.toRows)
private def box27686_16_gram417_run0 : Option (Grid 12) := box27686_16_gram417_run0Rows.map Grid.ofRows
private theorem box27686_16_gram417_run0_eq : (box27686_16_gram415_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573b79292a0b398b79492a3a98397839873a2735273a0733270974097a387a3a37153717031)) = box27686_16_gram417_run0 := by decide +kernel

private theorem box27686_16_gram417_run : box27686_16_gram415_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573b79292a0b398b79492a3a98397839873a2735273a0733270974097a387a3a37153717031) = box27686_16_gram417_run0 :=
  box27686_16_gram417_run0_eq

def box27686_16_gram417 : Tree 12 := .close 21 0x52b6b2a3b573b79292a0b398b79492a3a98397839873a2735273a0733270974097a387a3a37153717031
private theorem box27686_16_gram417_checked : box27686_16_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram415_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram417_run (by decide +kernel)

def box27686_16_gram415 : Tree 12 := .split 17 0xa94098409810a07380738471a341403184a787a3914387a175a1a471a37143717031 3 7 (9959946345271) box27686_16_gram416 box27686_16_gram417
private theorem box27686_16_gram415_checked : box27686_16_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram413_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram415_run box27686_16_gram415_left_eq box27686_16_gram415_right_eq box27686_16_gram416_checked box27686_16_gram417_checked

def box27686_16_gram413 : Tree 12 := .split 0 0x0 1 7 (-103035995500933) box27686_16_gram414 box27686_16_gram415
private theorem box27686_16_gram413_checked : box27686_16_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram412_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram413_run box27686_16_gram413_left_eq box27686_16_gram413_right_eq box27686_16_gram414_checked box27686_16_gram415_checked

private def box27686_16_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram412_right.bind (run row27686Orientation.signs 9 0x84a798a397a387a3a341a940a471a051a041))).map Grid.toRows)
private def box27686_16_gram418_run0 : Option (Grid 12) := box27686_16_gram418_run0Rows.map Grid.ofRows
private theorem box27686_16_gram418_run0_eq : (box27686_16_gram412_right.bind (run row27686Orientation.signs 9 0x84a798a397a387a3a341a940a471a051a041)) = box27686_16_gram418_run0 := by decide +kernel

private theorem box27686_16_gram418_run : box27686_16_gram412_right.bind (run row27686Orientation.signs 9 0x84a798a397a387a3a341a940a471a051a041) = box27686_16_gram418_run0 :=
  box27686_16_gram418_run0_eq

private def box27686_16_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram418_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram418_left : Option (Grid 12) := box27686_16_gram418_leftRows.map Grid.ofRows
private theorem box27686_16_gram418_left_eq : splitChild? row27686Orientation.signs box27686_16_gram418_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram418_left := by decide +kernel

private def box27686_16_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram418_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram418_right : Option (Grid 12) := box27686_16_gram418_rightRows.map Grid.ofRows
private theorem box27686_16_gram418_right_eq : splitChild? row27686Orientation.signs box27686_16_gram418_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram418_right := by decide +kernel

private def box27686_16_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram418_left.bind (run row27686Orientation.signs 22 0x9740b39887939873907397409073a051a34140319840974061a5a67584938073507375a1a471847143717031))).map Grid.toRows)
private def box27686_16_gram419_run0 : Option (Grid 12) := box27686_16_gram419_run0Rows.map Grid.ofRows
private theorem box27686_16_gram419_run0_eq : (box27686_16_gram418_left.bind (run row27686Orientation.signs 22 0x9740b39887939873907397409073a051a34140319840974061a5a67584938073507375a1a471847143717031)) = box27686_16_gram419_run0 := by decide +kernel

private theorem box27686_16_gram419_run : box27686_16_gram418_left.bind (run row27686Orientation.signs 22 0x9740b39887939873907397409073a051a34140319840974061a5a67584938073507375a1a471847143717031) = box27686_16_gram419_run0 :=
  box27686_16_gram419_run0_eq

private def box27686_16_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram419_run0 0 0 3 7 (9959946345271) false).map Grid.toRows)
private def box27686_16_gram419_left : Option (Grid 12) := box27686_16_gram419_leftRows.map Grid.ofRows
private theorem box27686_16_gram419_left_eq : splitChild? row27686Orientation.signs box27686_16_gram419_run0 0 0 3 7 (9959946345271) false = box27686_16_gram419_left := by decide +kernel

private def box27686_16_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram419_run0 0 0 3 7 (9959946345271) true).map Grid.toRows)
private def box27686_16_gram419_right : Option (Grid 12) := box27686_16_gram419_rightRows.map Grid.ofRows
private theorem box27686_16_gram419_right_eq : splitChild? row27686Orientation.signs box27686_16_gram419_run0 0 0 3 7 (9959946345271) true = box27686_16_gram419_right := by decide +kernel

private def box27686_16_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram419_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b5735273ba81b781b398b198b375b7948793b193b78397839873a27391738173a34132709740b39887a39873907343717031))).map Grid.toRows)
private def box27686_16_gram420_run0 : Option (Grid 12) := box27686_16_gram420_run0Rows.map Grid.ofRows
private theorem box27686_16_gram420_run0_eq : (box27686_16_gram419_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b5735273ba81b781b398b198b375b7948793b193b78397839873a27391738173a34132709740b39887a39873907343717031)) = box27686_16_gram420_run0 := by decide +kernel

private theorem box27686_16_gram420_run : box27686_16_gram419_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b5735273ba81b781b398b198b375b7948793b193b78397839873a27391738173a34132709740b39887a39873907343717031) = box27686_16_gram420_run0 :=
  box27686_16_gram420_run0_eq

def box27686_16_gram420 : Tree 12 := .close 27 0x52b6b2a3b5735273ba81b781b398b198b375b7948793b193b78397839873a27391738173a34132709740b39887a39873907343717031
private theorem box27686_16_gram420_checked : box27686_16_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram419_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram420_run (by decide +kernel)

private def box27686_16_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram419_right.bind (run row27686Orientation.signs 32 0xb753b562b732b261b3a9a9b8b7a8b398b19852b661a5b265b184b2a39873b57391738173ba32a621a9409740b39884a7b265b7948793b193b78397839873b573a273527391732173a0739073a341403132709740b398b79487a387938493b783978398739073537143717031))).map Grid.toRows)
private def box27686_16_gram421_run0 : Option (Grid 12) := box27686_16_gram421_run0Rows.map Grid.ofRows
private theorem box27686_16_gram421_run0_eq : (box27686_16_gram419_right.bind (run row27686Orientation.signs 32 0xb753b562b732b261b3a9a9b8b7a8b398b19852b661a5b265b184b2a39873b57391738173ba32a621a9409740b39884a7b265b7948793b193b78397839873b573a273527391732173a0739073a341403132709740b398b79487a387938493b783978398739073537143717031)) = box27686_16_gram421_run0 := by decide +kernel

private def box27686_16_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram421_run0.bind (run row27686Orientation.signs 22 0xb753b562b732b261b3a9a9b8b7a8b398b19852b661a5b265b184b2a39873b57391738173ba32a621a9409740))).map Grid.toRows)
private def box27686_16_gram421_run32 : Option (Grid 12) := box27686_16_gram421_run32Rows.map Grid.ofRows
private theorem box27686_16_gram421_run32_eq : (box27686_16_gram421_run0.bind (run row27686Orientation.signs 22 0xb753b562b732b261b3a9a9b8b7a8b398b19852b661a5b265b184b2a39873b57391738173ba32a621a9409740)) = box27686_16_gram421_run32 := by decide +kernel

private theorem box27686_16_gram421_run : box27686_16_gram419_right.bind (run row27686Orientation.signs 54 0xb753b562b732b261b3a9a9b8b7a8b398b19852b661a5b265b184b2a39873b57391738173ba32a621a9409740b39884a7b265b7948793b193b78397839873b573a273527391732173a0739073a341403132709740b398b79487a387938493b783978398739073537143717031) = box27686_16_gram421_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb753b562b732b261b3a9a9b8b7a8b398b19852b661a5b265b184b2a39873b57391738173ba32a621a9409740b39884a7b265b7948793b193b78397839873b573a273527391732173a0739073a341403132709740b398b79487a387938493b783978398739073537143717031 box27686_16_gram421_run0_eq (box27686_16_gram421_run32_eq)

def box27686_16_gram421 : Tree 12 := .close 54 0xb753b562b732b261b3a9a9b8b7a8b398b19852b661a5b265b184b2a39873b57391738173ba32a621a9409740b39884a7b265b7948793b193b78397839873b573a273527391732173a0739073a341403132709740b398b79487a387938493b783978398739073537143717031
private theorem box27686_16_gram421_checked : box27686_16_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram419_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram421_run (by decide +kernel)

def box27686_16_gram419 : Tree 12 := .split 22 0x9740b39887939873907397409073a051a34140319840974061a5a67584938073507375a1a471847143717031 3 7 (9959946345271) box27686_16_gram420 box27686_16_gram421
private theorem box27686_16_gram419_checked : box27686_16_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram418_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram419_run box27686_16_gram419_left_eq box27686_16_gram419_right_eq box27686_16_gram420_checked box27686_16_gram421_checked

private def box27686_16_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram418_right.bind (run row27686Orientation.signs 19 0xa0515031a940974087a35371a051a3414031984084938073507375a1a4718471637143717031))).map Grid.toRows)
private def box27686_16_gram422_run0 : Option (Grid 12) := box27686_16_gram422_run0Rows.map Grid.ofRows
private theorem box27686_16_gram422_run0_eq : (box27686_16_gram418_right.bind (run row27686Orientation.signs 19 0xa0515031a940974087a35371a051a3414031984084938073507375a1a4718471637143717031)) = box27686_16_gram422_run0 := by decide +kernel

private theorem box27686_16_gram422_run : box27686_16_gram418_right.bind (run row27686Orientation.signs 19 0xa0515031a940974087a35371a051a3414031984084938073507375a1a4718471637143717031) = box27686_16_gram422_run0 :=
  box27686_16_gram422_run0_eq

private def box27686_16_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram422_run0 0 0 3 7 (9959946345271) false).map Grid.toRows)
private def box27686_16_gram422_left : Option (Grid 12) := box27686_16_gram422_leftRows.map Grid.ofRows
private theorem box27686_16_gram422_left_eq : splitChild? row27686Orientation.signs box27686_16_gram422_run0 0 0 3 7 (9959946345271) false = box27686_16_gram422_left := by decide +kernel

private def box27686_16_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram422_run0 0 0 3 7 (9959946345271) true).map Grid.toRows)
private def box27686_16_gram422_right : Option (Grid 12) := box27686_16_gram422_rightRows.map Grid.ofRows
private theorem box27686_16_gram422_right_eq : splitChild? row27686Orientation.signs box27686_16_gram422_run0 0 0 3 7 (9959946345271) true = box27686_16_gram422_right := by decide +kernel

private def box27686_16_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram422_left.bind (run row27686Orientation.signs 32 0x326163b996b8b39898b661a5b37598739673b57376a2b7929671a651a62186216321974061a5b26592a390a3b573827352739173817376a25371a62192a0a940b39861a5b79487a375a390a38793b78397839873a273217363725371a3414031a6213270a9409740b39861a5a67587a375a390a387939873a2732173a073437170313270))).map Grid.toRows)
private def box27686_16_gram423_run0 : Option (Grid 12) := box27686_16_gram423_run0Rows.map Grid.ofRows
private theorem box27686_16_gram423_run0_eq : (box27686_16_gram422_left.bind (run row27686Orientation.signs 32 0x326163b996b8b39898b661a5b37598739673b57376a2b7929671a651a62186216321974061a5b26592a390a3b573827352739173817376a25371a62192a0a940b39861a5b79487a375a390a38793b78397839873a273217363725371a3414031a6213270a9409740b39861a5a67587a375a390a387939873a2732173a073437170313270)) = box27686_16_gram423_run0 := by decide +kernel

private def box27686_16_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram423_run0.bind (run row27686Orientation.signs 32 0x326163b996b8b39898b661a5b37598739673b57376a2b7929671a651a62186216321974061a5b26592a390a3b573827352739173817376a25371a62192a0a940b39861a5))).map Grid.toRows)
private def box27686_16_gram423_run32 : Option (Grid 12) := box27686_16_gram423_run32Rows.map Grid.ofRows
private theorem box27686_16_gram423_run32_eq : (box27686_16_gram423_run0.bind (run row27686Orientation.signs 32 0x326163b996b8b39898b661a5b37598739673b57376a2b7929671a651a62186216321974061a5b26592a390a3b573827352739173817376a25371a62192a0a940b39861a5)) = box27686_16_gram423_run32 := by decide +kernel

private def box27686_16_gram423_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram423_run32.bind (run row27686Orientation.signs 2 0x326163b9))).map Grid.toRows)
private def box27686_16_gram423_run64 : Option (Grid 12) := box27686_16_gram423_run64Rows.map Grid.ofRows
private theorem box27686_16_gram423_run64_eq : (box27686_16_gram423_run32.bind (run row27686Orientation.signs 2 0x326163b9)) = box27686_16_gram423_run64 := by decide +kernel

private theorem box27686_16_gram423_run : box27686_16_gram422_left.bind (run row27686Orientation.signs 66 0x326163b996b8b39898b661a5b37598739673b57376a2b7929671a651a62186216321974061a5b26592a390a3b573827352739173817376a25371a62192a0a940b39861a5b79487a375a390a38793b78397839873a273217363725371a3414031a6213270a9409740b39861a5a67587a375a390a387939873a2732173a073437170313270) = box27686_16_gram423_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x326163b996b8b39898b661a5b37598739673b57376a2b7929671a651a62186216321974061a5b26592a390a3b573827352739173817376a25371a62192a0a940b39861a5b79487a375a390a38793b78397839873a273217363725371a3414031a6213270a9409740b39861a5a67587a375a390a387939873a2732173a073437170313270 box27686_16_gram423_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x326163b996b8b39898b661a5b37598739673b57376a2b7929671a651a62186216321974061a5b26592a390a3b573827352739173817376a25371a62192a0a940b39861a5 box27686_16_gram423_run32_eq (box27686_16_gram423_run64_eq))

def box27686_16_gram423 : Tree 12 := .close 66 0x326163b996b8b39898b661a5b37598739673b57376a2b7929671a651a62186216321974061a5b26592a390a3b573827352739173817376a25371a62192a0a940b39861a5b79487a375a390a38793b78397839873a273217363725371a3414031a6213270a9409740b39861a5a67587a375a390a387939873a2732173a073437170313270
private theorem box27686_16_gram423_checked : box27686_16_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram422_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram423_run (by decide +kernel)

private def box27686_16_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram422_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632161a59173817376a2a6219740914061a5a2738273217363724031a621327061a5a675879397839873a2732173437170313270))).map Grid.toRows)
private def box27686_16_gram424_run0 : Option (Grid 12) := box27686_16_gram424_run0Rows.map Grid.ofRows
private theorem box27686_16_gram424_run0_eq : (box27686_16_gram422_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632161a59173817376a2a6219740914061a5a2738273217363724031a621327061a5a675879397839873a2732173437170313270)) = box27686_16_gram424_run0 := by decide +kernel

private def box27686_16_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram424_run0.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_16_gram424_run32 : Option (Grid 12) := box27686_16_gram424_run32Rows.map Grid.ofRows
private theorem box27686_16_gram424_run32_eq : (box27686_16_gram424_run0.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_16_gram424_run32 := by decide +kernel

private theorem box27686_16_gram424_run : box27686_16_gram422_right.bind (run row27686Orientation.signs 34 0x63b996b8b39898b69873967186217621632161a59173817376a2a6219740914061a5a2738273217363724031a621327061a5a675879397839873a2732173437170313270) = box27686_16_gram424_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b69873967186217621632161a59173817376a2a6219740914061a5a2738273217363724031a621327061a5a675879397839873a2732173437170313270 box27686_16_gram424_run0_eq (box27686_16_gram424_run32_eq)

def box27686_16_gram424 : Tree 12 := .close 34 0x63b996b8b39898b69873967186217621632161a59173817376a2a6219740914061a5a2738273217363724031a621327061a5a675879397839873a2732173437170313270
private theorem box27686_16_gram424_checked : box27686_16_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram422_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram424_run (by decide +kernel)

def box27686_16_gram422 : Tree 12 := .split 19 0xa0515031a940974087a35371a051a3414031984084938073507375a1a4718471637143717031 3 7 (9959946345271) box27686_16_gram423 box27686_16_gram424
private theorem box27686_16_gram422_checked : box27686_16_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram418_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram422_run box27686_16_gram422_left_eq box27686_16_gram422_right_eq box27686_16_gram423_checked box27686_16_gram424_checked

def box27686_16_gram418 : Tree 12 := .split 9 0x84a798a397a387a3a341a940a471a051a041 1 7 (-103035995500933) box27686_16_gram419 box27686_16_gram422
private theorem box27686_16_gram418_checked : box27686_16_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram412_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram418_run box27686_16_gram418_left_eq box27686_16_gram418_right_eq box27686_16_gram419_checked box27686_16_gram422_checked

def box27686_16_gram412 : Tree 12 := .split 1 0x5073 1 10 (149210258988269) box27686_16_gram413 box27686_16_gram418
theorem box27686_16_gram412_checked : box27686_16_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram396_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram412_run box27686_16_gram412_left_eq box27686_16_gram412_right_eq box27686_16_gram413_checked box27686_16_gram418_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
