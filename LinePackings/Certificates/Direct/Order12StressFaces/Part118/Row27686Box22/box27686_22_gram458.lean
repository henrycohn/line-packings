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
private theorem box27686_22_gram458_run : box27686_22_gram457_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram457_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram457_left

private def box27686_22_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram457_left 0 0 3 7 (-17129694464417) false).map Grid.toRows)
private def box27686_22_gram458_left : Option (Grid 12) := box27686_22_gram458_leftRows.map Grid.ofRows
private theorem box27686_22_gram458_left_eq : splitChild? row27686Orientation.signs box27686_22_gram457_left 0 0 3 7 (-17129694464417) false = box27686_22_gram458_left := by decide +kernel

private def box27686_22_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram457_left 0 0 3 7 (-17129694464417) true).map Grid.toRows)
private def box27686_22_gram458_right : Option (Grid 12) := box27686_22_gram458_rightRows.map Grid.ofRows
private theorem box27686_22_gram458_right_eq : splitChild? row27686Orientation.signs box27686_22_gram457_left 0 0 3 7 (-17129694464417) true = box27686_22_gram458_right := by decide +kernel

private def box27686_22_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram458_left.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_22_gram459_run0 : Option (Grid 12) := box27686_22_gram459_run0Rows.map Grid.ofRows
private theorem box27686_22_gram459_run0_eq : (box27686_22_gram458_left.bind (run row27686Orientation.signs 1 0x9741)) = box27686_22_gram459_run0 := by decide +kernel

private theorem box27686_22_gram459_run : box27686_22_gram458_left.bind (run row27686Orientation.signs 1 0x9741) = box27686_22_gram459_run0 :=
  box27686_22_gram459_run0_eq

private def box27686_22_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram459_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram459_left : Option (Grid 12) := box27686_22_gram459_leftRows.map Grid.ofRows
private theorem box27686_22_gram459_left_eq : splitChild? row27686Orientation.signs box27686_22_gram459_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram459_left := by decide +kernel

private def box27686_22_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram459_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram459_right : Option (Grid 12) := box27686_22_gram459_rightRows.map Grid.ofRows
private theorem box27686_22_gram459_right_eq : splitChild? row27686Orientation.signs box27686_22_gram459_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram459_right := by decide +kernel

private def box27686_22_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram459_left.bind (run row27686Orientation.signs 23 0xb78380919140b3988793849398739840974084938073904398718471843140313270974087a3a471a37143717031))).map Grid.toRows)
private def box27686_22_gram460_run0 : Option (Grid 12) := box27686_22_gram460_run0Rows.map Grid.ofRows
private theorem box27686_22_gram460_run0_eq : (box27686_22_gram459_left.bind (run row27686Orientation.signs 23 0xb78380919140b3988793849398739840974084938073904398718471843140313270974087a3a471a37143717031)) = box27686_22_gram460_run0 := by decide +kernel

private theorem box27686_22_gram460_run : box27686_22_gram459_left.bind (run row27686Orientation.signs 23 0xb78380919140b3988793849398739840974084938073904398718471843140313270974087a3a471a37143717031) = box27686_22_gram460_run0 :=
  box27686_22_gram460_run0_eq

private def box27686_22_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram460_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram460_left : Option (Grid 12) := box27686_22_gram460_leftRows.map Grid.ofRows
private theorem box27686_22_gram460_left_eq : splitChild? row27686Orientation.signs box27686_22_gram460_run0 0 0 1 10 (128174959840615) false = box27686_22_gram460_left := by decide +kernel

private def box27686_22_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram460_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram460_right : Option (Grid 12) := box27686_22_gram460_rightRows.map Grid.ofRows
private theorem box27686_22_gram460_right_eq : splitChild? row27686Orientation.signs box27686_22_gram460_run0 0 0 1 10 (128174959840615) true = box27686_22_gram460_right := by decide +kernel

private def box27686_22_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram460_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a083a471a371a041))).map Grid.toRows)
private def box27686_22_gram461_run0 : Option (Grid 12) := box27686_22_gram461_run0Rows.map Grid.ofRows
private theorem box27686_22_gram461_run0_eq : (box27686_22_gram460_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a083a471a371a041)) = box27686_22_gram461_run0 := by decide +kernel

private theorem box27686_22_gram461_run : box27686_22_gram460_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a083a471a371a041) = box27686_22_gram461_run0 :=
  box27686_22_gram461_run0_eq

def box27686_22_gram461 : Tree 12 := .close 9 0x40a880a7a09480a3a983a083a471a371a041
private theorem box27686_22_gram461_checked : box27686_22_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram460_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram461_run (by decide +kernel)

private def box27686_22_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram460_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8ba98b375b7a39873b573ba32b732a940b3a9b375b265a983b783b573a273a341a041a490a940b3a9b398b79497a387a390a3a983987352735371a341a041a94087a3a983a07375a1a471a341a041))).map Grid.toRows)
private def box27686_22_gram462_run0 : Option (Grid 12) := box27686_22_gram462_run0Rows.map Grid.ofRows
private theorem box27686_22_gram462_run0_eq : (box27686_22_gram460_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8ba98b375b7a39873b573ba32b732a940b3a9b375b265a983b783b573a273a341a041a490a940b3a9b398b79497a387a390a3a983987352735371a341a041a94087a3a983a07375a1a471a341a041)) = box27686_22_gram462_run0 := by decide +kernel

private def box27686_22_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram462_run0.bind (run row27686Orientation.signs 9 0xa3b9a3b8ba98b375b7a39873b573ba32b732))).map Grid.toRows)
private def box27686_22_gram462_run32 : Option (Grid 12) := box27686_22_gram462_run32Rows.map Grid.ofRows
private theorem box27686_22_gram462_run32_eq : (box27686_22_gram462_run0.bind (run row27686Orientation.signs 9 0xa3b9a3b8ba98b375b7a39873b573ba32b732)) = box27686_22_gram462_run32 := by decide +kernel

private theorem box27686_22_gram462_run : box27686_22_gram460_right.bind (run row27686Orientation.signs 41 0xa3b9a3b8ba98b375b7a39873b573ba32b732a940b3a9b375b265a983b783b573a273a341a041a490a940b3a9b398b79497a387a390a3a983987352735371a341a041a94087a3a983a07375a1a471a341a041) = box27686_22_gram462_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa3b9a3b8ba98b375b7a39873b573ba32b732a940b3a9b375b265a983b783b573a273a341a041a490a940b3a9b398b79497a387a390a3a983987352735371a341a041a94087a3a983a07375a1a471a341a041 box27686_22_gram462_run0_eq (box27686_22_gram462_run32_eq)

def box27686_22_gram462 : Tree 12 := .close 41 0xa3b9a3b8ba98b375b7a39873b573ba32b732a940b3a9b375b265a983b783b573a273a341a041a490a940b3a9b398b79497a387a390a3a983987352735371a341a041a94087a3a983a07375a1a471a341a041
private theorem box27686_22_gram462_checked : box27686_22_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram460_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram462_run (by decide +kernel)

def box27686_22_gram460 : Tree 12 := .split 23 0xb78380919140b3988793849398739840974084938073904398718471843140313270974087a3a471a37143717031 1 10 (128174959840615) box27686_22_gram461 box27686_22_gram462
private theorem box27686_22_gram460_checked : box27686_22_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram459_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram460_run box27686_22_gram460_left_eq box27686_22_gram460_right_eq box27686_22_gram461_checked box27686_22_gram462_checked

private def box27686_22_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram459_right.bind (run row27686Orientation.signs 29 0xb78387938493987398408793849392738091973198409740914084939173807390439871847140313270974087a38493a072a471a37143717031))).map Grid.toRows)
private def box27686_22_gram463_run0 : Option (Grid 12) := box27686_22_gram463_run0Rows.map Grid.ofRows
private theorem box27686_22_gram463_run0_eq : (box27686_22_gram459_right.bind (run row27686Orientation.signs 29 0xb78387938493987398408793849392738091973198409740914084939173807390439871847140313270974087a38493a072a471a37143717031)) = box27686_22_gram463_run0 := by decide +kernel

private theorem box27686_22_gram463_run : box27686_22_gram459_right.bind (run row27686Orientation.signs 29 0xb78387938493987398408793849392738091973198409740914084939173807390439871847140313270974087a38493a072a471a37143717031) = box27686_22_gram463_run0 :=
  box27686_22_gram463_run0_eq

private def box27686_22_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram463_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram463_left : Option (Grid 12) := box27686_22_gram463_leftRows.map Grid.ofRows
private theorem box27686_22_gram463_left_eq : splitChild? row27686Orientation.signs box27686_22_gram463_run0 0 0 1 10 (128174959840615) false = box27686_22_gram463_left := by decide +kernel

private def box27686_22_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram463_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram463_right : Option (Grid 12) := box27686_22_gram463_rightRows.map Grid.ofRows
private theorem box27686_22_gram463_right_eq : splitChild? row27686Orientation.signs box27686_22_gram463_run0 0 0 1 10 (128174959840615) true = box27686_22_gram463_right := by decide +kernel

private def box27686_22_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram463_left.bind (run row27686Orientation.signs 32 0x21b8b2a8b198b1a5b265b5738273527381732173b352ba32b73287a18741b7903270b0a9b398b098b265b065b794b08490a380a3b7839783b483b0839873b5738173605270518741a04150415031b39884a7b79498a387a39873a27352738173807354715371a341a94087a3a98375a1a471a371a041))).map Grid.toRows)
private def box27686_22_gram464_run0 : Option (Grid 12) := box27686_22_gram464_run0Rows.map Grid.ofRows
private theorem box27686_22_gram464_run0_eq : (box27686_22_gram463_left.bind (run row27686Orientation.signs 32 0x21b8b2a8b198b1a5b265b5738273527381732173b352ba32b73287a18741b7903270b0a9b398b098b265b065b794b08490a380a3b7839783b483b0839873b5738173605270518741a04150415031b39884a7b79498a387a39873a27352738173807354715371a341a94087a3a98375a1a471a371a041)) = box27686_22_gram464_run0 := by decide +kernel

private def box27686_22_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram464_run0.bind (run row27686Orientation.signs 27 0x21b8b2a8b198b1a5b265b5738273527381732173b352ba32b73287a18741b7903270b0a9b398b098b265b065b794b08490a380a3b783))).map Grid.toRows)
private def box27686_22_gram464_run32 : Option (Grid 12) := box27686_22_gram464_run32Rows.map Grid.ofRows
private theorem box27686_22_gram464_run32_eq : (box27686_22_gram464_run0.bind (run row27686Orientation.signs 27 0x21b8b2a8b198b1a5b265b5738273527381732173b352ba32b73287a18741b7903270b0a9b398b098b265b065b794b08490a380a3b783)) = box27686_22_gram464_run32 := by decide +kernel

private theorem box27686_22_gram464_run : box27686_22_gram463_left.bind (run row27686Orientation.signs 59 0x21b8b2a8b198b1a5b265b5738273527381732173b352ba32b73287a18741b7903270b0a9b398b098b265b065b794b08490a380a3b7839783b483b0839873b5738173605270518741a04150415031b39884a7b79498a387a39873a27352738173807354715371a341a94087a3a98375a1a471a371a041) = box27686_22_gram464_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x21b8b2a8b198b1a5b265b5738273527381732173b352ba32b73287a18741b7903270b0a9b398b098b265b065b794b08490a380a3b7839783b483b0839873b5738173605270518741a04150415031b39884a7b79498a387a39873a27352738173807354715371a341a94087a3a98375a1a471a371a041 box27686_22_gram464_run0_eq (box27686_22_gram464_run32_eq)

def box27686_22_gram464 : Tree 12 := .close 59 0x21b8b2a8b198b1a5b265b5738273527381732173b352ba32b73287a18741b7903270b0a9b398b098b265b065b794b08490a380a3b7839783b483b0839873b5738173605270518741a04150415031b39884a7b79498a387a39873a27352738173807354715371a341a94087a3a98375a1a471a371a041
private theorem box27686_22_gram464_checked : box27686_22_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram463_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram464_run (by decide +kernel)

private def box27686_22_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram463_right.bind (run row27686Orientation.signs 12 0xb3989873a940632087a3a9835371a341a04175a1a471a371))).map Grid.toRows)
private def box27686_22_gram465_run0 : Option (Grid 12) := box27686_22_gram465_run0Rows.map Grid.ofRows
private theorem box27686_22_gram465_run0_eq : (box27686_22_gram463_right.bind (run row27686Orientation.signs 12 0xb3989873a940632087a3a9835371a341a04175a1a471a371)) = box27686_22_gram465_run0 := by decide +kernel

private theorem box27686_22_gram465_run : box27686_22_gram463_right.bind (run row27686Orientation.signs 12 0xb3989873a940632087a3a9835371a341a04175a1a471a371) = box27686_22_gram465_run0 :=
  box27686_22_gram465_run0_eq

private def box27686_22_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram465_run0 0 0 3 7 (-23055117899487) false).map Grid.toRows)
private def box27686_22_gram465_left : Option (Grid 12) := box27686_22_gram465_leftRows.map Grid.ofRows
private theorem box27686_22_gram465_left_eq : splitChild? row27686Orientation.signs box27686_22_gram465_run0 0 0 3 7 (-23055117899487) false = box27686_22_gram465_left := by decide +kernel

private def box27686_22_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram465_run0 0 0 3 7 (-23055117899487) true).map Grid.toRows)
private def box27686_22_gram465_right : Option (Grid 12) := box27686_22_gram465_rightRows.map Grid.ofRows
private theorem box27686_22_gram465_right_eq : splitChild? row27686Orientation.signs box27686_22_gram465_run0 0 0 3 7 (-23055117899487) true = box27686_22_gram465_right := by decide +kernel

private def box27686_22_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram465_left.bind (run row27686Orientation.signs 32 0x536263b9b3a9a9b8a3b8b375b573ba32b7329670b265b573b792769260529731503192a0a9409140b398b265b79492a390a39873b573a27352735371a04197314031327097409140b398b79487a375a390a3a983b7839873a371437197317031))).map Grid.toRows)
private def box27686_22_gram466_run0 : Option (Grid 12) := box27686_22_gram466_run0Rows.map Grid.ofRows
private theorem box27686_22_gram466_run0_eq : (box27686_22_gram465_left.bind (run row27686Orientation.signs 32 0x536263b9b3a9a9b8a3b8b375b573ba32b7329670b265b573b792769260529731503192a0a9409140b398b265b79492a390a39873b573a27352735371a04197314031327097409140b398b79487a375a390a3a983b7839873a371437197317031)) = box27686_22_gram466_run0 := by decide +kernel

private def box27686_22_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram466_run0.bind (run row27686Orientation.signs 16 0x536263b9b3a9a9b8a3b8b375b573ba32b7329670b265b573b792769260529731))).map Grid.toRows)
private def box27686_22_gram466_run32 : Option (Grid 12) := box27686_22_gram466_run32Rows.map Grid.ofRows
private theorem box27686_22_gram466_run32_eq : (box27686_22_gram466_run0.bind (run row27686Orientation.signs 16 0x536263b9b3a9a9b8a3b8b375b573ba32b7329670b265b573b792769260529731)) = box27686_22_gram466_run32 := by decide +kernel

private theorem box27686_22_gram466_run : box27686_22_gram465_left.bind (run row27686Orientation.signs 48 0x536263b9b3a9a9b8a3b8b375b573ba32b7329670b265b573b792769260529731503192a0a9409140b398b265b79492a390a39873b573a27352735371a04197314031327097409140b398b79487a375a390a3a983b7839873a371437197317031) = box27686_22_gram466_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x536263b9b3a9a9b8a3b8b375b573ba32b7329670b265b573b792769260529731503192a0a9409140b398b265b79492a390a39873b573a27352735371a04197314031327097409140b398b79487a375a390a3a983b7839873a371437197317031 box27686_22_gram466_run0_eq (box27686_22_gram466_run32_eq)

def box27686_22_gram466 : Tree 12 := .close 48 0x536263b9b3a9a9b8a3b8b375b573ba32b7329670b265b573b792769260529731503192a0a9409140b398b265b79492a390a39873b573a27352735371a04197314031327097409140b398b79487a375a390a3a983b7839873a371437197317031
private theorem box27686_22_gram466_checked : box27686_22_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram465_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram466_run (by decide +kernel)

private def box27686_22_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram465_right.bind (run row27686Orientation.signs 32 0x75b3b793b783b562b2a852b6b375b265b573b352ba32b732b7a8b265b5738273b792ba32b398b26592a387939873b573a273527332709740b398b79497a387a3a983b7839873a3717031))).map Grid.toRows)
private def box27686_22_gram467_run0 : Option (Grid 12) := box27686_22_gram467_run0Rows.map Grid.ofRows
private theorem box27686_22_gram467_run0_eq : (box27686_22_gram465_right.bind (run row27686Orientation.signs 32 0x75b3b793b783b562b2a852b6b375b265b573b352ba32b732b7a8b265b5738273b792ba32b398b26592a387939873b573a273527332709740b398b79497a387a3a983b7839873a3717031)) = box27686_22_gram467_run0 := by decide +kernel

private def box27686_22_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram467_run0.bind (run row27686Orientation.signs 5 0x75b3b793b783b562b2a8))).map Grid.toRows)
private def box27686_22_gram467_run32 : Option (Grid 12) := box27686_22_gram467_run32Rows.map Grid.ofRows
private theorem box27686_22_gram467_run32_eq : (box27686_22_gram467_run0.bind (run row27686Orientation.signs 5 0x75b3b793b783b562b2a8)) = box27686_22_gram467_run32 := by decide +kernel

private theorem box27686_22_gram467_run : box27686_22_gram465_right.bind (run row27686Orientation.signs 37 0x75b3b793b783b562b2a852b6b375b265b573b352ba32b732b7a8b265b5738273b792ba32b398b26592a387939873b573a273527332709740b398b79497a387a3a983b7839873a3717031) = box27686_22_gram467_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x75b3b793b783b562b2a852b6b375b265b573b352ba32b732b7a8b265b5738273b792ba32b398b26592a387939873b573a273527332709740b398b79497a387a3a983b7839873a3717031 box27686_22_gram467_run0_eq (box27686_22_gram467_run32_eq)

def box27686_22_gram467 : Tree 12 := .close 37 0x75b3b793b783b562b2a852b6b375b265b573b352ba32b732b7a8b265b5738273b792ba32b398b26592a387939873b573a273527332709740b398b79497a387a3a983b7839873a3717031
private theorem box27686_22_gram467_checked : box27686_22_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram465_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram467_run (by decide +kernel)

def box27686_22_gram465 : Tree 12 := .split 12 0xb3989873a940632087a3a9835371a341a04175a1a471a371 3 7 (-23055117899487) box27686_22_gram466 box27686_22_gram467
private theorem box27686_22_gram465_checked : box27686_22_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram463_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram465_run box27686_22_gram465_left_eq box27686_22_gram465_right_eq box27686_22_gram466_checked box27686_22_gram467_checked

def box27686_22_gram463 : Tree 12 := .split 29 0xb78387938493987398408793849392738091973198409740914084939173807390439871847140313270974087a38493a072a471a37143717031 1 10 (128174959840615) box27686_22_gram464 box27686_22_gram465
private theorem box27686_22_gram463_checked : box27686_22_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram459_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram463_run box27686_22_gram463_left_eq box27686_22_gram463_right_eq box27686_22_gram464_checked box27686_22_gram465_checked

def box27686_22_gram459 : Tree 12 := .split 1 0x9741 1 7 (-105357406632723) box27686_22_gram460 box27686_22_gram463
private theorem box27686_22_gram459_checked : box27686_22_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram458_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram459_run box27686_22_gram459_left_eq box27686_22_gram459_right_eq box27686_22_gram460_checked box27686_22_gram463_checked

private theorem box27686_22_gram468_run : box27686_22_gram458_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram458_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram458_right

private def box27686_22_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram458_right 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram468_left : Option (Grid 12) := box27686_22_gram468_leftRows.map Grid.ofRows
private theorem box27686_22_gram468_left_eq : splitChild? row27686Orientation.signs box27686_22_gram458_right 0 0 1 7 (-105357406632723) false = box27686_22_gram468_left := by decide +kernel

private def box27686_22_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram458_right 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram468_right : Option (Grid 12) := box27686_22_gram468_rightRows.map Grid.ofRows
private theorem box27686_22_gram468_right_eq : splitChild? row27686Orientation.signs box27686_22_gram458_right 0 0 1 7 (-105357406632723) true = box27686_22_gram468_right := by decide +kernel

private def box27686_22_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram468_left.bind (run row27686Orientation.signs 21 0x984084938471984084a78793849390738073809198714031974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_22_gram469_run0 : Option (Grid 12) := box27686_22_gram469_run0Rows.map Grid.ofRows
private theorem box27686_22_gram469_run0_eq : (box27686_22_gram468_left.bind (run row27686Orientation.signs 21 0x984084938471984084a78793849390738073809198714031974087a3a0739143a471a371437197417031)) = box27686_22_gram469_run0 := by decide +kernel

private theorem box27686_22_gram469_run : box27686_22_gram468_left.bind (run row27686Orientation.signs 21 0x984084938471984084a78793849390738073809198714031974087a3a0739143a471a371437197417031) = box27686_22_gram469_run0 :=
  box27686_22_gram469_run0_eq

private def box27686_22_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram469_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram469_left : Option (Grid 12) := box27686_22_gram469_leftRows.map Grid.ofRows
private theorem box27686_22_gram469_left_eq : splitChild? row27686Orientation.signs box27686_22_gram469_run0 0 0 1 10 (128174959840615) false = box27686_22_gram469_left := by decide +kernel

private def box27686_22_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram469_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram469_right : Option (Grid 12) := box27686_22_gram469_rightRows.map Grid.ofRows
private theorem box27686_22_gram469_right_eq : splitChild? row27686Orientation.signs box27686_22_gram469_run0 0 0 1 10 (128174959840615) true = box27686_22_gram469_right := by decide +kernel

private def box27686_22_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram469_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a471a371a341a041))).map Grid.toRows)
private def box27686_22_gram470_run0 : Option (Grid 12) := box27686_22_gram470_run0Rows.map Grid.ofRows
private theorem box27686_22_gram470_run0_eq : (box27686_22_gram469_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a471a371a341a041)) = box27686_22_gram470_run0 := by decide +kernel

private theorem box27686_22_gram470_run : box27686_22_gram469_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a471a371a341a041) = box27686_22_gram470_run0 :=
  box27686_22_gram470_run0_eq

def box27686_22_gram470 : Tree 12 := .close 9 0x40a880a7a09480a3a983a471a371a341a041
private theorem box27686_22_gram470_checked : box27686_22_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram469_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram470_run (by decide +kernel)

private def box27686_22_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram469_right.bind (run row27686Orientation.signs 10 0xa940b3988793a983987387a375a1a471a371a041))).map Grid.toRows)
private def box27686_22_gram471_run0 : Option (Grid 12) := box27686_22_gram471_run0Rows.map Grid.ofRows
private theorem box27686_22_gram471_run0_eq : (box27686_22_gram469_right.bind (run row27686Orientation.signs 10 0xa940b3988793a983987387a375a1a471a371a041)) = box27686_22_gram471_run0 := by decide +kernel

private theorem box27686_22_gram471_run : box27686_22_gram469_right.bind (run row27686Orientation.signs 10 0xa940b3988793a983987387a375a1a471a371a041) = box27686_22_gram471_run0 :=
  box27686_22_gram471_run0_eq

private def box27686_22_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram471_run0 0 0 3 7 (-11204271029347) false).map Grid.toRows)
private def box27686_22_gram471_left : Option (Grid 12) := box27686_22_gram471_leftRows.map Grid.ofRows
private theorem box27686_22_gram471_left_eq : splitChild? row27686Orientation.signs box27686_22_gram471_run0 0 0 3 7 (-11204271029347) false = box27686_22_gram471_left := by decide +kernel

private def box27686_22_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram471_run0 0 0 3 7 (-11204271029347) true).map Grid.toRows)
private def box27686_22_gram471_right : Option (Grid 12) := box27686_22_gram471_rightRows.map Grid.ofRows
private theorem box27686_22_gram471_right_eq : splitChild? row27686Orientation.signs box27686_22_gram471_run0 0 0 3 7 (-11204271029347) true = box27686_22_gram471_right := by decide +kernel

private def box27686_22_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram471_left.bind (run row27686Orientation.signs 21 0x85b995b89873b5738573957185719740b3a9b398b794917497a387a38793a983b7839873a37153717031))).map Grid.toRows)
private def box27686_22_gram472_run0 : Option (Grid 12) := box27686_22_gram472_run0Rows.map Grid.ofRows
private theorem box27686_22_gram472_run0_eq : (box27686_22_gram471_left.bind (run row27686Orientation.signs 21 0x85b995b89873b5738573957185719740b3a9b398b794917497a387a38793a983b7839873a37153717031)) = box27686_22_gram472_run0 := by decide +kernel

private theorem box27686_22_gram472_run : box27686_22_gram471_left.bind (run row27686Orientation.signs 21 0x85b995b89873b5738573957185719740b3a9b398b794917497a387a38793a983b7839873a37153717031) = box27686_22_gram472_run0 :=
  box27686_22_gram472_run0_eq

def box27686_22_gram472 : Tree 12 := .close 21 0x85b995b89873b5738573957185719740b3a9b398b794917497a387a38793a983b7839873a37153717031
private theorem box27686_22_gram472_checked : box27686_22_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram471_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram472_run (by decide +kernel)

private def box27686_22_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram471_right.bind (run row27686Orientation.signs 27 0x85b985a995b8a9839873b573857395718571a341a490a9409740b3a9b398b794a094917497a387a390a38793a983b7839873a3715371))).map Grid.toRows)
private def box27686_22_gram473_run0 : Option (Grid 12) := box27686_22_gram473_run0Rows.map Grid.ofRows
private theorem box27686_22_gram473_run0_eq : (box27686_22_gram471_right.bind (run row27686Orientation.signs 27 0x85b985a995b8a9839873b573857395718571a341a490a9409740b3a9b398b794a094917497a387a390a38793a983b7839873a3715371)) = box27686_22_gram473_run0 := by decide +kernel

private theorem box27686_22_gram473_run : box27686_22_gram471_right.bind (run row27686Orientation.signs 27 0x85b985a995b8a9839873b573857395718571a341a490a9409740b3a9b398b794a094917497a387a390a38793a983b7839873a3715371) = box27686_22_gram473_run0 :=
  box27686_22_gram473_run0_eq

def box27686_22_gram473 : Tree 12 := .close 27 0x85b985a995b8a9839873b573857395718571a341a490a9409740b3a9b398b794a094917497a387a390a38793a983b7839873a3715371
private theorem box27686_22_gram473_checked : box27686_22_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram471_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram473_run (by decide +kernel)

def box27686_22_gram471 : Tree 12 := .split 10 0xa940b3988793a983987387a375a1a471a371a041 3 7 (-11204271029347) box27686_22_gram472 box27686_22_gram473
private theorem box27686_22_gram471_checked : box27686_22_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram469_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram471_run box27686_22_gram471_left_eq box27686_22_gram471_right_eq box27686_22_gram472_checked box27686_22_gram473_checked

def box27686_22_gram469 : Tree 12 := .split 21 0x984084938471984084a78793849390738073809198714031974087a3a0739143a471a371437197417031 1 10 (128174959840615) box27686_22_gram470 box27686_22_gram471
private theorem box27686_22_gram469_checked : box27686_22_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram468_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram469_run box27686_22_gram469_left_eq box27686_22_gram469_right_eq box27686_22_gram470_checked box27686_22_gram471_checked

private def box27686_22_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram468_right.bind (run row27686Orientation.signs 22 0x879384939840849398408493809198718471847392739173807340313270974087a3a073a371437197417031))).map Grid.toRows)
private def box27686_22_gram474_run0 : Option (Grid 12) := box27686_22_gram474_run0Rows.map Grid.ofRows
private theorem box27686_22_gram474_run0_eq : (box27686_22_gram468_right.bind (run row27686Orientation.signs 22 0x879384939840849398408493809198718471847392739173807340313270974087a3a073a371437197417031)) = box27686_22_gram474_run0 := by decide +kernel

private theorem box27686_22_gram474_run : box27686_22_gram468_right.bind (run row27686Orientation.signs 22 0x879384939840849398408493809198718471847392739173807340313270974087a3a073a371437197417031) = box27686_22_gram474_run0 :=
  box27686_22_gram474_run0_eq

private def box27686_22_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram474_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram474_left : Option (Grid 12) := box27686_22_gram474_leftRows.map Grid.ofRows
private theorem box27686_22_gram474_left_eq : splitChild? row27686Orientation.signs box27686_22_gram474_run0 0 0 1 10 (128174959840615) false = box27686_22_gram474_left := by decide +kernel

private def box27686_22_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram474_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram474_right : Option (Grid 12) := box27686_22_gram474_rightRows.map Grid.ofRows
private theorem box27686_22_gram474_right_eq : splitChild? row27686Orientation.signs box27686_22_gram474_run0 0 0 1 10 (128174959840615) true = box27686_22_gram474_right := by decide +kernel

private def box27686_22_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram474_left.bind (run row27686Orientation.signs 32 0x21b8b1a5b265b573b273827352738173217387a1ba81b781b398b198b794917498a39783b183817387a18741a341a490a940b398a09490a3a9839873817384715371a341a041a94087a3a98375a1a471a371))).map Grid.toRows)
private def box27686_22_gram475_run0 : Option (Grid 12) := box27686_22_gram475_run0Rows.map Grid.ofRows
private theorem box27686_22_gram475_run0_eq : (box27686_22_gram474_left.bind (run row27686Orientation.signs 32 0x21b8b1a5b265b573b273827352738173217387a1ba81b781b398b198b794917498a39783b183817387a18741a341a490a940b398a09490a3a9839873817384715371a341a041a94087a3a98375a1a471a371)) = box27686_22_gram475_run0 := by decide +kernel

private def box27686_22_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram475_run0.bind (run row27686Orientation.signs 9 0x21b8b1a5b265b573b2738273527381732173))).map Grid.toRows)
private def box27686_22_gram475_run32 : Option (Grid 12) := box27686_22_gram475_run32Rows.map Grid.ofRows
private theorem box27686_22_gram475_run32_eq : (box27686_22_gram475_run0.bind (run row27686Orientation.signs 9 0x21b8b1a5b265b573b2738273527381732173)) = box27686_22_gram475_run32 := by decide +kernel

private theorem box27686_22_gram475_run : box27686_22_gram474_left.bind (run row27686Orientation.signs 41 0x21b8b1a5b265b573b273827352738173217387a1ba81b781b398b198b794917498a39783b183817387a18741a341a490a940b398a09490a3a9839873817384715371a341a041a94087a3a98375a1a471a371) = box27686_22_gram475_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x21b8b1a5b265b573b273827352738173217387a1ba81b781b398b198b794917498a39783b183817387a18741a341a490a940b398a09490a3a9839873817384715371a341a041a94087a3a98375a1a471a371 box27686_22_gram475_run0_eq (box27686_22_gram475_run32_eq)

def box27686_22_gram475 : Tree 12 := .close 41 0x21b8b1a5b265b573b273827352738173217387a1ba81b781b398b198b794917498a39783b183817387a18741a341a490a940b398a09490a3a9839873817384715371a341a041a94087a3a98375a1a471a371
private theorem box27686_22_gram475_checked : box27686_22_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram474_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram475_run (by decide +kernel)

private def box27686_22_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram474_right.bind (run row27686Orientation.signs 12 0xa9406052503187a3a98352735371a341a041974075a1a471))).map Grid.toRows)
private def box27686_22_gram476_run0 : Option (Grid 12) := box27686_22_gram476_run0Rows.map Grid.ofRows
private theorem box27686_22_gram476_run0_eq : (box27686_22_gram474_right.bind (run row27686Orientation.signs 12 0xa9406052503187a3a98352735371a341a041974075a1a471)) = box27686_22_gram476_run0 := by decide +kernel

private theorem box27686_22_gram476_run : box27686_22_gram474_right.bind (run row27686Orientation.signs 12 0xa9406052503187a3a98352735371a341a041974075a1a471) = box27686_22_gram476_run0 :=
  box27686_22_gram476_run0_eq

private def box27686_22_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram476_run0 0 0 3 7 (-11204271029347) false).map Grid.toRows)
private def box27686_22_gram476_left : Option (Grid 12) := box27686_22_gram476_leftRows.map Grid.ofRows
private theorem box27686_22_gram476_left_eq : splitChild? row27686Orientation.signs box27686_22_gram476_run0 0 0 3 7 (-11204271029347) false = box27686_22_gram476_left := by decide +kernel

private def box27686_22_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram476_run0 0 0 3 7 (-11204271029347) true).map Grid.toRows)
private def box27686_22_gram476_right : Option (Grid 12) := box27686_22_gram476_rightRows.map Grid.ofRows
private theorem box27686_22_gram476_right_eq : splitChild? row27686Orientation.signs box27686_22_gram476_run0 0 0 3 7 (-11204271029347) true = box27686_22_gram476_right := by decide +kernel

private def box27686_22_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram476_left.bind (run row27686Orientation.signs 32 0x85b985a9a9b898b695b685b69673b573b7927692ba3276328621967086b963b996b861a5b2659873b57395738173a653769263528571862192a09670a9409740b39861a592a390a38793b7839873a2738273527381732173a653769263526052a0415031403192a03270a94097406320b398b79497a387a392a390a38793a9839873a2735273a073a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram477_run0 : Option (Grid 12) := box27686_22_gram477_run0Rows.map Grid.ofRows
private theorem box27686_22_gram477_run0_eq : (box27686_22_gram476_left.bind (run row27686Orientation.signs 32 0x85b985a9a9b898b695b685b69673b573b7927692ba3276328621967086b963b996b861a5b2659873b57395738173a653769263528571862192a09670a9409740b39861a592a390a38793b7839873a2738273527381732173a653769263526052a0415031403192a03270a94097406320b398b79497a387a392a390a38793a9839873a2735273a073a3715371437170313270)) = box27686_22_gram477_run0 := by decide +kernel

private def box27686_22_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram477_run0.bind (run row27686Orientation.signs 32 0x85b985a9a9b898b695b685b69673b573b7927692ba3276328621967086b963b996b861a5b2659873b57395738173a653769263528571862192a09670a9409740b39861a592a390a38793b7839873a2738273))).map Grid.toRows)
private def box27686_22_gram477_run32 : Option (Grid 12) := box27686_22_gram477_run32Rows.map Grid.ofRows
private theorem box27686_22_gram477_run32_eq : (box27686_22_gram477_run0.bind (run row27686Orientation.signs 32 0x85b985a9a9b898b695b685b69673b573b7927692ba3276328621967086b963b996b861a5b2659873b57395738173a653769263528571862192a09670a9409740b39861a592a390a38793b7839873a2738273)) = box27686_22_gram477_run32 := by decide +kernel

private def box27686_22_gram477_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram477_run32.bind (run row27686Orientation.signs 9 0x85b985a9a9b898b695b685b69673b573b792))).map Grid.toRows)
private def box27686_22_gram477_run64 : Option (Grid 12) := box27686_22_gram477_run64Rows.map Grid.ofRows
private theorem box27686_22_gram477_run64_eq : (box27686_22_gram477_run32.bind (run row27686Orientation.signs 9 0x85b985a9a9b898b695b685b69673b573b792)) = box27686_22_gram477_run64 := by decide +kernel

private theorem box27686_22_gram477_run : box27686_22_gram476_left.bind (run row27686Orientation.signs 73 0x85b985a9a9b898b695b685b69673b573b7927692ba3276328621967086b963b996b861a5b2659873b57395738173a653769263528571862192a09670a9409740b39861a592a390a38793b7839873a2738273527381732173a653769263526052a0415031403192a03270a94097406320b398b79497a387a392a390a38793a9839873a2735273a073a3715371437170313270) = box27686_22_gram477_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x85b985a9a9b898b695b685b69673b573b7927692ba3276328621967086b963b996b861a5b2659873b57395738173a653769263528571862192a09670a9409740b39861a592a390a38793b7839873a2738273527381732173a653769263526052a0415031403192a03270a94097406320b398b79497a387a392a390a38793a9839873a2735273a073a3715371437170313270 box27686_22_gram477_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x85b985a9a9b898b695b685b69673b573b7927692ba3276328621967086b963b996b861a5b2659873b57395738173a653769263528571862192a09670a9409740b39861a592a390a38793b7839873a2738273 box27686_22_gram477_run32_eq (box27686_22_gram477_run64_eq))

def box27686_22_gram477 : Tree 12 := .close 73 0x85b985a9a9b898b695b685b69673b573b7927692ba3276328621967086b963b996b861a5b2659873b57395738173a653769263528571862192a09670a9409740b39861a592a390a38793b7839873a2738273527381732173a653769263526052a0415031403192a03270a94097406320b398b79497a387a392a390a38793a9839873a2735273a073a3715371437170313270
private theorem box27686_22_gram477_checked : box27686_22_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram477_run (by decide +kernel)

private def box27686_22_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram476_right.bind (run row27686Orientation.signs 32 0x92659673975376929562967163b996b88621b39861a59174987395738273527381732173a6537692635292a03270a9409740632097a387a392a390a38793a9839873a2735273a371537170313270))).map Grid.toRows)
private def box27686_22_gram478_run0 : Option (Grid 12) := box27686_22_gram478_run0Rows.map Grid.ofRows
private theorem box27686_22_gram478_run0_eq : (box27686_22_gram476_right.bind (run row27686Orientation.signs 32 0x92659673975376929562967163b996b88621b39861a59174987395738273527381732173a6537692635292a03270a9409740632097a387a392a390a38793a9839873a2735273a371537170313270)) = box27686_22_gram478_run0 := by decide +kernel

private def box27686_22_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram478_run0.bind (run row27686Orientation.signs 7 0x92659673975376929562967163b9))).map Grid.toRows)
private def box27686_22_gram478_run32 : Option (Grid 12) := box27686_22_gram478_run32Rows.map Grid.ofRows
private theorem box27686_22_gram478_run32_eq : (box27686_22_gram478_run0.bind (run row27686Orientation.signs 7 0x92659673975376929562967163b9)) = box27686_22_gram478_run32 := by decide +kernel

private theorem box27686_22_gram478_run : box27686_22_gram476_right.bind (run row27686Orientation.signs 39 0x92659673975376929562967163b996b88621b39861a59174987395738273527381732173a6537692635292a03270a9409740632097a387a392a390a38793a9839873a2735273a371537170313270) = box27686_22_gram478_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x92659673975376929562967163b996b88621b39861a59174987395738273527381732173a6537692635292a03270a9409740632097a387a392a390a38793a9839873a2735273a371537170313270 box27686_22_gram478_run0_eq (box27686_22_gram478_run32_eq)

def box27686_22_gram478 : Tree 12 := .close 39 0x92659673975376929562967163b996b88621b39861a59174987395738273527381732173a6537692635292a03270a9409740632097a387a392a390a38793a9839873a2735273a371537170313270
private theorem box27686_22_gram478_checked : box27686_22_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram476_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram478_run (by decide +kernel)

def box27686_22_gram476 : Tree 12 := .split 12 0xa9406052503187a3a98352735371a341a041974075a1a471 3 7 (-11204271029347) box27686_22_gram477 box27686_22_gram478
private theorem box27686_22_gram476_checked : box27686_22_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram474_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram476_run box27686_22_gram476_left_eq box27686_22_gram476_right_eq box27686_22_gram477_checked box27686_22_gram478_checked

def box27686_22_gram474 : Tree 12 := .split 22 0x879384939840849398408493809198718471847392739173807340313270974087a3a073a371437197417031 1 10 (128174959840615) box27686_22_gram475 box27686_22_gram476
private theorem box27686_22_gram474_checked : box27686_22_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram468_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram474_run box27686_22_gram474_left_eq box27686_22_gram474_right_eq box27686_22_gram475_checked box27686_22_gram476_checked

def box27686_22_gram468 : Tree 12 := .split 0 0x0 1 7 (-105357406632723) box27686_22_gram469 box27686_22_gram474
private theorem box27686_22_gram468_checked : box27686_22_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram458_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram468_run box27686_22_gram468_left_eq box27686_22_gram468_right_eq box27686_22_gram469_checked box27686_22_gram474_checked

def box27686_22_gram458 : Tree 12 := .split 0 0x0 3 7 (-17129694464417) box27686_22_gram459 box27686_22_gram468
theorem box27686_22_gram458_checked : box27686_22_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram457_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram458_run box27686_22_gram458_left_eq box27686_22_gram458_right_eq box27686_22_gram459_checked box27686_22_gram468_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
