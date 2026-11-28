module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram227_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a941))).map Grid.toRows)
private def box27686_27_gram247_run0 : Option (Grid 12) := box27686_27_gram247_run0Rows.map Grid.ofRows
private theorem box27686_27_gram247_run0_eq : (box27686_27_gram227_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a941)) = box27686_27_gram247_run0 := by decide +kernel

private theorem box27686_27_gram247_run : box27686_27_gram227_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a941) = box27686_27_gram247_run0 :=
  box27686_27_gram247_run0_eq

private def box27686_27_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram247_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram247_left : Option (Grid 12) := box27686_27_gram247_leftRows.map Grid.ofRows
private theorem box27686_27_gram247_left_eq : splitChild? row27686Orientation.signs box27686_27_gram247_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram247_left := by decide +kernel

private def box27686_27_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram247_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram247_right : Option (Grid 12) := box27686_27_gram247_rightRows.map Grid.ofRows
private theorem box27686_27_gram247_right_eq : splitChild? row27686Orientation.signs box27686_27_gram247_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram247_right := by decide +kernel

private def box27686_27_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram247_left.bind (run row27686Orientation.signs 8 0x974087a3a34175a1a471437197417031))).map Grid.toRows)
private def box27686_27_gram248_run0 : Option (Grid 12) := box27686_27_gram248_run0Rows.map Grid.ofRows
private theorem box27686_27_gram248_run0_eq : (box27686_27_gram247_left.bind (run row27686Orientation.signs 8 0x974087a3a34175a1a471437197417031)) = box27686_27_gram248_run0 := by decide +kernel

private theorem box27686_27_gram248_run : box27686_27_gram247_left.bind (run row27686Orientation.signs 8 0x974087a3a34175a1a471437197417031) = box27686_27_gram248_run0 :=
  box27686_27_gram248_run0_eq

private def box27686_27_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram248_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram248_left : Option (Grid 12) := box27686_27_gram248_leftRows.map Grid.ofRows
private theorem box27686_27_gram248_left_eq : splitChild? row27686Orientation.signs box27686_27_gram248_run0 0 0 3 7 (8754010218727) false = box27686_27_gram248_left := by decide +kernel

private def box27686_27_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram248_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram248_right : Option (Grid 12) := box27686_27_gram248_rightRows.map Grid.ofRows
private theorem box27686_27_gram248_right_eq : splitChild? row27686Orientation.signs box27686_27_gram248_run0 0 0 3 7 (8754010218727) true = box27686_27_gram248_right := by decide +kernel

private def box27686_27_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram248_left.bind (run row27686Orientation.signs 20 0x9740b39887939873917390739740879340319870a940974087a3a073907380735073537143717031))).map Grid.toRows)
private def box27686_27_gram249_run0 : Option (Grid 12) := box27686_27_gram249_run0Rows.map Grid.ofRows
private theorem box27686_27_gram249_run0_eq : (box27686_27_gram248_left.bind (run row27686Orientation.signs 20 0x9740b39887939873917390739740879340319870a940974087a3a073907380735073537143717031)) = box27686_27_gram249_run0 := by decide +kernel

private theorem box27686_27_gram249_run : box27686_27_gram248_left.bind (run row27686Orientation.signs 20 0x9740b39887939873917390739740879340319870a940974087a3a073907380735073537143717031) = box27686_27_gram249_run0 :=
  box27686_27_gram249_run0_eq

private def box27686_27_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram249_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram249_left : Option (Grid 12) := box27686_27_gram249_leftRows.map Grid.ofRows
private theorem box27686_27_gram249_left_eq : splitChild? row27686Orientation.signs box27686_27_gram249_run0 0 0 1 10 (152481891742644) false = box27686_27_gram249_left := by decide +kernel

private def box27686_27_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram249_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram249_right : Option (Grid 12) := box27686_27_gram249_rightRows.map Grid.ofRows
private theorem box27686_27_gram249_right_eq : splitChild? row27686Orientation.signs box27686_27_gram249_run0 0 0 1 10 (152481891742644) true = box27686_27_gram249_right := by decide +kernel

private def box27686_27_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram249_left.bind (run row27686Orientation.signs 15 0xb073a940b783b08398738073b39887a39873a073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_27_gram250_run0 : Option (Grid 12) := box27686_27_gram250_run0Rows.map Grid.ofRows
private theorem box27686_27_gram250_run0_eq : (box27686_27_gram249_left.bind (run row27686Orientation.signs 15 0xb073a940b783b08398738073b39887a39873a073a34187a3a471a051a341)) = box27686_27_gram250_run0 := by decide +kernel

private theorem box27686_27_gram250_run : box27686_27_gram249_left.bind (run row27686Orientation.signs 15 0xb073a940b783b08398738073b39887a39873a073a34187a3a471a051a341) = box27686_27_gram250_run0 :=
  box27686_27_gram250_run0_eq

private def box27686_27_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram250_run0 0 0 1 7 (-150008271245220) false).map Grid.toRows)
private def box27686_27_gram250_left : Option (Grid 12) := box27686_27_gram250_leftRows.map Grid.ofRows
private theorem box27686_27_gram250_left_eq : splitChild? row27686Orientation.signs box27686_27_gram250_run0 0 0 1 7 (-150008271245220) false = box27686_27_gram250_left := by decide +kernel

private def box27686_27_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram250_run0 0 0 1 7 (-150008271245220) true).map Grid.toRows)
private def box27686_27_gram250_right : Option (Grid 12) := box27686_27_gram250_rightRows.map Grid.ofRows
private theorem box27686_27_gram250_right_eq : splitChild? row27686Orientation.signs box27686_27_gram250_run0 0 0 1 7 (-150008271245220) true = box27686_27_gram250_right := by decide +kernel

private def box27686_27_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram250_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_27_gram251_run0 : Option (Grid 12) := box27686_27_gram251_run0Rows.map Grid.ofRows
private theorem box27686_27_gram251_run0_eq : (box27686_27_gram250_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_27_gram251_run0 := by decide +kernel

private theorem box27686_27_gram251_run : box27686_27_gram250_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_27_gram251_run0 :=
  box27686_27_gram251_run0_eq

def box27686_27_gram251 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_27_gram251_checked : box27686_27_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram250_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram251_run (by decide +kernel)

private def box27686_27_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram250_right.bind (run row27686Orientation.signs 32 0xa9b8ba98ba739873b781a9409740b3a9b7a8b19887a38793b1938193a98398739173a3414031ba80a9409740b0a9b09880a7a983a07390738073a471a37143717031))).map Grid.toRows)
private def box27686_27_gram252_run0 : Option (Grid 12) := box27686_27_gram252_run0Rows.map Grid.ofRows
private theorem box27686_27_gram252_run0_eq : (box27686_27_gram250_right.bind (run row27686Orientation.signs 32 0xa9b8ba98ba739873b781a9409740b3a9b7a8b19887a38793b1938193a98398739173a3414031ba80a9409740b0a9b09880a7a983a07390738073a471a37143717031)) = box27686_27_gram252_run0 := by decide +kernel

private def box27686_27_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram252_run0.bind (run row27686Orientation.signs 1 0xa9b8))).map Grid.toRows)
private def box27686_27_gram252_run32 : Option (Grid 12) := box27686_27_gram252_run32Rows.map Grid.ofRows
private theorem box27686_27_gram252_run32_eq : (box27686_27_gram252_run0.bind (run row27686Orientation.signs 1 0xa9b8)) = box27686_27_gram252_run32 := by decide +kernel

private theorem box27686_27_gram252_run : box27686_27_gram250_right.bind (run row27686Orientation.signs 33 0xa9b8ba98ba739873b781a9409740b3a9b7a8b19887a38793b1938193a98398739173a3414031ba80a9409740b0a9b09880a7a983a07390738073a471a37143717031) = box27686_27_gram252_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa9b8ba98ba739873b781a9409740b3a9b7a8b19887a38793b1938193a98398739173a3414031ba80a9409740b0a9b09880a7a983a07390738073a471a37143717031 box27686_27_gram252_run0_eq (box27686_27_gram252_run32_eq)

def box27686_27_gram252 : Tree 12 := .close 33 0xa9b8ba98ba739873b781a9409740b3a9b7a8b19887a38793b1938193a98398739173a3414031ba80a9409740b0a9b09880a7a983a07390738073a471a37143717031
private theorem box27686_27_gram252_checked : box27686_27_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram250_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram252_run (by decide +kernel)

def box27686_27_gram250 : Tree 12 := .split 15 0xb073a940b783b08398738073b39887a39873a073a34187a3a471a051a341 1 7 (-150008271245220) box27686_27_gram251 box27686_27_gram252
private theorem box27686_27_gram250_checked : box27686_27_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram249_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram250_run box27686_27_gram250_left_eq box27686_27_gram250_right_eq box27686_27_gram251_checked box27686_27_gram252_checked

private def box27686_27_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram249_right.bind (run row27686Orientation.signs 32 0x917497a39173a34197a0a490a9b89873a0739073ba81a3519740b19891a587a3b1938193987395735371a3414031a94091a5437587a39573a07375a154a1a471a351a051))).map Grid.toRows)
private def box27686_27_gram253_run0 : Option (Grid 12) := box27686_27_gram253_run0Rows.map Grid.ofRows
private theorem box27686_27_gram253_run0_eq : (box27686_27_gram249_right.bind (run row27686Orientation.signs 32 0x917497a39173a34197a0a490a9b89873a0739073ba81a3519740b19891a587a3b1938193987395735371a3414031a94091a5437587a39573a07375a154a1a471a351a051)) = box27686_27_gram253_run0 := by decide +kernel

private def box27686_27_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram253_run0.bind (run row27686Orientation.signs 2 0x917497a3))).map Grid.toRows)
private def box27686_27_gram253_run32 : Option (Grid 12) := box27686_27_gram253_run32Rows.map Grid.ofRows
private theorem box27686_27_gram253_run32_eq : (box27686_27_gram253_run0.bind (run row27686Orientation.signs 2 0x917497a3)) = box27686_27_gram253_run32 := by decide +kernel

private theorem box27686_27_gram253_run : box27686_27_gram249_right.bind (run row27686Orientation.signs 34 0x917497a39173a34197a0a490a9b89873a0739073ba81a3519740b19891a587a3b1938193987395735371a3414031a94091a5437587a39573a07375a154a1a471a351a051) = box27686_27_gram253_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x917497a39173a34197a0a490a9b89873a0739073ba81a3519740b19891a587a3b1938193987395735371a3414031a94091a5437587a39573a07375a154a1a471a351a051 box27686_27_gram253_run0_eq (box27686_27_gram253_run32_eq)

def box27686_27_gram253 : Tree 12 := .close 34 0x917497a39173a34197a0a490a9b89873a0739073ba81a3519740b19891a587a3b1938193987395735371a3414031a94091a5437587a39573a07375a154a1a471a351a051
private theorem box27686_27_gram253_checked : box27686_27_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram249_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram253_run (by decide +kernel)

def box27686_27_gram249 : Tree 12 := .split 20 0x9740b39887939873917390739740879340319870a940974087a3a073907380735073537143717031 1 10 (152481891742644) box27686_27_gram250 box27686_27_gram253
private theorem box27686_27_gram249_checked : box27686_27_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram248_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram249_run box27686_27_gram249_left_eq box27686_27_gram249_right_eq box27686_27_gram250_checked box27686_27_gram253_checked

private def box27686_27_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram248_right.bind (run row27686Orientation.signs 15 0x917497a3a9839173a3419870a94071a5a375a07390738073537143717531))).map Grid.toRows)
private def box27686_27_gram254_run0 : Option (Grid 12) := box27686_27_gram254_run0Rows.map Grid.ofRows
private theorem box27686_27_gram254_run0_eq : (box27686_27_gram248_right.bind (run row27686Orientation.signs 15 0x917497a3a9839173a3419870a94071a5a375a07390738073537143717531)) = box27686_27_gram254_run0 := by decide +kernel

private theorem box27686_27_gram254_run : box27686_27_gram248_right.bind (run row27686Orientation.signs 15 0x917497a3a9839173a3419870a94071a5a375a07390738073537143717531) = box27686_27_gram254_run0 :=
  box27686_27_gram254_run0_eq

def box27686_27_gram254 : Tree 12 := .close 15 0x917497a3a9839173a3419870a94071a5a375a07390738073537143717531
private theorem box27686_27_gram254_checked : box27686_27_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram248_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram254_run (by decide +kernel)

def box27686_27_gram248 : Tree 12 := .split 8 0x974087a3a34175a1a471437197417031 3 7 (8754010218727) box27686_27_gram249 box27686_27_gram254
private theorem box27686_27_gram248_checked : box27686_27_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram247_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram248_run box27686_27_gram248_left_eq box27686_27_gram248_right_eq box27686_27_gram249_checked box27686_27_gram254_checked

private def box27686_27_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram247_right.bind (run row27686Orientation.signs 3 0xa341a4719741))).map Grid.toRows)
private def box27686_27_gram255_run0 : Option (Grid 12) := box27686_27_gram255_run0Rows.map Grid.ofRows
private theorem box27686_27_gram255_run0_eq : (box27686_27_gram247_right.bind (run row27686Orientation.signs 3 0xa341a4719741)) = box27686_27_gram255_run0 := by decide +kernel

private theorem box27686_27_gram255_run : box27686_27_gram247_right.bind (run row27686Orientation.signs 3 0xa341a4719741) = box27686_27_gram255_run0 :=
  box27686_27_gram255_run0_eq

private def box27686_27_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram255_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram255_left : Option (Grid 12) := box27686_27_gram255_leftRows.map Grid.ofRows
private theorem box27686_27_gram255_left_eq : splitChild? row27686Orientation.signs box27686_27_gram255_run0 0 0 3 7 (8754010218727) false = box27686_27_gram255_left := by decide +kernel

private def box27686_27_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram255_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram255_right : Option (Grid 12) := box27686_27_gram255_rightRows.map Grid.ofRows
private theorem box27686_27_gram255_right_eq : splitChild? row27686Orientation.signs box27686_27_gram255_run0 0 0 3 7 (8754010218727) true = box27686_27_gram255_right := by decide +kernel

private def box27686_27_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram255_left.bind (run row27686Orientation.signs 5 0x97404031507343717031))).map Grid.toRows)
private def box27686_27_gram256_run0 : Option (Grid 12) := box27686_27_gram256_run0Rows.map Grid.ofRows
private theorem box27686_27_gram256_run0_eq : (box27686_27_gram255_left.bind (run row27686Orientation.signs 5 0x97404031507343717031)) = box27686_27_gram256_run0 := by decide +kernel

private theorem box27686_27_gram256_run : box27686_27_gram255_left.bind (run row27686Orientation.signs 5 0x97404031507343717031) = box27686_27_gram256_run0 :=
  box27686_27_gram256_run0_eq

private def box27686_27_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram256_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram256_left : Option (Grid 12) := box27686_27_gram256_leftRows.map Grid.ofRows
private theorem box27686_27_gram256_left_eq : splitChild? row27686Orientation.signs box27686_27_gram256_run0 0 0 1 10 (152481891742644) false = box27686_27_gram256_left := by decide +kernel

private def box27686_27_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram256_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram256_right : Option (Grid 12) := box27686_27_gram256_rightRows.map Grid.ofRows
private theorem box27686_27_gram256_right_eq : splitChild? row27686Orientation.signs box27686_27_gram256_run0 0 0 1 10 (152481891742644) true = box27686_27_gram256_right := by decide +kernel

private def box27686_27_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram256_left.bind (run row27686Orientation.signs 18 0x8493984084a787938073984084a787938493807398a387a3a341a940a073a471a051a341))).map Grid.toRows)
private def box27686_27_gram257_run0 : Option (Grid 12) := box27686_27_gram257_run0Rows.map Grid.ofRows
private theorem box27686_27_gram257_run0_eq : (box27686_27_gram256_left.bind (run row27686Orientation.signs 18 0x8493984084a787938073984084a787938493807398a387a3a341a940a073a471a051a341)) = box27686_27_gram257_run0 := by decide +kernel

private theorem box27686_27_gram257_run : box27686_27_gram256_left.bind (run row27686Orientation.signs 18 0x8493984084a787938073984084a787938493807398a387a3a341a940a073a471a051a341) = box27686_27_gram257_run0 :=
  box27686_27_gram257_run0_eq

private def box27686_27_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram257_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram257_left : Option (Grid 12) := box27686_27_gram257_leftRows.map Grid.ofRows
private theorem box27686_27_gram257_left_eq : splitChild? row27686Orientation.signs box27686_27_gram257_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram257_left := by decide +kernel

private def box27686_27_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram257_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram257_right : Option (Grid 12) := box27686_27_gram257_rightRows.map Grid.ofRows
private theorem box27686_27_gram257_right_eq : splitChild? row27686Orientation.signs box27686_27_gram257_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram257_right := by decide +kernel

private def box27686_27_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram257_left.bind (run row27686Orientation.signs 32 0x97b575b3b783b5739573b75397a0b3a9a9b8b7a88793b783ba81a9409740b3a9b198b1938193987391739073a9409740b39887a38793a983987390735371a341a04140319840974084a7879384939073807375a1a471437170319840))).map Grid.toRows)
private def box27686_27_gram258_run0 : Option (Grid 12) := box27686_27_gram258_run0Rows.map Grid.ofRows
private theorem box27686_27_gram258_run0_eq : (box27686_27_gram257_left.bind (run row27686Orientation.signs 32 0x97b575b3b783b5739573b75397a0b3a9a9b8b7a88793b783ba81a9409740b3a9b198b1938193987391739073a9409740b39887a38793a983987390735371a341a04140319840974084a7879384939073807375a1a471437170319840)) = box27686_27_gram258_run0 := by decide +kernel

private def box27686_27_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram258_run0.bind (run row27686Orientation.signs 14 0x97b575b3b783b5739573b75397a0b3a9a9b8b7a88793b783ba81a940))).map Grid.toRows)
private def box27686_27_gram258_run32 : Option (Grid 12) := box27686_27_gram258_run32Rows.map Grid.ofRows
private theorem box27686_27_gram258_run32_eq : (box27686_27_gram258_run0.bind (run row27686Orientation.signs 14 0x97b575b3b783b5739573b75397a0b3a9a9b8b7a88793b783ba81a940)) = box27686_27_gram258_run32 := by decide +kernel

private theorem box27686_27_gram258_run : box27686_27_gram257_left.bind (run row27686Orientation.signs 46 0x97b575b3b783b5739573b75397a0b3a9a9b8b7a88793b783ba81a9409740b3a9b198b1938193987391739073a9409740b39887a38793a983987390735371a341a04140319840974084a7879384939073807375a1a471437170319840) = box27686_27_gram258_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x97b575b3b783b5739573b75397a0b3a9a9b8b7a88793b783ba81a9409740b3a9b198b1938193987391739073a9409740b39887a38793a983987390735371a341a04140319840974084a7879384939073807375a1a471437170319840 box27686_27_gram258_run0_eq (box27686_27_gram258_run32_eq)

def box27686_27_gram258 : Tree 12 := .close 46 0x97b575b3b783b5739573b75397a0b3a9a9b8b7a88793b783ba81a9409740b3a9b198b1938193987391739073a9409740b39887a38793a983987390735371a341a04140319840974084a7879384939073807375a1a471437170319840
private theorem box27686_27_gram258_checked : box27686_27_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram257_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram258_run (by decide +kernel)

private def box27686_27_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram257_right.bind (run row27686Orientation.signs 13 0xb39887939873974087a3a3414031984075a1a471847143717031))).map Grid.toRows)
private def box27686_27_gram259_run0 : Option (Grid 12) := box27686_27_gram259_run0Rows.map Grid.ofRows
private theorem box27686_27_gram259_run0_eq : (box27686_27_gram257_right.bind (run row27686Orientation.signs 13 0xb39887939873974087a3a3414031984075a1a471847143717031)) = box27686_27_gram259_run0 := by decide +kernel

private theorem box27686_27_gram259_run : box27686_27_gram257_right.bind (run row27686Orientation.signs 13 0xb39887939873974087a3a3414031984075a1a471847143717031) = box27686_27_gram259_run0 :=
  box27686_27_gram259_run0_eq

private def box27686_27_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram259_run0 0 0 3 7 (2865599171173) false).map Grid.toRows)
private def box27686_27_gram259_left : Option (Grid 12) := box27686_27_gram259_leftRows.map Grid.ofRows
private theorem box27686_27_gram259_left_eq : splitChild? row27686Orientation.signs box27686_27_gram259_run0 0 0 3 7 (2865599171173) false = box27686_27_gram259_left := by decide +kernel

private def box27686_27_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram259_run0 0 0 3 7 (2865599171173) true).map Grid.toRows)
private def box27686_27_gram259_right : Option (Grid 12) := box27686_27_gram259_rightRows.map Grid.ofRows
private theorem box27686_27_gram259_right_eq : splitChild? row27686Orientation.signs box27686_27_gram259_run0 0 0 3 7 (2865599171173) true = box27686_27_gram259_right := by decide +kernel

private def box27686_27_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram259_left.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b781b3a9a9b8b7a887a38793ba81a9409740b198b1939873527391738173a073907370313270))).map Grid.toRows)
private def box27686_27_gram260_run0 : Option (Grid 12) := box27686_27_gram260_run0Rows.map Grid.ofRows
private theorem box27686_27_gram260_run0_eq : (box27686_27_gram259_left.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b781b3a9a9b8b7a887a38793ba81a9409740b198b1939873527391738173a073907370313270)) = box27686_27_gram260_run0 := by decide +kernel

private theorem box27686_27_gram260_run : box27686_27_gram259_left.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b781b3a9a9b8b7a887a38793ba81a9409740b198b1939873527391738173a073907370313270) = box27686_27_gram260_run0 :=
  box27686_27_gram260_run0_eq

def box27686_27_gram260 : Tree 12 := .close 23 0x52b6b265b573b273b781b3a9a9b8b7a887a38793ba81a9409740b198b1939873527391738173a073907370313270
private theorem box27686_27_gram260_checked : box27686_27_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram259_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram260_run (by decide +kernel)

private def box27686_27_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram259_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b781b3a9a9b8b7a8ba813270a940b19887a38793b1939873527391738173a073907370313270))).map Grid.toRows)
private def box27686_27_gram261_run0 : Option (Grid 12) := box27686_27_gram261_run0Rows.map Grid.ofRows
private theorem box27686_27_gram261_run0_eq : (box27686_27_gram259_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b781b3a9a9b8b7a8ba813270a940b19887a38793b1939873527391738173a073907370313270)) = box27686_27_gram261_run0 := by decide +kernel

private theorem box27686_27_gram261_run : box27686_27_gram259_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b781b3a9a9b8b7a8ba813270a940b19887a38793b1939873527391738173a073907370313270) = box27686_27_gram261_run0 :=
  box27686_27_gram261_run0_eq

def box27686_27_gram261 : Tree 12 := .close 23 0x52b6b265b573b273b781b3a9a9b8b7a8ba813270a940b19887a38793b1939873527391738173a073907370313270
private theorem box27686_27_gram261_checked : box27686_27_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram259_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram261_run (by decide +kernel)

def box27686_27_gram259 : Tree 12 := .split 13 0xb39887939873974087a3a3414031984075a1a471847143717031 3 7 (2865599171173) box27686_27_gram260 box27686_27_gram261
private theorem box27686_27_gram259_checked : box27686_27_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram257_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram259_run box27686_27_gram259_left_eq box27686_27_gram259_right_eq box27686_27_gram260_checked box27686_27_gram261_checked

def box27686_27_gram257 : Tree 12 := .split 18 0x8493984084a787938073984084a787938493807398a387a3a341a940a073a471a051a341 1 7 (-129066113939666) box27686_27_gram258 box27686_27_gram259
private theorem box27686_27_gram257_checked : box27686_27_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram256_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram257_run box27686_27_gram257_left_eq box27686_27_gram257_right_eq box27686_27_gram258_checked box27686_27_gram259_checked

private def box27686_27_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram256_right.bind (run row27686Orientation.signs 12 0x984084938073847184a7879398a387a3a341a940a471a051))).map Grid.toRows)
private def box27686_27_gram262_run0 : Option (Grid 12) := box27686_27_gram262_run0Rows.map Grid.ofRows
private theorem box27686_27_gram262_run0_eq : (box27686_27_gram256_right.bind (run row27686Orientation.signs 12 0x984084938073847184a7879398a387a3a341a940a471a051)) = box27686_27_gram262_run0 := by decide +kernel

private theorem box27686_27_gram262_run : box27686_27_gram256_right.bind (run row27686Orientation.signs 12 0x984084938073847184a7879398a387a3a341a940a471a051) = box27686_27_gram262_run0 :=
  box27686_27_gram262_run0_eq

private def box27686_27_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram262_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram262_left : Option (Grid 12) := box27686_27_gram262_leftRows.map Grid.ofRows
private theorem box27686_27_gram262_left_eq : splitChild? row27686Orientation.signs box27686_27_gram262_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram262_left := by decide +kernel

private def box27686_27_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram262_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram262_right : Option (Grid 12) := box27686_27_gram262_rightRows.map Grid.ofRows
private theorem box27686_27_gram262_right_eq : splitChild? row27686Orientation.signs box27686_27_gram262_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram262_right := by decide +kernel

private def box27686_27_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram262_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b375b7a3ba81b781a940b7a8b398b1988793b1938193ba839873917390739740b39898739073a341a0414031974075a1a471437175317031))).map Grid.toRows)
private def box27686_27_gram263_run0 : Option (Grid 12) := box27686_27_gram263_run0Rows.map Grid.ofRows
private theorem box27686_27_gram263_run0_eq : (box27686_27_gram262_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b375b7a3ba81b781a940b7a8b398b1988793b1938193ba839873917390739740b39898739073a341a0414031974075a1a471437175317031)) = box27686_27_gram263_run0 := by decide +kernel

private theorem box27686_27_gram263_run : box27686_27_gram262_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b375b7a3ba81b781a940b7a8b398b1988793b1938193ba839873917390739740b39898739073a341a0414031974075a1a471437175317031) = box27686_27_gram263_run0 :=
  box27686_27_gram263_run0_eq

def box27686_27_gram263 : Tree 12 := .close 32 0xb793b753b3a9a9b8b375b7a3ba81b781a940b7a8b398b1988793b1938193ba839873917390739740b39898739073a341a0414031974075a1a471437175317031
private theorem box27686_27_gram263_checked : box27686_27_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram262_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram263_run (by decide +kernel)

private def box27686_27_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram262_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273a27352732173b781b3a9a9b8b7a8ba81b198b193987391738173a94097409140b398879398739073a051503197405371a3414031327087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram264_run0 : Option (Grid 12) := box27686_27_gram264_run0Rows.map Grid.ofRows
private theorem box27686_27_gram264_run0_eq : (box27686_27_gram262_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273a27352732173b781b3a9a9b8b7a8ba81b198b193987391738173a94097409140b398879398739073a051503197405371a3414031327087a375a1a471a37143717031)) = box27686_27_gram264_run0 := by decide +kernel

private def box27686_27_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram264_run0.bind (run row27686Orientation.signs 6 0xa15252b6b265b573b273a273))).map Grid.toRows)
private def box27686_27_gram264_run32 : Option (Grid 12) := box27686_27_gram264_run32Rows.map Grid.ofRows
private theorem box27686_27_gram264_run32_eq : (box27686_27_gram264_run0.bind (run row27686Orientation.signs 6 0xa15252b6b265b573b273a273)) = box27686_27_gram264_run32 := by decide +kernel

private theorem box27686_27_gram264_run : box27686_27_gram262_right.bind (run row27686Orientation.signs 38 0xa15252b6b265b573b273a27352732173b781b3a9a9b8b7a8ba81b198b193987391738173a94097409140b398879398739073a051503197405371a3414031327087a375a1a471a37143717031) = box27686_27_gram264_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa15252b6b265b573b273a27352732173b781b3a9a9b8b7a8ba81b198b193987391738173a94097409140b398879398739073a051503197405371a3414031327087a375a1a471a37143717031 box27686_27_gram264_run0_eq (box27686_27_gram264_run32_eq)

def box27686_27_gram264 : Tree 12 := .close 38 0xa15252b6b265b573b273a27352732173b781b3a9a9b8b7a8ba81b198b193987391738173a94097409140b398879398739073a051503197405371a3414031327087a375a1a471a37143717031
private theorem box27686_27_gram264_checked : box27686_27_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram262_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram264_run (by decide +kernel)

def box27686_27_gram262 : Tree 12 := .split 12 0x984084938073847184a7879398a387a3a341a940a471a051 1 7 (-129066113939666) box27686_27_gram263 box27686_27_gram264
private theorem box27686_27_gram262_checked : box27686_27_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram256_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram262_run box27686_27_gram262_left_eq box27686_27_gram262_right_eq box27686_27_gram263_checked box27686_27_gram264_checked

def box27686_27_gram256 : Tree 12 := .split 5 0x97404031507343717031 1 10 (152481891742644) box27686_27_gram257 box27686_27_gram262
private theorem box27686_27_gram256_checked : box27686_27_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram255_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram256_run box27686_27_gram256_left_eq box27686_27_gram256_right_eq box27686_27_gram257_checked box27686_27_gram262_checked

private def box27686_27_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram255_right.bind (run row27686Orientation.signs 29 0x984084a787938493907380739840974084a787938493984084a787938493907380739870974087a390738073a3414031974087a3507343717031))).map Grid.toRows)
private def box27686_27_gram265_run0 : Option (Grid 12) := box27686_27_gram265_run0Rows.map Grid.ofRows
private theorem box27686_27_gram265_run0_eq : (box27686_27_gram255_right.bind (run row27686Orientation.signs 29 0x984084a787938493907380739840974084a787938493984084a787938493907380739870974087a390738073a3414031974087a3507343717031)) = box27686_27_gram265_run0 := by decide +kernel

private theorem box27686_27_gram265_run : box27686_27_gram255_right.bind (run row27686Orientation.signs 29 0x984084a787938493907380739840974084a787938493984084a787938493907380739870974087a390738073a3414031974087a3507343717031) = box27686_27_gram265_run0 :=
  box27686_27_gram265_run0_eq

private def box27686_27_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram265_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram265_left : Option (Grid 12) := box27686_27_gram265_leftRows.map Grid.ofRows
private theorem box27686_27_gram265_left_eq : splitChild? row27686Orientation.signs box27686_27_gram265_run0 0 0 1 10 (152481891742644) false = box27686_27_gram265_left := by decide +kernel

private def box27686_27_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram265_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram265_right : Option (Grid 12) := box27686_27_gram265_rightRows.map Grid.ofRows
private theorem box27686_27_gram265_right_eq : splitChild? row27686Orientation.signs box27686_27_gram265_run0 0 0 1 10 (152481891742644) true = box27686_27_gram265_right := by decide +kernel

private def box27686_27_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram265_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_27_gram266_run0 : Option (Grid 12) := box27686_27_gram266_run0Rows.map Grid.ofRows
private theorem box27686_27_gram266_run0_eq : (box27686_27_gram265_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_27_gram266_run0 := by decide +kernel

private theorem box27686_27_gram266_run : box27686_27_gram265_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_27_gram266_run0 :=
  box27686_27_gram266_run0_eq

private def box27686_27_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram266_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram266_left : Option (Grid 12) := box27686_27_gram266_leftRows.map Grid.ofRows
private theorem box27686_27_gram266_left_eq : splitChild? row27686Orientation.signs box27686_27_gram266_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram266_left := by decide +kernel

private def box27686_27_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram266_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram266_right : Option (Grid 12) := box27686_27_gram266_rightRows.map Grid.ofRows
private theorem box27686_27_gram266_right_eq : splitChild? row27686Orientation.signs box27686_27_gram266_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram266_right := by decide +kernel

private def box27686_27_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram266_left.bind (run row27686Orientation.signs 16 0xa094a98398739073a341a4909740a9839073a341a04140319740a47143717031))).map Grid.toRows)
private def box27686_27_gram267_run0 : Option (Grid 12) := box27686_27_gram267_run0Rows.map Grid.ofRows
private theorem box27686_27_gram267_run0_eq : (box27686_27_gram266_left.bind (run row27686Orientation.signs 16 0xa094a98398739073a341a4909740a9839073a341a04140319740a47143717031)) = box27686_27_gram267_run0 := by decide +kernel

private theorem box27686_27_gram267_run : box27686_27_gram266_left.bind (run row27686Orientation.signs 16 0xa094a98398739073a341a4909740a9839073a341a04140319740a47143717031) = box27686_27_gram267_run0 :=
  box27686_27_gram267_run0_eq

def box27686_27_gram267 : Tree 12 := .close 16 0xa094a98398739073a341a4909740a9839073a341a04140319740a47143717031
private theorem box27686_27_gram267_checked : box27686_27_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram266_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram267_run (by decide +kernel)

private def box27686_27_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram266_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a952b6b7a3b2a3b793ba83a983b783b573a341a490a940b3a9b79497a38793a983b783a0739073a341a490a9409740b3988793a9839873a2735273a07390735371a341403132709740907375a1a47143717031))).map Grid.toRows)
private def box27686_27_gram268_run0 : Option (Grid 12) := box27686_27_gram268_run0Rows.map Grid.ofRows
private theorem box27686_27_gram268_run0_eq : (box27686_27_gram266_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a952b6b7a3b2a3b793ba83a983b783b573a341a490a940b3a9b79497a38793a983b783a0739073a341a490a9409740b3988793a9839873a2735273a07390735371a341403132709740907375a1a47143717031)) = box27686_27_gram268_run0 := by decide +kernel

private def box27686_27_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram268_run0.bind (run row27686Orientation.signs 14 0xb265b573b273b753b3a952b6b7a3b2a3b793ba83a983b783b573a341))).map Grid.toRows)
private def box27686_27_gram268_run32 : Option (Grid 12) := box27686_27_gram268_run32Rows.map Grid.ofRows
private theorem box27686_27_gram268_run32_eq : (box27686_27_gram268_run0.bind (run row27686Orientation.signs 14 0xb265b573b273b753b3a952b6b7a3b2a3b793ba83a983b783b573a341)) = box27686_27_gram268_run32 := by decide +kernel

private theorem box27686_27_gram268_run : box27686_27_gram266_right.bind (run row27686Orientation.signs 46 0xb265b573b273b753b3a952b6b7a3b2a3b793ba83a983b783b573a341a490a940b3a9b79497a38793a983b783a0739073a341a490a9409740b3988793a9839873a2735273a07390735371a341403132709740907375a1a47143717031) = box27686_27_gram268_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb265b573b273b753b3a952b6b7a3b2a3b793ba83a983b783b573a341a490a940b3a9b79497a38793a983b783a0739073a341a490a9409740b3988793a9839873a2735273a07390735371a341403132709740907375a1a47143717031 box27686_27_gram268_run0_eq (box27686_27_gram268_run32_eq)

def box27686_27_gram268 : Tree 12 := .close 46 0xb265b573b273b753b3a952b6b7a3b2a3b793ba83a983b783b573a341a490a940b3a9b79497a38793a983b783a0739073a341a490a9409740b3988793a9839873a2735273a07390735371a341403132709740907375a1a47143717031
private theorem box27686_27_gram268_checked : box27686_27_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram266_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram268_run (by decide +kernel)

def box27686_27_gram266 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-129066113939666) box27686_27_gram267 box27686_27_gram268
private theorem box27686_27_gram266_checked : box27686_27_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram265_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram266_run box27686_27_gram266_left_eq box27686_27_gram266_right_eq box27686_27_gram267_checked box27686_27_gram268_checked

private def box27686_27_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram265_right.bind (run row27686Orientation.signs 13 0xa27332a0a27332a0a273a341321087a32173a471a051a3413210))).map Grid.toRows)
private def box27686_27_gram269_run0 : Option (Grid 12) := box27686_27_gram269_run0Rows.map Grid.ofRows
private theorem box27686_27_gram269_run0_eq : (box27686_27_gram265_right.bind (run row27686Orientation.signs 13 0xa27332a0a27332a0a273a341321087a32173a471a051a3413210)) = box27686_27_gram269_run0 := by decide +kernel

private theorem box27686_27_gram269_run : box27686_27_gram265_right.bind (run row27686Orientation.signs 13 0xa27332a0a27332a0a273a341321087a32173a471a051a3413210) = box27686_27_gram269_run0 :=
  box27686_27_gram269_run0_eq

private def box27686_27_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram269_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram269_left : Option (Grid 12) := box27686_27_gram269_leftRows.map Grid.ofRows
private theorem box27686_27_gram269_left_eq : splitChild? row27686Orientation.signs box27686_27_gram269_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram269_left := by decide +kernel

private def box27686_27_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram269_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram269_right : Option (Grid 12) := box27686_27_gram269_rightRows.map Grid.ofRows
private theorem box27686_27_gram269_right_eq : splitChild? row27686Orientation.signs box27686_27_gram269_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram269_right := by decide +kernel

private def box27686_27_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram269_left.bind (run row27686Orientation.signs 32 0xb763b75376536352735132a0b3a963a9b7a863a5a695a675b375a375b79497a375a3ba83a983b7839673b5739573a273527376535371735132a0a94097406320b3a9b398a37575a370a38793a983b7839873a273a073907353717051a34140316321602132a0a9409740213061a5a273a0739073507375a1a471437132717531703132a0))).map Grid.toRows)
private def box27686_27_gram270_run0 : Option (Grid 12) := box27686_27_gram270_run0Rows.map Grid.ofRows
private theorem box27686_27_gram270_run0_eq : (box27686_27_gram269_left.bind (run row27686Orientation.signs 32 0xb763b75376536352735132a0b3a963a9b7a863a5a695a675b375a375b79497a375a3ba83a983b7839673b5739573a273527376535371735132a0a94097406320b3a9b398a37575a370a38793a983b7839873a273a073907353717051a34140316321602132a0a9409740213061a5a273a0739073507375a1a471437132717531703132a0)) = box27686_27_gram270_run0 := by decide +kernel

private def box27686_27_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram270_run0.bind (run row27686Orientation.signs 32 0xb763b75376536352735132a0b3a963a9b7a863a5a695a675b375a375b79497a375a3ba83a983b7839673b5739573a273527376535371735132a0a94097406320b3a9b398))).map Grid.toRows)
private def box27686_27_gram270_run32 : Option (Grid 12) := box27686_27_gram270_run32Rows.map Grid.ofRows
private theorem box27686_27_gram270_run32_eq : (box27686_27_gram270_run0.bind (run row27686Orientation.signs 32 0xb763b75376536352735132a0b3a963a9b7a863a5a695a675b375a375b79497a375a3ba83a983b7839673b5739573a273527376535371735132a0a94097406320b3a9b398)) = box27686_27_gram270_run32 := by decide +kernel

private def box27686_27_gram270_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram270_run32.bind (run row27686Orientation.signs 2 0xb763b753))).map Grid.toRows)
private def box27686_27_gram270_run64 : Option (Grid 12) := box27686_27_gram270_run64Rows.map Grid.ofRows
private theorem box27686_27_gram270_run64_eq : (box27686_27_gram270_run32.bind (run row27686Orientation.signs 2 0xb763b753)) = box27686_27_gram270_run64 := by decide +kernel

private theorem box27686_27_gram270_run : box27686_27_gram269_left.bind (run row27686Orientation.signs 66 0xb763b75376536352735132a0b3a963a9b7a863a5a695a675b375a375b79497a375a3ba83a983b7839673b5739573a273527376535371735132a0a94097406320b3a9b398a37575a370a38793a983b7839873a273a073907353717051a34140316321602132a0a9409740213061a5a273a0739073507375a1a471437132717531703132a0) = box27686_27_gram270_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb763b75376536352735132a0b3a963a9b7a863a5a695a675b375a375b79497a375a3ba83a983b7839673b5739573a273527376535371735132a0a94097406320b3a9b398a37575a370a38793a983b7839873a273a073907353717051a34140316321602132a0a9409740213061a5a273a0739073507375a1a471437132717531703132a0 box27686_27_gram270_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb763b75376536352735132a0b3a963a9b7a863a5a695a675b375a375b79497a375a3ba83a983b7839673b5739573a273527376535371735132a0a94097406320b3a9b398 box27686_27_gram270_run32_eq (box27686_27_gram270_run64_eq))

def box27686_27_gram270 : Tree 12 := .close 66 0xb763b75376536352735132a0b3a963a9b7a863a5a695a675b375a375b79497a375a3ba83a983b7839673b5739573a273527376535371735132a0a94097406320b3a9b398a37575a370a38793a983b7839873a273a073907353717051a34140316321602132a0a9409740213061a5a273a0739073507375a1a471437132717531703132a0
private theorem box27686_27_gram270_checked : box27686_27_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram269_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram270_run (by decide +kernel)

private def box27686_27_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram269_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b2735273b75332a0b3a9a9b8b7a8ba815371a940b19875a38793b193b39881939873917390739740914087a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_27_gram271_run0 : Option (Grid 12) := box27686_27_gram271_run0Rows.map Grid.ofRows
private theorem box27686_27_gram271_run0_eq : (box27686_27_gram269_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b2735273b75332a0b3a9a9b8b7a8ba815371a940b19875a38793b193b39881939873917390739740914087a3a073a3414031a47143717031)) = box27686_27_gram271_run0 := by decide +kernel

private theorem box27686_27_gram271_run : box27686_27_gram269_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b2735273b75332a0b3a9a9b8b7a8ba815371a940b19875a38793b193b39881939873917390739740914087a3a073a3414031a47143717031) = box27686_27_gram271_run0 :=
  box27686_27_gram271_run0_eq

def box27686_27_gram271 : Tree 12 := .close 31 0x52b6b265b573b2735273b75332a0b3a9a9b8b7a8ba815371a940b19875a38793b193b39881939873917390739740914087a3a073a3414031a47143717031
private theorem box27686_27_gram271_checked : box27686_27_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram269_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram271_run (by decide +kernel)

def box27686_27_gram269 : Tree 12 := .split 13 0xa27332a0a27332a0a273a341321087a32173a471a051a3413210 1 7 (-129066113939666) box27686_27_gram270 box27686_27_gram271
private theorem box27686_27_gram269_checked : box27686_27_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram265_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram269_run box27686_27_gram269_left_eq box27686_27_gram269_right_eq box27686_27_gram270_checked box27686_27_gram271_checked

def box27686_27_gram265 : Tree 12 := .split 29 0x984084a787938493907380739840974084a787938493984084a787938493907380739870974087a390738073a3414031974087a3507343717031 1 10 (152481891742644) box27686_27_gram266 box27686_27_gram269
private theorem box27686_27_gram265_checked : box27686_27_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram255_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram265_run box27686_27_gram265_left_eq box27686_27_gram265_right_eq box27686_27_gram266_checked box27686_27_gram269_checked

def box27686_27_gram255 : Tree 12 := .split 3 0xa341a4719741 3 7 (8754010218727) box27686_27_gram256 box27686_27_gram265
private theorem box27686_27_gram255_checked : box27686_27_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram247_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram255_run box27686_27_gram255_left_eq box27686_27_gram255_right_eq box27686_27_gram256_checked box27686_27_gram265_checked

def box27686_27_gram247 : Tree 12 := .split 5 0x9541437575a154a1a941 1 7 (-139537192592443) box27686_27_gram248 box27686_27_gram255
theorem box27686_27_gram247_checked : box27686_27_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram227_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram247_run box27686_27_gram247_left_eq box27686_27_gram247_right_eq box27686_27_gram248_checked box27686_27_gram255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
