module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram233_right.bind (run row27686Orientation.signs 3 0x4351954154a1))).map Grid.toRows)
private def box27686_30_gram251_run0 : Option (Grid 12) := box27686_30_gram251_run0Rows.map Grid.ofRows
private theorem box27686_30_gram251_run0_eq : (box27686_30_gram233_right.bind (run row27686Orientation.signs 3 0x4351954154a1)) = box27686_30_gram251_run0 := by decide +kernel

private theorem box27686_30_gram251_run : box27686_30_gram233_right.bind (run row27686Orientation.signs 3 0x4351954154a1) = box27686_30_gram251_run0 :=
  box27686_30_gram251_run0_eq

private def box27686_30_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram251_run0 0 0 1 7 (-139506307386800) false).map Grid.toRows)
private def box27686_30_gram251_left : Option (Grid 12) := box27686_30_gram251_leftRows.map Grid.ofRows
private theorem box27686_30_gram251_left_eq : splitChild? row27686Orientation.signs box27686_30_gram251_run0 0 0 1 7 (-139506307386800) false = box27686_30_gram251_left := by decide +kernel

private def box27686_30_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram251_run0 0 0 1 7 (-139506307386800) true).map Grid.toRows)
private def box27686_30_gram251_right : Option (Grid 12) := box27686_30_gram251_rightRows.map Grid.ofRows
private theorem box27686_30_gram251_right_eq : splitChild? row27686Orientation.signs box27686_30_gram251_run0 0 0 1 7 (-139506307386800) true = box27686_30_gram251_right := by decide +kernel

private def box27686_30_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram251_left.bind (run row27686Orientation.signs 20 0x97403210879390739870974021309073974087a380a3a073a341403175a1a4714371327175317031))).map Grid.toRows)
private def box27686_30_gram252_run0 : Option (Grid 12) := box27686_30_gram252_run0Rows.map Grid.ofRows
private theorem box27686_30_gram252_run0_eq : (box27686_30_gram251_left.bind (run row27686Orientation.signs 20 0x97403210879390739870974021309073974087a380a3a073a341403175a1a4714371327175317031)) = box27686_30_gram252_run0 := by decide +kernel

private theorem box27686_30_gram252_run : box27686_30_gram251_left.bind (run row27686Orientation.signs 20 0x97403210879390739870974021309073974087a380a3a073a341403175a1a4714371327175317031) = box27686_30_gram252_run0 :=
  box27686_30_gram252_run0_eq

private def box27686_30_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram252_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
private def box27686_30_gram252_left : Option (Grid 12) := box27686_30_gram252_leftRows.map Grid.ofRows
private theorem box27686_30_gram252_left_eq : splitChild? row27686Orientation.signs box27686_30_gram252_run0 0 0 3 7 (10076956707081) false = box27686_30_gram252_left := by decide +kernel

private def box27686_30_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram252_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
private def box27686_30_gram252_right : Option (Grid 12) := box27686_30_gram252_rightRows.map Grid.ofRows
private theorem box27686_30_gram252_right_eq : splitChild? row27686Orientation.signs box27686_30_gram252_run0 0 0 3 7 (10076956707081) true = box27686_30_gram252_right := by decide +kernel

private def box27686_30_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram252_left.bind (run row27686Orientation.signs 12 0xb1938193b783b3988793987391739870974087a350737031))).map Grid.toRows)
private def box27686_30_gram253_run0 : Option (Grid 12) := box27686_30_gram253_run0Rows.map Grid.ofRows
private theorem box27686_30_gram253_run0_eq : (box27686_30_gram252_left.bind (run row27686Orientation.signs 12 0xb1938193b783b3988793987391739870974087a350737031)) = box27686_30_gram253_run0 := by decide +kernel

private theorem box27686_30_gram253_run : box27686_30_gram252_left.bind (run row27686Orientation.signs 12 0xb1938193b783b3988793987391739870974087a350737031) = box27686_30_gram253_run0 :=
  box27686_30_gram253_run0_eq

private def box27686_30_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram253_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram253_left : Option (Grid 12) := box27686_30_gram253_leftRows.map Grid.ofRows
private theorem box27686_30_gram253_left_eq : splitChild? row27686Orientation.signs box27686_30_gram253_run0 0 0 1 10 (153377337276481) false = box27686_30_gram253_left := by decide +kernel

private def box27686_30_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram253_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram253_right : Option (Grid 12) := box27686_30_gram253_rightRows.map Grid.ofRows
private theorem box27686_30_gram253_right_eq : splitChild? row27686Orientation.signs box27686_30_gram253_run0 0 0 1 10 (153377337276481) true = box27686_30_gram253_right := by decide +kernel

private def box27686_30_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram253_left.bind (run row27686Orientation.signs 14 0x9740b39898739073974090734031437587a3a34175a154a1a471a051))).map Grid.toRows)
private def box27686_30_gram254_run0 : Option (Grid 12) := box27686_30_gram254_run0Rows.map Grid.ofRows
private theorem box27686_30_gram254_run0_eq : (box27686_30_gram253_left.bind (run row27686Orientation.signs 14 0x9740b39898739073974090734031437587a3a34175a154a1a471a051)) = box27686_30_gram254_run0 := by decide +kernel

private theorem box27686_30_gram254_run : box27686_30_gram253_left.bind (run row27686Orientation.signs 14 0x9740b39898739073974090734031437587a3a34175a154a1a471a051) = box27686_30_gram254_run0 :=
  box27686_30_gram254_run0_eq

private def box27686_30_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram254_run0 0 0 1 7 (-149411833167807) false).map Grid.toRows)
private def box27686_30_gram254_left : Option (Grid 12) := box27686_30_gram254_leftRows.map Grid.ofRows
private theorem box27686_30_gram254_left_eq : splitChild? row27686Orientation.signs box27686_30_gram254_run0 0 0 1 7 (-149411833167807) false = box27686_30_gram254_left := by decide +kernel

private def box27686_30_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram254_run0 0 0 1 7 (-149411833167807) true).map Grid.toRows)
private def box27686_30_gram254_right : Option (Grid 12) := box27686_30_gram254_rightRows.map Grid.ofRows
private theorem box27686_30_gram254_right_eq : splitChild? row27686Orientation.signs box27686_30_gram254_run0 0 0 1 7 (-149411833167807) true = box27686_30_gram254_right := by decide +kernel

private def box27686_30_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram254_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_30_gram255_run0 : Option (Grid 12) := box27686_30_gram255_run0Rows.map Grid.ofRows
private theorem box27686_30_gram255_run0_eq : (box27686_30_gram254_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_30_gram255_run0 := by decide +kernel

private theorem box27686_30_gram255_run : box27686_30_gram254_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_30_gram255_run0 :=
  box27686_30_gram255_run0_eq

def box27686_30_gram255 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_30_gram255_checked : box27686_30_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram254_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram255_run (by decide +kernel)

private def box27686_30_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram254_right.bind (run row27686Orientation.signs 23 0xa041a47040a9a9b89873a0739073ba814031a9409740b19887a3b1938193a9839173907340a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram256_run0 : Option (Grid 12) := box27686_30_gram256_run0Rows.map Grid.ofRows
private theorem box27686_30_gram256_run0_eq : (box27686_30_gram254_right.bind (run row27686Orientation.signs 23 0xa041a47040a9a9b89873a0739073ba814031a9409740b19887a3b1938193a9839173907340a1a471a37143717031)) = box27686_30_gram256_run0 := by decide +kernel

private theorem box27686_30_gram256_run : box27686_30_gram254_right.bind (run row27686Orientation.signs 23 0xa041a47040a9a9b89873a0739073ba814031a9409740b19887a3b1938193a9839173907340a1a471a37143717031) = box27686_30_gram256_run0 :=
  box27686_30_gram256_run0_eq

def box27686_30_gram256 : Tree 12 := .close 23 0xa041a47040a9a9b89873a0739073ba814031a9409740b19887a3b1938193a9839173907340a1a471a37143717031
private theorem box27686_30_gram256_checked : box27686_30_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram254_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram256_run (by decide +kernel)

def box27686_30_gram254 : Tree 12 := .split 14 0x9740b39898739073974090734031437587a3a34175a154a1a471a051 1 7 (-149411833167807) box27686_30_gram255 box27686_30_gram256
private theorem box27686_30_gram254_checked : box27686_30_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram253_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram254_run box27686_30_gram254_left_eq box27686_30_gram254_right_eq box27686_30_gram255_checked box27686_30_gram256_checked

private def box27686_30_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram253_right.bind (run row27686Orientation.signs 32 0xa1757194a17497a375a39173a34197a0a490a9b89873a0739073ba81a3414031a4909740a9b8b198b1a591a5437587a375a3ba739873b5739573a07390735371a3414031a940b7a8437587a3a98375a154a1ba81a471a051a341))).map Grid.toRows)
private def box27686_30_gram257_run0 : Option (Grid 12) := box27686_30_gram257_run0Rows.map Grid.ofRows
private theorem box27686_30_gram257_run0_eq : (box27686_30_gram253_right.bind (run row27686Orientation.signs 32 0xa1757194a17497a375a39173a34197a0a490a9b89873a0739073ba81a3414031a4909740a9b8b198b1a591a5437587a375a3ba739873b5739573a07390735371a3414031a940b7a8437587a3a98375a154a1ba81a471a051a341)) = box27686_30_gram257_run0 := by decide +kernel

private def box27686_30_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram257_run0.bind (run row27686Orientation.signs 13 0xa1757194a17497a375a39173a34197a0a490a9b89873a0739073))).map Grid.toRows)
private def box27686_30_gram257_run32 : Option (Grid 12) := box27686_30_gram257_run32Rows.map Grid.ofRows
private theorem box27686_30_gram257_run32_eq : (box27686_30_gram257_run0.bind (run row27686Orientation.signs 13 0xa1757194a17497a375a39173a34197a0a490a9b89873a0739073)) = box27686_30_gram257_run32 := by decide +kernel

private theorem box27686_30_gram257_run : box27686_30_gram253_right.bind (run row27686Orientation.signs 45 0xa1757194a17497a375a39173a34197a0a490a9b89873a0739073ba81a3414031a4909740a9b8b198b1a591a5437587a375a3ba739873b5739573a07390735371a3414031a940b7a8437587a3a98375a154a1ba81a471a051a341) = box27686_30_gram257_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa1757194a17497a375a39173a34197a0a490a9b89873a0739073ba81a3414031a4909740a9b8b198b1a591a5437587a375a3ba739873b5739573a07390735371a3414031a940b7a8437587a3a98375a154a1ba81a471a051a341 box27686_30_gram257_run0_eq (box27686_30_gram257_run32_eq)

def box27686_30_gram257 : Tree 12 := .close 45 0xa1757194a17497a375a39173a34197a0a490a9b89873a0739073ba81a3414031a4909740a9b8b198b1a591a5437587a375a3ba739873b5739573a07390735371a3414031a940b7a8437587a3a98375a154a1ba81a471a051a341
private theorem box27686_30_gram257_checked : box27686_30_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram253_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram257_run (by decide +kernel)

def box27686_30_gram253 : Tree 12 := .split 12 0xb1938193b783b3988793987391739870974087a350737031 1 10 (153377337276481) box27686_30_gram254 box27686_30_gram257
private theorem box27686_30_gram253_checked : box27686_30_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram252_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram253_run box27686_30_gram253_left_eq box27686_30_gram253_right_eq box27686_30_gram254_checked box27686_30_gram257_checked

private def box27686_30_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram252_right.bind (run row27686Orientation.signs 14 0x73212130321073a871a5a37575a38793987321735371327175319870))).map Grid.toRows)
private def box27686_30_gram258_run0 : Option (Grid 12) := box27686_30_gram258_run0Rows.map Grid.ofRows
private theorem box27686_30_gram258_run0_eq : (box27686_30_gram252_right.bind (run row27686Orientation.signs 14 0x73212130321073a871a5a37575a38793987321735371327175319870)) = box27686_30_gram258_run0 := by decide +kernel

private theorem box27686_30_gram258_run : box27686_30_gram252_right.bind (run row27686Orientation.signs 14 0x73212130321073a871a5a37575a38793987321735371327175319870) = box27686_30_gram258_run0 :=
  box27686_30_gram258_run0_eq

def box27686_30_gram258 : Tree 12 := .close 14 0x73212130321073a871a5a37575a38793987321735371327175319870
private theorem box27686_30_gram258_checked : box27686_30_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram258_run (by decide +kernel)

def box27686_30_gram252 : Tree 12 := .split 20 0x97403210879390739870974021309073974087a380a3a073a341403175a1a4714371327175317031 3 7 (10076956707081) box27686_30_gram253 box27686_30_gram258
private theorem box27686_30_gram252_checked : box27686_30_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram251_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram252_run box27686_30_gram252_left_eq box27686_30_gram252_right_eq box27686_30_gram253_checked box27686_30_gram258_checked

private def box27686_30_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram251_right.bind (run row27686Orientation.signs 5 0xa34175a1a47143719741))).map Grid.toRows)
private def box27686_30_gram259_run0 : Option (Grid 12) := box27686_30_gram259_run0Rows.map Grid.ofRows
private theorem box27686_30_gram259_run0_eq : (box27686_30_gram251_right.bind (run row27686Orientation.signs 5 0xa34175a1a47143719741)) = box27686_30_gram259_run0 := by decide +kernel

private theorem box27686_30_gram259_run : box27686_30_gram251_right.bind (run row27686Orientation.signs 5 0xa34175a1a47143719741) = box27686_30_gram259_run0 :=
  box27686_30_gram259_run0_eq

private def box27686_30_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram259_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
private def box27686_30_gram259_left : Option (Grid 12) := box27686_30_gram259_leftRows.map Grid.ofRows
private theorem box27686_30_gram259_left_eq : splitChild? row27686Orientation.signs box27686_30_gram259_run0 0 0 3 7 (10076956707081) false = box27686_30_gram259_left := by decide +kernel

private def box27686_30_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram259_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
private def box27686_30_gram259_right : Option (Grid 12) := box27686_30_gram259_rightRows.map Grid.ofRows
private theorem box27686_30_gram259_right_eq : splitChild? row27686Orientation.signs box27686_30_gram259_run0 0 0 3 7 (10076956707081) true = box27686_30_gram259_right := by decide +kernel

private def box27686_30_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram259_left.bind (run row27686Orientation.signs 26 0x84a787938493984084a787938493984084a7849380738793987097408793907398709740907380734031974087a3507343717031))).map Grid.toRows)
private def box27686_30_gram260_run0 : Option (Grid 12) := box27686_30_gram260_run0Rows.map Grid.ofRows
private theorem box27686_30_gram260_run0_eq : (box27686_30_gram259_left.bind (run row27686Orientation.signs 26 0x84a787938493984084a787938493984084a7849380738793987097408793907398709740907380734031974087a3507343717031)) = box27686_30_gram260_run0 := by decide +kernel

private theorem box27686_30_gram260_run : box27686_30_gram259_left.bind (run row27686Orientation.signs 26 0x84a787938493984084a787938493984084a7849380738793987097408793907398709740907380734031974087a3507343717031) = box27686_30_gram260_run0 :=
  box27686_30_gram260_run0_eq

private def box27686_30_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram260_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram260_left : Option (Grid 12) := box27686_30_gram260_leftRows.map Grid.ofRows
private theorem box27686_30_gram260_left_eq : splitChild? row27686Orientation.signs box27686_30_gram260_run0 0 0 1 10 (153377337276481) false = box27686_30_gram260_left := by decide +kernel

private def box27686_30_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram260_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram260_right : Option (Grid 12) := box27686_30_gram260_rightRows.map Grid.ofRows
private theorem box27686_30_gram260_right_eq : splitChild? row27686Orientation.signs box27686_30_gram260_run0 0 0 1 10 (153377337276481) true = box27686_30_gram260_right := by decide +kernel

private def box27686_30_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram260_left.bind (run row27686Orientation.signs 15 0x9840879380738471984087a387938493a341984084a787a3a471a051a341))).map Grid.toRows)
private def box27686_30_gram261_run0 : Option (Grid 12) := box27686_30_gram261_run0Rows.map Grid.ofRows
private theorem box27686_30_gram261_run0_eq : (box27686_30_gram260_left.bind (run row27686Orientation.signs 15 0x9840879380738471984087a387938493a341984084a787a3a471a051a341)) = box27686_30_gram261_run0 := by decide +kernel

private theorem box27686_30_gram261_run : box27686_30_gram260_left.bind (run row27686Orientation.signs 15 0x9840879380738471984087a387938493a341984084a787a3a471a051a341) = box27686_30_gram261_run0 :=
  box27686_30_gram261_run0_eq

private def box27686_30_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram261_run0 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram261_left : Option (Grid 12) := box27686_30_gram261_leftRows.map Grid.ofRows
private theorem box27686_30_gram261_left_eq : splitChild? row27686Orientation.signs box27686_30_gram261_run0 0 0 1 7 (-129600781605794) false = box27686_30_gram261_left := by decide +kernel

private def box27686_30_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram261_run0 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram261_right : Option (Grid 12) := box27686_30_gram261_rightRows.map Grid.ofRows
private theorem box27686_30_gram261_right_eq : splitChild? row27686Orientation.signs box27686_30_gram261_run0 0 0 1 7 (-129600781605794) true = box27686_30_gram261_right := by decide +kernel

private def box27686_30_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram261_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7533210b3a9a9b8b7a8ba81b781a940b1988793b193819398739173907397402130b39887a3987390735371a341a04140313270974075a1a471437132717031))).map Grid.toRows)
private def box27686_30_gram262_run0 : Option (Grid 12) := box27686_30_gram262_run0Rows.map Grid.ofRows
private theorem box27686_30_gram262_run0_eq : (box27686_30_gram261_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7533210b3a9a9b8b7a8ba81b781a940b1988793b193819398739173907397402130b39887a3987390735371a341a04140313270974075a1a471437132717031)) = box27686_30_gram262_run0 := by decide +kernel

private def box27686_30_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram262_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b2735273))).map Grid.toRows)
private def box27686_30_gram262_run32 : Option (Grid 12) := box27686_30_gram262_run32Rows.map Grid.ofRows
private theorem box27686_30_gram262_run32_eq : (box27686_30_gram262_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b2735273)) = box27686_30_gram262_run32 := by decide +kernel

private theorem box27686_30_gram262_run : box27686_30_gram261_left.bind (run row27686Orientation.signs 37 0x52b6b265b573b2735273b7533210b3a9a9b8b7a8ba81b781a940b1988793b193819398739173907397402130b39887a3987390735371a341a04140313270974075a1a471437132717031) = box27686_30_gram262_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b2735273b7533210b3a9a9b8b7a8ba81b781a940b1988793b193819398739173907397402130b39887a3987390735371a341a04140313270974075a1a471437132717031 box27686_30_gram262_run0_eq (box27686_30_gram262_run32_eq)

def box27686_30_gram262 : Tree 12 := .close 37 0x52b6b265b573b2735273b7533210b3a9a9b8b7a8ba81b781a940b1988793b193819398739173907397402130b39887a3987390735371a341a04140313270974075a1a471437132717031
private theorem box27686_30_gram262_checked : box27686_30_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram262_run (by decide +kernel)

private def box27686_30_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram261_right.bind (run row27686Orientation.signs 11 0xb39887939873974087a3a341403175a1a47143717031))).map Grid.toRows)
private def box27686_30_gram263_run0 : Option (Grid 12) := box27686_30_gram263_run0Rows.map Grid.ofRows
private theorem box27686_30_gram263_run0_eq : (box27686_30_gram261_right.bind (run row27686Orientation.signs 11 0xb39887939873974087a3a341403175a1a47143717031)) = box27686_30_gram263_run0 := by decide +kernel

private theorem box27686_30_gram263_run : box27686_30_gram261_right.bind (run row27686Orientation.signs 11 0xb39887939873974087a3a341403175a1a47143717031) = box27686_30_gram263_run0 :=
  box27686_30_gram263_run0_eq

private def box27686_30_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram263_run0 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram263_left : Option (Grid 12) := box27686_30_gram263_leftRows.map Grid.ofRows
private theorem box27686_30_gram263_left_eq : splitChild? row27686Orientation.signs box27686_30_gram263_run0 0 0 3 7 (4211157207408) false = box27686_30_gram263_left := by decide +kernel

private def box27686_30_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram263_run0 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram263_right : Option (Grid 12) := box27686_30_gram263_rightRows.map Grid.ofRows
private theorem box27686_30_gram263_right_eq : splitChild? row27686Orientation.signs box27686_30_gram263_run0 0 0 3 7 (4211157207408) true = box27686_30_gram263_right := by decide +kernel

private def box27686_30_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram263_left.bind (run row27686Orientation.signs 22 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b193987391738173a07390737031))).map Grid.toRows)
private def box27686_30_gram264_run0 : Option (Grid 12) := box27686_30_gram264_run0Rows.map Grid.ofRows
private theorem box27686_30_gram264_run0_eq : (box27686_30_gram263_left.bind (run row27686Orientation.signs 22 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b193987391738173a07390737031)) = box27686_30_gram264_run0 := by decide +kernel

private theorem box27686_30_gram264_run : box27686_30_gram263_left.bind (run row27686Orientation.signs 22 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b193987391738173a07390737031) = box27686_30_gram264_run0 :=
  box27686_30_gram264_run0_eq

def box27686_30_gram264 : Tree 12 := .close 22 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b193987391738173a07390737031
private theorem box27686_30_gram264_checked : box27686_30_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram264_run (by decide +kernel)

private def box27686_30_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram263_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b193987391738173a073907353717031))).map Grid.toRows)
private def box27686_30_gram265_run0 : Option (Grid 12) := box27686_30_gram265_run0Rows.map Grid.ofRows
private theorem box27686_30_gram265_run0_eq : (box27686_30_gram263_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b193987391738173a073907353717031)) = box27686_30_gram265_run0 := by decide +kernel

private theorem box27686_30_gram265_run : box27686_30_gram263_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b193987391738173a073907353717031) = box27686_30_gram265_run0 :=
  box27686_30_gram265_run0_eq

def box27686_30_gram265 : Tree 12 := .close 23 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b193987391738173a073907353717031
private theorem box27686_30_gram265_checked : box27686_30_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram263_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram265_run (by decide +kernel)

def box27686_30_gram263 : Tree 12 := .split 11 0xb39887939873974087a3a341403175a1a47143717031 3 7 (4211157207408) box27686_30_gram264 box27686_30_gram265
private theorem box27686_30_gram263_checked : box27686_30_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram263_run box27686_30_gram263_left_eq box27686_30_gram263_right_eq box27686_30_gram264_checked box27686_30_gram265_checked

def box27686_30_gram261 : Tree 12 := .split 15 0x9840879380738471984087a387938493a341984084a787a3a471a051a341 1 7 (-129600781605794) box27686_30_gram262 box27686_30_gram263
private theorem box27686_30_gram261_checked : box27686_30_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram260_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram261_run box27686_30_gram261_left_eq box27686_30_gram261_right_eq box27686_30_gram262_checked box27686_30_gram263_checked

private def box27686_30_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram260_right.bind (run row27686Orientation.signs 9 0x9840847184a787a38793a471a051a3419840))).map Grid.toRows)
private def box27686_30_gram266_run0 : Option (Grid 12) := box27686_30_gram266_run0Rows.map Grid.ofRows
private theorem box27686_30_gram266_run0_eq : (box27686_30_gram260_right.bind (run row27686Orientation.signs 9 0x9840847184a787a38793a471a051a3419840)) = box27686_30_gram266_run0 := by decide +kernel

private theorem box27686_30_gram266_run : box27686_30_gram260_right.bind (run row27686Orientation.signs 9 0x9840847184a787a38793a471a051a3419840) = box27686_30_gram266_run0 :=
  box27686_30_gram266_run0_eq

private def box27686_30_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram266_run0 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram266_left : Option (Grid 12) := box27686_30_gram266_leftRows.map Grid.ofRows
private theorem box27686_30_gram266_left_eq : splitChild? row27686Orientation.signs box27686_30_gram266_run0 0 0 1 7 (-129600781605794) false = box27686_30_gram266_left := by decide +kernel

private def box27686_30_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram266_run0 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram266_right : Option (Grid 12) := box27686_30_gram266_rightRows.map Grid.ofRows
private theorem box27686_30_gram266_right_eq : splitChild? row27686Orientation.signs box27686_30_gram266_run0 0 0 1 7 (-129600781605794) true = box27686_30_gram266_right := by decide +kernel

private def box27686_30_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram266_left.bind (run row27686Orientation.signs 32 0xb79575b397a395a375a3b793b5739573b753a341a4909740b3a9a9b8b7a8b375b783ba81a940b3a9b7a8b398b1988793b1938193ba83987391739073a9409740b398a9839873907353718741a341a04140319740849375a1a471437175317031))).map Grid.toRows)
private def box27686_30_gram267_run0 : Option (Grid 12) := box27686_30_gram267_run0Rows.map Grid.ofRows
private theorem box27686_30_gram267_run0_eq : (box27686_30_gram266_left.bind (run row27686Orientation.signs 32 0xb79575b397a395a375a3b793b5739573b753a341a4909740b3a9a9b8b7a8b375b783ba81a940b3a9b7a8b398b1988793b1938193ba83987391739073a9409740b398a9839873907353718741a341a04140319740849375a1a471437175317031)) = box27686_30_gram267_run0 := by decide +kernel

private def box27686_30_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram267_run0.bind (run row27686Orientation.signs 16 0xb79575b397a395a375a3b793b5739573b753a341a4909740b3a9a9b8b7a8b375))).map Grid.toRows)
private def box27686_30_gram267_run32 : Option (Grid 12) := box27686_30_gram267_run32Rows.map Grid.ofRows
private theorem box27686_30_gram267_run32_eq : (box27686_30_gram267_run0.bind (run row27686Orientation.signs 16 0xb79575b397a395a375a3b793b5739573b753a341a4909740b3a9a9b8b7a8b375)) = box27686_30_gram267_run32 := by decide +kernel

private theorem box27686_30_gram267_run : box27686_30_gram266_left.bind (run row27686Orientation.signs 48 0xb79575b397a395a375a3b793b5739573b753a341a4909740b3a9a9b8b7a8b375b783ba81a940b3a9b7a8b398b1988793b1938193ba83987391739073a9409740b398a9839873907353718741a341a04140319740849375a1a471437175317031) = box27686_30_gram267_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb79575b397a395a375a3b793b5739573b753a341a4909740b3a9a9b8b7a8b375b783ba81a940b3a9b7a8b398b1988793b1938193ba83987391739073a9409740b398a9839873907353718741a341a04140319740849375a1a471437175317031 box27686_30_gram267_run0_eq (box27686_30_gram267_run32_eq)

def box27686_30_gram267 : Tree 12 := .close 48 0xb79575b397a395a375a3b793b5739573b753a341a4909740b3a9a9b8b7a8b375b783ba81a940b3a9b7a8b398b1988793b1938193ba83987391739073a9409740b398a9839873907353718741a341a04140319740849375a1a471437175317031
private theorem box27686_30_gram267_checked : box27686_30_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram266_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram267_run (by decide +kernel)

private def box27686_30_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram266_right.bind (run row27686Orientation.signs 32 0xa251213032b7b39752b6b265b7a3ba93b793b573b273b732b39752b6b375b265b7a3b783b573b2735273b3a9a9b8b7a8b375ba81b78132a0a9409740b7a8b1988793b193ba839873a2739173817390739740b398879398739073a0515031974087a375a35371a3414031327075a1a47143717031))).map Grid.toRows)
private def box27686_30_gram268_run0 : Option (Grid 12) := box27686_30_gram268_run0Rows.map Grid.ofRows
private theorem box27686_30_gram268_run0_eq : (box27686_30_gram266_right.bind (run row27686Orientation.signs 32 0xa251213032b7b39752b6b265b7a3ba93b793b573b273b732b39752b6b375b265b7a3b783b573b2735273b3a9a9b8b7a8b375ba81b78132a0a9409740b7a8b1988793b193ba839873a2739173817390739740b398879398739073a0515031974087a375a35371a3414031327075a1a47143717031)) = box27686_30_gram268_run0 := by decide +kernel

private def box27686_30_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram268_run0.bind (run row27686Orientation.signs 26 0xa251213032b7b39752b6b265b7a3ba93b793b573b273b732b39752b6b375b265b7a3b783b573b2735273b3a9a9b8b7a8b375ba81))).map Grid.toRows)
private def box27686_30_gram268_run32 : Option (Grid 12) := box27686_30_gram268_run32Rows.map Grid.ofRows
private theorem box27686_30_gram268_run32_eq : (box27686_30_gram268_run0.bind (run row27686Orientation.signs 26 0xa251213032b7b39752b6b265b7a3ba93b793b573b273b732b39752b6b375b265b7a3b783b573b2735273b3a9a9b8b7a8b375ba81)) = box27686_30_gram268_run32 := by decide +kernel

private theorem box27686_30_gram268_run : box27686_30_gram266_right.bind (run row27686Orientation.signs 58 0xa251213032b7b39752b6b265b7a3ba93b793b573b273b732b39752b6b375b265b7a3b783b573b2735273b3a9a9b8b7a8b375ba81b78132a0a9409740b7a8b1988793b193ba839873a2739173817390739740b398879398739073a0515031974087a375a35371a3414031327075a1a47143717031) = box27686_30_gram268_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa251213032b7b39752b6b265b7a3ba93b793b573b273b732b39752b6b375b265b7a3b783b573b2735273b3a9a9b8b7a8b375ba81b78132a0a9409740b7a8b1988793b193ba839873a2739173817390739740b398879398739073a0515031974087a375a35371a3414031327075a1a47143717031 box27686_30_gram268_run0_eq (box27686_30_gram268_run32_eq)

def box27686_30_gram268 : Tree 12 := .close 58 0xa251213032b7b39752b6b265b7a3ba93b793b573b273b732b39752b6b375b265b7a3b783b573b2735273b3a9a9b8b7a8b375ba81b78132a0a9409740b7a8b1988793b193ba839873a2739173817390739740b398879398739073a0515031974087a375a35371a3414031327075a1a47143717031
private theorem box27686_30_gram268_checked : box27686_30_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram266_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram268_run (by decide +kernel)

def box27686_30_gram266 : Tree 12 := .split 9 0x9840847184a787a38793a471a051a3419840 1 7 (-129600781605794) box27686_30_gram267 box27686_30_gram268
private theorem box27686_30_gram266_checked : box27686_30_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram260_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram266_run box27686_30_gram266_left_eq box27686_30_gram266_right_eq box27686_30_gram267_checked box27686_30_gram268_checked

def box27686_30_gram260 : Tree 12 := .split 26 0x84a787938493984084a787938493984084a7849380738793987097408793907398709740907380734031974087a3507343717031 1 10 (153377337276481) box27686_30_gram261 box27686_30_gram266
private theorem box27686_30_gram260_checked : box27686_30_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram259_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram260_run box27686_30_gram260_left_eq box27686_30_gram260_right_eq box27686_30_gram261_checked box27686_30_gram266_checked

private def box27686_30_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram259_right.bind (run row27686Orientation.signs 17 0x984084a7879384935073984084a7879384939073987097408073403187a343717031))).map Grid.toRows)
private def box27686_30_gram269_run0 : Option (Grid 12) := box27686_30_gram269_run0Rows.map Grid.ofRows
private theorem box27686_30_gram269_run0_eq : (box27686_30_gram259_right.bind (run row27686Orientation.signs 17 0x984084a7879384935073984084a7879384939073987097408073403187a343717031)) = box27686_30_gram269_run0 := by decide +kernel

private theorem box27686_30_gram269_run : box27686_30_gram259_right.bind (run row27686Orientation.signs 17 0x984084a7879384935073984084a7879384939073987097408073403187a343717031) = box27686_30_gram269_run0 :=
  box27686_30_gram269_run0_eq

private def box27686_30_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram269_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram269_left : Option (Grid 12) := box27686_30_gram269_leftRows.map Grid.ofRows
private theorem box27686_30_gram269_left_eq : splitChild? row27686Orientation.signs box27686_30_gram269_run0 0 0 1 10 (153377337276481) false = box27686_30_gram269_left := by decide +kernel

private def box27686_30_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram269_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram269_right : Option (Grid 12) := box27686_30_gram269_rightRows.map Grid.ofRows
private theorem box27686_30_gram269_right_eq : splitChild? row27686Orientation.signs box27686_30_gram269_run0 0 0 1 10 (153377337276481) true = box27686_30_gram269_right := by decide +kernel

private def box27686_30_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram269_left.bind (run row27686Orientation.signs 9 0x87939740a9835073537187a375a1a051a341))).map Grid.toRows)
private def box27686_30_gram270_run0 : Option (Grid 12) := box27686_30_gram270_run0Rows.map Grid.ofRows
private theorem box27686_30_gram270_run0_eq : (box27686_30_gram269_left.bind (run row27686Orientation.signs 9 0x87939740a9835073537187a375a1a051a341)) = box27686_30_gram270_run0 := by decide +kernel

private theorem box27686_30_gram270_run : box27686_30_gram269_left.bind (run row27686Orientation.signs 9 0x87939740a9835073537187a375a1a051a341) = box27686_30_gram270_run0 :=
  box27686_30_gram270_run0_eq

private def box27686_30_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram270_run0 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram270_left : Option (Grid 12) := box27686_30_gram270_leftRows.map Grid.ofRows
private theorem box27686_30_gram270_left_eq : splitChild? row27686Orientation.signs box27686_30_gram270_run0 0 0 1 7 (-129600781605794) false = box27686_30_gram270_left := by decide +kernel

private def box27686_30_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram270_run0 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram270_right : Option (Grid 12) := box27686_30_gram270_rightRows.map Grid.ofRows
private theorem box27686_30_gram270_right_eq : splitChild? row27686Orientation.signs box27686_30_gram270_run0 0 0 1 7 (-129600781605794) true = box27686_30_gram270_right := by decide +kernel

private def box27686_30_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram270_left.bind (run row27686Orientation.signs 32 0x97b5b79575a3b783b5739573b753b7815371a341a4909740b3a9a9b8b7a8b19891a575a38793b1938193ba839873957391739073a9409740b3a9b398a9839873a07390737051a34150314031a9409740a073907375a1a47153714371705175317031))).map Grid.toRows)
private def box27686_30_gram271_run0 : Option (Grid 12) := box27686_30_gram271_run0Rows.map Grid.ofRows
private theorem box27686_30_gram271_run0_eq : (box27686_30_gram270_left.bind (run row27686Orientation.signs 32 0x97b5b79575a3b783b5739573b753b7815371a341a4909740b3a9a9b8b7a8b19891a575a38793b1938193ba839873957391739073a9409740b3a9b398a9839873a07390737051a34150314031a9409740a073907375a1a47153714371705175317031)) = box27686_30_gram271_run0 := by decide +kernel

private def box27686_30_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram271_run0.bind (run row27686Orientation.signs 17 0x97b5b79575a3b783b5739573b753b7815371a341a4909740b3a9a9b8b7a8b19891a5))).map Grid.toRows)
private def box27686_30_gram271_run32 : Option (Grid 12) := box27686_30_gram271_run32Rows.map Grid.ofRows
private theorem box27686_30_gram271_run32_eq : (box27686_30_gram271_run0.bind (run row27686Orientation.signs 17 0x97b5b79575a3b783b5739573b753b7815371a341a4909740b3a9a9b8b7a8b19891a5)) = box27686_30_gram271_run32 := by decide +kernel

private theorem box27686_30_gram271_run : box27686_30_gram270_left.bind (run row27686Orientation.signs 49 0x97b5b79575a3b783b5739573b753b7815371a341a4909740b3a9a9b8b7a8b19891a575a38793b1938193ba839873957391739073a9409740b3a9b398a9839873a07390737051a34150314031a9409740a073907375a1a47153714371705175317031) = box27686_30_gram271_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x97b5b79575a3b783b5739573b753b7815371a341a4909740b3a9a9b8b7a8b19891a575a38793b1938193ba839873957391739073a9409740b3a9b398a9839873a07390737051a34150314031a9409740a073907375a1a47153714371705175317031 box27686_30_gram271_run0_eq (box27686_30_gram271_run32_eq)

def box27686_30_gram271 : Tree 12 := .close 49 0x97b5b79575a3b783b5739573b753b7815371a341a4909740b3a9a9b8b7a8b19891a575a38793b1938193ba839873957391739073a9409740b3a9b398a9839873a07390737051a34150314031a9409740a073907375a1a47153714371705175317031
private theorem box27686_30_gram271_checked : box27686_30_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram270_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram271_run (by decide +kernel)

private def box27686_30_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram270_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b573b3a9b7a8b375b793ba83b783b573a940b3a9b3988793b78398739073a9409740b79487a3a9835273a07390735371a34140313270974075a1a47143717031))).map Grid.toRows)
private def box27686_30_gram272_run0 : Option (Grid 12) := box27686_30_gram272_run0Rows.map Grid.ofRows
private theorem box27686_30_gram272_run0_eq : (box27686_30_gram270_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b573b3a9b7a8b375b793ba83b783b573a940b3a9b3988793b78398739073a9409740b79487a3a9835273a07390735371a34140313270974075a1a47143717031)) = box27686_30_gram272_run0 := by decide +kernel

private def box27686_30_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram272_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b753))).map Grid.toRows)
private def box27686_30_gram272_run32 : Option (Grid 12) := box27686_30_gram272_run32Rows.map Grid.ofRows
private theorem box27686_30_gram272_run32_eq : (box27686_30_gram272_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b753)) = box27686_30_gram272_run32 := by decide +kernel

private theorem box27686_30_gram272_run : box27686_30_gram270_right.bind (run row27686Orientation.signs 37 0x52b6b265b573b273b753b573b3a9b7a8b375b793ba83b783b573a940b3a9b3988793b78398739073a9409740b79487a3a9835273a07390735371a34140313270974075a1a47143717031) = box27686_30_gram272_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b273b753b573b3a9b7a8b375b793ba83b783b573a940b3a9b3988793b78398739073a9409740b79487a3a9835273a07390735371a34140313270974075a1a47143717031 box27686_30_gram272_run0_eq (box27686_30_gram272_run32_eq)

def box27686_30_gram272 : Tree 12 := .close 37 0x52b6b265b573b273b753b573b3a9b7a8b375b793ba83b783b573a940b3a9b3988793b78398739073a9409740b79487a3a9835273a07390735371a34140313270974075a1a47143717031
private theorem box27686_30_gram272_checked : box27686_30_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram270_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram272_run (by decide +kernel)

def box27686_30_gram270 : Tree 12 := .split 9 0x87939740a9835073537187a375a1a051a341 1 7 (-129600781605794) box27686_30_gram271 box27686_30_gram272
private theorem box27686_30_gram270_checked : box27686_30_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram269_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram270_run box27686_30_gram270_left_eq box27686_30_gram270_right_eq box27686_30_gram271_checked box27686_30_gram272_checked

private def box27686_30_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram269_right.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_30_gram273_run0 : Option (Grid 12) := box27686_30_gram273_run0Rows.map Grid.ofRows
private theorem box27686_30_gram273_run0_eq : (box27686_30_gram269_right.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_30_gram273_run0 := by decide +kernel

private theorem box27686_30_gram273_run : box27686_30_gram269_right.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_30_gram273_run0 :=
  box27686_30_gram273_run0_eq

private def box27686_30_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram273_run0 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram273_left : Option (Grid 12) := box27686_30_gram273_leftRows.map Grid.ofRows
private theorem box27686_30_gram273_left_eq : splitChild? row27686Orientation.signs box27686_30_gram273_run0 0 0 1 7 (-129600781605794) false = box27686_30_gram273_left := by decide +kernel

private def box27686_30_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram273_run0 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram273_right : Option (Grid 12) := box27686_30_gram273_rightRows.map Grid.ofRows
private theorem box27686_30_gram273_right_eq : splitChild? row27686Orientation.signs box27686_30_gram273_run0 0 0 1 7 (-129600781605794) true = box27686_30_gram273_right := by decide +kernel

private def box27686_30_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram273_left.bind (run row27686Orientation.signs 25 0x907497a3a983a9737351a3414031a490a37575a3a9839873a07390735371a3419740a37587a375a3a4715371437175317031))).map Grid.toRows)
private def box27686_30_gram274_run0 : Option (Grid 12) := box27686_30_gram274_run0Rows.map Grid.ofRows
private theorem box27686_30_gram274_run0_eq : (box27686_30_gram273_left.bind (run row27686Orientation.signs 25 0x907497a3a983a9737351a3414031a490a37575a3a9839873a07390735371a3419740a37587a375a3a4715371437175317031)) = box27686_30_gram274_run0 := by decide +kernel

private theorem box27686_30_gram274_run : box27686_30_gram273_left.bind (run row27686Orientation.signs 25 0x907497a3a983a9737351a3414031a490a37575a3a9839873a07390735371a3419740a37587a375a3a4715371437175317031) = box27686_30_gram274_run0 :=
  box27686_30_gram274_run0_eq

def box27686_30_gram274 : Tree 12 := .close 25 0x907497a3a983a9737351a3414031a490a37575a3a9839873a07390735371a3419740a37587a375a3a4715371437175317031
private theorem box27686_30_gram274_checked : box27686_30_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram273_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram274_run (by decide +kernel)

private def box27686_30_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram273_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7535371b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193b39881939873917390739740914087a375a3a07390735371a34140313270974075a1a47143717031))).map Grid.toRows)
private def box27686_30_gram275_run0 : Option (Grid 12) := box27686_30_gram275_run0Rows.map Grid.ofRows
private theorem box27686_30_gram275_run0_eq : (box27686_30_gram273_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7535371b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193b39881939873917390739740914087a375a3a07390735371a34140313270974075a1a47143717031)) = box27686_30_gram275_run0 := by decide +kernel

private def box27686_30_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram275_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b2735273b753))).map Grid.toRows)
private def box27686_30_gram275_run32 : Option (Grid 12) := box27686_30_gram275_run32Rows.map Grid.ofRows
private theorem box27686_30_gram275_run32_eq : (box27686_30_gram275_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b2735273b753)) = box27686_30_gram275_run32 := by decide +kernel

private theorem box27686_30_gram275_run : box27686_30_gram273_right.bind (run row27686Orientation.signs 38 0x52b6b265b573b2735273b7535371b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193b39881939873917390739740914087a375a3a07390735371a34140313270974075a1a47143717031) = box27686_30_gram275_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b573b2735273b7535371b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193b39881939873917390739740914087a375a3a07390735371a34140313270974075a1a47143717031 box27686_30_gram275_run0_eq (box27686_30_gram275_run32_eq)

def box27686_30_gram275 : Tree 12 := .close 38 0x52b6b265b573b2735273b7535371b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193b39881939873917390739740914087a375a3a07390735371a34140313270974075a1a47143717031
private theorem box27686_30_gram275_checked : box27686_30_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram273_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram275_run (by decide +kernel)

def box27686_30_gram273 : Tree 12 := .split 3 0xa341a471a051 1 7 (-129600781605794) box27686_30_gram274 box27686_30_gram275
private theorem box27686_30_gram273_checked : box27686_30_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram269_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram273_run box27686_30_gram273_left_eq box27686_30_gram273_right_eq box27686_30_gram274_checked box27686_30_gram275_checked

def box27686_30_gram269 : Tree 12 := .split 17 0x984084a7879384935073984084a7879384939073987097408073403187a343717031 1 10 (153377337276481) box27686_30_gram270 box27686_30_gram273
private theorem box27686_30_gram269_checked : box27686_30_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram259_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram269_run box27686_30_gram269_left_eq box27686_30_gram269_right_eq box27686_30_gram270_checked box27686_30_gram273_checked

def box27686_30_gram259 : Tree 12 := .split 5 0xa34175a1a47143719741 3 7 (10076956707081) box27686_30_gram260 box27686_30_gram269
private theorem box27686_30_gram259_checked : box27686_30_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram251_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram259_run box27686_30_gram259_left_eq box27686_30_gram259_right_eq box27686_30_gram260_checked box27686_30_gram269_checked

def box27686_30_gram251 : Tree 12 := .split 3 0x4351954154a1 1 7 (-139506307386800) box27686_30_gram252 box27686_30_gram259
theorem box27686_30_gram251_checked : box27686_30_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram233_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram251_run box27686_30_gram251_left_eq box27686_30_gram251_right_eq box27686_30_gram252_checked box27686_30_gram259_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
