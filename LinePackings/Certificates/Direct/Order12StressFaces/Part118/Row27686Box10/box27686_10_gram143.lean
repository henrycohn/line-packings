module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_10_gram143_run : box27686_10_gram125_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram125_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram125_right

private def box27686_10_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram125_right 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram143_left : Option (Grid 12) := box27686_10_gram143_leftRows.map Grid.ofRows
private theorem box27686_10_gram143_left_eq : splitChild? row27686Orientation.signs box27686_10_gram125_right 0 0 1 7 (-135756195730785) false = box27686_10_gram143_left := by decide +kernel

private def box27686_10_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram125_right 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram143_right : Option (Grid 12) := box27686_10_gram143_rightRows.map Grid.ofRows
private theorem box27686_10_gram143_right_eq : splitChild? row27686Orientation.signs box27686_10_gram125_right 0 0 1 7 (-135756195730785) true = box27686_10_gram143_right := by decide +kernel

private def box27686_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram143_left.bind (run row27686Orientation.signs 10 0x437197404375a9749574507375a1974175317031))).map Grid.toRows)
private def box27686_10_gram144_run0 : Option (Grid 12) := box27686_10_gram144_run0Rows.map Grid.ofRows
private theorem box27686_10_gram144_run0_eq : (box27686_10_gram143_left.bind (run row27686Orientation.signs 10 0x437197404375a9749574507375a1974175317031)) = box27686_10_gram144_run0 := by decide +kernel

private theorem box27686_10_gram144_run : box27686_10_gram143_left.bind (run row27686Orientation.signs 10 0x437197404375a9749574507375a1974175317031) = box27686_10_gram144_run0 :=
  box27686_10_gram144_run0_eq

private def box27686_10_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram144_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram144_left : Option (Grid 12) := box27686_10_gram144_leftRows.map Grid.ofRows
private theorem box27686_10_gram144_left_eq : splitChild? row27686Orientation.signs box27686_10_gram144_run0 0 0 1 10 (135756195730783) false = box27686_10_gram144_left := by decide +kernel

private def box27686_10_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram144_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram144_right : Option (Grid 12) := box27686_10_gram144_rightRows.map Grid.ofRows
private theorem box27686_10_gram144_right_eq : splitChild? row27686Orientation.signs box27686_10_gram144_run0 0 0 1 10 (135756195730783) true = box27686_10_gram144_right := by decide +kernel

private def box27686_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram144_left.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a051))).map Grid.toRows)
private def box27686_10_gram145_run0 : Option (Grid 12) := box27686_10_gram145_run0Rows.map Grid.ofRows
private theorem box27686_10_gram145_run0_eq : (box27686_10_gram144_left.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a051)) = box27686_10_gram145_run0 := by decide +kernel

private theorem box27686_10_gram145_run : box27686_10_gram144_left.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a051) = box27686_10_gram145_run0 :=
  box27686_10_gram145_run0_eq

private def box27686_10_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram145_run0 0 0 3 7 (1451272805532) false).map Grid.toRows)
private def box27686_10_gram145_left : Option (Grid 12) := box27686_10_gram145_leftRows.map Grid.ofRows
private theorem box27686_10_gram145_left_eq : splitChild? row27686Orientation.signs box27686_10_gram145_run0 0 0 3 7 (1451272805532) false = box27686_10_gram145_left := by decide +kernel

private def box27686_10_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram145_run0 0 0 3 7 (1451272805532) true).map Grid.toRows)
private def box27686_10_gram145_right : Option (Grid 12) := box27686_10_gram145_rightRows.map Grid.ofRows
private theorem box27686_10_gram145_right_eq : splitChild? row27686Orientation.signs box27686_10_gram145_run0 0 0 3 7 (1451272805532) true = box27686_10_gram145_right := by decide +kernel

private def box27686_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram145_left.bind (run row27686Orientation.signs 32 0xa097a094a983a341a4909870a983907380738091a341a4909870a940974087a38793a9839173907380738091a341a04140319870974087a380a391739073a37143717031))).map Grid.toRows)
private def box27686_10_gram146_run0 : Option (Grid 12) := box27686_10_gram146_run0Rows.map Grid.ofRows
private theorem box27686_10_gram146_run0_eq : (box27686_10_gram145_left.bind (run row27686Orientation.signs 32 0xa097a094a983a341a4909870a983907380738091a341a4909870a940974087a38793a9839173907380738091a341a04140319870974087a380a391739073a37143717031)) = box27686_10_gram146_run0 := by decide +kernel

private def box27686_10_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram146_run0.bind (run row27686Orientation.signs 2 0xa097a094))).map Grid.toRows)
private def box27686_10_gram146_run32 : Option (Grid 12) := box27686_10_gram146_run32Rows.map Grid.ofRows
private theorem box27686_10_gram146_run32_eq : (box27686_10_gram146_run0.bind (run row27686Orientation.signs 2 0xa097a094)) = box27686_10_gram146_run32 := by decide +kernel

private theorem box27686_10_gram146_run : box27686_10_gram145_left.bind (run row27686Orientation.signs 34 0xa097a094a983a341a4909870a983907380738091a341a4909870a940974087a38793a9839173907380738091a341a04140319870974087a380a391739073a37143717031) = box27686_10_gram146_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa097a094a983a341a4909870a983907380738091a341a4909870a940974087a38793a9839173907380738091a341a04140319870974087a380a391739073a37143717031 box27686_10_gram146_run0_eq (box27686_10_gram146_run32_eq)

def box27686_10_gram146 : Tree 12 := .close 34 0xa097a094a983a341a4909870a983907380738091a341a4909870a940974087a38793a9839173907380738091a341a04140319870974087a380a391739073a37143717031
private theorem box27686_10_gram146_checked : box27686_10_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram145_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram146_run (by decide +kernel)

private def box27686_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram145_right.bind (run row27686Orientation.signs 28 0x73a88793a341a4909870a94080a78793a983a073907380739870974087a3879390738073a34140319870a370974087a38073a37143717031))).map Grid.toRows)
private def box27686_10_gram147_run0 : Option (Grid 12) := box27686_10_gram147_run0Rows.map Grid.ofRows
private theorem box27686_10_gram147_run0_eq : (box27686_10_gram145_right.bind (run row27686Orientation.signs 28 0x73a88793a341a4909870a94080a78793a983a073907380739870974087a3879390738073a34140319870a370974087a38073a37143717031)) = box27686_10_gram147_run0 := by decide +kernel

private theorem box27686_10_gram147_run : box27686_10_gram145_right.bind (run row27686Orientation.signs 28 0x73a88793a341a4909870a94080a78793a983a073907380739870974087a3879390738073a34140319870a370974087a38073a37143717031) = box27686_10_gram147_run0 :=
  box27686_10_gram147_run0_eq

def box27686_10_gram147 : Tree 12 := .close 28 0x73a88793a341a4909870a94080a78793a983a073907380739870974087a3879390738073a34140319870a370974087a38073a37143717031
private theorem box27686_10_gram147_checked : box27686_10_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram145_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram147_run (by decide +kernel)

def box27686_10_gram145 : Tree 12 := .split 5 0x87a3a341a041a471a051 3 7 (1451272805532) box27686_10_gram146 box27686_10_gram147
private theorem box27686_10_gram145_checked : box27686_10_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram144_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram145_run box27686_10_gram145_left_eq box27686_10_gram145_right_eq box27686_10_gram146_checked box27686_10_gram147_checked

private def box27686_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram144_right.bind (run row27686Orientation.signs 4 0x87a375a1a051a341))).map Grid.toRows)
private def box27686_10_gram148_run0 : Option (Grid 12) := box27686_10_gram148_run0Rows.map Grid.ofRows
private theorem box27686_10_gram148_run0_eq : (box27686_10_gram144_right.bind (run row27686Orientation.signs 4 0x87a375a1a051a341)) = box27686_10_gram148_run0 := by decide +kernel

private theorem box27686_10_gram148_run : box27686_10_gram144_right.bind (run row27686Orientation.signs 4 0x87a375a1a051a341) = box27686_10_gram148_run0 :=
  box27686_10_gram148_run0_eq

private def box27686_10_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram148_run0 0 0 3 7 (1451272805532) false).map Grid.toRows)
private def box27686_10_gram148_left : Option (Grid 12) := box27686_10_gram148_leftRows.map Grid.ofRows
private theorem box27686_10_gram148_left_eq : splitChild? row27686Orientation.signs box27686_10_gram148_run0 0 0 3 7 (1451272805532) false = box27686_10_gram148_left := by decide +kernel

private def box27686_10_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram148_run0 0 0 3 7 (1451272805532) true).map Grid.toRows)
private def box27686_10_gram148_right : Option (Grid 12) := box27686_10_gram148_rightRows.map Grid.ofRows
private theorem box27686_10_gram148_right_eq : splitChild? row27686Orientation.signs box27686_10_gram148_run0 0 0 3 7 (1451272805532) true = box27686_10_gram148_right := by decide +kernel

private def box27686_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram148_left.bind (run row27686Orientation.signs 15 0xb7838793987080a787938493987090738073974087a39073537143717031))).map Grid.toRows)
private def box27686_10_gram149_run0 : Option (Grid 12) := box27686_10_gram149_run0Rows.map Grid.ofRows
private theorem box27686_10_gram149_run0_eq : (box27686_10_gram148_left.bind (run row27686Orientation.signs 15 0xb7838793987080a787938493987090738073974087a39073537143717031)) = box27686_10_gram149_run0 := by decide +kernel

private theorem box27686_10_gram149_run : box27686_10_gram148_left.bind (run row27686Orientation.signs 15 0xb7838793987080a787938493987090738073974087a39073537143717031) = box27686_10_gram149_run0 :=
  box27686_10_gram149_run0_eq

private def box27686_10_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram149_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram149_left : Option (Grid 12) := box27686_10_gram149_leftRows.map Grid.ofRows
private theorem box27686_10_gram149_left_eq : splitChild? row27686Orientation.signs box27686_10_gram149_run0 0 0 1 10 (147433459880093) false = box27686_10_gram149_left := by decide +kernel

private def box27686_10_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram149_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram149_right : Option (Grid 12) := box27686_10_gram149_rightRows.map Grid.ofRows
private theorem box27686_10_gram149_right_eq : splitChild? row27686Orientation.signs box27686_10_gram149_run0 0 0 1 10 (147433459880093) true = box27686_10_gram149_right := by decide +kernel

private def box27686_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram149_left.bind (run row27686Orientation.signs 20 0xa09790a4a094a983a341a490987087a3a9838073a341a041a940984084a780a787a3a471a051a341))).map Grid.toRows)
private def box27686_10_gram150_run0 : Option (Grid 12) := box27686_10_gram150_run0Rows.map Grid.ofRows
private theorem box27686_10_gram150_run0_eq : (box27686_10_gram149_left.bind (run row27686Orientation.signs 20 0xa09790a4a094a983a341a490987087a3a9838073a341a041a940984084a780a787a3a471a051a341)) = box27686_10_gram150_run0 := by decide +kernel

private theorem box27686_10_gram150_run : box27686_10_gram149_left.bind (run row27686Orientation.signs 20 0xa09790a4a094a983a341a490987087a3a9838073a341a041a940984084a780a787a3a471a051a341) = box27686_10_gram150_run0 :=
  box27686_10_gram150_run0_eq

def box27686_10_gram150 : Tree 12 := .close 20 0xa09790a4a094a983a341a490987087a3a9838073a341a041a940984084a780a787a3a471a051a341
private theorem box27686_10_gram150_checked : box27686_10_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram149_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram150_run (by decide +kernel)

private def box27686_10_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram149_right.bind (run row27686Orientation.signs 32 0xb9a8ba98ba85a9839873b57385739853b781a94085b9b3a995b8b7a8b19885a7a38787a38793b193a9839873b5739573857381739073a9409740b7a8b398a38791a587a3879398739573a341a0414031a940984084a7437587a375a154a1a471a451a351a051))).map Grid.toRows)
private def box27686_10_gram151_run0 : Option (Grid 12) := box27686_10_gram151_run0Rows.map Grid.ofRows
private theorem box27686_10_gram151_run0_eq : (box27686_10_gram149_right.bind (run row27686Orientation.signs 32 0xb9a8ba98ba85a9839873b57385739853b781a94085b9b3a995b8b7a8b19885a7a38787a38793b193a9839873b5739573857381739073a9409740b7a8b398a38791a587a3879398739573a341a0414031a940984084a7437587a375a154a1a471a451a351a051)) = box27686_10_gram151_run0 := by decide +kernel

private def box27686_10_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram151_run0.bind (run row27686Orientation.signs 19 0xb9a8ba98ba85a9839873b57385739853b781a94085b9b3a995b8b7a8b19885a7a38787a38793))).map Grid.toRows)
private def box27686_10_gram151_run32 : Option (Grid 12) := box27686_10_gram151_run32Rows.map Grid.ofRows
private theorem box27686_10_gram151_run32_eq : (box27686_10_gram151_run0.bind (run row27686Orientation.signs 19 0xb9a8ba98ba85a9839873b57385739853b781a94085b9b3a995b8b7a8b19885a7a38787a38793)) = box27686_10_gram151_run32 := by decide +kernel

private theorem box27686_10_gram151_run : box27686_10_gram149_right.bind (run row27686Orientation.signs 51 0xb9a8ba98ba85a9839873b57385739853b781a94085b9b3a995b8b7a8b19885a7a38787a38793b193a9839873b5739573857381739073a9409740b7a8b398a38791a587a3879398739573a341a0414031a940984084a7437587a375a154a1a471a451a351a051) = box27686_10_gram151_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb9a8ba98ba85a9839873b57385739853b781a94085b9b3a995b8b7a8b19885a7a38787a38793b193a9839873b5739573857381739073a9409740b7a8b398a38791a587a3879398739573a341a0414031a940984084a7437587a375a154a1a471a451a351a051 box27686_10_gram151_run0_eq (box27686_10_gram151_run32_eq)

def box27686_10_gram151 : Tree 12 := .close 51 0xb9a8ba98ba85a9839873b57385739853b781a94085b9b3a995b8b7a8b19885a7a38787a38793b193a9839873b5739573857381739073a9409740b7a8b398a38791a587a3879398739573a341a0414031a940984084a7437587a375a154a1a471a451a351a051
private theorem box27686_10_gram151_checked : box27686_10_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram149_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram151_run (by decide +kernel)

def box27686_10_gram149 : Tree 12 := .split 15 0xb7838793987080a787938493987090738073974087a39073537143717031 1 10 (147433459880093) box27686_10_gram150 box27686_10_gram151
private theorem box27686_10_gram149_checked : box27686_10_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram148_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram149_run box27686_10_gram149_left_eq box27686_10_gram149_right_eq box27686_10_gram150_checked box27686_10_gram151_checked

private def box27686_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram148_right.bind (run row27686Orientation.signs 28 0x73a8a37575a3a38787a387939873a341a4909870a940974087a38793a983a07390738073a35140319870a37587a380735371437175317031))).map Grid.toRows)
private def box27686_10_gram152_run0 : Option (Grid 12) := box27686_10_gram152_run0Rows.map Grid.ofRows
private theorem box27686_10_gram152_run0_eq : (box27686_10_gram148_right.bind (run row27686Orientation.signs 28 0x73a8a37575a3a38787a387939873a341a4909870a940974087a38793a983a07390738073a35140319870a37587a380735371437175317031)) = box27686_10_gram152_run0 := by decide +kernel

private theorem box27686_10_gram152_run : box27686_10_gram148_right.bind (run row27686Orientation.signs 28 0x73a8a37575a3a38787a387939873a341a4909870a940974087a38793a983a07390738073a35140319870a37587a380735371437175317031) = box27686_10_gram152_run0 :=
  box27686_10_gram152_run0_eq

def box27686_10_gram152 : Tree 12 := .close 28 0x73a8a37575a3a38787a387939873a341a4909870a940974087a38793a983a07390738073a35140319870a37587a380735371437175317031
private theorem box27686_10_gram152_checked : box27686_10_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram148_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram152_run (by decide +kernel)

def box27686_10_gram148 : Tree 12 := .split 4 0x87a375a1a051a341 3 7 (1451272805532) box27686_10_gram149 box27686_10_gram152
private theorem box27686_10_gram148_checked : box27686_10_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram144_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram148_run box27686_10_gram148_left_eq box27686_10_gram148_right_eq box27686_10_gram149_checked box27686_10_gram152_checked

def box27686_10_gram144 : Tree 12 := .split 10 0x437197404375a9749574507375a1974175317031 1 10 (135756195730783) box27686_10_gram145 box27686_10_gram148
private theorem box27686_10_gram144_checked : box27686_10_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram143_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram144_run box27686_10_gram144_left_eq box27686_10_gram144_right_eq box27686_10_gram145_checked box27686_10_gram148_checked

private def box27686_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram143_right.bind (run row27686Orientation.signs 8 0x9740a941974195414031914343717031))).map Grid.toRows)
private def box27686_10_gram153_run0 : Option (Grid 12) := box27686_10_gram153_run0Rows.map Grid.ofRows
private theorem box27686_10_gram153_run0_eq : (box27686_10_gram143_right.bind (run row27686Orientation.signs 8 0x9740a941974195414031914343717031)) = box27686_10_gram153_run0 := by decide +kernel

private theorem box27686_10_gram153_run : box27686_10_gram143_right.bind (run row27686Orientation.signs 8 0x9740a941974195414031914343717031) = box27686_10_gram153_run0 :=
  box27686_10_gram153_run0_eq

private def box27686_10_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram153_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram153_left : Option (Grid 12) := box27686_10_gram153_leftRows.map Grid.ofRows
private theorem box27686_10_gram153_left_eq : splitChild? row27686Orientation.signs box27686_10_gram153_run0 0 0 1 10 (135756195730783) false = box27686_10_gram153_left := by decide +kernel

private def box27686_10_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram153_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram153_right : Option (Grid 12) := box27686_10_gram153_rightRows.map Grid.ofRows
private theorem box27686_10_gram153_right_eq : splitChild? row27686Orientation.signs box27686_10_gram153_run0 0 0 1 10 (135756195730783) true = box27686_10_gram153_right := by decide +kernel

private def box27686_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram153_left.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471))).map Grid.toRows)
private def box27686_10_gram154_run0 : Option (Grid 12) := box27686_10_gram154_run0Rows.map Grid.ofRows
private theorem box27686_10_gram154_run0_eq : (box27686_10_gram153_left.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471)) = box27686_10_gram154_run0 := by decide +kernel

private theorem box27686_10_gram154_run : box27686_10_gram153_left.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471) = box27686_10_gram154_run0 :=
  box27686_10_gram154_run0_eq

private def box27686_10_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram154_run0 0 0 3 7 (1451272805532) false).map Grid.toRows)
private def box27686_10_gram154_left : Option (Grid 12) := box27686_10_gram154_leftRows.map Grid.ofRows
private theorem box27686_10_gram154_left_eq : splitChild? row27686Orientation.signs box27686_10_gram154_run0 0 0 3 7 (1451272805532) false = box27686_10_gram154_left := by decide +kernel

private def box27686_10_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram154_run0 0 0 3 7 (1451272805532) true).map Grid.toRows)
private def box27686_10_gram154_right : Option (Grid 12) := box27686_10_gram154_rightRows.map Grid.ofRows
private theorem box27686_10_gram154_right_eq : splitChild? row27686Orientation.signs box27686_10_gram154_run0 0 0 3 7 (1451272805532) true = box27686_10_gram154_right := by decide +kernel

private def box27686_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram154_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a9838073a341a490984087a38493a9839073a341a490a940984097408091847184a787938493a983984084a78793849391739073807380919840974084a787a38793849391739073807380919871a341a0414031974087a39173a37143717031))).map Grid.toRows)
private def box27686_10_gram155_run0 : Option (Grid 12) := box27686_10_gram155_run0Rows.map Grid.ofRows
private theorem box27686_10_gram155_run0_eq : (box27686_10_gram154_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a9838073a341a490984087a38493a9839073a341a490a940984097408091847184a787938493a983984084a78793849391739073807380919840974084a787a38793849391739073807380919871a341a0414031974087a39173a37143717031)) = box27686_10_gram155_run0 := by decide +kernel

private def box27686_10_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram155_run0.bind (run row27686Orientation.signs 25 0x73a88793a341a490984084a787a387938493a9838073a341a490984087a38493a9839073a341a490a9409840974080918471))).map Grid.toRows)
private def box27686_10_gram155_run32 : Option (Grid 12) := box27686_10_gram155_run32Rows.map Grid.ofRows
private theorem box27686_10_gram155_run32_eq : (box27686_10_gram155_run0.bind (run row27686Orientation.signs 25 0x73a88793a341a490984084a787a387938493a9838073a341a490984087a38493a9839073a341a490a9409840974080918471)) = box27686_10_gram155_run32 := by decide +kernel

private theorem box27686_10_gram155_run : box27686_10_gram154_left.bind (run row27686Orientation.signs 57 0x73a88793a341a490984084a787a387938493a9838073a341a490984087a38493a9839073a341a490a940984097408091847184a787938493a983984084a78793849391739073807380919840974084a787a38793849391739073807380919871a341a0414031974087a39173a37143717031) = box27686_10_gram155_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x73a88793a341a490984084a787a387938493a9838073a341a490984087a38493a9839073a341a490a940984097408091847184a787938493a983984084a78793849391739073807380919840974084a787a38793849391739073807380919871a341a0414031974087a39173a37143717031 box27686_10_gram155_run0_eq (box27686_10_gram155_run32_eq)

def box27686_10_gram155 : Tree 12 := .close 57 0x73a88793a341a490984084a787a387938493a9838073a341a490984087a38493a9839073a341a490a940984097408091847184a787938493a983984084a78793849391739073807380919840974084a787a38793849391739073807380919871a341a0414031974087a39173a37143717031
private theorem box27686_10_gram155_checked : box27686_10_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram154_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram155_run (by decide +kernel)

private def box27686_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram154_right.bind (run row27686Orientation.signs 4 0x974087a391737031))).map Grid.toRows)
private def box27686_10_gram156_run0 : Option (Grid 12) := box27686_10_gram156_run0Rows.map Grid.ofRows
private theorem box27686_10_gram156_run0_eq : (box27686_10_gram154_right.bind (run row27686Orientation.signs 4 0x974087a391737031)) = box27686_10_gram156_run0 := by decide +kernel

private theorem box27686_10_gram156_run : box27686_10_gram154_right.bind (run row27686Orientation.signs 4 0x974087a391737031) = box27686_10_gram156_run0 :=
  box27686_10_gram156_run0_eq

private def box27686_10_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram156_run0 0 0 1 7 (-124078931581475) false).map Grid.toRows)
private def box27686_10_gram156_left : Option (Grid 12) := box27686_10_gram156_leftRows.map Grid.ofRows
private theorem box27686_10_gram156_left_eq : splitChild? row27686Orientation.signs box27686_10_gram156_run0 0 0 1 7 (-124078931581475) false = box27686_10_gram156_left := by decide +kernel

private def box27686_10_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram156_run0 0 0 1 7 (-124078931581475) true).map Grid.toRows)
private def box27686_10_gram156_right : Option (Grid 12) := box27686_10_gram156_rightRows.map Grid.ofRows
private theorem box27686_10_gram156_right_eq : splitChild? row27686Orientation.signs box27686_10_gram156_run0 0 0 1 7 (-124078931581475) true = box27686_10_gram156_right := by decide +kernel

private def box27686_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram156_left.bind (run row27686Orientation.signs 15 0xa983a341a4909870a94087a380a3a983a07390739871a471a37143717031))).map Grid.toRows)
private def box27686_10_gram157_run0 : Option (Grid 12) := box27686_10_gram157_run0Rows.map Grid.ofRows
private theorem box27686_10_gram157_run0_eq : (box27686_10_gram156_left.bind (run row27686Orientation.signs 15 0xa983a341a4909870a94087a380a3a983a07390739871a471a37143717031)) = box27686_10_gram157_run0 := by decide +kernel

private theorem box27686_10_gram157_run : box27686_10_gram156_left.bind (run row27686Orientation.signs 15 0xa983a341a4909870a94087a380a3a983a07390739871a471a37143717031) = box27686_10_gram157_run0 :=
  box27686_10_gram157_run0_eq

def box27686_10_gram157 : Tree 12 := .close 15 0xa983a341a4909870a94087a380a3a983a07390739871a471a37143717031
private theorem box27686_10_gram157_checked : box27686_10_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram156_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram157_run (by decide +kernel)

private def box27686_10_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram156_right.bind (run row27686Orientation.signs 11 0xa094a9839873981087a380a39173a073a471a3717031))).map Grid.toRows)
private def box27686_10_gram158_run0 : Option (Grid 12) := box27686_10_gram158_run0Rows.map Grid.ofRows
private theorem box27686_10_gram158_run0_eq : (box27686_10_gram156_right.bind (run row27686Orientation.signs 11 0xa094a9839873981087a380a39173a073a471a3717031)) = box27686_10_gram158_run0 := by decide +kernel

private theorem box27686_10_gram158_run : box27686_10_gram156_right.bind (run row27686Orientation.signs 11 0xa094a9839873981087a380a39173a073a471a3717031) = box27686_10_gram158_run0 :=
  box27686_10_gram158_run0_eq

def box27686_10_gram158 : Tree 12 := .close 11 0xa094a9839873981087a380a39173a073a471a3717031
private theorem box27686_10_gram158_checked : box27686_10_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram156_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram158_run (by decide +kernel)

def box27686_10_gram156 : Tree 12 := .split 4 0x974087a391737031 1 7 (-124078931581475) box27686_10_gram157 box27686_10_gram158
private theorem box27686_10_gram156_checked : box27686_10_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram154_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram156_run box27686_10_gram156_left_eq box27686_10_gram156_right_eq box27686_10_gram157_checked box27686_10_gram158_checked

def box27686_10_gram154 : Tree 12 := .split 5 0xa051a341504154a1a471 3 7 (1451272805532) box27686_10_gram155 box27686_10_gram156
private theorem box27686_10_gram154_checked : box27686_10_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram153_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram154_run box27686_10_gram154_left_eq box27686_10_gram154_right_eq box27686_10_gram155_checked box27686_10_gram156_checked

private def box27686_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram153_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_10_gram159_run0 : Option (Grid 12) := box27686_10_gram159_run0Rows.map Grid.ofRows
private theorem box27686_10_gram159_run0_eq : (box27686_10_gram153_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_10_gram159_run0 := by decide +kernel

private theorem box27686_10_gram159_run : box27686_10_gram153_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_10_gram159_run0 :=
  box27686_10_gram159_run0_eq

private def box27686_10_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram159_run0 0 0 3 7 (1451272805532) false).map Grid.toRows)
private def box27686_10_gram159_left : Option (Grid 12) := box27686_10_gram159_leftRows.map Grid.ofRows
private theorem box27686_10_gram159_left_eq : splitChild? row27686Orientation.signs box27686_10_gram159_run0 0 0 3 7 (1451272805532) false = box27686_10_gram159_left := by decide +kernel

private def box27686_10_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram159_run0 0 0 3 7 (1451272805532) true).map Grid.toRows)
private def box27686_10_gram159_right : Option (Grid 12) := box27686_10_gram159_rightRows.map Grid.ofRows
private theorem box27686_10_gram159_right_eq : splitChild? row27686Orientation.signs box27686_10_gram159_run0 0 0 3 7 (1451272805532) true = box27686_10_gram159_right := by decide +kernel

private def box27686_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram159_left.bind (run row27686Orientation.signs 8 0x84a787939871974087a3914343717031))).map Grid.toRows)
private def box27686_10_gram160_run0 : Option (Grid 12) := box27686_10_gram160_run0Rows.map Grid.ofRows
private theorem box27686_10_gram160_run0_eq : (box27686_10_gram159_left.bind (run row27686Orientation.signs 8 0x84a787939871974087a3914343717031)) = box27686_10_gram160_run0 := by decide +kernel

private theorem box27686_10_gram160_run : box27686_10_gram159_left.bind (run row27686Orientation.signs 8 0x84a787939871974087a3914343717031) = box27686_10_gram160_run0 :=
  box27686_10_gram160_run0_eq

private def box27686_10_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram160_run0 0 0 1 7 (-124078931581475) false).map Grid.toRows)
private def box27686_10_gram160_left : Option (Grid 12) := box27686_10_gram160_leftRows.map Grid.ofRows
private theorem box27686_10_gram160_left_eq : splitChild? row27686Orientation.signs box27686_10_gram160_run0 0 0 1 7 (-124078931581475) false = box27686_10_gram160_left := by decide +kernel

private def box27686_10_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram160_run0 0 0 1 7 (-124078931581475) true).map Grid.toRows)
private def box27686_10_gram160_right : Option (Grid 12) := box27686_10_gram160_rightRows.map Grid.ofRows
private theorem box27686_10_gram160_right_eq : splitChild? row27686Orientation.signs box27686_10_gram160_run0 0 0 1 7 (-124078931581475) true = box27686_10_gram160_right := by decide +kernel

private def box27686_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram160_left.bind (run row27686Orientation.signs 31 0xb265b573b273b753b3a9a9b8b7a8ba81b781a940b1988793b193b39898735273917390735371a04132709840974087a38493807375a1a4718471a3717031))).map Grid.toRows)
private def box27686_10_gram161_run0 : Option (Grid 12) := box27686_10_gram161_run0Rows.map Grid.ofRows
private theorem box27686_10_gram161_run0_eq : (box27686_10_gram160_left.bind (run row27686Orientation.signs 31 0xb265b573b273b753b3a9a9b8b7a8ba81b781a940b1988793b193b39898735273917390735371a04132709840974087a38493807375a1a4718471a3717031)) = box27686_10_gram161_run0 := by decide +kernel

private theorem box27686_10_gram161_run : box27686_10_gram160_left.bind (run row27686Orientation.signs 31 0xb265b573b273b753b3a9a9b8b7a8ba81b781a940b1988793b193b39898735273917390735371a04132709840974087a38493807375a1a4718471a3717031) = box27686_10_gram161_run0 :=
  box27686_10_gram161_run0_eq

def box27686_10_gram161 : Tree 12 := .close 31 0xb265b573b273b753b3a9a9b8b7a8ba81b781a940b1988793b193b39898735273917390735371a04132709840974087a38493807375a1a4718471a3717031
private theorem box27686_10_gram161_checked : box27686_10_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram160_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram161_run (by decide +kernel)

private def box27686_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram160_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b198b19398739173817390739740b398879398735273403132709840974087a38493a07390738073a4718471a37143717031))).map Grid.toRows)
private def box27686_10_gram162_run0 : Option (Grid 12) := box27686_10_gram162_run0Rows.map Grid.ofRows
private theorem box27686_10_gram162_run0_eq : (box27686_10_gram160_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b198b19398739173817390739740b398879398735273403132709840974087a38493a07390738073a4718471a37143717031)) = box27686_10_gram162_run0 := by decide +kernel

private def box27686_10_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram162_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273))).map Grid.toRows)
private def box27686_10_gram162_run32 : Option (Grid 12) := box27686_10_gram162_run32Rows.map Grid.ofRows
private theorem box27686_10_gram162_run32_eq : (box27686_10_gram162_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273)) = box27686_10_gram162_run32 := by decide +kernel

private theorem box27686_10_gram162_run : box27686_10_gram160_right.bind (run row27686Orientation.signs 36 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b198b19398739173817390739740b398879398735273403132709840974087a38493a07390738073a4718471a37143717031) = box27686_10_gram162_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b198b19398739173817390739740b398879398735273403132709840974087a38493a07390738073a4718471a37143717031 box27686_10_gram162_run0_eq (box27686_10_gram162_run32_eq)

def box27686_10_gram162 : Tree 12 := .close 36 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b198b19398739173817390739740b398879398735273403132709840974087a38493a07390738073a4718471a37143717031
private theorem box27686_10_gram162_checked : box27686_10_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram160_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram162_run (by decide +kernel)

def box27686_10_gram160 : Tree 12 := .split 8 0x84a787939871974087a3914343717031 1 7 (-124078931581475) box27686_10_gram161 box27686_10_gram162
private theorem box27686_10_gram160_checked : box27686_10_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram159_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram160_run box27686_10_gram160_left_eq box27686_10_gram160_right_eq box27686_10_gram161_checked box27686_10_gram162_checked

private def box27686_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram159_right.bind (run row27686Orientation.signs 15 0x8793984084a78793984084a78793849380739871974087a3917390737031))).map Grid.toRows)
private def box27686_10_gram163_run0 : Option (Grid 12) := box27686_10_gram163_run0Rows.map Grid.ofRows
private theorem box27686_10_gram163_run0_eq : (box27686_10_gram159_right.bind (run row27686Orientation.signs 15 0x8793984084a78793984084a78793849380739871974087a3917390737031)) = box27686_10_gram163_run0 := by decide +kernel

private theorem box27686_10_gram163_run : box27686_10_gram159_right.bind (run row27686Orientation.signs 15 0x8793984084a78793984084a78793849380739871974087a3917390737031) = box27686_10_gram163_run0 :=
  box27686_10_gram163_run0_eq

private def box27686_10_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram163_run0 0 0 1 7 (-124078931581475) false).map Grid.toRows)
private def box27686_10_gram163_left : Option (Grid 12) := box27686_10_gram163_leftRows.map Grid.ofRows
private theorem box27686_10_gram163_left_eq : splitChild? row27686Orientation.signs box27686_10_gram163_run0 0 0 1 7 (-124078931581475) false = box27686_10_gram163_left := by decide +kernel

private def box27686_10_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram163_run0 0 0 1 7 (-124078931581475) true).map Grid.toRows)
private def box27686_10_gram163_right : Option (Grid 12) := box27686_10_gram163_rightRows.map Grid.ofRows
private theorem box27686_10_gram163_right_eq : splitChild? row27686Orientation.signs box27686_10_gram163_run0 0 0 1 7 (-124078931581475) true = box27686_10_gram163_right := by decide +kernel

private def box27686_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram163_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a8a387b5738573ba81b781b7a8b19885a48793b1939873957391738173a9409740b39884a7879384939873a0739073547140319840974084a787a3849375a18571a471a3715371437175317031))).map Grid.toRows)
private def box27686_10_gram164_run0 : Option (Grid 12) := box27686_10_gram164_run0Rows.map Grid.ofRows
private theorem box27686_10_gram164_run0_eq : (box27686_10_gram163_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a8a387b5738573ba81b781b7a8b19885a48793b1939873957391738173a9409740b39884a7879384939873a0739073547140319840974084a787a3849375a18571a471a3715371437175317031)) = box27686_10_gram164_run0 := by decide +kernel

private def box27686_10_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram164_run0.bind (run row27686Orientation.signs 14 0xb783b753875385b9b3a9a9b895b8b7a8a387b5738573ba81b781b7a8))).map Grid.toRows)
private def box27686_10_gram164_run32 : Option (Grid 12) := box27686_10_gram164_run32Rows.map Grid.ofRows
private theorem box27686_10_gram164_run32_eq : (box27686_10_gram164_run0.bind (run row27686Orientation.signs 14 0xb783b753875385b9b3a9a9b895b8b7a8a387b5738573ba81b781b7a8)) = box27686_10_gram164_run32 := by decide +kernel

private theorem box27686_10_gram164_run : box27686_10_gram163_left.bind (run row27686Orientation.signs 46 0xb783b753875385b9b3a9a9b895b8b7a8a387b5738573ba81b781b7a8b19885a48793b1939873957391738173a9409740b39884a7879384939873a0739073547140319840974084a787a3849375a18571a471a3715371437175317031) = box27686_10_gram164_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb783b753875385b9b3a9a9b895b8b7a8a387b5738573ba81b781b7a8b19885a48793b1939873957391738173a9409740b39884a7879384939873a0739073547140319840974084a787a3849375a18571a471a3715371437175317031 box27686_10_gram164_run0_eq (box27686_10_gram164_run32_eq)

def box27686_10_gram164 : Tree 12 := .close 46 0xb783b753875385b9b3a9a9b895b8b7a8a387b5738573ba81b781b7a8b19885a48793b1939873957391738173a9409740b39884a7879384939873a0739073547140319840974084a787a3849375a18571a471a3715371437175317031
private theorem box27686_10_gram164_checked : box27686_10_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram163_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram164_run (by decide +kernel)

private def box27686_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram163_right.bind (run row27686Orientation.signs 22 0xb193b7838173b7a8b398879398739173974087a39073a34140313270984097408073a4718471a37143717031))).map Grid.toRows)
private def box27686_10_gram165_run0 : Option (Grid 12) := box27686_10_gram165_run0Rows.map Grid.ofRows
private theorem box27686_10_gram165_run0_eq : (box27686_10_gram163_right.bind (run row27686Orientation.signs 22 0xb193b7838173b7a8b398879398739173974087a39073a34140313270984097408073a4718471a37143717031)) = box27686_10_gram165_run0 := by decide +kernel

private theorem box27686_10_gram165_run : box27686_10_gram163_right.bind (run row27686Orientation.signs 22 0xb193b7838173b7a8b398879398739173974087a39073a34140313270984097408073a4718471a37143717031) = box27686_10_gram165_run0 :=
  box27686_10_gram165_run0_eq

private def box27686_10_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram165_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram165_left : Option (Grid 12) := box27686_10_gram165_leftRows.map Grid.ofRows
private theorem box27686_10_gram165_left_eq : splitChild? row27686Orientation.signs box27686_10_gram165_run0 0 0 1 10 (147433459880093) false = box27686_10_gram165_left := by decide +kernel

private def box27686_10_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram165_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram165_right : Option (Grid 12) := box27686_10_gram165_rightRows.map Grid.ofRows
private theorem box27686_10_gram165_right_eq : splitChild? row27686Orientation.signs box27686_10_gram165_run0 0 0 1 10 (147433459880093) true = box27686_10_gram165_right := by decide +kernel

private def box27686_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram165_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371))).map Grid.toRows)
private def box27686_10_gram166_run0 : Option (Grid 12) := box27686_10_gram166_run0Rows.map Grid.ofRows
private theorem box27686_10_gram166_run0_eq : (box27686_10_gram165_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371)) = box27686_10_gram166_run0 := by decide +kernel

private theorem box27686_10_gram166_run : box27686_10_gram165_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371) = box27686_10_gram166_run0 :=
  box27686_10_gram166_run0_eq

def box27686_10_gram166 : Tree 12 := .close 5 0xa094a983a073a471a371
private theorem box27686_10_gram166_checked : box27686_10_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram165_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram166_run (by decide +kernel)

private def box27686_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram165_right.bind (run row27686Orientation.signs 23 0xb753b732b3a9b7a8b265a983b5735273ba325371a341a940b7a8b265b573a273527375a1ba81a471a051a341a041))).map Grid.toRows)
private def box27686_10_gram167_run0 : Option (Grid 12) := box27686_10_gram167_run0Rows.map Grid.ofRows
private theorem box27686_10_gram167_run0_eq : (box27686_10_gram165_right.bind (run row27686Orientation.signs 23 0xb753b732b3a9b7a8b265a983b5735273ba325371a341a940b7a8b265b573a273527375a1ba81a471a051a341a041)) = box27686_10_gram167_run0 := by decide +kernel

private theorem box27686_10_gram167_run : box27686_10_gram165_right.bind (run row27686Orientation.signs 23 0xb753b732b3a9b7a8b265a983b5735273ba325371a341a940b7a8b265b573a273527375a1ba81a471a051a341a041) = box27686_10_gram167_run0 :=
  box27686_10_gram167_run0_eq

def box27686_10_gram167 : Tree 12 := .close 23 0xb753b732b3a9b7a8b265a983b5735273ba325371a341a940b7a8b265b573a273527375a1ba81a471a051a341a041
private theorem box27686_10_gram167_checked : box27686_10_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram165_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram167_run (by decide +kernel)

def box27686_10_gram165 : Tree 12 := .split 22 0xb193b7838173b7a8b398879398739173974087a39073a34140313270984097408073a4718471a37143717031 1 10 (147433459880093) box27686_10_gram166 box27686_10_gram167
private theorem box27686_10_gram165_checked : box27686_10_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram163_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram165_run box27686_10_gram165_left_eq box27686_10_gram165_right_eq box27686_10_gram166_checked box27686_10_gram167_checked

def box27686_10_gram163 : Tree 12 := .split 15 0x8793984084a78793984084a78793849380739871974087a3917390737031 1 7 (-124078931581475) box27686_10_gram164 box27686_10_gram165
private theorem box27686_10_gram163_checked : box27686_10_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram159_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram163_run box27686_10_gram163_left_eq box27686_10_gram163_right_eq box27686_10_gram164_checked box27686_10_gram165_checked

def box27686_10_gram159 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (1451272805532) box27686_10_gram160 box27686_10_gram163
private theorem box27686_10_gram159_checked : box27686_10_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram153_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram159_run box27686_10_gram159_left_eq box27686_10_gram159_right_eq box27686_10_gram160_checked box27686_10_gram163_checked

def box27686_10_gram153 : Tree 12 := .split 8 0x9740a941974195414031914343717031 1 10 (135756195730783) box27686_10_gram154 box27686_10_gram159
private theorem box27686_10_gram153_checked : box27686_10_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram143_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram153_run box27686_10_gram153_left_eq box27686_10_gram153_right_eq box27686_10_gram154_checked box27686_10_gram159_checked

def box27686_10_gram143 : Tree 12 := .split 0 0x0 1 7 (-135756195730785) box27686_10_gram144 box27686_10_gram153
theorem box27686_10_gram143_checked : box27686_10_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram125_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram143_run box27686_10_gram143_left_eq box27686_10_gram143_right_eq box27686_10_gram144_checked box27686_10_gram153_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
