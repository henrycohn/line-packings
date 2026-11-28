module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram233_right.bind (run row27686Orientation.signs 3 0x4351954154a1))).map Grid.toRows)
private def box27686_29_gram251_run0 : Option (Grid 12) := box27686_29_gram251_run0Rows.map Grid.ofRows
private theorem box27686_29_gram251_run0_eq : (box27686_29_gram233_right.bind (run row27686Orientation.signs 3 0x4351954154a1)) = box27686_29_gram251_run0 := by decide +kernel

private theorem box27686_29_gram251_run : box27686_29_gram233_right.bind (run row27686Orientation.signs 3 0x4351954154a1) = box27686_29_gram251_run0 :=
  box27686_29_gram251_run0_eq

private def box27686_29_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram251_run0 0 0 1 7 (-139518174666795) false).map Grid.toRows)
private def box27686_29_gram251_left : Option (Grid 12) := box27686_29_gram251_leftRows.map Grid.ofRows
private theorem box27686_29_gram251_left_eq : splitChild? row27686Orientation.signs box27686_29_gram251_run0 0 0 1 7 (-139518174666795) false = box27686_29_gram251_left := by decide +kernel

private def box27686_29_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram251_run0 0 0 1 7 (-139518174666795) true).map Grid.toRows)
private def box27686_29_gram251_right : Option (Grid 12) := box27686_29_gram251_rightRows.map Grid.ofRows
private theorem box27686_29_gram251_right_eq : splitChild? row27686Orientation.signs box27686_29_gram251_run0 0 0 1 7 (-139518174666795) true = box27686_29_gram251_right := by decide +kernel

private def box27686_29_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram251_left.bind (run row27686Orientation.signs 7 0x87a3a341403175a1a47143717531))).map Grid.toRows)
private def box27686_29_gram252_run0 : Option (Grid 12) := box27686_29_gram252_run0Rows.map Grid.ofRows
private theorem box27686_29_gram252_run0_eq : (box27686_29_gram251_left.bind (run row27686Orientation.signs 7 0x87a3a341403175a1a47143717531)) = box27686_29_gram252_run0 := by decide +kernel

private theorem box27686_29_gram252_run : box27686_29_gram251_left.bind (run row27686Orientation.signs 7 0x87a3a341403175a1a47143717531) = box27686_29_gram252_run0 :=
  box27686_29_gram252_run0_eq

private def box27686_29_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram252_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
private def box27686_29_gram252_left : Option (Grid 12) := box27686_29_gram252_leftRows.map Grid.ofRows
private theorem box27686_29_gram252_left_eq : splitChild? row27686Orientation.signs box27686_29_gram252_run0 0 0 3 7 (9634827184666) false = box27686_29_gram252_left := by decide +kernel

private def box27686_29_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram252_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
private def box27686_29_gram252_right : Option (Grid 12) := box27686_29_gram252_rightRows.map Grid.ofRows
private theorem box27686_29_gram252_right_eq : splitChild? row27686Orientation.signs box27686_29_gram252_run0 0 0 3 7 (9634827184666) true = box27686_29_gram252_right := by decide +kernel

private def box27686_29_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram252_left.bind (run row27686Orientation.signs 16 0xb39898739173907397408793907340319870974087a380735073537143717031))).map Grid.toRows)
private def box27686_29_gram253_run0 : Option (Grid 12) := box27686_29_gram253_run0Rows.map Grid.ofRows
private theorem box27686_29_gram253_run0_eq : (box27686_29_gram252_left.bind (run row27686Orientation.signs 16 0xb39898739173907397408793907340319870974087a380735073537143717031)) = box27686_29_gram253_run0 := by decide +kernel

private theorem box27686_29_gram253_run : box27686_29_gram252_left.bind (run row27686Orientation.signs 16 0xb39898739173907397408793907340319870974087a380735073537143717031) = box27686_29_gram253_run0 :=
  box27686_29_gram253_run0_eq

private def box27686_29_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram253_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram253_left : Option (Grid 12) := box27686_29_gram253_leftRows.map Grid.ofRows
private theorem box27686_29_gram253_left_eq : splitChild? row27686Orientation.signs box27686_29_gram253_run0 0 0 1 10 (153078703905422) false = box27686_29_gram253_left := by decide +kernel

private def box27686_29_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram253_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram253_right : Option (Grid 12) := box27686_29_gram253_rightRows.map Grid.ofRows
private theorem box27686_29_gram253_right_eq : splitChild? row27686Orientation.signs box27686_29_gram253_run0 0 0 1 10 (153078703905422) true = box27686_29_gram253_right := by decide +kernel

private def box27686_29_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram253_left.bind (run row27686Orientation.signs 7 0xb3989873974087a3a341a471a051))).map Grid.toRows)
private def box27686_29_gram254_run0 : Option (Grid 12) := box27686_29_gram254_run0Rows.map Grid.ofRows
private theorem box27686_29_gram254_run0_eq : (box27686_29_gram253_left.bind (run row27686Orientation.signs 7 0xb3989873974087a3a341a471a051)) = box27686_29_gram254_run0 := by decide +kernel

private theorem box27686_29_gram254_run : box27686_29_gram253_left.bind (run row27686Orientation.signs 7 0xb3989873974087a3a341a471a051) = box27686_29_gram254_run0 :=
  box27686_29_gram254_run0_eq

private def box27686_29_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram254_run0 0 0 1 7 (-149613125398606) false).map Grid.toRows)
private def box27686_29_gram254_left : Option (Grid 12) := box27686_29_gram254_leftRows.map Grid.ofRows
private theorem box27686_29_gram254_left_eq : splitChild? row27686Orientation.signs box27686_29_gram254_run0 0 0 1 7 (-149613125398606) false = box27686_29_gram254_left := by decide +kernel

private def box27686_29_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram254_run0 0 0 1 7 (-149613125398606) true).map Grid.toRows)
private def box27686_29_gram254_right : Option (Grid 12) := box27686_29_gram254_rightRows.map Grid.ofRows
private theorem box27686_29_gram254_right_eq : splitChild? row27686Orientation.signs box27686_29_gram254_run0 0 0 1 7 (-149613125398606) true = box27686_29_gram254_right := by decide +kernel

private def box27686_29_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram254_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_29_gram255_run0 : Option (Grid 12) := box27686_29_gram255_run0Rows.map Grid.ofRows
private theorem box27686_29_gram255_run0_eq : (box27686_29_gram254_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_29_gram255_run0 := by decide +kernel

private theorem box27686_29_gram255_run : box27686_29_gram254_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_29_gram255_run0 :=
  box27686_29_gram255_run0_eq

def box27686_29_gram255 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_29_gram255_checked : box27686_29_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram254_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram255_run (by decide +kernel)

private def box27686_29_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram254_right.bind (run row27686Orientation.signs 22 0x431040a9a9b89873a0739073ba814031a9409740b19887a3b1938193a9839173907340a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram256_run0 : Option (Grid 12) := box27686_29_gram256_run0Rows.map Grid.ofRows
private theorem box27686_29_gram256_run0_eq : (box27686_29_gram254_right.bind (run row27686Orientation.signs 22 0x431040a9a9b89873a0739073ba814031a9409740b19887a3b1938193a9839173907340a1a471a37143717031)) = box27686_29_gram256_run0 := by decide +kernel

private theorem box27686_29_gram256_run : box27686_29_gram254_right.bind (run row27686Orientation.signs 22 0x431040a9a9b89873a0739073ba814031a9409740b19887a3b1938193a9839173907340a1a471a37143717031) = box27686_29_gram256_run0 :=
  box27686_29_gram256_run0_eq

def box27686_29_gram256 : Tree 12 := .close 22 0x431040a9a9b89873a0739073ba814031a9409740b19887a3b1938193a9839173907340a1a471a37143717031
private theorem box27686_29_gram256_checked : box27686_29_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram254_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram256_run (by decide +kernel)

def box27686_29_gram254 : Tree 12 := .split 7 0xb3989873974087a3a341a471a051 1 7 (-149613125398606) box27686_29_gram255 box27686_29_gram256
private theorem box27686_29_gram254_checked : box27686_29_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram253_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram254_run box27686_29_gram254_left_eq box27686_29_gram254_right_eq box27686_29_gram255_checked box27686_29_gram256_checked

private def box27686_29_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram253_right.bind (run row27686Orientation.signs 32 0xa1757194a17497a375a39173a34197a0a490a9b89873ba81b19891a587a3b193819398739573a0735371a341a940974091a587a3a9839573a07375a140a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram257_run0 : Option (Grid 12) := box27686_29_gram257_run0Rows.map Grid.ofRows
private theorem box27686_29_gram257_run0_eq : (box27686_29_gram253_right.bind (run row27686Orientation.signs 32 0xa1757194a17497a375a39173a34197a0a490a9b89873ba81b19891a587a3b193819398739573a0735371a341a940974091a587a3a9839573a07375a140a1a471a051a341)) = box27686_29_gram257_run0 := by decide +kernel

private def box27686_29_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram257_run0.bind (run row27686Orientation.signs 2 0xa1757194))).map Grid.toRows)
private def box27686_29_gram257_run32 : Option (Grid 12) := box27686_29_gram257_run32Rows.map Grid.ofRows
private theorem box27686_29_gram257_run32_eq : (box27686_29_gram257_run0.bind (run row27686Orientation.signs 2 0xa1757194)) = box27686_29_gram257_run32 := by decide +kernel

private theorem box27686_29_gram257_run : box27686_29_gram253_right.bind (run row27686Orientation.signs 34 0xa1757194a17497a375a39173a34197a0a490a9b89873ba81b19891a587a3b193819398739573a0735371a341a940974091a587a3a9839573a07375a140a1a471a051a341) = box27686_29_gram257_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa1757194a17497a375a39173a34197a0a490a9b89873ba81b19891a587a3b193819398739573a0735371a341a940974091a587a3a9839573a07375a140a1a471a051a341 box27686_29_gram257_run0_eq (box27686_29_gram257_run32_eq)

def box27686_29_gram257 : Tree 12 := .close 34 0xa1757194a17497a375a39173a34197a0a490a9b89873ba81b19891a587a3b193819398739573a0735371a341a940974091a587a3a9839573a07375a140a1a471a051a341
private theorem box27686_29_gram257_checked : box27686_29_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram253_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram257_run (by decide +kernel)

def box27686_29_gram253 : Tree 12 := .split 16 0xb39898739173907397408793907340319870974087a380735073537143717031 1 10 (153078703905422) box27686_29_gram254 box27686_29_gram257
private theorem box27686_29_gram253_checked : box27686_29_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram252_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram253_run box27686_29_gram253_left_eq box27686_29_gram253_right_eq box27686_29_gram254_checked box27686_29_gram257_checked

private def box27686_29_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram252_right.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_29_gram258_run0 : Option (Grid 12) := box27686_29_gram258_run0Rows.map Grid.ofRows
private theorem box27686_29_gram258_run0_eq : (box27686_29_gram252_right.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_29_gram258_run0 := by decide +kernel

private theorem box27686_29_gram258_run : box27686_29_gram252_right.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_29_gram258_run0 :=
  box27686_29_gram258_run0_eq

def box27686_29_gram258 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_29_gram258_checked : box27686_29_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram258_run (by decide +kernel)

def box27686_29_gram252 : Tree 12 := .split 7 0x87a3a341403175a1a47143717531 3 7 (9634827184666) box27686_29_gram253 box27686_29_gram258
private theorem box27686_29_gram252_checked : box27686_29_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram251_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram252_run box27686_29_gram252_left_eq box27686_29_gram252_right_eq box27686_29_gram253_checked box27686_29_gram258_checked

private def box27686_29_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram251_right.bind (run row27686Orientation.signs 5 0xa34175a1a47143719741))).map Grid.toRows)
private def box27686_29_gram259_run0 : Option (Grid 12) := box27686_29_gram259_run0Rows.map Grid.ofRows
private theorem box27686_29_gram259_run0_eq : (box27686_29_gram251_right.bind (run row27686Orientation.signs 5 0xa34175a1a47143719741)) = box27686_29_gram259_run0 := by decide +kernel

private theorem box27686_29_gram259_run : box27686_29_gram251_right.bind (run row27686Orientation.signs 5 0xa34175a1a47143719741) = box27686_29_gram259_run0 :=
  box27686_29_gram259_run0_eq

private def box27686_29_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram259_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
private def box27686_29_gram259_left : Option (Grid 12) := box27686_29_gram259_leftRows.map Grid.ofRows
private theorem box27686_29_gram259_left_eq : splitChild? row27686Orientation.signs box27686_29_gram259_run0 0 0 3 7 (9634827184666) false = box27686_29_gram259_left := by decide +kernel

private def box27686_29_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram259_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
private def box27686_29_gram259_right : Option (Grid 12) := box27686_29_gram259_rightRows.map Grid.ofRows
private theorem box27686_29_gram259_right_eq : splitChild? row27686Orientation.signs box27686_29_gram259_run0 0 0 3 7 (9634827184666) true = box27686_29_gram259_right := by decide +kernel

private def box27686_29_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram259_left.bind (run row27686Orientation.signs 16 0x87938073987097408793907398709740907380734031974087a3507343717031))).map Grid.toRows)
private def box27686_29_gram260_run0 : Option (Grid 12) := box27686_29_gram260_run0Rows.map Grid.ofRows
private theorem box27686_29_gram260_run0_eq : (box27686_29_gram259_left.bind (run row27686Orientation.signs 16 0x87938073987097408793907398709740907380734031974087a3507343717031)) = box27686_29_gram260_run0 := by decide +kernel

private theorem box27686_29_gram260_run : box27686_29_gram259_left.bind (run row27686Orientation.signs 16 0x87938073987097408793907398709740907380734031974087a3507343717031) = box27686_29_gram260_run0 :=
  box27686_29_gram260_run0_eq

private def box27686_29_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram260_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram260_left : Option (Grid 12) := box27686_29_gram260_leftRows.map Grid.ofRows
private theorem box27686_29_gram260_left_eq : splitChild? row27686Orientation.signs box27686_29_gram260_run0 0 0 1 10 (153078703905422) false = box27686_29_gram260_left := by decide +kernel

private def box27686_29_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram260_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram260_right : Option (Grid 12) := box27686_29_gram260_rightRows.map Grid.ofRows
private theorem box27686_29_gram260_right_eq : splitChild? row27686Orientation.signs box27686_29_gram260_run0 0 0 1 10 (153078703905422) true = box27686_29_gram260_right := by decide +kernel

private def box27686_29_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram260_left.bind (run row27686Orientation.signs 20 0x98408793849398408073847184a787a38793a341984084a787a3879384938073a471a051a3419870))).map Grid.toRows)
private def box27686_29_gram261_run0 : Option (Grid 12) := box27686_29_gram261_run0Rows.map Grid.ofRows
private theorem box27686_29_gram261_run0_eq : (box27686_29_gram260_left.bind (run row27686Orientation.signs 20 0x98408793849398408073847184a787a38793a341984084a787a3879384938073a471a051a3419870)) = box27686_29_gram261_run0 := by decide +kernel

private theorem box27686_29_gram261_run : box27686_29_gram260_left.bind (run row27686Orientation.signs 20 0x98408793849398408073847184a787a38793a341984084a787a3879384938073a471a051a3419870) = box27686_29_gram261_run0 :=
  box27686_29_gram261_run0_eq

private def box27686_29_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram261_run0 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram261_left : Option (Grid 12) := box27686_29_gram261_leftRows.map Grid.ofRows
private theorem box27686_29_gram261_left_eq : splitChild? row27686Orientation.signs box27686_29_gram261_run0 0 0 1 7 (-129423223934984) false = box27686_29_gram261_left := by decide +kernel

private def box27686_29_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram261_run0 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram261_right : Option (Grid 12) := box27686_29_gram261_rightRows.map Grid.ofRows
private theorem box27686_29_gram261_right_eq : splitChild? row27686Orientation.signs box27686_29_gram261_run0 0 0 1 7 (-129423223934984) true = box27686_29_gram261_right := by decide +kernel

private def box27686_29_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram261_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba81b781a940b1988793b19381939873917390739740b39887a3987352739073a341a04140313270974075a1a47143717031))).map Grid.toRows)
private def box27686_29_gram262_run0 : Option (Grid 12) := box27686_29_gram262_run0Rows.map Grid.ofRows
private theorem box27686_29_gram262_run0_eq : (box27686_29_gram261_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba81b781a940b1988793b19381939873917390739740b39887a3987352739073a341a04140313270974075a1a47143717031)) = box27686_29_gram262_run0 := by decide +kernel

private def box27686_29_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram262_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_29_gram262_run32 : Option (Grid 12) := box27686_29_gram262_run32Rows.map Grid.ofRows
private theorem box27686_29_gram262_run32_eq : (box27686_29_gram262_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_29_gram262_run32 := by decide +kernel

private theorem box27686_29_gram262_run : box27686_29_gram261_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b753b3a9a9b8b7a8ba81b781a940b1988793b19381939873917390739740b39887a3987352739073a341a04140313270974075a1a47143717031) = box27686_29_gram262_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b753b3a9a9b8b7a8ba81b781a940b1988793b19381939873917390739740b39887a3987352739073a341a04140313270974075a1a47143717031 box27686_29_gram262_run0_eq (box27686_29_gram262_run32_eq)

def box27686_29_gram262 : Tree 12 := .close 33 0x52b6b265b573b273b753b3a9a9b8b7a8ba81b781a940b1988793b19381939873917390739740b39887a3987352739073a341a04140313270974075a1a47143717031
private theorem box27686_29_gram262_checked : box27686_29_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram262_run (by decide +kernel)

private def box27686_29_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram261_right.bind (run row27686Orientation.signs 10 0xb3989873974087a3a341403175a1a47143717031))).map Grid.toRows)
private def box27686_29_gram263_run0 : Option (Grid 12) := box27686_29_gram263_run0Rows.map Grid.ofRows
private theorem box27686_29_gram263_run0_eq : (box27686_29_gram261_right.bind (run row27686Orientation.signs 10 0xb3989873974087a3a341403175a1a47143717031)) = box27686_29_gram263_run0 := by decide +kernel

private theorem box27686_29_gram263_run : box27686_29_gram261_right.bind (run row27686Orientation.signs 10 0xb3989873974087a3a341403175a1a47143717031) = box27686_29_gram263_run0 :=
  box27686_29_gram263_run0_eq

private def box27686_29_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram263_run0 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram263_left : Option (Grid 12) := box27686_29_gram263_leftRows.map Grid.ofRows
private theorem box27686_29_gram263_left_eq : splitChild? row27686Orientation.signs box27686_29_gram263_run0 0 0 3 7 (3761456756494) false = box27686_29_gram263_left := by decide +kernel

private def box27686_29_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram263_run0 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram263_right : Option (Grid 12) := box27686_29_gram263_rightRows.map Grid.ofRows
private theorem box27686_29_gram263_right_eq : splitChild? row27686Orientation.signs box27686_29_gram263_run0 0 0 3 7 (3761456756494) true = box27686_29_gram263_right := by decide +kernel

private def box27686_29_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram263_left.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b3a9a9b8b7a887a3879398735273ba81a3413270a9409740b198b19398739173a073907343717031))).map Grid.toRows)
private def box27686_29_gram264_run0 : Option (Grid 12) := box27686_29_gram264_run0Rows.map Grid.ofRows
private theorem box27686_29_gram264_run0_eq : (box27686_29_gram263_left.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b3a9a9b8b7a887a3879398735273ba81a3413270a9409740b198b19398739173a073907343717031)) = box27686_29_gram264_run0 := by decide +kernel

private theorem box27686_29_gram264_run : box27686_29_gram263_left.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b3a9a9b8b7a887a3879398735273ba81a3413270a9409740b198b19398739173a073907343717031) = box27686_29_gram264_run0 :=
  box27686_29_gram264_run0_eq

def box27686_29_gram264 : Tree 12 := .close 25 0x52b6b265b573b273b781b3a9a9b8b7a887a3879398735273ba81a3413270a9409740b198b19398739173a073907343717031
private theorem box27686_29_gram264_checked : box27686_29_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram264_run (by decide +kernel)

private def box27686_29_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram263_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8b19887a3879352738173ba81a3413270a9409740b1988793b19398739173a0739073537143717031))).map Grid.toRows)
private def box27686_29_gram265_run0 : Option (Grid 12) := box27686_29_gram265_run0Rows.map Grid.ofRows
private theorem box27686_29_gram265_run0_eq : (box27686_29_gram263_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8b19887a3879352738173ba81a3413270a9409740b1988793b19398739173a0739073537143717031)) = box27686_29_gram265_run0 := by decide +kernel

private theorem box27686_29_gram265_run : box27686_29_gram263_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8b19887a3879352738173ba81a3413270a9409740b1988793b19398739173a0739073537143717031) = box27686_29_gram265_run0 :=
  box27686_29_gram265_run0_eq

def box27686_29_gram265 : Tree 12 := .close 28 0x52b6b265b573b273b781b3a9a9b8b7a8b19887a3879352738173ba81a3413270a9409740b1988793b19398739173a0739073537143717031
private theorem box27686_29_gram265_checked : box27686_29_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram263_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram265_run (by decide +kernel)

def box27686_29_gram263 : Tree 12 := .split 10 0xb3989873974087a3a341403175a1a47143717031 3 7 (3761456756494) box27686_29_gram264 box27686_29_gram265
private theorem box27686_29_gram263_checked : box27686_29_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram263_run box27686_29_gram263_left_eq box27686_29_gram263_right_eq box27686_29_gram264_checked box27686_29_gram265_checked

def box27686_29_gram261 : Tree 12 := .split 20 0x98408793849398408073847184a787a38793a341984084a787a3879384938073a471a051a3419870 1 7 (-129423223934984) box27686_29_gram262 box27686_29_gram263
private theorem box27686_29_gram261_checked : box27686_29_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram260_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram261_run box27686_29_gram261_left_eq box27686_29_gram261_right_eq box27686_29_gram262_checked box27686_29_gram263_checked

private def box27686_29_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram260_right.bind (run row27686Orientation.signs 9 0x984084938073847184a787a3a341a471a051))).map Grid.toRows)
private def box27686_29_gram266_run0 : Option (Grid 12) := box27686_29_gram266_run0Rows.map Grid.ofRows
private theorem box27686_29_gram266_run0_eq : (box27686_29_gram260_right.bind (run row27686Orientation.signs 9 0x984084938073847184a787a3a341a471a051)) = box27686_29_gram266_run0 := by decide +kernel

private theorem box27686_29_gram266_run : box27686_29_gram260_right.bind (run row27686Orientation.signs 9 0x984084938073847184a787a3a341a471a051) = box27686_29_gram266_run0 :=
  box27686_29_gram266_run0_eq

private def box27686_29_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram266_run0 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram266_left : Option (Grid 12) := box27686_29_gram266_leftRows.map Grid.ofRows
private theorem box27686_29_gram266_left_eq : splitChild? row27686Orientation.signs box27686_29_gram266_run0 0 0 1 7 (-129423223934984) false = box27686_29_gram266_left := by decide +kernel

private def box27686_29_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram266_run0 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram266_right : Option (Grid 12) := box27686_29_gram266_rightRows.map Grid.ofRows
private theorem box27686_29_gram266_right_eq : splitChild? row27686Orientation.signs box27686_29_gram266_run0 0 0 1 7 (-129423223934984) true = box27686_29_gram266_right := by decide +kernel

private def box27686_29_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram266_left.bind (run row27686Orientation.signs 32 0xa17575b475b3b793b493b573b753b45354a1a490b3a9a9b8b7a8b375b7839873ba81a9409740b3a9b7a8b398b1988793b1938193ba83987391739073a9409740b398a9839873a0739073a3414031974075a1a471437175317031))).map Grid.toRows)
private def box27686_29_gram267_run0 : Option (Grid 12) := box27686_29_gram267_run0Rows.map Grid.ofRows
private theorem box27686_29_gram267_run0_eq : (box27686_29_gram266_left.bind (run row27686Orientation.signs 32 0xa17575b475b3b793b493b573b753b45354a1a490b3a9a9b8b7a8b375b7839873ba81a9409740b3a9b7a8b398b1988793b1938193ba83987391739073a9409740b398a9839873a0739073a3414031974075a1a471437175317031)) = box27686_29_gram267_run0 := by decide +kernel

private def box27686_29_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram267_run0.bind (run row27686Orientation.signs 13 0xa17575b475b3b793b493b573b753b45354a1a490b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_29_gram267_run32 : Option (Grid 12) := box27686_29_gram267_run32Rows.map Grid.ofRows
private theorem box27686_29_gram267_run32_eq : (box27686_29_gram267_run0.bind (run row27686Orientation.signs 13 0xa17575b475b3b793b493b573b753b45354a1a490b3a9a9b8b7a8)) = box27686_29_gram267_run32 := by decide +kernel

private theorem box27686_29_gram267_run : box27686_29_gram266_left.bind (run row27686Orientation.signs 45 0xa17575b475b3b793b493b573b753b45354a1a490b3a9a9b8b7a8b375b7839873ba81a9409740b3a9b7a8b398b1988793b1938193ba83987391739073a9409740b398a9839873a0739073a3414031974075a1a471437175317031) = box27686_29_gram267_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa17575b475b3b793b493b573b753b45354a1a490b3a9a9b8b7a8b375b7839873ba81a9409740b3a9b7a8b398b1988793b1938193ba83987391739073a9409740b398a9839873a0739073a3414031974075a1a471437175317031 box27686_29_gram267_run0_eq (box27686_29_gram267_run32_eq)

def box27686_29_gram267 : Tree 12 := .close 45 0xa17575b475b3b793b493b573b753b45354a1a490b3a9a9b8b7a8b375b7839873ba81a9409740b3a9b7a8b398b1988793b1938193ba83987391739073a9409740b398a9839873a0739073a3414031974075a1a471437175317031
private theorem box27686_29_gram267_checked : box27686_29_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram266_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram267_run (by decide +kernel)

private def box27686_29_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram266_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753537252b6b265b783b573b2735273b781b3a9a9b8b7a8b1988173ba81a940b198b193b3988793987391739073a0515031974087a381a390735371a34140313270974075a1a47143717031))).map Grid.toRows)
private def box27686_29_gram268_run0 : Option (Grid 12) := box27686_29_gram268_run0Rows.map Grid.ofRows
private theorem box27686_29_gram268_run0_eq : (box27686_29_gram266_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753537252b6b265b783b573b2735273b781b3a9a9b8b7a8b1988173ba81a940b198b193b3988793987391739073a0515031974087a381a390735371a34140313270974075a1a47143717031)) = box27686_29_gram268_run0 := by decide +kernel

private def box27686_29_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram268_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753537252b6b265b783b573))).map Grid.toRows)
private def box27686_29_gram268_run32 : Option (Grid 12) := box27686_29_gram268_run32Rows.map Grid.ofRows
private theorem box27686_29_gram268_run32_eq : (box27686_29_gram268_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753537252b6b265b783b573)) = box27686_29_gram268_run32 := by decide +kernel

private theorem box27686_29_gram268_run : box27686_29_gram266_right.bind (run row27686Orientation.signs 41 0xb265b573b273b753537252b6b265b783b573b2735273b781b3a9a9b8b7a8b1988173ba81a940b198b193b3988793987391739073a0515031974087a381a390735371a34140313270974075a1a47143717031) = box27686_29_gram268_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb265b573b273b753537252b6b265b783b573b2735273b781b3a9a9b8b7a8b1988173ba81a940b198b193b3988793987391739073a0515031974087a381a390735371a34140313270974075a1a47143717031 box27686_29_gram268_run0_eq (box27686_29_gram268_run32_eq)

def box27686_29_gram268 : Tree 12 := .close 41 0xb265b573b273b753537252b6b265b783b573b2735273b781b3a9a9b8b7a8b1988173ba81a940b198b193b3988793987391739073a0515031974087a381a390735371a34140313270974075a1a47143717031
private theorem box27686_29_gram268_checked : box27686_29_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram266_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram268_run (by decide +kernel)

def box27686_29_gram266 : Tree 12 := .split 9 0x984084938073847184a787a3a341a471a051 1 7 (-129423223934984) box27686_29_gram267 box27686_29_gram268
private theorem box27686_29_gram266_checked : box27686_29_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram260_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram266_run box27686_29_gram266_left_eq box27686_29_gram266_right_eq box27686_29_gram267_checked box27686_29_gram268_checked

def box27686_29_gram260 : Tree 12 := .split 16 0x87938073987097408793907398709740907380734031974087a3507343717031 1 10 (153078703905422) box27686_29_gram261 box27686_29_gram266
private theorem box27686_29_gram260_checked : box27686_29_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram259_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram260_run box27686_29_gram260_left_eq box27686_29_gram260_right_eq box27686_29_gram261_checked box27686_29_gram266_checked

private def box27686_29_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram259_right.bind (run row27686Orientation.signs 21 0x984084a7879384939840974084a787938493907380739870974087a38073a341403187a3507343717031))).map Grid.toRows)
private def box27686_29_gram269_run0 : Option (Grid 12) := box27686_29_gram269_run0Rows.map Grid.ofRows
private theorem box27686_29_gram269_run0_eq : (box27686_29_gram259_right.bind (run row27686Orientation.signs 21 0x984084a7879384939840974084a787938493907380739870974087a38073a341403187a3507343717031)) = box27686_29_gram269_run0 := by decide +kernel

private theorem box27686_29_gram269_run : box27686_29_gram259_right.bind (run row27686Orientation.signs 21 0x984084a7879384939840974084a787938493907380739870974087a38073a341403187a3507343717031) = box27686_29_gram269_run0 :=
  box27686_29_gram269_run0_eq

private def box27686_29_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram269_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram269_left : Option (Grid 12) := box27686_29_gram269_leftRows.map Grid.ofRows
private theorem box27686_29_gram269_left_eq : splitChild? row27686Orientation.signs box27686_29_gram269_run0 0 0 1 10 (153078703905422) false = box27686_29_gram269_left := by decide +kernel

private def box27686_29_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram269_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram269_right : Option (Grid 12) := box27686_29_gram269_rightRows.map Grid.ofRows
private theorem box27686_29_gram269_right_eq : splitChild? row27686Orientation.signs box27686_29_gram269_run0 0 0 1 10 (153078703905422) true = box27686_29_gram269_right := by decide +kernel

private def box27686_29_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram269_left.bind (run row27686Orientation.signs 6 0x879387a3a983a341a471a051))).map Grid.toRows)
private def box27686_29_gram270_run0 : Option (Grid 12) := box27686_29_gram270_run0Rows.map Grid.ofRows
private theorem box27686_29_gram270_run0_eq : (box27686_29_gram269_left.bind (run row27686Orientation.signs 6 0x879387a3a983a341a471a051)) = box27686_29_gram270_run0 := by decide +kernel

private theorem box27686_29_gram270_run : box27686_29_gram269_left.bind (run row27686Orientation.signs 6 0x879387a3a983a341a471a051) = box27686_29_gram270_run0 :=
  box27686_29_gram270_run0_eq

private def box27686_29_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram270_run0 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram270_left : Option (Grid 12) := box27686_29_gram270_leftRows.map Grid.ofRows
private theorem box27686_29_gram270_left_eq : splitChild? row27686Orientation.signs box27686_29_gram270_run0 0 0 1 7 (-129423223934984) false = box27686_29_gram270_left := by decide +kernel

private def box27686_29_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram270_run0 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram270_right : Option (Grid 12) := box27686_29_gram270_rightRows.map Grid.ofRows
private theorem box27686_29_gram270_right_eq : splitChild? row27686Orientation.signs box27686_29_gram270_run0 0 0 1 7 (-129423223934984) true = box27686_29_gram270_right := by decide +kernel

private def box27686_29_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram270_left.bind (run row27686Orientation.signs 32 0x97b5b79597a375a3a983b783b5739573b753b7815371a341a4909740b3a9b7a8b19891a587a375a38793ba83a983b183987395737051a3415031a490a9409740b3a9b3988193a98398739173a0739073a3414031a9409740a4715371437175317031))).map Grid.toRows)
private def box27686_29_gram271_run0 : Option (Grid 12) := box27686_29_gram271_run0Rows.map Grid.ofRows
private theorem box27686_29_gram271_run0_eq : (box27686_29_gram270_left.bind (run row27686Orientation.signs 32 0x97b5b79597a375a3a983b783b5739573b753b7815371a341a4909740b3a9b7a8b19891a587a375a38793ba83a983b183987395737051a3415031a490a9409740b3a9b3988193a98398739173a0739073a3414031a9409740a4715371437175317031)) = box27686_29_gram271_run0 := by decide +kernel

private def box27686_29_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram271_run0.bind (run row27686Orientation.signs 17 0x97b5b79597a375a3a983b783b5739573b753b7815371a341a4909740b3a9b7a8b198))).map Grid.toRows)
private def box27686_29_gram271_run32 : Option (Grid 12) := box27686_29_gram271_run32Rows.map Grid.ofRows
private theorem box27686_29_gram271_run32_eq : (box27686_29_gram271_run0.bind (run row27686Orientation.signs 17 0x97b5b79597a375a3a983b783b5739573b753b7815371a341a4909740b3a9b7a8b198)) = box27686_29_gram271_run32 := by decide +kernel

private theorem box27686_29_gram271_run : box27686_29_gram270_left.bind (run row27686Orientation.signs 49 0x97b5b79597a375a3a983b783b5739573b753b7815371a341a4909740b3a9b7a8b19891a587a375a38793ba83a983b183987395737051a3415031a490a9409740b3a9b3988193a98398739173a0739073a3414031a9409740a4715371437175317031) = box27686_29_gram271_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x97b5b79597a375a3a983b783b5739573b753b7815371a341a4909740b3a9b7a8b19891a587a375a38793ba83a983b183987395737051a3415031a490a9409740b3a9b3988193a98398739173a0739073a3414031a9409740a4715371437175317031 box27686_29_gram271_run0_eq (box27686_29_gram271_run32_eq)

def box27686_29_gram271 : Tree 12 := .close 49 0x97b5b79597a375a3a983b783b5739573b753b7815371a341a4909740b3a9b7a8b19891a587a375a38793ba83a983b183987395737051a3415031a490a9409740b3a9b3988193a98398739173a0739073a3414031a9409740a4715371437175317031
private theorem box27686_29_gram271_checked : box27686_29_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram270_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram271_run (by decide +kernel)

private def box27686_29_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram270_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9b7a88793ba83b783b573a940b3a9b7839073a9409740b398b79487a3a98398735273a07390735371a341403132709740907375a1a47143717031))).map Grid.toRows)
private def box27686_29_gram272_run0 : Option (Grid 12) := box27686_29_gram272_run0Rows.map Grid.ofRows
private theorem box27686_29_gram272_run0_eq : (box27686_29_gram270_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9b7a88793ba83b783b573a940b3a9b7839073a9409740b398b79487a3a98398735273a07390735371a341403132709740907375a1a47143717031)) = box27686_29_gram272_run0 := by decide +kernel

private def box27686_29_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram272_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573))).map Grid.toRows)
private def box27686_29_gram272_run32 : Option (Grid 12) := box27686_29_gram272_run32Rows.map Grid.ofRows
private theorem box27686_29_gram272_run32_eq : (box27686_29_gram272_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573)) = box27686_29_gram272_run32 := by decide +kernel

private theorem box27686_29_gram272_run : box27686_29_gram270_right.bind (run row27686Orientation.signs 35 0x52b6b265b573b273b753b3a9b7a88793ba83b783b573a940b3a9b7839073a9409740b398b79487a3a98398735273a07390735371a341403132709740907375a1a47143717031) = box27686_29_gram272_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b265b573b273b753b3a9b7a88793ba83b783b573a940b3a9b7839073a9409740b398b79487a3a98398735273a07390735371a341403132709740907375a1a47143717031 box27686_29_gram272_run0_eq (box27686_29_gram272_run32_eq)

def box27686_29_gram272 : Tree 12 := .close 35 0x52b6b265b573b273b753b3a9b7a88793ba83b783b573a940b3a9b7839073a9409740b398b79487a3a98398735273a07390735371a341403132709740907375a1a47143717031
private theorem box27686_29_gram272_checked : box27686_29_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram270_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram272_run (by decide +kernel)

def box27686_29_gram270 : Tree 12 := .split 6 0x879387a3a983a341a471a051 1 7 (-129423223934984) box27686_29_gram271 box27686_29_gram272
private theorem box27686_29_gram270_checked : box27686_29_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram269_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram270_run box27686_29_gram270_left_eq box27686_29_gram270_right_eq box27686_29_gram271_checked box27686_29_gram272_checked

private def box27686_29_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram269_right.bind (run row27686Orientation.signs 6 0x50735371a34175a1a471a051))).map Grid.toRows)
private def box27686_29_gram273_run0 : Option (Grid 12) := box27686_29_gram273_run0Rows.map Grid.ofRows
private theorem box27686_29_gram273_run0_eq : (box27686_29_gram269_right.bind (run row27686Orientation.signs 6 0x50735371a34175a1a471a051)) = box27686_29_gram273_run0 := by decide +kernel

private theorem box27686_29_gram273_run : box27686_29_gram269_right.bind (run row27686Orientation.signs 6 0x50735371a34175a1a471a051) = box27686_29_gram273_run0 :=
  box27686_29_gram273_run0_eq

private def box27686_29_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram273_run0 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram273_left : Option (Grid 12) := box27686_29_gram273_leftRows.map Grid.ofRows
private theorem box27686_29_gram273_left_eq : splitChild? row27686Orientation.signs box27686_29_gram273_run0 0 0 1 7 (-129423223934984) false = box27686_29_gram273_left := by decide +kernel

private def box27686_29_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram273_run0 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram273_right : Option (Grid 12) := box27686_29_gram273_rightRows.map Grid.ofRows
private theorem box27686_29_gram273_right_eq : splitChild? row27686Orientation.signs box27686_29_gram273_run0 0 0 1 7 (-129423223934984) true = box27686_29_gram273_right := by decide +kernel

private def box27686_29_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram273_left.bind (run row27686Orientation.signs 32 0xa194917497a3a493a983a97391737351a341a4909740a375437597a375a370a3a9839873a0739073547153717051a341543150314031a9409740a37575a3a0739073a47153714371705175317031))).map Grid.toRows)
private def box27686_29_gram274_run0 : Option (Grid 12) := box27686_29_gram274_run0Rows.map Grid.ofRows
private theorem box27686_29_gram274_run0_eq : (box27686_29_gram273_left.bind (run row27686Orientation.signs 32 0xa194917497a3a493a983a97391737351a341a4909740a375437597a375a370a3a9839873a0739073547153717051a341543150314031a9409740a37575a3a0739073a47153714371705175317031)) = box27686_29_gram274_run0 := by decide +kernel

private def box27686_29_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram274_run0.bind (run row27686Orientation.signs 7 0xa194917497a3a493a983a9739173))).map Grid.toRows)
private def box27686_29_gram274_run32 : Option (Grid 12) := box27686_29_gram274_run32Rows.map Grid.ofRows
private theorem box27686_29_gram274_run32_eq : (box27686_29_gram274_run0.bind (run row27686Orientation.signs 7 0xa194917497a3a493a983a9739173)) = box27686_29_gram274_run32 := by decide +kernel

private theorem box27686_29_gram274_run : box27686_29_gram273_left.bind (run row27686Orientation.signs 39 0xa194917497a3a493a983a97391737351a341a4909740a375437597a375a370a3a9839873a0739073547153717051a341543150314031a9409740a37575a3a0739073a47153714371705175317031) = box27686_29_gram274_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa194917497a3a493a983a97391737351a341a4909740a375437597a375a370a3a9839873a0739073547153717051a341543150314031a9409740a37575a3a0739073a47153714371705175317031 box27686_29_gram274_run0_eq (box27686_29_gram274_run32_eq)

def box27686_29_gram274 : Tree 12 := .close 39 0xa194917497a3a493a983a97391737351a341a4909740a375437597a375a370a3a9839873a0739073547153717051a341543150314031a9409740a37575a3a0739073a47153714371705175317031
private theorem box27686_29_gram274_checked : box27686_29_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram273_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram274_run (by decide +kernel)

private def box27686_29_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram273_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7535371b3a9a9b8b7a875a3b573ba81b781a940b7a8b1988793b19391739073b39881939873974087a39173a0739073a34140313270a47143717031))).map Grid.toRows)
private def box27686_29_gram275_run0 : Option (Grid 12) := box27686_29_gram275_run0Rows.map Grid.ofRows
private theorem box27686_29_gram275_run0_eq : (box27686_29_gram273_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7535371b3a9a9b8b7a875a3b573ba81b781a940b7a8b1988793b19391739073b39881939873974087a39173a0739073a34140313270a47143717031)) = box27686_29_gram275_run0 := by decide +kernel

private def box27686_29_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram275_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573))).map Grid.toRows)
private def box27686_29_gram275_run32 : Option (Grid 12) := box27686_29_gram275_run32Rows.map Grid.ofRows
private theorem box27686_29_gram275_run32_eq : (box27686_29_gram275_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573)) = box27686_29_gram275_run32 := by decide +kernel

private theorem box27686_29_gram275_run : box27686_29_gram273_right.bind (run row27686Orientation.signs 35 0x52b6b265b573b2735273b7535371b3a9a9b8b7a875a3b573ba81b781a940b7a8b1988793b19391739073b39881939873974087a39173a0739073a34140313270a47143717031) = box27686_29_gram275_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b265b573b2735273b7535371b3a9a9b8b7a875a3b573ba81b781a940b7a8b1988793b19391739073b39881939873974087a39173a0739073a34140313270a47143717031 box27686_29_gram275_run0_eq (box27686_29_gram275_run32_eq)

def box27686_29_gram275 : Tree 12 := .close 35 0x52b6b265b573b2735273b7535371b3a9a9b8b7a875a3b573ba81b781a940b7a8b1988793b19391739073b39881939873974087a39173a0739073a34140313270a47143717031
private theorem box27686_29_gram275_checked : box27686_29_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram273_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram275_run (by decide +kernel)

def box27686_29_gram273 : Tree 12 := .split 6 0x50735371a34175a1a471a051 1 7 (-129423223934984) box27686_29_gram274 box27686_29_gram275
private theorem box27686_29_gram273_checked : box27686_29_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram269_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram273_run box27686_29_gram273_left_eq box27686_29_gram273_right_eq box27686_29_gram274_checked box27686_29_gram275_checked

def box27686_29_gram269 : Tree 12 := .split 21 0x984084a7879384939840974084a787938493907380739870974087a38073a341403187a3507343717031 1 10 (153078703905422) box27686_29_gram270 box27686_29_gram273
private theorem box27686_29_gram269_checked : box27686_29_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram259_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram269_run box27686_29_gram269_left_eq box27686_29_gram269_right_eq box27686_29_gram270_checked box27686_29_gram273_checked

def box27686_29_gram259 : Tree 12 := .split 5 0xa34175a1a47143719741 3 7 (9634827184666) box27686_29_gram260 box27686_29_gram269
private theorem box27686_29_gram259_checked : box27686_29_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram251_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram259_run box27686_29_gram259_left_eq box27686_29_gram259_right_eq box27686_29_gram260_checked box27686_29_gram269_checked

def box27686_29_gram251 : Tree 12 := .split 3 0x4351954154a1 1 7 (-139518174666795) box27686_29_gram252 box27686_29_gram259
theorem box27686_29_gram251_checked : box27686_29_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram233_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram251_run box27686_29_gram251_left_eq box27686_29_gram251_right_eq box27686_29_gram252_checked box27686_29_gram259_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
