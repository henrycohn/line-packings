module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram177_run : box27686_18_gram143_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram143_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram143_right

private def box27686_18_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram143_right 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram177_left : Option (Grid 12) := box27686_18_gram177_leftRows.map Grid.ofRows
private theorem box27686_18_gram177_left_eq : splitChild? row27686Orientation.signs box27686_18_gram143_right 0 0 1 7 (-138304980232202) false = box27686_18_gram177_left := by decide +kernel

private def box27686_18_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram143_right 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram177_right : Option (Grid 12) := box27686_18_gram177_rightRows.map Grid.ofRows
private theorem box27686_18_gram177_right_eq : splitChild? row27686Orientation.signs box27686_18_gram143_right 0 0 1 7 (-138304980232202) true = box27686_18_gram177_right := by decide +kernel

private def box27686_18_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram177_left.bind (run row27686Orientation.signs 12 0x9740907397404375a9749574507375a1a471974175317031))).map Grid.toRows)
private def box27686_18_gram178_run0 : Option (Grid 12) := box27686_18_gram178_run0Rows.map Grid.ofRows
private theorem box27686_18_gram178_run0_eq : (box27686_18_gram177_left.bind (run row27686Orientation.signs 12 0x9740907397404375a9749574507375a1a471974175317031)) = box27686_18_gram178_run0 := by decide +kernel

private theorem box27686_18_gram178_run : box27686_18_gram177_left.bind (run row27686Orientation.signs 12 0x9740907397404375a9749574507375a1a471974175317031) = box27686_18_gram178_run0 :=
  box27686_18_gram178_run0_eq

private def box27686_18_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram178_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram178_left : Option (Grid 12) := box27686_18_gram178_leftRows.map Grid.ofRows
private theorem box27686_18_gram178_left_eq : splitChild? row27686Orientation.signs box27686_18_gram178_run0 0 0 1 10 (138304980232201) false = box27686_18_gram178_left := by decide +kernel

private def box27686_18_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram178_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram178_right : Option (Grid 12) := box27686_18_gram178_rightRows.map Grid.ofRows
private theorem box27686_18_gram178_right_eq : splitChild? row27686Orientation.signs box27686_18_gram178_run0 0 0 1 10 (138304980232201) true = box27686_18_gram178_right := by decide +kernel

private def box27686_18_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram178_left.bind (run row27686Orientation.signs 2 0xa051a341))).map Grid.toRows)
private def box27686_18_gram179_run0 : Option (Grid 12) := box27686_18_gram179_run0Rows.map Grid.ofRows
private theorem box27686_18_gram179_run0_eq : (box27686_18_gram178_left.bind (run row27686Orientation.signs 2 0xa051a341)) = box27686_18_gram179_run0 := by decide +kernel

private theorem box27686_18_gram179_run : box27686_18_gram178_left.bind (run row27686Orientation.signs 2 0xa051a341) = box27686_18_gram179_run0 :=
  box27686_18_gram179_run0_eq

private def box27686_18_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram179_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram179_left : Option (Grid 12) := box27686_18_gram179_leftRows.map Grid.ofRows
private theorem box27686_18_gram179_left_eq : splitChild? row27686Orientation.signs box27686_18_gram179_run0 0 0 3 7 (4846927394696) false = box27686_18_gram179_left := by decide +kernel

private def box27686_18_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram179_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram179_right : Option (Grid 12) := box27686_18_gram179_rightRows.map Grid.ofRows
private theorem box27686_18_gram179_right_eq : splitChild? row27686Orientation.signs box27686_18_gram179_run0 0 0 3 7 (4846927394696) true = box27686_18_gram179_right := by decide +kernel

private def box27686_18_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram179_left.bind (run row27686Orientation.signs 6 0x8073403187a3907343717031))).map Grid.toRows)
private def box27686_18_gram180_run0 : Option (Grid 12) := box27686_18_gram180_run0Rows.map Grid.ofRows
private theorem box27686_18_gram180_run0_eq : (box27686_18_gram179_left.bind (run row27686Orientation.signs 6 0x8073403187a3907343717031)) = box27686_18_gram180_run0 := by decide +kernel

private theorem box27686_18_gram180_run : box27686_18_gram179_left.bind (run row27686Orientation.signs 6 0x8073403187a3907343717031) = box27686_18_gram180_run0 :=
  box27686_18_gram180_run0_eq

private def box27686_18_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram180_run0 0 0 1 7 (-149803737569231) false).map Grid.toRows)
private def box27686_18_gram180_left : Option (Grid 12) := box27686_18_gram180_leftRows.map Grid.ofRows
private theorem box27686_18_gram180_left_eq : splitChild? row27686Orientation.signs box27686_18_gram180_run0 0 0 1 7 (-149803737569231) false = box27686_18_gram180_left := by decide +kernel

private def box27686_18_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram180_run0 0 0 1 7 (-149803737569231) true).map Grid.toRows)
private def box27686_18_gram180_right : Option (Grid 12) := box27686_18_gram180_rightRows.map Grid.ofRows
private theorem box27686_18_gram180_right_eq : splitChild? row27686Orientation.signs box27686_18_gram180_run0 0 0 1 7 (-149803737569231) true = box27686_18_gram180_right := by decide +kernel

private def box27686_18_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram180_left.bind (run row27686Orientation.signs 16 0xa983a341a4909870a940974087a380a3a983a0739073a471a371437170319870))).map Grid.toRows)
private def box27686_18_gram181_run0 : Option (Grid 12) := box27686_18_gram181_run0Rows.map Grid.ofRows
private theorem box27686_18_gram181_run0_eq : (box27686_18_gram180_left.bind (run row27686Orientation.signs 16 0xa983a341a4909870a940974087a380a3a983a0739073a471a371437170319870)) = box27686_18_gram181_run0 := by decide +kernel

private theorem box27686_18_gram181_run : box27686_18_gram180_left.bind (run row27686Orientation.signs 16 0xa983a341a4909870a940974087a380a3a983a0739073a471a371437170319870) = box27686_18_gram181_run0 :=
  box27686_18_gram181_run0_eq

def box27686_18_gram181 : Tree 12 := .close 16 0xa983a341a4909870a940974087a380a3a983a0739073a471a371437170319870
private theorem box27686_18_gram181_checked : box27686_18_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram180_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram181_run (by decide +kernel)

private def box27686_18_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram180_right.bind (run row27686Orientation.signs 15 0xa094a983a341a04140319870974087a387938073a471a371437170319870))).map Grid.toRows)
private def box27686_18_gram182_run0 : Option (Grid 12) := box27686_18_gram182_run0Rows.map Grid.ofRows
private theorem box27686_18_gram182_run0_eq : (box27686_18_gram180_right.bind (run row27686Orientation.signs 15 0xa094a983a341a04140319870974087a387938073a471a371437170319870)) = box27686_18_gram182_run0 := by decide +kernel

private theorem box27686_18_gram182_run : box27686_18_gram180_right.bind (run row27686Orientation.signs 15 0xa094a983a341a04140319870974087a387938073a471a371437170319870) = box27686_18_gram182_run0 :=
  box27686_18_gram182_run0_eq

def box27686_18_gram182 : Tree 12 := .close 15 0xa094a983a341a04140319870974087a387938073a471a371437170319870
private theorem box27686_18_gram182_checked : box27686_18_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram180_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram182_run (by decide +kernel)

def box27686_18_gram180 : Tree 12 := .split 6 0x8073403187a3907343717031 1 7 (-149803737569231) box27686_18_gram181 box27686_18_gram182
private theorem box27686_18_gram180_checked : box27686_18_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram179_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram180_run box27686_18_gram180_left_eq box27686_18_gram180_right_eq box27686_18_gram181_checked box27686_18_gram182_checked

private def box27686_18_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram179_right.bind (run row27686Orientation.signs 12 0x73a88793987090738073974087a3a3414031a37043717031))).map Grid.toRows)
private def box27686_18_gram183_run0 : Option (Grid 12) := box27686_18_gram183_run0Rows.map Grid.ofRows
private theorem box27686_18_gram183_run0_eq : (box27686_18_gram179_right.bind (run row27686Orientation.signs 12 0x73a88793987090738073974087a3a3414031a37043717031)) = box27686_18_gram183_run0 := by decide +kernel

private theorem box27686_18_gram183_run : box27686_18_gram179_right.bind (run row27686Orientation.signs 12 0x73a88793987090738073974087a3a3414031a37043717031) = box27686_18_gram183_run0 :=
  box27686_18_gram183_run0_eq

def box27686_18_gram183 : Tree 12 := .close 12 0x73a88793987090738073974087a3a3414031a37043717031
private theorem box27686_18_gram183_checked : box27686_18_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram179_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram183_run (by decide +kernel)

def box27686_18_gram179 : Tree 12 := .split 2 0xa051a341 3 7 (4846927394696) box27686_18_gram180 box27686_18_gram183
private theorem box27686_18_gram179_checked : box27686_18_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram178_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram179_run box27686_18_gram179_left_eq box27686_18_gram179_right_eq box27686_18_gram180_checked box27686_18_gram183_checked

private def box27686_18_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram178_right.bind (run row27686Orientation.signs 9 0x8793987087a380a3a341a04175a1a471a051))).map Grid.toRows)
private def box27686_18_gram184_run0 : Option (Grid 12) := box27686_18_gram184_run0Rows.map Grid.ofRows
private theorem box27686_18_gram184_run0_eq : (box27686_18_gram178_right.bind (run row27686Orientation.signs 9 0x8793987087a380a3a341a04175a1a471a051)) = box27686_18_gram184_run0 := by decide +kernel

private theorem box27686_18_gram184_run : box27686_18_gram178_right.bind (run row27686Orientation.signs 9 0x8793987087a380a3a341a04175a1a471a051) = box27686_18_gram184_run0 :=
  box27686_18_gram184_run0_eq

private def box27686_18_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram184_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram184_left : Option (Grid 12) := box27686_18_gram184_leftRows.map Grid.ofRows
private theorem box27686_18_gram184_left_eq : splitChild? row27686Orientation.signs box27686_18_gram184_run0 0 0 3 7 (4846927394696) false = box27686_18_gram184_left := by decide +kernel

private def box27686_18_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram184_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram184_right : Option (Grid 12) := box27686_18_gram184_rightRows.map Grid.ofRows
private theorem box27686_18_gram184_right_eq : splitChild? row27686Orientation.signs box27686_18_gram184_run0 0 0 3 7 (4846927394696) true = box27686_18_gram184_right := by decide +kernel

private def box27686_18_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram184_left.bind (run row27686Orientation.signs 21 0xb3988793b78398739870974087a3879391738073a35140319870974087a3879390738073537143717031))).map Grid.toRows)
private def box27686_18_gram185_run0 : Option (Grid 12) := box27686_18_gram185_run0Rows.map Grid.ofRows
private theorem box27686_18_gram185_run0_eq : (box27686_18_gram184_left.bind (run row27686Orientation.signs 21 0xb3988793b78398739870974087a3879391738073a35140319870974087a3879390738073537143717031)) = box27686_18_gram185_run0 := by decide +kernel

private theorem box27686_18_gram185_run : box27686_18_gram184_left.bind (run row27686Orientation.signs 21 0xb3988793b78398739870974087a3879391738073a35140319870974087a3879390738073537143717031) = box27686_18_gram185_run0 :=
  box27686_18_gram185_run0_eq

private def box27686_18_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram185_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram185_left : Option (Grid 12) := box27686_18_gram185_leftRows.map Grid.ofRows
private theorem box27686_18_gram185_left_eq : splitChild? row27686Orientation.signs box27686_18_gram185_run0 0 0 1 10 (149803737569230) false = box27686_18_gram185_left := by decide +kernel

private def box27686_18_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram185_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram185_right : Option (Grid 12) := box27686_18_gram185_rightRows.map Grid.ofRows
private theorem box27686_18_gram185_right_eq : splitChild? row27686Orientation.signs box27686_18_gram185_run0 0 0 1 10 (149803737569230) true = box27686_18_gram185_right := by decide +kernel

private theorem box27686_18_gram186_run : box27686_18_gram185_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram185_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram185_left

private def box27686_18_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram185_left 0 0 1 7 (-149803737569231) false).map Grid.toRows)
private def box27686_18_gram186_left : Option (Grid 12) := box27686_18_gram186_leftRows.map Grid.ofRows
private theorem box27686_18_gram186_left_eq : splitChild? row27686Orientation.signs box27686_18_gram185_left 0 0 1 7 (-149803737569231) false = box27686_18_gram186_left := by decide +kernel

private def box27686_18_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram185_left 0 0 1 7 (-149803737569231) true).map Grid.toRows)
private def box27686_18_gram186_right : Option (Grid 12) := box27686_18_gram186_rightRows.map Grid.ofRows
private theorem box27686_18_gram186_right_eq : splitChild? row27686Orientation.signs box27686_18_gram185_left 0 0 1 7 (-149803737569231) true = box27686_18_gram186_right := by decide +kernel

private def box27686_18_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram186_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_18_gram187_run0 : Option (Grid 12) := box27686_18_gram187_run0Rows.map Grid.ofRows
private theorem box27686_18_gram187_run0_eq : (box27686_18_gram186_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_18_gram187_run0 := by decide +kernel

private theorem box27686_18_gram187_run : box27686_18_gram186_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_18_gram187_run0 :=
  box27686_18_gram187_run0_eq

def box27686_18_gram187 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_18_gram187_checked : box27686_18_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram186_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram187_run (by decide +kernel)

private def box27686_18_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram186_right.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371))).map Grid.toRows)
private def box27686_18_gram188_run0 : Option (Grid 12) := box27686_18_gram188_run0Rows.map Grid.ofRows
private theorem box27686_18_gram188_run0_eq : (box27686_18_gram186_right.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371)) = box27686_18_gram188_run0 := by decide +kernel

private theorem box27686_18_gram188_run : box27686_18_gram186_right.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371) = box27686_18_gram188_run0 :=
  box27686_18_gram188_run0_eq

def box27686_18_gram188 : Tree 12 := .close 6 0xa094a983a341a041a4714371
private theorem box27686_18_gram188_checked : box27686_18_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram186_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram188_run (by decide +kernel)

def box27686_18_gram186 : Tree 12 := .split 0 0x0 1 7 (-149803737569231) box27686_18_gram187 box27686_18_gram188
private theorem box27686_18_gram186_checked : box27686_18_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram185_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram186_run box27686_18_gram186_left_eq box27686_18_gram186_right_eq box27686_18_gram187_checked box27686_18_gram188_checked

private def box27686_18_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram185_right.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a8987395738573ba81a94085b995b8b598b19885a791a587a38793b1938193a9839873b5738573a073a351974095b8b7a8b39885a791a587a39873b573957385735371a3414031a940b7a8437587a375a154a1a471a451a351))).map Grid.toRows)
private def box27686_18_gram189_run0 : Option (Grid 12) := box27686_18_gram189_run0Rows.map Grid.ofRows
private theorem box27686_18_gram189_run0_eq : (box27686_18_gram185_right.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a8987395738573ba81a94085b995b8b598b19885a791a587a38793b1938193a9839873b5738573a073a351974095b8b7a8b39885a791a587a39873b573957385735371a3414031a940b7a8437587a375a154a1a471a451a351)) = box27686_18_gram189_run0 := by decide +kernel

private def box27686_18_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram189_run0.bind (run row27686Orientation.signs 20 0xb783b753875385b9b3a9a9b895b8b7a8987395738573ba81a94085b995b8b598b19885a791a587a3))).map Grid.toRows)
private def box27686_18_gram189_run32 : Option (Grid 12) := box27686_18_gram189_run32Rows.map Grid.ofRows
private theorem box27686_18_gram189_run32_eq : (box27686_18_gram189_run0.bind (run row27686Orientation.signs 20 0xb783b753875385b9b3a9a9b895b8b7a8987395738573ba81a94085b995b8b598b19885a791a587a3)) = box27686_18_gram189_run32 := by decide +kernel

private theorem box27686_18_gram189_run : box27686_18_gram185_right.bind (run row27686Orientation.signs 52 0xb783b753875385b9b3a9a9b895b8b7a8987395738573ba81a94085b995b8b598b19885a791a587a38793b1938193a9839873b5738573a073a351974095b8b7a8b39885a791a587a39873b573957385735371a3414031a940b7a8437587a375a154a1a471a451a351) = box27686_18_gram189_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb783b753875385b9b3a9a9b895b8b7a8987395738573ba81a94085b995b8b598b19885a791a587a38793b1938193a9839873b5738573a073a351974095b8b7a8b39885a791a587a39873b573957385735371a3414031a940b7a8437587a375a154a1a471a451a351 box27686_18_gram189_run0_eq (box27686_18_gram189_run32_eq)

def box27686_18_gram189 : Tree 12 := .close 52 0xb783b753875385b9b3a9a9b895b8b7a8987395738573ba81a94085b995b8b598b19885a791a587a38793b1938193a9839873b5738573a073a351974095b8b7a8b39885a791a587a39873b573957385735371a3414031a940b7a8437587a375a154a1a471a451a351
private theorem box27686_18_gram189_checked : box27686_18_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram185_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram189_run (by decide +kernel)

def box27686_18_gram185 : Tree 12 := .split 21 0xb3988793b78398739870974087a3879391738073a35140319870974087a3879390738073537143717031 1 10 (149803737569230) box27686_18_gram186 box27686_18_gram189
private theorem box27686_18_gram185_checked : box27686_18_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram184_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram185_run box27686_18_gram185_left_eq box27686_18_gram185_right_eq box27686_18_gram186_checked box27686_18_gram189_checked

private def box27686_18_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram184_right.bind (run row27686Orientation.signs 30 0xa175719497a375a3a9839173a341753197a0a490a370a94073a88793a9839873a073a35198709740a37587a387939073807353714371753170319870))).map Grid.toRows)
private def box27686_18_gram190_run0 : Option (Grid 12) := box27686_18_gram190_run0Rows.map Grid.ofRows
private theorem box27686_18_gram190_run0_eq : (box27686_18_gram184_right.bind (run row27686Orientation.signs 30 0xa175719497a375a3a9839173a341753197a0a490a370a94073a88793a9839873a073a35198709740a37587a387939073807353714371753170319870)) = box27686_18_gram190_run0 := by decide +kernel

private theorem box27686_18_gram190_run : box27686_18_gram184_right.bind (run row27686Orientation.signs 30 0xa175719497a375a3a9839173a341753197a0a490a370a94073a88793a9839873a073a35198709740a37587a387939073807353714371753170319870) = box27686_18_gram190_run0 :=
  box27686_18_gram190_run0_eq

def box27686_18_gram190 : Tree 12 := .close 30 0xa175719497a375a3a9839173a341753197a0a490a370a94073a88793a9839873a073a35198709740a37587a387939073807353714371753170319870
private theorem box27686_18_gram190_checked : box27686_18_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram184_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram190_run (by decide +kernel)

def box27686_18_gram184 : Tree 12 := .split 9 0x8793987087a380a3a341a04175a1a471a051 3 7 (4846927394696) box27686_18_gram185 box27686_18_gram190
private theorem box27686_18_gram184_checked : box27686_18_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram178_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram184_run box27686_18_gram184_left_eq box27686_18_gram184_right_eq box27686_18_gram185_checked box27686_18_gram190_checked

def box27686_18_gram178 : Tree 12 := .split 12 0x9740907397404375a9749574507375a1a471974175317031 1 10 (138304980232201) box27686_18_gram179 box27686_18_gram184
private theorem box27686_18_gram178_checked : box27686_18_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram177_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram178_run box27686_18_gram178_left_eq box27686_18_gram178_right_eq box27686_18_gram179_checked box27686_18_gram184_checked

private def box27686_18_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram177_right.bind (run row27686Orientation.signs 3 0xa97497417031))).map Grid.toRows)
private def box27686_18_gram191_run0 : Option (Grid 12) := box27686_18_gram191_run0Rows.map Grid.ofRows
private theorem box27686_18_gram191_run0_eq : (box27686_18_gram177_right.bind (run row27686Orientation.signs 3 0xa97497417031)) = box27686_18_gram191_run0 := by decide +kernel

private theorem box27686_18_gram191_run : box27686_18_gram177_right.bind (run row27686Orientation.signs 3 0xa97497417031) = box27686_18_gram191_run0 :=
  box27686_18_gram191_run0_eq

private def box27686_18_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram191_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram191_left : Option (Grid 12) := box27686_18_gram191_leftRows.map Grid.ofRows
private theorem box27686_18_gram191_left_eq : splitChild? row27686Orientation.signs box27686_18_gram191_run0 0 0 1 10 (138304980232201) false = box27686_18_gram191_left := by decide +kernel

private def box27686_18_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram191_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram191_right : Option (Grid 12) := box27686_18_gram191_rightRows.map Grid.ofRows
private theorem box27686_18_gram191_right_eq : splitChild? row27686Orientation.signs box27686_18_gram191_run0 0 0 1 10 (138304980232201) true = box27686_18_gram191_right := by decide +kernel

private def box27686_18_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram191_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_18_gram192_run0 : Option (Grid 12) := box27686_18_gram192_run0Rows.map Grid.ofRows
private theorem box27686_18_gram192_run0_eq : (box27686_18_gram191_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_18_gram192_run0 := by decide +kernel

private theorem box27686_18_gram192_run : box27686_18_gram191_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_18_gram192_run0 :=
  box27686_18_gram192_run0_eq

private def box27686_18_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram192_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram192_left : Option (Grid 12) := box27686_18_gram192_leftRows.map Grid.ofRows
private theorem box27686_18_gram192_left_eq : splitChild? row27686Orientation.signs box27686_18_gram192_run0 0 0 3 7 (4846927394696) false = box27686_18_gram192_left := by decide +kernel

private def box27686_18_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram192_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram192_right : Option (Grid 12) := box27686_18_gram192_rightRows.map Grid.ofRows
private theorem box27686_18_gram192_right_eq : splitChild? row27686Orientation.signs box27686_18_gram192_run0 0 0 3 7 (4846927394696) true = box27686_18_gram192_right := by decide +kernel

private def box27686_18_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram192_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031a37143717031))).map Grid.toRows)
private def box27686_18_gram193_run0 : Option (Grid 12) := box27686_18_gram193_run0Rows.map Grid.ofRows
private theorem box27686_18_gram193_run0_eq : (box27686_18_gram192_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031a37143717031)) = box27686_18_gram193_run0 := by decide +kernel

private theorem box27686_18_gram193_run : box27686_18_gram192_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031a37143717031) = box27686_18_gram193_run0 :=
  box27686_18_gram193_run0_eq

private def box27686_18_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram193_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram193_left : Option (Grid 12) := box27686_18_gram193_leftRows.map Grid.ofRows
private theorem box27686_18_gram193_left_eq : splitChild? row27686Orientation.signs box27686_18_gram193_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram193_left := by decide +kernel

private def box27686_18_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram193_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram193_right : Option (Grid 12) := box27686_18_gram193_rightRows.map Grid.ofRows
private theorem box27686_18_gram193_right_eq : splitChild? row27686Orientation.signs box27686_18_gram193_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram193_right := by decide +kernel

private def box27686_18_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram193_left.bind (run row27686Orientation.signs 9 0x73a887939870974087a390738073a3717031))).map Grid.toRows)
private def box27686_18_gram194_run0 : Option (Grid 12) := box27686_18_gram194_run0Rows.map Grid.ofRows
private theorem box27686_18_gram194_run0_eq : (box27686_18_gram193_left.bind (run row27686Orientation.signs 9 0x73a887939870974087a390738073a3717031)) = box27686_18_gram194_run0 := by decide +kernel

private theorem box27686_18_gram194_run : box27686_18_gram193_left.bind (run row27686Orientation.signs 9 0x73a887939870974087a390738073a3717031) = box27686_18_gram194_run0 :=
  box27686_18_gram194_run0_eq

def box27686_18_gram194 : Tree 12 := .close 9 0x73a887939870974087a390738073a3717031
private theorem box27686_18_gram194_checked : box27686_18_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram194_run (by decide +kernel)

private def box27686_18_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram193_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a0738073a371437173a8879398714031974087a391739073a471a37143717031))).map Grid.toRows)
private def box27686_18_gram195_run0 : Option (Grid 12) := box27686_18_gram195_run0Rows.map Grid.ofRows
private theorem box27686_18_gram195_run0_eq : (box27686_18_gram193_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a0738073a371437173a8879398714031974087a391739073a471a37143717031)) = box27686_18_gram195_run0 := by decide +kernel

private theorem box27686_18_gram195_run : box27686_18_gram193_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a0738073a371437173a8879398714031974087a391739073a471a37143717031) = box27686_18_gram195_run0 :=
  box27686_18_gram195_run0_eq

def box27686_18_gram195 : Tree 12 := .close 21 0xa094a0848493a9839873a0738073a371437173a8879398714031974087a391739073a471a37143717031
private theorem box27686_18_gram195_checked : box27686_18_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram193_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram195_run (by decide +kernel)

def box27686_18_gram193 : Tree 12 := .split 7 0x974087a3a3414031a37143717031 1 7 (-126806222895173) box27686_18_gram194 box27686_18_gram195
private theorem box27686_18_gram193_checked : box27686_18_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram192_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram193_run box27686_18_gram193_left_eq box27686_18_gram193_right_eq box27686_18_gram194_checked box27686_18_gram195_checked

private def box27686_18_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram192_right.bind (run row27686Orientation.signs 6 0x974087a3a341403143717031))).map Grid.toRows)
private def box27686_18_gram196_run0 : Option (Grid 12) := box27686_18_gram196_run0Rows.map Grid.ofRows
private theorem box27686_18_gram196_run0_eq : (box27686_18_gram192_right.bind (run row27686Orientation.signs 6 0x974087a3a341403143717031)) = box27686_18_gram196_run0 := by decide +kernel

private theorem box27686_18_gram196_run : box27686_18_gram192_right.bind (run row27686Orientation.signs 6 0x974087a3a341403143717031) = box27686_18_gram196_run0 :=
  box27686_18_gram196_run0_eq

private def box27686_18_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram196_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram196_left : Option (Grid 12) := box27686_18_gram196_leftRows.map Grid.ofRows
private theorem box27686_18_gram196_left_eq : splitChild? row27686Orientation.signs box27686_18_gram196_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram196_left := by decide +kernel

private def box27686_18_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram196_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram196_right : Option (Grid 12) := box27686_18_gram196_rightRows.map Grid.ofRows
private theorem box27686_18_gram196_right_eq : splitChild? row27686Orientation.signs box27686_18_gram196_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram196_right := by decide +kernel

private def box27686_18_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram196_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_18_gram197_run0 : Option (Grid 12) := box27686_18_gram197_run0Rows.map Grid.ofRows
private theorem box27686_18_gram197_run0_eq : (box27686_18_gram196_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031)) = box27686_18_gram197_run0 := by decide +kernel

private theorem box27686_18_gram197_run : box27686_18_gram196_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031) = box27686_18_gram197_run0 :=
  box27686_18_gram197_run0_eq

def box27686_18_gram197 : Tree 12 := .close 15 0xa094a983a0739073a34140319870974087a390738073a471a37143717031
private theorem box27686_18_gram197_checked : box27686_18_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram196_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram197_run (by decide +kernel)

private def box27686_18_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram196_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a073907380739740981087a390738073a341403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_18_gram198_run0 : Option (Grid 12) := box27686_18_gram198_run0Rows.map Grid.ofRows
private theorem box27686_18_gram198_run0_eq : (box27686_18_gram196_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a073907380739740981087a390738073a341403187a39143a471a37143717031)) = box27686_18_gram198_run0 := by decide +kernel

private theorem box27686_18_gram198_run : box27686_18_gram196_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a073907380739740981087a390738073a341403187a39143a471a37143717031) = box27686_18_gram198_run0 :=
  box27686_18_gram198_run0_eq

def box27686_18_gram198 : Tree 12 := .close 21 0xa094a0848493a9839873a073907380739740981087a390738073a341403187a39143a471a37143717031
private theorem box27686_18_gram198_checked : box27686_18_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram198_run (by decide +kernel)

def box27686_18_gram196 : Tree 12 := .split 6 0x974087a3a341403143717031 1 7 (-126806222895173) box27686_18_gram197 box27686_18_gram198
private theorem box27686_18_gram196_checked : box27686_18_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram192_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram196_run box27686_18_gram196_left_eq box27686_18_gram196_right_eq box27686_18_gram197_checked box27686_18_gram198_checked

def box27686_18_gram192 : Tree 12 := .split 1 0xa471 3 7 (4846927394696) box27686_18_gram193 box27686_18_gram196
private theorem box27686_18_gram192_checked : box27686_18_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram191_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram192_run box27686_18_gram192_left_eq box27686_18_gram192_right_eq box27686_18_gram193_checked box27686_18_gram196_checked

private def box27686_18_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram191_right.bind (run row27686Orientation.signs 3 0xa0515073a471))).map Grid.toRows)
private def box27686_18_gram199_run0 : Option (Grid 12) := box27686_18_gram199_run0Rows.map Grid.ofRows
private theorem box27686_18_gram199_run0_eq : (box27686_18_gram191_right.bind (run row27686Orientation.signs 3 0xa0515073a471)) = box27686_18_gram199_run0 := by decide +kernel

private theorem box27686_18_gram199_run : box27686_18_gram191_right.bind (run row27686Orientation.signs 3 0xa0515073a471) = box27686_18_gram199_run0 :=
  box27686_18_gram199_run0_eq

private def box27686_18_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram199_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram199_left : Option (Grid 12) := box27686_18_gram199_leftRows.map Grid.ofRows
private theorem box27686_18_gram199_left_eq : splitChild? row27686Orientation.signs box27686_18_gram199_run0 0 0 3 7 (4846927394696) false = box27686_18_gram199_left := by decide +kernel

private def box27686_18_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram199_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram199_right : Option (Grid 12) := box27686_18_gram199_rightRows.map Grid.ofRows
private theorem box27686_18_gram199_right_eq : splitChild? row27686Orientation.signs box27686_18_gram199_run0 0 0 3 7 (4846927394696) true = box27686_18_gram199_right := by decide +kernel

private def box27686_18_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram199_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031914343717031))).map Grid.toRows)
private def box27686_18_gram200_run0 : Option (Grid 12) := box27686_18_gram200_run0Rows.map Grid.ofRows
private theorem box27686_18_gram200_run0_eq : (box27686_18_gram199_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031914343717031)) = box27686_18_gram200_run0 := by decide +kernel

private theorem box27686_18_gram200_run : box27686_18_gram199_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031914343717031) = box27686_18_gram200_run0 :=
  box27686_18_gram200_run0_eq

private def box27686_18_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram200_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram200_left : Option (Grid 12) := box27686_18_gram200_leftRows.map Grid.ofRows
private theorem box27686_18_gram200_left_eq : splitChild? row27686Orientation.signs box27686_18_gram200_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram200_left := by decide +kernel

private def box27686_18_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram200_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram200_right : Option (Grid 12) := box27686_18_gram200_rightRows.map Grid.ofRows
private theorem box27686_18_gram200_right_eq : splitChild? row27686Orientation.signs box27686_18_gram200_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram200_right := by decide +kernel

private def box27686_18_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram200_left.bind (run row27686Orientation.signs 32 0xb793b753b397b375b7a3b783ba73a341a490b3a9a9b8b7a8ba81b198b193b783a940b3988793987391739073a05150319840974084a78793849353714031987087a39073807375a1a471a371437175317031))).map Grid.toRows)
private def box27686_18_gram201_run0 : Option (Grid 12) := box27686_18_gram201_run0Rows.map Grid.ofRows
private theorem box27686_18_gram201_run0_eq : (box27686_18_gram200_left.bind (run row27686Orientation.signs 32 0xb793b753b397b375b7a3b783ba73a341a490b3a9a9b8b7a8ba81b198b193b783a940b3988793987391739073a05150319840974084a78793849353714031987087a39073807375a1a471a371437175317031)) = box27686_18_gram201_run0 := by decide +kernel

private def box27686_18_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram201_run0.bind (run row27686Orientation.signs 9 0xb793b753b397b375b7a3b783ba73a341a490))).map Grid.toRows)
private def box27686_18_gram201_run32 : Option (Grid 12) := box27686_18_gram201_run32Rows.map Grid.ofRows
private theorem box27686_18_gram201_run32_eq : (box27686_18_gram201_run0.bind (run row27686Orientation.signs 9 0xb793b753b397b375b7a3b783ba73a341a490)) = box27686_18_gram201_run32 := by decide +kernel

private theorem box27686_18_gram201_run : box27686_18_gram200_left.bind (run row27686Orientation.signs 41 0xb793b753b397b375b7a3b783ba73a341a490b3a9a9b8b7a8ba81b198b193b783a940b3988793987391739073a05150319840974084a78793849353714031987087a39073807375a1a471a371437175317031) = box27686_18_gram201_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb793b753b397b375b7a3b783ba73a341a490b3a9a9b8b7a8ba81b198b193b783a940b3988793987391739073a05150319840974084a78793849353714031987087a39073807375a1a471a371437175317031 box27686_18_gram201_run0_eq (box27686_18_gram201_run32_eq)

def box27686_18_gram201 : Tree 12 := .close 41 0xb793b753b397b375b7a3b783ba73a341a490b3a9a9b8b7a8ba81b198b193b783a940b3988793987391739073a05150319840974084a78793849353714031987087a39073807375a1a471a371437175317031
private theorem box27686_18_gram201_checked : box27686_18_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram200_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram201_run (by decide +kernel)

private def box27686_18_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram200_right.bind (run row27686Orientation.signs 26 0xb7839140b398879398739173907350319840974080735073847153714031327084a787a38793849375a19871a471a37143717031))).map Grid.toRows)
private def box27686_18_gram202_run0 : Option (Grid 12) := box27686_18_gram202_run0Rows.map Grid.ofRows
private theorem box27686_18_gram202_run0_eq : (box27686_18_gram200_right.bind (run row27686Orientation.signs 26 0xb7839140b398879398739173907350319840974080735073847153714031327084a787a38793849375a19871a471a37143717031)) = box27686_18_gram202_run0 := by decide +kernel

private theorem box27686_18_gram202_run : box27686_18_gram200_right.bind (run row27686Orientation.signs 26 0xb7839140b398879398739173907350319840974080735073847153714031327084a787a38793849375a19871a471a37143717031) = box27686_18_gram202_run0 :=
  box27686_18_gram202_run0_eq

private def box27686_18_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram202_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram202_left : Option (Grid 12) := box27686_18_gram202_leftRows.map Grid.ofRows
private theorem box27686_18_gram202_left_eq : splitChild? row27686Orientation.signs box27686_18_gram202_run0 0 0 1 10 (149803737569230) false = box27686_18_gram202_left := by decide +kernel

private def box27686_18_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram202_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram202_right : Option (Grid 12) := box27686_18_gram202_rightRows.map Grid.ofRows
private theorem box27686_18_gram202_right_eq : splitChild? row27686Orientation.signs box27686_18_gram202_run0 0 0 1 10 (149803737569230) true = box27686_18_gram202_right := by decide +kernel

private def box27686_18_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram202_left.bind (run row27686Orientation.signs 28 0xb793b753b5627532b3a9b7a852b6b375b265b2a3ba83b783b573a940b3a9b79497a387a3a983a27352735371a341a041a94075a1a471a051))).map Grid.toRows)
private def box27686_18_gram203_run0 : Option (Grid 12) := box27686_18_gram203_run0Rows.map Grid.ofRows
private theorem box27686_18_gram203_run0_eq : (box27686_18_gram202_left.bind (run row27686Orientation.signs 28 0xb793b753b5627532b3a9b7a852b6b375b265b2a3ba83b783b573a940b3a9b79497a387a3a983a27352735371a341a041a94075a1a471a051)) = box27686_18_gram203_run0 := by decide +kernel

private theorem box27686_18_gram203_run : box27686_18_gram202_left.bind (run row27686Orientation.signs 28 0xb793b753b5627532b3a9b7a852b6b375b265b2a3ba83b783b573a940b3a9b79497a387a3a983a27352735371a341a041a94075a1a471a051) = box27686_18_gram203_run0 :=
  box27686_18_gram203_run0_eq

def box27686_18_gram203 : Tree 12 := .close 28 0xb793b753b5627532b3a9b7a852b6b375b265b2a3ba83b783b573a940b3a9b79497a387a3a983a27352735371a341a041a94075a1a471a051
private theorem box27686_18_gram203_checked : box27686_18_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram202_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram203_run (by decide +kernel)

private def box27686_18_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram202_right.bind (run row27686Orientation.signs 26 0xb265b573b273b753b3a9a9b8b7a8ba81b781a940b198b19398738173a0515031b39887a398735371a34187a3527375a1a471a371))).map Grid.toRows)
private def box27686_18_gram204_run0 : Option (Grid 12) := box27686_18_gram204_run0Rows.map Grid.ofRows
private theorem box27686_18_gram204_run0_eq : (box27686_18_gram202_right.bind (run row27686Orientation.signs 26 0xb265b573b273b753b3a9a9b8b7a8ba81b781a940b198b19398738173a0515031b39887a398735371a34187a3527375a1a471a371)) = box27686_18_gram204_run0 := by decide +kernel

private theorem box27686_18_gram204_run : box27686_18_gram202_right.bind (run row27686Orientation.signs 26 0xb265b573b273b753b3a9a9b8b7a8ba81b781a940b198b19398738173a0515031b39887a398735371a34187a3527375a1a471a371) = box27686_18_gram204_run0 :=
  box27686_18_gram204_run0_eq

def box27686_18_gram204 : Tree 12 := .close 26 0xb265b573b273b753b3a9a9b8b7a8ba81b781a940b198b19398738173a0515031b39887a398735371a34187a3527375a1a471a371
private theorem box27686_18_gram204_checked : box27686_18_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram202_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram204_run (by decide +kernel)

def box27686_18_gram202 : Tree 12 := .split 26 0xb7839140b398879398739173907350319840974080735073847153714031327084a787a38793849375a19871a471a37143717031 1 10 (149803737569230) box27686_18_gram203 box27686_18_gram204
private theorem box27686_18_gram202_checked : box27686_18_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram200_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram202_run box27686_18_gram202_left_eq box27686_18_gram202_right_eq box27686_18_gram203_checked box27686_18_gram204_checked

def box27686_18_gram200 : Tree 12 := .split 7 0x974087a3a3414031914343717031 1 7 (-126806222895173) box27686_18_gram201 box27686_18_gram202
private theorem box27686_18_gram200_checked : box27686_18_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram200_run box27686_18_gram200_left_eq box27686_18_gram200_right_eq box27686_18_gram201_checked box27686_18_gram202_checked

private def box27686_18_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram199_right.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031))).map Grid.toRows)
private def box27686_18_gram205_run0 : Option (Grid 12) := box27686_18_gram205_run0Rows.map Grid.ofRows
private theorem box27686_18_gram205_run0_eq : (box27686_18_gram199_right.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031)) = box27686_18_gram205_run0 := by decide +kernel

private theorem box27686_18_gram205_run : box27686_18_gram199_right.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031) = box27686_18_gram205_run0 :=
  box27686_18_gram205_run0_eq

private def box27686_18_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram205_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram205_left : Option (Grid 12) := box27686_18_gram205_leftRows.map Grid.ofRows
private theorem box27686_18_gram205_left_eq : splitChild? row27686Orientation.signs box27686_18_gram205_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram205_left := by decide +kernel

private def box27686_18_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram205_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram205_right : Option (Grid 12) := box27686_18_gram205_rightRows.map Grid.ofRows
private theorem box27686_18_gram205_right_eq : splitChild? row27686Orientation.signs box27686_18_gram205_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram205_right := by decide +kernel

private def box27686_18_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram205_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b1938193b39898739740981087a352739173a073907380738091a34140313270974087a3914375a1a471a371437175317031))).map Grid.toRows)
private def box27686_18_gram206_run0 : Option (Grid 12) := box27686_18_gram206_run0Rows.map Grid.ofRows
private theorem box27686_18_gram206_run0_eq : (box27686_18_gram205_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b1938193b39898739740981087a352739173a073907380738091a34140313270974087a3914375a1a471a371437175317031)) = box27686_18_gram206_run0 := by decide +kernel

private def box27686_18_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram206_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b273b753b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_18_gram206_run32 : Option (Grid 12) := box27686_18_gram206_run32Rows.map Grid.ofRows
private theorem box27686_18_gram206_run32_eq : (box27686_18_gram206_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b273b753b3a9a9b8b7a8)) = box27686_18_gram206_run32 := by decide +kernel

private theorem box27686_18_gram206_run : box27686_18_gram205_left.bind (run row27686Orientation.signs 40 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b1938193b39898739740981087a352739173a073907380738091a34140313270974087a3914375a1a471a371437175317031) = box27686_18_gram206_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b1938193b39898739740981087a352739173a073907380738091a34140313270974087a3914375a1a471a371437175317031 box27686_18_gram206_run0_eq (box27686_18_gram206_run32_eq)

def box27686_18_gram206 : Tree 12 := .close 40 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b1938193b39898739740981087a352739173a073907380738091a34140313270974087a3914375a1a471a371437175317031
private theorem box27686_18_gram206_checked : box27686_18_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram205_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram206_run (by decide +kernel)

private def box27686_18_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram205_right.bind (run row27686Orientation.signs 24 0xb193b783917381739740b3988793987390739840974087a38493907380738471a341403184a787939871a47143717031))).map Grid.toRows)
private def box27686_18_gram207_run0 : Option (Grid 12) := box27686_18_gram207_run0Rows.map Grid.ofRows
private theorem box27686_18_gram207_run0_eq : (box27686_18_gram205_right.bind (run row27686Orientation.signs 24 0xb193b783917381739740b3988793987390739840974087a38493907380738471a341403184a787939871a47143717031)) = box27686_18_gram207_run0 := by decide +kernel

private theorem box27686_18_gram207_run : box27686_18_gram205_right.bind (run row27686Orientation.signs 24 0xb193b783917381739740b3988793987390739840974087a38493907380738471a341403184a787939871a47143717031) = box27686_18_gram207_run0 :=
  box27686_18_gram207_run0_eq

private def box27686_18_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram207_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram207_left : Option (Grid 12) := box27686_18_gram207_leftRows.map Grid.ofRows
private theorem box27686_18_gram207_left_eq : splitChild? row27686Orientation.signs box27686_18_gram207_run0 0 0 1 10 (149803737569230) false = box27686_18_gram207_left := by decide +kernel

private def box27686_18_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram207_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram207_right : Option (Grid 12) := box27686_18_gram207_rightRows.map Grid.ofRows
private theorem box27686_18_gram207_right_eq : splitChild? row27686Orientation.signs box27686_18_gram207_run0 0 0 1 10 (149803737569230) true = box27686_18_gram207_right := by decide +kernel

private def box27686_18_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram207_left.bind (run row27686Orientation.signs 7 0xa094a983a341a073a471a051a341))).map Grid.toRows)
private def box27686_18_gram208_run0 : Option (Grid 12) := box27686_18_gram208_run0Rows.map Grid.ofRows
private theorem box27686_18_gram208_run0_eq : (box27686_18_gram207_left.bind (run row27686Orientation.signs 7 0xa094a983a341a073a471a051a341)) = box27686_18_gram208_run0 := by decide +kernel

private theorem box27686_18_gram208_run : box27686_18_gram207_left.bind (run row27686Orientation.signs 7 0xa094a983a341a073a471a051a341) = box27686_18_gram208_run0 :=
  box27686_18_gram208_run0_eq

def box27686_18_gram208 : Tree 12 := .close 7 0xa094a983a341a073a471a051a341
private theorem box27686_18_gram208_checked : box27686_18_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram207_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram208_run (by decide +kernel)

private def box27686_18_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram207_right.bind (run row27686Orientation.signs 30 0xb793b753b3a9a9b8b7a8b375b793ba81b781a940b7a8b198b375b193ba83b783b5738173a0515031b7a8b39898735371a34187a375a1ba81a471a341))).map Grid.toRows)
private def box27686_18_gram209_run0 : Option (Grid 12) := box27686_18_gram209_run0Rows.map Grid.ofRows
private theorem box27686_18_gram209_run0_eq : (box27686_18_gram207_right.bind (run row27686Orientation.signs 30 0xb793b753b3a9a9b8b7a8b375b793ba81b781a940b7a8b198b375b193ba83b783b5738173a0515031b7a8b39898735371a34187a375a1ba81a471a341)) = box27686_18_gram209_run0 := by decide +kernel

private theorem box27686_18_gram209_run : box27686_18_gram207_right.bind (run row27686Orientation.signs 30 0xb793b753b3a9a9b8b7a8b375b793ba81b781a940b7a8b198b375b193ba83b783b5738173a0515031b7a8b39898735371a34187a375a1ba81a471a341) = box27686_18_gram209_run0 :=
  box27686_18_gram209_run0_eq

def box27686_18_gram209 : Tree 12 := .close 30 0xb793b753b3a9a9b8b7a8b375b793ba81b781a940b7a8b198b375b193ba83b783b5738173a0515031b7a8b39898735371a34187a375a1ba81a471a341
private theorem box27686_18_gram209_checked : box27686_18_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram207_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram209_run (by decide +kernel)

def box27686_18_gram207 : Tree 12 := .split 24 0xb193b783917381739740b3988793987390739840974087a38493907380738471a341403184a787939871a47143717031 1 10 (149803737569230) box27686_18_gram208 box27686_18_gram209
private theorem box27686_18_gram207_checked : box27686_18_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram205_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram207_run box27686_18_gram207_left_eq box27686_18_gram207_right_eq box27686_18_gram208_checked box27686_18_gram209_checked

def box27686_18_gram205 : Tree 12 := .split 7 0x9173974087a3a341403143717031 1 7 (-126806222895173) box27686_18_gram206 box27686_18_gram207
private theorem box27686_18_gram205_checked : box27686_18_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram205_run box27686_18_gram205_left_eq box27686_18_gram205_right_eq box27686_18_gram206_checked box27686_18_gram207_checked

def box27686_18_gram199 : Tree 12 := .split 3 0xa0515073a471 3 7 (4846927394696) box27686_18_gram200 box27686_18_gram205
private theorem box27686_18_gram199_checked : box27686_18_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram191_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram199_run box27686_18_gram199_left_eq box27686_18_gram199_right_eq box27686_18_gram200_checked box27686_18_gram205_checked

def box27686_18_gram191 : Tree 12 := .split 3 0xa97497417031 1 10 (138304980232201) box27686_18_gram192 box27686_18_gram199
private theorem box27686_18_gram191_checked : box27686_18_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram177_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram191_run box27686_18_gram191_left_eq box27686_18_gram191_right_eq box27686_18_gram192_checked box27686_18_gram199_checked

def box27686_18_gram177 : Tree 12 := .split 0 0x0 1 7 (-138304980232202) box27686_18_gram178 box27686_18_gram191
theorem box27686_18_gram177_checked : box27686_18_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram143_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram177_run box27686_18_gram177_left_eq box27686_18_gram177_right_eq box27686_18_gram178_checked box27686_18_gram191_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
