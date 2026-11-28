module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram156_right.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_23_gram176_run0 : Option (Grid 12) := box27686_23_gram176_run0Rows.map Grid.ofRows
private theorem box27686_23_gram176_run0_eq : (box27686_23_gram156_right.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_23_gram176_run0 := by decide +kernel

private theorem box27686_23_gram176_run : box27686_23_gram156_right.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_23_gram176_run0 :=
  box27686_23_gram176_run0_eq

private def box27686_23_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram176_run0 0 0 1 7 (-139556790374808) false).map Grid.toRows)
private def box27686_23_gram176_left : Option (Grid 12) := box27686_23_gram176_leftRows.map Grid.ofRows
private theorem box27686_23_gram176_left_eq : splitChild? row27686Orientation.signs box27686_23_gram176_run0 0 0 1 7 (-139556790374808) false = box27686_23_gram176_left := by decide +kernel

private def box27686_23_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram176_run0 0 0 1 7 (-139556790374808) true).map Grid.toRows)
private def box27686_23_gram176_right : Option (Grid 12) := box27686_23_gram176_rightRows.map Grid.ofRows
private theorem box27686_23_gram176_right_eq : splitChild? row27686Orientation.signs box27686_23_gram176_run0 0 0 1 7 (-139556790374808) true = box27686_23_gram176_right := by decide +kernel

private def box27686_23_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram176_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031))).map Grid.toRows)
private def box27686_23_gram177_run0 : Option (Grid 12) := box27686_23_gram177_run0Rows.map Grid.ofRows
private theorem box27686_23_gram177_run0_eq : (box27686_23_gram176_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031)) = box27686_23_gram177_run0 := by decide +kernel

private theorem box27686_23_gram177_run : box27686_23_gram176_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031) = box27686_23_gram177_run0 :=
  box27686_23_gram177_run0_eq

private def box27686_23_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram177_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram177_left : Option (Grid 12) := box27686_23_gram177_leftRows.map Grid.ofRows
private theorem box27686_23_gram177_left_eq : splitChild? row27686Orientation.signs box27686_23_gram177_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram177_left := by decide +kernel

private def box27686_23_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram177_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram177_right : Option (Grid 12) := box27686_23_gram177_rightRows.map Grid.ofRows
private theorem box27686_23_gram177_right_eq : splitChild? row27686Orientation.signs box27686_23_gram177_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram177_right := by decide +kernel

private def box27686_23_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram177_left.bind (run row27686Orientation.signs 13 0x8073879391739870974087a380a3a04140319073507343717031))).map Grid.toRows)
private def box27686_23_gram178_run0 : Option (Grid 12) := box27686_23_gram178_run0Rows.map Grid.ofRows
private theorem box27686_23_gram178_run0_eq : (box27686_23_gram177_left.bind (run row27686Orientation.signs 13 0x8073879391739870974087a380a3a04140319073507343717031)) = box27686_23_gram178_run0 := by decide +kernel

private theorem box27686_23_gram178_run : box27686_23_gram177_left.bind (run row27686Orientation.signs 13 0x8073879391739870974087a380a3a04140319073507343717031) = box27686_23_gram178_run0 :=
  box27686_23_gram178_run0_eq

private def box27686_23_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram178_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram178_left : Option (Grid 12) := box27686_23_gram178_leftRows.map Grid.ofRows
private theorem box27686_23_gram178_left_eq : splitChild? row27686Orientation.signs box27686_23_gram178_run0 0 0 1 10 (151290085734442) false = box27686_23_gram178_left := by decide +kernel

private def box27686_23_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram178_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram178_right : Option (Grid 12) := box27686_23_gram178_rightRows.map Grid.ofRows
private theorem box27686_23_gram178_right_eq : splitChild? row27686Orientation.signs box27686_23_gram178_run0 0 0 1 10 (151290085734442) true = box27686_23_gram178_right := by decide +kernel

private def box27686_23_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram178_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341987087a380a3a471a051a341))).map Grid.toRows)
private def box27686_23_gram179_run0 : Option (Grid 12) := box27686_23_gram179_run0Rows.map Grid.ofRows
private theorem box27686_23_gram179_run0_eq : (box27686_23_gram178_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341987087a380a3a471a051a341)) = box27686_23_gram179_run0 := by decide +kernel

private theorem box27686_23_gram179_run : box27686_23_gram178_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341987087a380a3a471a051a341) = box27686_23_gram179_run0 :=
  box27686_23_gram179_run0_eq

private def box27686_23_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram179_run0 0 0 1 7 (-150769451181170) false).map Grid.toRows)
private def box27686_23_gram179_left : Option (Grid 12) := box27686_23_gram179_leftRows.map Grid.ofRows
private theorem box27686_23_gram179_left_eq : splitChild? row27686Orientation.signs box27686_23_gram179_run0 0 0 1 7 (-150769451181170) false = box27686_23_gram179_left := by decide +kernel

private def box27686_23_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram179_run0 0 0 1 7 (-150769451181170) true).map Grid.toRows)
private def box27686_23_gram179_right : Option (Grid 12) := box27686_23_gram179_rightRows.map Grid.ofRows
private theorem box27686_23_gram179_right_eq : splitChild? row27686Orientation.signs box27686_23_gram179_run0 0 0 1 7 (-150769451181170) true = box27686_23_gram179_right := by decide +kernel

private def box27686_23_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram179_left.bind (run row27686Orientation.signs 15 0xa9b8ba81a940b198b1939873a04140319740a98381739073a47143717031))).map Grid.toRows)
private def box27686_23_gram180_run0 : Option (Grid 12) := box27686_23_gram180_run0Rows.map Grid.ofRows
private theorem box27686_23_gram180_run0_eq : (box27686_23_gram179_left.bind (run row27686Orientation.signs 15 0xa9b8ba81a940b198b1939873a04140319740a98381739073a47143717031)) = box27686_23_gram180_run0 := by decide +kernel

private theorem box27686_23_gram180_run : box27686_23_gram179_left.bind (run row27686Orientation.signs 15 0xa9b8ba81a940b198b1939873a04140319740a98381739073a47143717031) = box27686_23_gram180_run0 :=
  box27686_23_gram180_run0_eq

def box27686_23_gram180 : Tree 12 := .close 15 0xa9b8ba81a940b198b1939873a04140319740a98381739073a47143717031
private theorem box27686_23_gram180_checked : box27686_23_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram179_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram180_run (by decide +kernel)

private def box27686_23_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram179_right.bind (run row27686Orientation.signs 15 0x40a9a9b89873ba81a041a9409740b19887a3b193a9839173a471a3717031))).map Grid.toRows)
private def box27686_23_gram181_run0 : Option (Grid 12) := box27686_23_gram181_run0Rows.map Grid.ofRows
private theorem box27686_23_gram181_run0_eq : (box27686_23_gram179_right.bind (run row27686Orientation.signs 15 0x40a9a9b89873ba81a041a9409740b19887a3b193a9839173a471a3717031)) = box27686_23_gram181_run0 := by decide +kernel

private theorem box27686_23_gram181_run : box27686_23_gram179_right.bind (run row27686Orientation.signs 15 0x40a9a9b89873ba81a041a9409740b19887a3b193a9839173a471a3717031) = box27686_23_gram181_run0 :=
  box27686_23_gram181_run0_eq

def box27686_23_gram181 : Tree 12 := .close 15 0x40a9a9b89873ba81a041a9409740b19887a3b193a9839173a471a3717031
private theorem box27686_23_gram181_checked : box27686_23_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram179_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram181_run (by decide +kernel)

def box27686_23_gram179 : Tree 12 := .split 10 0xb398987387a3a341987087a380a3a471a051a341 1 7 (-150769451181170) box27686_23_gram180 box27686_23_gram181
private theorem box27686_23_gram179_checked : box27686_23_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram178_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram179_run box27686_23_gram179_left_eq box27686_23_gram179_right_eq box27686_23_gram180_checked box27686_23_gram181_checked

private def box27686_23_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram178_right.bind (run row27686Orientation.signs 27 0xa09790a4a09497a3a341a490974040a9a9b8ba81b198b19398738173a940b39887a3a9839873a341a041987087a3a471a451a051a341))).map Grid.toRows)
private def box27686_23_gram182_run0 : Option (Grid 12) := box27686_23_gram182_run0Rows.map Grid.ofRows
private theorem box27686_23_gram182_run0_eq : (box27686_23_gram178_right.bind (run row27686Orientation.signs 27 0xa09790a4a09497a3a341a490974040a9a9b8ba81b198b19398738173a940b39887a3a9839873a341a041987087a3a471a451a051a341)) = box27686_23_gram182_run0 := by decide +kernel

private theorem box27686_23_gram182_run : box27686_23_gram178_right.bind (run row27686Orientation.signs 27 0xa09790a4a09497a3a341a490974040a9a9b8ba81b198b19398738173a940b39887a3a9839873a341a041987087a3a471a451a051a341) = box27686_23_gram182_run0 :=
  box27686_23_gram182_run0_eq

def box27686_23_gram182 : Tree 12 := .close 27 0xa09790a4a09497a3a341a490974040a9a9b8ba81b198b19398738173a940b39887a3a9839873a341a041987087a3a471a451a051a341
private theorem box27686_23_gram182_checked : box27686_23_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram178_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram182_run (by decide +kernel)

def box27686_23_gram178 : Tree 12 := .split 13 0x8073879391739870974087a380a3a04140319073507343717031 1 10 (151290085734442) box27686_23_gram179 box27686_23_gram182
private theorem box27686_23_gram178_checked : box27686_23_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram177_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram178_run box27686_23_gram178_left_eq box27686_23_gram178_right_eq box27686_23_gram179_checked box27686_23_gram182_checked

private def box27686_23_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram177_right.bind (run row27686Orientation.signs 13 0x987087938073987087939870974087a391739073807350737031))).map Grid.toRows)
private def box27686_23_gram183_run0 : Option (Grid 12) := box27686_23_gram183_run0Rows.map Grid.ofRows
private theorem box27686_23_gram183_run0_eq : (box27686_23_gram177_right.bind (run row27686Orientation.signs 13 0x987087938073987087939870974087a391739073807350737031)) = box27686_23_gram183_run0 := by decide +kernel

private theorem box27686_23_gram183_run : box27686_23_gram177_right.bind (run row27686Orientation.signs 13 0x987087938073987087939870974087a391739073807350737031) = box27686_23_gram183_run0 :=
  box27686_23_gram183_run0_eq

private def box27686_23_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram183_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram183_left : Option (Grid 12) := box27686_23_gram183_leftRows.map Grid.ofRows
private theorem box27686_23_gram183_left_eq : splitChild? row27686Orientation.signs box27686_23_gram183_run0 0 0 1 10 (151290085734442) false = box27686_23_gram183_left := by decide +kernel

private def box27686_23_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram183_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram183_right : Option (Grid 12) := box27686_23_gram183_rightRows.map Grid.ofRows
private theorem box27686_23_gram183_right_eq : splitChild? row27686Orientation.signs box27686_23_gram183_run0 0 0 1 10 (151290085734442) true = box27686_23_gram183_right := by decide +kernel

private def box27686_23_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram183_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341))).map Grid.toRows)
private def box27686_23_gram184_run0 : Option (Grid 12) := box27686_23_gram184_run0Rows.map Grid.ofRows
private theorem box27686_23_gram184_run0_eq : (box27686_23_gram183_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341)) = box27686_23_gram184_run0 := by decide +kernel

private theorem box27686_23_gram184_run : box27686_23_gram183_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341) = box27686_23_gram184_run0 :=
  box27686_23_gram184_run0_eq

private def box27686_23_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram184_run0 0 0 1 7 (-150769451181170) false).map Grid.toRows)
private def box27686_23_gram184_left : Option (Grid 12) := box27686_23_gram184_leftRows.map Grid.ofRows
private theorem box27686_23_gram184_left_eq : splitChild? row27686Orientation.signs box27686_23_gram184_run0 0 0 1 7 (-150769451181170) false = box27686_23_gram184_left := by decide +kernel

private def box27686_23_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram184_run0 0 0 1 7 (-150769451181170) true).map Grid.toRows)
private def box27686_23_gram184_right : Option (Grid 12) := box27686_23_gram184_rightRows.map Grid.ofRows
private theorem box27686_23_gram184_right_eq : splitChild? row27686Orientation.signs box27686_23_gram184_run0 0 0 1 7 (-150769451181170) true = box27686_23_gram184_right := by decide +kernel

private def box27686_23_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram184_left.bind (run row27686Orientation.signs 5 0x73a88793a37097407031))).map Grid.toRows)
private def box27686_23_gram185_run0 : Option (Grid 12) := box27686_23_gram185_run0Rows.map Grid.ofRows
private theorem box27686_23_gram185_run0_eq : (box27686_23_gram184_left.bind (run row27686Orientation.signs 5 0x73a88793a37097407031)) = box27686_23_gram185_run0 := by decide +kernel

private theorem box27686_23_gram185_run : box27686_23_gram184_left.bind (run row27686Orientation.signs 5 0x73a88793a37097407031) = box27686_23_gram185_run0 :=
  box27686_23_gram185_run0_eq

def box27686_23_gram185 : Tree 12 := .close 5 0x73a88793a37097407031
private theorem box27686_23_gram185_checked : box27686_23_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram184_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram185_run (by decide +kernel)

private def box27686_23_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram184_right.bind (run row27686Orientation.signs 18 0x40a9a9b8ba81a940b198a9839873a0414031974087a3b19391738173a471a37143717031))).map Grid.toRows)
private def box27686_23_gram186_run0 : Option (Grid 12) := box27686_23_gram186_run0Rows.map Grid.ofRows
private theorem box27686_23_gram186_run0_eq : (box27686_23_gram184_right.bind (run row27686Orientation.signs 18 0x40a9a9b8ba81a940b198a9839873a0414031974087a3b19391738173a471a37143717031)) = box27686_23_gram186_run0 := by decide +kernel

private theorem box27686_23_gram186_run : box27686_23_gram184_right.bind (run row27686Orientation.signs 18 0x40a9a9b8ba81a940b198a9839873a0414031974087a3b19391738173a471a37143717031) = box27686_23_gram186_run0 :=
  box27686_23_gram186_run0_eq

def box27686_23_gram186 : Tree 12 := .close 18 0x40a9a9b8ba81a940b198a9839873a0414031974087a3b19391738173a471a37143717031
private theorem box27686_23_gram186_checked : box27686_23_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram184_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram186_run (by decide +kernel)

def box27686_23_gram184 : Tree 12 := .split 5 0xb398987387a3a051a341 1 7 (-150769451181170) box27686_23_gram185 box27686_23_gram186
private theorem box27686_23_gram184_checked : box27686_23_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram183_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram184_run box27686_23_gram184_left_eq box27686_23_gram184_right_eq box27686_23_gram185_checked box27686_23_gram186_checked

private def box27686_23_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram183_right.bind (run row27686Orientation.signs 31 0xb397b387b783b753b3a9a9b8b7a8b573ba81b781b198b1939873a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051))).map Grid.toRows)
private def box27686_23_gram187_run0 : Option (Grid 12) := box27686_23_gram187_run0Rows.map Grid.ofRows
private theorem box27686_23_gram187_run0_eq : (box27686_23_gram183_right.bind (run row27686Orientation.signs 31 0xb397b387b783b753b3a9a9b8b7a8b573ba81b781b198b1939873a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051)) = box27686_23_gram187_run0 := by decide +kernel

private theorem box27686_23_gram187_run : box27686_23_gram183_right.bind (run row27686Orientation.signs 31 0xb397b387b783b753b3a9a9b8b7a8b573ba81b781b198b1939873a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051) = box27686_23_gram187_run0 :=
  box27686_23_gram187_run0_eq

def box27686_23_gram187 : Tree 12 := .close 31 0xb397b387b783b753b3a9a9b8b7a8b573ba81b781b198b1939873a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051
private theorem box27686_23_gram187_checked : box27686_23_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram183_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram187_run (by decide +kernel)

def box27686_23_gram183 : Tree 12 := .split 13 0x987087938073987087939870974087a391739073807350737031 1 10 (151290085734442) box27686_23_gram184 box27686_23_gram187
private theorem box27686_23_gram183_checked : box27686_23_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram177_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram183_run box27686_23_gram183_left_eq box27686_23_gram183_right_eq box27686_23_gram184_checked box27686_23_gram187_checked

def box27686_23_gram177 : Tree 12 := .split 9 0x974087a3a34140319574a471437197417031 3 7 (-16666236474296) box27686_23_gram178 box27686_23_gram183
private theorem box27686_23_gram177_checked : box27686_23_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram176_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram177_run box27686_23_gram177_left_eq box27686_23_gram177_right_eq box27686_23_gram178_checked box27686_23_gram183_checked

private def box27686_23_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram176_right.bind (run row27686Orientation.signs 4 0x4031a47143719741))).map Grid.toRows)
private def box27686_23_gram188_run0 : Option (Grid 12) := box27686_23_gram188_run0Rows.map Grid.ofRows
private theorem box27686_23_gram188_run0_eq : (box27686_23_gram176_right.bind (run row27686Orientation.signs 4 0x4031a47143719741)) = box27686_23_gram188_run0 := by decide +kernel

private theorem box27686_23_gram188_run : box27686_23_gram176_right.bind (run row27686Orientation.signs 4 0x4031a47143719741) = box27686_23_gram188_run0 :=
  box27686_23_gram188_run0_eq

private def box27686_23_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram188_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram188_left : Option (Grid 12) := box27686_23_gram188_leftRows.map Grid.ofRows
private theorem box27686_23_gram188_left_eq : splitChild? row27686Orientation.signs box27686_23_gram188_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram188_left := by decide +kernel

private def box27686_23_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram188_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram188_right : Option (Grid 12) := box27686_23_gram188_rightRows.map Grid.ofRows
private theorem box27686_23_gram188_right_eq : splitChild? row27686Orientation.signs box27686_23_gram188_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram188_right := by decide +kernel

private def box27686_23_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram188_left.bind (run row27686Orientation.signs 20 0x809197409140917390738471974084a787938493987140319740914087a350739143a37143717031))).map Grid.toRows)
private def box27686_23_gram189_run0 : Option (Grid 12) := box27686_23_gram189_run0Rows.map Grid.ofRows
private theorem box27686_23_gram189_run0_eq : (box27686_23_gram188_left.bind (run row27686Orientation.signs 20 0x809197409140917390738471974084a787938493987140319740914087a350739143a37143717031)) = box27686_23_gram189_run0 := by decide +kernel

private theorem box27686_23_gram189_run : box27686_23_gram188_left.bind (run row27686Orientation.signs 20 0x809197409140917390738471974084a787938493987140319740914087a350739143a37143717031) = box27686_23_gram189_run0 :=
  box27686_23_gram189_run0_eq

private def box27686_23_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram189_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram189_left : Option (Grid 12) := box27686_23_gram189_leftRows.map Grid.ofRows
private theorem box27686_23_gram189_left_eq : splitChild? row27686Orientation.signs box27686_23_gram189_run0 0 0 1 10 (151290085734442) false = box27686_23_gram189_left := by decide +kernel

private def box27686_23_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram189_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram189_right : Option (Grid 12) := box27686_23_gram189_rightRows.map Grid.ofRows
private theorem box27686_23_gram189_right_eq : splitChild? row27686Orientation.signs box27686_23_gram189_run0 0 0 1 10 (151290085734442) true = box27686_23_gram189_right := by decide +kernel

private def box27686_23_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram189_left.bind (run row27686Orientation.signs 16 0xb3989873984087a380a3879384938471a341a041984087a380a3a471a051a341))).map Grid.toRows)
private def box27686_23_gram190_run0 : Option (Grid 12) := box27686_23_gram190_run0Rows.map Grid.ofRows
private theorem box27686_23_gram190_run0_eq : (box27686_23_gram189_left.bind (run row27686Orientation.signs 16 0xb3989873984087a380a3879384938471a341a041984087a380a3a471a051a341)) = box27686_23_gram190_run0 := by decide +kernel

private theorem box27686_23_gram190_run : box27686_23_gram189_left.bind (run row27686Orientation.signs 16 0xb3989873984087a380a3879384938471a341a041984087a380a3a471a051a341) = box27686_23_gram190_run0 :=
  box27686_23_gram190_run0_eq

private def box27686_23_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram190_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram190_left : Option (Grid 12) := box27686_23_gram190_leftRows.map Grid.ofRows
private theorem box27686_23_gram190_left_eq : splitChild? row27686Orientation.signs box27686_23_gram190_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram190_left := by decide +kernel

private def box27686_23_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram190_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram190_right : Option (Grid 12) := box27686_23_gram190_rightRows.map Grid.ofRows
private theorem box27686_23_gram190_right_eq : splitChild? row27686Orientation.signs box27686_23_gram190_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram190_right := by decide +kernel

private def box27686_23_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram190_left.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b753b3a9a9b8b7a88793ba81a940b198b193a983987352739173907332709740914087a3907375a1a471a3717031))).map Grid.toRows)
private def box27686_23_gram191_run0 : Option (Grid 12) := box27686_23_gram191_run0Rows.map Grid.ofRows
private theorem box27686_23_gram191_run0_eq : (box27686_23_gram190_left.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b753b3a9a9b8b7a88793ba81a940b198b193a983987352739173907332709740914087a3907375a1a471a3717031)) = box27686_23_gram191_run0 := by decide +kernel

private theorem box27686_23_gram191_run : box27686_23_gram190_left.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b753b3a9a9b8b7a88793ba81a940b198b193a983987352739173907332709740914087a3907375a1a471a3717031) = box27686_23_gram191_run0 :=
  box27686_23_gram191_run0_eq

def box27686_23_gram191 : Tree 12 := .close 27 0x52b6b265b573b273b753b3a9a9b8b7a88793ba81a940b198b193a983987352739173907332709740914087a3907375a1a471a3717031
private theorem box27686_23_gram191_checked : box27686_23_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram190_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram191_run (by decide +kernel)

private def box27686_23_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram190_right.bind (run row27686Orientation.signs 32 0x735252b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b193917381739073a05150319740b3988793987352735371a04140313270974087a3a98375a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram192_run0 : Option (Grid 12) := box27686_23_gram192_run0Rows.map Grid.ofRows
private theorem box27686_23_gram192_run0_eq : (box27686_23_gram190_right.bind (run row27686Orientation.signs 32 0x735252b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b193917381739073a05150319740b3988793987352735371a04140313270974087a3a98375a1a471a37143717031)) = box27686_23_gram192_run0 := by decide +kernel

private def box27686_23_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram192_run0.bind (run row27686Orientation.signs 4 0x735252b6b265b573))).map Grid.toRows)
private def box27686_23_gram192_run32 : Option (Grid 12) := box27686_23_gram192_run32Rows.map Grid.ofRows
private theorem box27686_23_gram192_run32_eq : (box27686_23_gram192_run0.bind (run row27686Orientation.signs 4 0x735252b6b265b573)) = box27686_23_gram192_run32 := by decide +kernel

private theorem box27686_23_gram192_run : box27686_23_gram190_right.bind (run row27686Orientation.signs 36 0x735252b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b193917381739073a05150319740b3988793987352735371a04140313270974087a3a98375a1a471a37143717031) = box27686_23_gram192_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x735252b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b193917381739073a05150319740b3988793987352735371a04140313270974087a3a98375a1a471a37143717031 box27686_23_gram192_run0_eq (box27686_23_gram192_run32_eq)

def box27686_23_gram192 : Tree 12 := .close 36 0x735252b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b193917381739073a05150319740b3988793987352735371a04140313270974087a3a98375a1a471a37143717031
private theorem box27686_23_gram192_checked : box27686_23_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram190_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram192_run (by decide +kernel)

def box27686_23_gram190 : Tree 12 := .split 16 0xb3989873984087a380a3879384938471a341a041984087a380a3a471a051a341 1 7 (-128344129568447) box27686_23_gram191 box27686_23_gram192
private theorem box27686_23_gram190_checked : box27686_23_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram189_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram190_run box27686_23_gram190_left_eq box27686_23_gram190_right_eq box27686_23_gram191_checked box27686_23_gram192_checked

private def box27686_23_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram189_right.bind (run row27686Orientation.signs 15 0xb398b1939873b39887a387939873a341984087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_23_gram193_run0 : Option (Grid 12) := box27686_23_gram193_run0Rows.map Grid.ofRows
private theorem box27686_23_gram193_run0_eq : (box27686_23_gram189_right.bind (run row27686Orientation.signs 15 0xb398b1939873b39887a387939873a341984087a380a3a471a051a341a041)) = box27686_23_gram193_run0 := by decide +kernel

private theorem box27686_23_gram193_run : box27686_23_gram189_right.bind (run row27686Orientation.signs 15 0xb398b1939873b39887a387939873a341984087a380a3a471a051a341a041) = box27686_23_gram193_run0 :=
  box27686_23_gram193_run0_eq

private def box27686_23_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram193_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram193_left : Option (Grid 12) := box27686_23_gram193_leftRows.map Grid.ofRows
private theorem box27686_23_gram193_left_eq : splitChild? row27686Orientation.signs box27686_23_gram193_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram193_left := by decide +kernel

private def box27686_23_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram193_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram193_right : Option (Grid 12) := box27686_23_gram193_rightRows.map Grid.ofRows
private theorem box27686_23_gram193_right_eq : splitChild? row27686Orientation.signs box27686_23_gram193_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram193_right := by decide +kernel

private def box27686_23_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram193_left.bind (run row27686Orientation.signs 32 0xb973b75397a197409140b3a940a9a9b8b7a8ba98b375b7a3b573ba81b781a940b7a8b398b19887939873917381739073ba815371a0414031974087a3a9838173907375a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram194_run0 : Option (Grid 12) := box27686_23_gram194_run0Rows.map Grid.ofRows
private theorem box27686_23_gram194_run0_eq : (box27686_23_gram193_left.bind (run row27686Orientation.signs 32 0xb973b75397a197409140b3a940a9a9b8b7a8ba98b375b7a3b573ba81b781a940b7a8b398b19887939873917381739073ba815371a0414031974087a3a9838173907375a1a471a37143717031)) = box27686_23_gram194_run0 := by decide +kernel

private def box27686_23_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram194_run0.bind (run row27686Orientation.signs 6 0xb973b75397a197409140b3a9))).map Grid.toRows)
private def box27686_23_gram194_run32 : Option (Grid 12) := box27686_23_gram194_run32Rows.map Grid.ofRows
private theorem box27686_23_gram194_run32_eq : (box27686_23_gram194_run0.bind (run row27686Orientation.signs 6 0xb973b75397a197409140b3a9)) = box27686_23_gram194_run32 := by decide +kernel

private theorem box27686_23_gram194_run : box27686_23_gram193_left.bind (run row27686Orientation.signs 38 0xb973b75397a197409140b3a940a9a9b8b7a8ba98b375b7a3b573ba81b781a940b7a8b398b19887939873917381739073ba815371a0414031974087a3a9838173907375a1a471a37143717031) = box27686_23_gram194_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb973b75397a197409140b3a940a9a9b8b7a8ba98b375b7a3b573ba81b781a940b7a8b398b19887939873917381739073ba815371a0414031974087a3a9838173907375a1a471a37143717031 box27686_23_gram194_run0_eq (box27686_23_gram194_run32_eq)

def box27686_23_gram194 : Tree 12 := .close 38 0xb973b75397a197409140b3a940a9a9b8b7a8ba98b375b7a3b573ba81b781a940b7a8b398b19887939873917381739073ba815371a0414031974087a3a9838173907375a1a471a37143717031
private theorem box27686_23_gram194_checked : box27686_23_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram194_run (by decide +kernel)

private def box27686_23_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram193_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8b19887939873ba813270a9409740b19887a3b193a983908391738173a073807375a1a471a3717031))).map Grid.toRows)
private def box27686_23_gram195_run0 : Option (Grid 12) := box27686_23_gram195_run0Rows.map Grid.ofRows
private theorem box27686_23_gram195_run0_eq : (box27686_23_gram193_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8b19887939873ba813270a9409740b19887a3b193a983908391738173a073807375a1a471a3717031)) = box27686_23_gram195_run0 := by decide +kernel

private theorem box27686_23_gram195_run : box27686_23_gram193_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8b19887939873ba813270a9409740b19887a3b193a983908391738173a073807375a1a471a3717031) = box27686_23_gram195_run0 :=
  box27686_23_gram195_run0_eq

def box27686_23_gram195 : Tree 12 := .close 30 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8b19887939873ba813270a9409740b19887a3b193a983908391738173a073807375a1a471a3717031
private theorem box27686_23_gram195_checked : box27686_23_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram193_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram195_run (by decide +kernel)

def box27686_23_gram193 : Tree 12 := .split 15 0xb398b1939873b39887a387939873a341984087a380a3a471a051a341a041 1 7 (-128344129568447) box27686_23_gram194 box27686_23_gram195
private theorem box27686_23_gram193_checked : box27686_23_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram189_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram193_run box27686_23_gram193_left_eq box27686_23_gram193_right_eq box27686_23_gram194_checked box27686_23_gram195_checked

def box27686_23_gram189 : Tree 12 := .split 20 0x809197409140917390738471974084a787938493987140319740914087a350739143a37143717031 1 10 (151290085734442) box27686_23_gram190 box27686_23_gram193
private theorem box27686_23_gram189_checked : box27686_23_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram188_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram189_run box27686_23_gram189_left_eq box27686_23_gram189_right_eq box27686_23_gram190_checked box27686_23_gram193_checked

private def box27686_23_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram188_right.bind (run row27686Orientation.signs 4 0x9173974050737031))).map Grid.toRows)
private def box27686_23_gram196_run0 : Option (Grid 12) := box27686_23_gram196_run0Rows.map Grid.ofRows
private theorem box27686_23_gram196_run0_eq : (box27686_23_gram188_right.bind (run row27686Orientation.signs 4 0x9173974050737031)) = box27686_23_gram196_run0 := by decide +kernel

private theorem box27686_23_gram196_run : box27686_23_gram188_right.bind (run row27686Orientation.signs 4 0x9173974050737031) = box27686_23_gram196_run0 :=
  box27686_23_gram196_run0_eq

private def box27686_23_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram196_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram196_left : Option (Grid 12) := box27686_23_gram196_leftRows.map Grid.ofRows
private theorem box27686_23_gram196_left_eq : splitChild? row27686Orientation.signs box27686_23_gram196_run0 0 0 1 10 (151290085734442) false = box27686_23_gram196_left := by decide +kernel

private def box27686_23_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram196_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram196_right : Option (Grid 12) := box27686_23_gram196_rightRows.map Grid.ofRows
private theorem box27686_23_gram196_right_eq : splitChild? row27686Orientation.signs box27686_23_gram196_run0 0 0 1 10 (151290085734442) true = box27686_23_gram196_right := by decide +kernel

private def box27686_23_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram196_left.bind (run row27686Orientation.signs 9 0x84a78793981087a380a3a341a041a471a051))).map Grid.toRows)
private def box27686_23_gram197_run0 : Option (Grid 12) := box27686_23_gram197_run0Rows.map Grid.ofRows
private theorem box27686_23_gram197_run0_eq : (box27686_23_gram196_left.bind (run row27686Orientation.signs 9 0x84a78793981087a380a3a341a041a471a051)) = box27686_23_gram197_run0 := by decide +kernel

private theorem box27686_23_gram197_run : box27686_23_gram196_left.bind (run row27686Orientation.signs 9 0x84a78793981087a380a3a341a041a471a051) = box27686_23_gram197_run0 :=
  box27686_23_gram197_run0_eq

private def box27686_23_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram197_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram197_left : Option (Grid 12) := box27686_23_gram197_leftRows.map Grid.ofRows
private theorem box27686_23_gram197_left_eq : splitChild? row27686Orientation.signs box27686_23_gram197_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram197_left := by decide +kernel

private def box27686_23_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram197_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram197_right : Option (Grid 12) := box27686_23_gram197_rightRows.map Grid.ofRows
private theorem box27686_23_gram197_right_eq : splitChild? row27686Orientation.signs box27686_23_gram197_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram197_right := by decide +kernel

private def box27686_23_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram197_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b1939740b398a98398735273917390735371a341a041403132709840974084939073807375a1a471847143717031))).map Grid.toRows)
private def box27686_23_gram198_run0 : Option (Grid 12) := box27686_23_gram198_run0Rows.map Grid.ofRows
private theorem box27686_23_gram198_run0_eq : (box27686_23_gram197_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b1939740b398a98398735273917390735371a341a041403132709840974084939073807375a1a471847143717031)) = box27686_23_gram198_run0 := by decide +kernel

private def box27686_23_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram198_run0.bind (run row27686Orientation.signs 5 0x52b6b573b273b753b3a9))).map Grid.toRows)
private def box27686_23_gram198_run32 : Option (Grid 12) := box27686_23_gram198_run32Rows.map Grid.ofRows
private theorem box27686_23_gram198_run32_eq : (box27686_23_gram198_run0.bind (run row27686Orientation.signs 5 0x52b6b573b273b753b3a9)) = box27686_23_gram198_run32 := by decide +kernel

private theorem box27686_23_gram198_run : box27686_23_gram197_left.bind (run row27686Orientation.signs 37 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b1939740b398a98398735273917390735371a341a041403132709840974084939073807375a1a471847143717031) = box27686_23_gram198_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b1939740b398a98398735273917390735371a341a041403132709840974084939073807375a1a471847143717031 box27686_23_gram198_run0_eq (box27686_23_gram198_run32_eq)

def box27686_23_gram198 : Tree 12 := .close 37 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b1939740b398a98398735273917390735371a341a041403132709840974084939073807375a1a471847143717031
private theorem box27686_23_gram198_checked : box27686_23_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram197_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram198_run (by decide +kernel)

private def box27686_23_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram197_right.bind (run row27686Orientation.signs 16 0xb39887939873974087a3a3414031984084939073807375a1a471847143717031))).map Grid.toRows)
private def box27686_23_gram199_run0 : Option (Grid 12) := box27686_23_gram199_run0Rows.map Grid.ofRows
private theorem box27686_23_gram199_run0_eq : (box27686_23_gram197_right.bind (run row27686Orientation.signs 16 0xb39887939873974087a3a3414031984084939073807375a1a471847143717031)) = box27686_23_gram199_run0 := by decide +kernel

private theorem box27686_23_gram199_run : box27686_23_gram197_right.bind (run row27686Orientation.signs 16 0xb39887939873974087a3a3414031984084939073807375a1a471847143717031) = box27686_23_gram199_run0 :=
  box27686_23_gram199_run0_eq

private def box27686_23_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram199_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram199_left : Option (Grid 12) := box27686_23_gram199_leftRows.map Grid.ofRows
private theorem box27686_23_gram199_left_eq : splitChild? row27686Orientation.signs box27686_23_gram199_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram199_left := by decide +kernel

private def box27686_23_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram199_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram199_right : Option (Grid 12) := box27686_23_gram199_rightRows.map Grid.ofRows
private theorem box27686_23_gram199_right_eq : splitChild? row27686Orientation.signs box27686_23_gram199_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram199_right := by decide +kernel

private def box27686_23_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram199_left.bind (run row27686Orientation.signs 21 0x52b6b265b573b273b781b3a9a9b8b7a852738173ba813270a940b1988793b193a9839873917381737031))).map Grid.toRows)
private def box27686_23_gram200_run0 : Option (Grid 12) := box27686_23_gram200_run0Rows.map Grid.ofRows
private theorem box27686_23_gram200_run0_eq : (box27686_23_gram199_left.bind (run row27686Orientation.signs 21 0x52b6b265b573b273b781b3a9a9b8b7a852738173ba813270a940b1988793b193a9839873917381737031)) = box27686_23_gram200_run0 := by decide +kernel

private theorem box27686_23_gram200_run : box27686_23_gram199_left.bind (run row27686Orientation.signs 21 0x52b6b265b573b273b781b3a9a9b8b7a852738173ba813270a940b1988793b193a9839873917381737031) = box27686_23_gram200_run0 :=
  box27686_23_gram200_run0_eq

def box27686_23_gram200 : Tree 12 := .close 21 0x52b6b265b573b273b781b3a9a9b8b7a852738173ba813270a940b1988793b193a9839873917381737031
private theorem box27686_23_gram200_checked : box27686_23_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram199_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram200_run (by decide +kernel)

private def box27686_23_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram199_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b3a9a9b8b7a85273ba81b7813270a940b19887a38793b193a9839873917381739073a3715371))).map Grid.toRows)
private def box27686_23_gram201_run0 : Option (Grid 12) := box27686_23_gram201_run0Rows.map Grid.ofRows
private theorem box27686_23_gram201_run0_eq : (box27686_23_gram199_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b3a9a9b8b7a85273ba81b7813270a940b19887a38793b193a9839873917381739073a3715371)) = box27686_23_gram201_run0 := by decide +kernel

private theorem box27686_23_gram201_run : box27686_23_gram199_right.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b3a9a9b8b7a85273ba81b7813270a940b19887a38793b193a9839873917381739073a3715371) = box27686_23_gram201_run0 :=
  box27686_23_gram201_run0_eq

def box27686_23_gram201 : Tree 12 := .close 23 0x52b6b265b573b273b3a9a9b8b7a85273ba81b7813270a940b19887a38793b193a9839873917381739073a3715371
private theorem box27686_23_gram201_checked : box27686_23_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram199_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram201_run (by decide +kernel)

def box27686_23_gram199 : Tree 12 := .split 16 0xb39887939873974087a3a3414031984084939073807375a1a471847143717031 3 7 (-10748148303349) box27686_23_gram200 box27686_23_gram201
private theorem box27686_23_gram199_checked : box27686_23_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram197_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram199_run box27686_23_gram199_left_eq box27686_23_gram199_right_eq box27686_23_gram200_checked box27686_23_gram201_checked

def box27686_23_gram197 : Tree 12 := .split 9 0x84a78793981087a380a3a341a041a471a051 1 7 (-128344129568447) box27686_23_gram198 box27686_23_gram199
private theorem box27686_23_gram197_checked : box27686_23_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram196_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram197_run box27686_23_gram197_left_eq box27686_23_gram197_right_eq box27686_23_gram198_checked box27686_23_gram199_checked

private def box27686_23_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram196_right.bind (run row27686Orientation.signs 11 0x9840847184a787a387938493981080a3a051a341a041))).map Grid.toRows)
private def box27686_23_gram202_run0 : Option (Grid 12) := box27686_23_gram202_run0Rows.map Grid.ofRows
private theorem box27686_23_gram202_run0_eq : (box27686_23_gram196_right.bind (run row27686Orientation.signs 11 0x9840847184a787a387938493981080a3a051a341a041)) = box27686_23_gram202_run0 := by decide +kernel

private theorem box27686_23_gram202_run : box27686_23_gram196_right.bind (run row27686Orientation.signs 11 0x9840847184a787a387938493981080a3a051a341a041) = box27686_23_gram202_run0 :=
  box27686_23_gram202_run0_eq

private def box27686_23_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram202_run0 0 0 1 7 (-128344129568447) false).map Grid.toRows)
private def box27686_23_gram202_left : Option (Grid 12) := box27686_23_gram202_leftRows.map Grid.ofRows
private theorem box27686_23_gram202_left_eq : splitChild? row27686Orientation.signs box27686_23_gram202_run0 0 0 1 7 (-128344129568447) false = box27686_23_gram202_left := by decide +kernel

private def box27686_23_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram202_run0 0 0 1 7 (-128344129568447) true).map Grid.toRows)
private def box27686_23_gram202_right : Option (Grid 12) := box27686_23_gram202_rightRows.map Grid.ofRows
private theorem box27686_23_gram202_right_eq : splitChild? row27686Orientation.signs box27686_23_gram202_run0 0 0 1 7 (-128344129568447) true = box27686_23_gram202_right := by decide +kernel

private def box27686_23_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram202_left.bind (run row27686Orientation.signs 32 0xb793b7539740b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba839873917381739073b39887a38793a983987340319740a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram203_run0 : Option (Grid 12) := box27686_23_gram203_run0Rows.map Grid.ofRows
private theorem box27686_23_gram203_run0_eq : (box27686_23_gram202_left.bind (run row27686Orientation.signs 32 0xb793b7539740b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba839873917381739073b39887a38793a983987340319740a073907375a1a471a37143717031)) = box27686_23_gram203_run0 := by decide +kernel

private def box27686_23_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram203_run0.bind (run row27686Orientation.signs 1 0xb793))).map Grid.toRows)
private def box27686_23_gram203_run32 : Option (Grid 12) := box27686_23_gram203_run32Rows.map Grid.ofRows
private theorem box27686_23_gram203_run32_eq : (box27686_23_gram203_run0.bind (run row27686Orientation.signs 1 0xb793)) = box27686_23_gram203_run32 := by decide +kernel

private theorem box27686_23_gram203_run : box27686_23_gram202_left.bind (run row27686Orientation.signs 33 0xb793b7539740b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba839873917381739073b39887a38793a983987340319740a073907375a1a471a37143717031) = box27686_23_gram203_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb793b7539740b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba839873917381739073b39887a38793a983987340319740a073907375a1a471a37143717031 box27686_23_gram203_run0_eq (box27686_23_gram203_run32_eq)

def box27686_23_gram203 : Tree 12 := .close 33 0xb793b7539740b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba839873917381739073b39887a38793a983987340319740a073907375a1a471a37143717031
private theorem box27686_23_gram203_checked : box27686_23_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram202_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram203_run (by decide +kernel)

private def box27686_23_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram202_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273b781b3a9a9b8b7a8ba81a940b198b19391738173b3988793a9839873a2735273a041403132702170974087a3907375a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram204_run0 : Option (Grid 12) := box27686_23_gram204_run0Rows.map Grid.ofRows
private theorem box27686_23_gram204_run0_eq : (box27686_23_gram202_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273b781b3a9a9b8b7a8ba81a940b198b19391738173b3988793a9839873a2735273a041403132702170974087a3907375a1a471a37143717031)) = box27686_23_gram204_run0 := by decide +kernel

private def box27686_23_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram204_run0.bind (run row27686Orientation.signs 1 0xa152))).map Grid.toRows)
private def box27686_23_gram204_run32 : Option (Grid 12) := box27686_23_gram204_run32Rows.map Grid.ofRows
private theorem box27686_23_gram204_run32_eq : (box27686_23_gram204_run0.bind (run row27686Orientation.signs 1 0xa152)) = box27686_23_gram204_run32 := by decide +kernel

private theorem box27686_23_gram204_run : box27686_23_gram202_right.bind (run row27686Orientation.signs 33 0xa15252b6b265b573b273b781b3a9a9b8b7a8ba81a940b198b19391738173b3988793a9839873a2735273a041403132702170974087a3907375a1a471a37143717031) = box27686_23_gram204_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa15252b6b265b573b273b781b3a9a9b8b7a8ba81a940b198b19391738173b3988793a9839873a2735273a041403132702170974087a3907375a1a471a37143717031 box27686_23_gram204_run0_eq (box27686_23_gram204_run32_eq)

def box27686_23_gram204 : Tree 12 := .close 33 0xa15252b6b265b573b273b781b3a9a9b8b7a8ba81a940b198b19391738173b3988793a9839873a2735273a041403132702170974087a3907375a1a471a37143717031
private theorem box27686_23_gram204_checked : box27686_23_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram202_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram204_run (by decide +kernel)

def box27686_23_gram202 : Tree 12 := .split 11 0x9840847184a787a387938493981080a3a051a341a041 1 7 (-128344129568447) box27686_23_gram203 box27686_23_gram204
private theorem box27686_23_gram202_checked : box27686_23_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram196_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram202_run box27686_23_gram202_left_eq box27686_23_gram202_right_eq box27686_23_gram203_checked box27686_23_gram204_checked

def box27686_23_gram196 : Tree 12 := .split 4 0x9173974050737031 1 10 (151290085734442) box27686_23_gram197 box27686_23_gram202
private theorem box27686_23_gram196_checked : box27686_23_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram188_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram196_run box27686_23_gram196_left_eq box27686_23_gram196_right_eq box27686_23_gram197_checked box27686_23_gram202_checked

def box27686_23_gram188 : Tree 12 := .split 4 0x4031a47143719741 3 7 (-16666236474296) box27686_23_gram189 box27686_23_gram196
private theorem box27686_23_gram188_checked : box27686_23_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram176_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram188_run box27686_23_gram188_left_eq box27686_23_gram188_right_eq box27686_23_gram189_checked box27686_23_gram196_checked

def box27686_23_gram176 : Tree 12 := .split 3 0x437575a154a1 1 7 (-139556790374808) box27686_23_gram177 box27686_23_gram188
theorem box27686_23_gram176_checked : box27686_23_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram156_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram176_run box27686_23_gram176_left_eq box27686_23_gram176_right_eq box27686_23_gram177_checked box27686_23_gram188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
