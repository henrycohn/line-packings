module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram128_right.bind (run row27686Orientation.signs 5 0x437575a154a1a451a351))).map Grid.toRows)
private def box27686_11_gram174_run0 : Option (Grid 12) := box27686_11_gram174_run0Rows.map Grid.ofRows
private theorem box27686_11_gram174_run0_eq : (box27686_11_gram128_right.bind (run row27686Orientation.signs 5 0x437575a154a1a451a351)) = box27686_11_gram174_run0 := by decide +kernel

private theorem box27686_11_gram174_run : box27686_11_gram128_right.bind (run row27686Orientation.signs 5 0x437575a154a1a451a351) = box27686_11_gram174_run0 :=
  box27686_11_gram174_run0_eq

private def box27686_11_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram174_run0 0 0 3 7 (-10136038120407) false).map Grid.toRows)
private def box27686_11_gram174_left : Option (Grid 12) := box27686_11_gram174_leftRows.map Grid.ofRows
private theorem box27686_11_gram174_left_eq : splitChild? row27686Orientation.signs box27686_11_gram174_run0 0 0 3 7 (-10136038120407) false = box27686_11_gram174_left := by decide +kernel

private def box27686_11_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram174_run0 0 0 3 7 (-10136038120407) true).map Grid.toRows)
private def box27686_11_gram174_right : Option (Grid 12) := box27686_11_gram174_rightRows.map Grid.ofRows
private theorem box27686_11_gram174_right_eq : splitChild? row27686Orientation.signs box27686_11_gram174_run0 0 0 3 7 (-10136038120407) true = box27686_11_gram174_right := by decide +kernel

private def box27686_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram174_left.bind (run row27686Orientation.signs 7 0xa051954150415471a93187a375a3))).map Grid.toRows)
private def box27686_11_gram175_run0 : Option (Grid 12) := box27686_11_gram175_run0Rows.map Grid.ofRows
private theorem box27686_11_gram175_run0_eq : (box27686_11_gram174_left.bind (run row27686Orientation.signs 7 0xa051954150415471a93187a375a3)) = box27686_11_gram175_run0 := by decide +kernel

private theorem box27686_11_gram175_run : box27686_11_gram174_left.bind (run row27686Orientation.signs 7 0xa051954150415471a93187a375a3) = box27686_11_gram175_run0 :=
  box27686_11_gram175_run0_eq

private def box27686_11_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram175_run0 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram175_left : Option (Grid 12) := box27686_11_gram175_leftRows.map Grid.ofRows
private theorem box27686_11_gram175_left_eq : splitChild? row27686Orientation.signs box27686_11_gram175_run0 0 0 1 7 (-136074157382388) false = box27686_11_gram175_left := by decide +kernel

private def box27686_11_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram175_run0 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram175_right : Option (Grid 12) := box27686_11_gram175_rightRows.map Grid.ofRows
private theorem box27686_11_gram175_right_eq : splitChild? row27686Orientation.signs box27686_11_gram175_run0 0 0 1 7 (-136074157382388) true = box27686_11_gram175_right := by decide +kernel

private def box27686_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram175_left.bind (run row27686Orientation.signs 17 0x80918793849391739870974080a39073a0414031a9409740a073a471437197417031))).map Grid.toRows)
private def box27686_11_gram176_run0 : Option (Grid 12) := box27686_11_gram176_run0Rows.map Grid.ofRows
private theorem box27686_11_gram176_run0_eq : (box27686_11_gram175_left.bind (run row27686Orientation.signs 17 0x80918793849391739870974080a39073a0414031a9409740a073a471437197417031)) = box27686_11_gram176_run0 := by decide +kernel

private theorem box27686_11_gram176_run : box27686_11_gram175_left.bind (run row27686Orientation.signs 17 0x80918793849391739870974080a39073a0414031a9409740a073a471437197417031) = box27686_11_gram176_run0 :=
  box27686_11_gram176_run0_eq

private def box27686_11_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram176_run0 0 0 1 10 (182694384847535) false).map Grid.toRows)
private def box27686_11_gram176_left : Option (Grid 12) := box27686_11_gram176_leftRows.map Grid.ofRows
private theorem box27686_11_gram176_left_eq : splitChild? row27686Orientation.signs box27686_11_gram176_run0 0 0 1 10 (182694384847535) false = box27686_11_gram176_left := by decide +kernel

private def box27686_11_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram176_run0 0 0 1 10 (182694384847535) true).map Grid.toRows)
private def box27686_11_gram176_right : Option (Grid 12) := box27686_11_gram176_rightRows.map Grid.ofRows
private theorem box27686_11_gram176_right_eq : splitChild? row27686Orientation.signs box27686_11_gram176_run0 0 0 1 10 (182694384847535) true = box27686_11_gram176_right := by decide +kernel

private def box27686_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram176_left.bind (run row27686Orientation.signs 8 0xb398987387a3a341984084a7a471a451))).map Grid.toRows)
private def box27686_11_gram177_run0 : Option (Grid 12) := box27686_11_gram177_run0Rows.map Grid.ofRows
private theorem box27686_11_gram177_run0_eq : (box27686_11_gram176_left.bind (run row27686Orientation.signs 8 0xb398987387a3a341984084a7a471a451)) = box27686_11_gram177_run0 := by decide +kernel

private theorem box27686_11_gram177_run : box27686_11_gram176_left.bind (run row27686Orientation.signs 8 0xb398987387a3a341984084a7a471a451) = box27686_11_gram177_run0 :=
  box27686_11_gram177_run0_eq

private def box27686_11_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram177_run0 0 0 3 7 (-22143845714880) false).map Grid.toRows)
private def box27686_11_gram177_left : Option (Grid 12) := box27686_11_gram177_leftRows.map Grid.ofRows
private theorem box27686_11_gram177_left_eq : splitChild? row27686Orientation.signs box27686_11_gram177_run0 0 0 3 7 (-22143845714880) false = box27686_11_gram177_left := by decide +kernel

private def box27686_11_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram177_run0 0 0 3 7 (-22143845714880) true).map Grid.toRows)
private def box27686_11_gram177_right : Option (Grid 12) := box27686_11_gram177_rightRows.map Grid.ofRows
private theorem box27686_11_gram177_right_eq : splitChild? row27686Orientation.signs box27686_11_gram177_run0 0 0 3 7 (-22143845714880) true = box27686_11_gram177_right := by decide +kernel

private def box27686_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram177_left.bind (run row27686Orientation.signs 8 0x73a9a9b8ba81b198b193a97398739173))).map Grid.toRows)
private def box27686_11_gram178_run0 : Option (Grid 12) := box27686_11_gram178_run0Rows.map Grid.ofRows
private theorem box27686_11_gram178_run0_eq : (box27686_11_gram177_left.bind (run row27686Orientation.signs 8 0x73a9a9b8ba81b198b193a97398739173)) = box27686_11_gram178_run0 := by decide +kernel

private theorem box27686_11_gram178_run : box27686_11_gram177_left.bind (run row27686Orientation.signs 8 0x73a9a9b8ba81b198b193a97398739173) = box27686_11_gram178_run0 :=
  box27686_11_gram178_run0_eq

def box27686_11_gram178 : Tree 12 := .close 8 0x73a9a9b8ba81b198b193a97398739173
private theorem box27686_11_gram178_checked : box27686_11_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram177_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram178_run (by decide +kernel)

private def box27686_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram177_right.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba819740b198b19398737031))).map Grid.toRows)
private def box27686_11_gram179_run0 : Option (Grid 12) := box27686_11_gram179_run0Rows.map Grid.ofRows
private theorem box27686_11_gram179_run0_eq : (box27686_11_gram177_right.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba819740b198b19398737031)) = box27686_11_gram179_run0 := by decide +kernel

private theorem box27686_11_gram179_run : box27686_11_gram177_right.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba819740b198b19398737031) = box27686_11_gram179_run0 :=
  box27686_11_gram179_run0_eq

def box27686_11_gram179 : Tree 12 := .close 10 0x73a9a9b8a9739873ba819740b198b19398737031
private theorem box27686_11_gram179_checked : box27686_11_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram177_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram179_run (by decide +kernel)

def box27686_11_gram177 : Tree 12 := .split 8 0xb398987387a3a341984084a7a471a451 3 7 (-22143845714880) box27686_11_gram178 box27686_11_gram179
private theorem box27686_11_gram177_checked : box27686_11_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram176_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram177_run box27686_11_gram177_left_eq box27686_11_gram177_right_eq box27686_11_gram178_checked box27686_11_gram179_checked

private def box27686_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram176_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_11_gram180_run0 : Option (Grid 12) := box27686_11_gram180_run0Rows.map Grid.ofRows
private theorem box27686_11_gram180_run0_eq : (box27686_11_gram176_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_11_gram180_run0 := by decide +kernel

private theorem box27686_11_gram180_run : box27686_11_gram176_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_11_gram180_run0 :=
  box27686_11_gram180_run0_eq

def box27686_11_gram180 : Tree 12 := .close 1 0xa031
private theorem box27686_11_gram180_checked : box27686_11_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram176_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram180_run (by decide +kernel)

def box27686_11_gram176 : Tree 12 := .split 17 0x80918793849391739870974080a39073a0414031a9409740a073a471437197417031 1 10 (182694384847535) box27686_11_gram177 box27686_11_gram180
private theorem box27686_11_gram176_checked : box27686_11_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram175_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram176_run box27686_11_gram176_left_eq box27686_11_gram176_right_eq box27686_11_gram177_checked box27686_11_gram180_checked

private def box27686_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram175_right.bind (run row27686Orientation.signs 13 0x87938493987197404031a940a95395439143a471437197417031))).map Grid.toRows)
private def box27686_11_gram181_run0 : Option (Grid 12) := box27686_11_gram181_run0Rows.map Grid.ofRows
private theorem box27686_11_gram181_run0_eq : (box27686_11_gram175_right.bind (run row27686Orientation.signs 13 0x87938493987197404031a940a95395439143a471437197417031)) = box27686_11_gram181_run0 := by decide +kernel

private theorem box27686_11_gram181_run : box27686_11_gram175_right.bind (run row27686Orientation.signs 13 0x87938493987197404031a940a95395439143a471437197417031) = box27686_11_gram181_run0 :=
  box27686_11_gram181_run0_eq

private def box27686_11_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram181_run0 0 0 1 10 (180815531949499) false).map Grid.toRows)
private def box27686_11_gram181_left : Option (Grid 12) := box27686_11_gram181_leftRows.map Grid.ofRows
private theorem box27686_11_gram181_left_eq : splitChild? row27686Orientation.signs box27686_11_gram181_run0 0 0 1 10 (180815531949499) false = box27686_11_gram181_left := by decide +kernel

private def box27686_11_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram181_run0 0 0 1 10 (180815531949499) true).map Grid.toRows)
private def box27686_11_gram181_right : Option (Grid 12) := box27686_11_gram181_rightRows.map Grid.ofRows
private theorem box27686_11_gram181_right_eq : splitChild? row27686Orientation.signs box27686_11_gram181_run0 0 0 1 10 (180815531949499) true = box27686_11_gram181_right := by decide +kernel

private def box27686_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram181_left.bind (run row27686Orientation.signs 10 0x984087a380a38471a341a04187a375a1a471a341))).map Grid.toRows)
private def box27686_11_gram182_run0 : Option (Grid 12) := box27686_11_gram182_run0Rows.map Grid.ofRows
private theorem box27686_11_gram182_run0_eq : (box27686_11_gram181_left.bind (run row27686Orientation.signs 10 0x984087a380a38471a341a04187a375a1a471a341)) = box27686_11_gram182_run0 := by decide +kernel

private theorem box27686_11_gram182_run : box27686_11_gram181_left.bind (run row27686Orientation.signs 10 0x984087a380a38471a341a04187a375a1a471a341) = box27686_11_gram182_run0 :=
  box27686_11_gram182_run0_eq

private def box27686_11_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram182_run0 0 0 3 7 (-22143845714880) false).map Grid.toRows)
private def box27686_11_gram182_left : Option (Grid 12) := box27686_11_gram182_leftRows.map Grid.ofRows
private theorem box27686_11_gram182_left_eq : splitChild? row27686Orientation.signs box27686_11_gram182_run0 0 0 3 7 (-22143845714880) false = box27686_11_gram182_left := by decide +kernel

private def box27686_11_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram182_run0 0 0 3 7 (-22143845714880) true).map Grid.toRows)
private def box27686_11_gram182_right : Option (Grid 12) := box27686_11_gram182_rightRows.map Grid.ofRows
private theorem box27686_11_gram182_right_eq : splitChild? row27686Orientation.signs box27686_11_gram182_run0 0 0 3 7 (-22143845714880) true = box27686_11_gram182_right := by decide +kernel

private def box27686_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram182_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b7819740b398b198b7948793b1939783987340319740b39887a375a398739173a37143717031))).map Grid.toRows)
private def box27686_11_gram183_run0 : Option (Grid 12) := box27686_11_gram183_run0Rows.map Grid.ofRows
private theorem box27686_11_gram183_run0_eq : (box27686_11_gram182_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b7819740b398b198b7948793b1939783987340319740b39887a375a398739173a37143717031)) = box27686_11_gram183_run0 := by decide +kernel

private theorem box27686_11_gram183_run : box27686_11_gram182_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b7819740b398b198b7948793b1939783987340319740b39887a375a398739173a37143717031) = box27686_11_gram183_run0 :=
  box27686_11_gram183_run0_eq

def box27686_11_gram183 : Tree 12 := .close 29 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b7819740b398b198b7948793b1939783987340319740b39887a375a398739173a37143717031
private theorem box27686_11_gram183_checked : box27686_11_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram182_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram183_run (by decide +kernel)

private def box27686_11_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram182_right.bind (run row27686Orientation.signs 29 0x7352327052b6b265709497a3b573b273b3a9a9b8b7a8ba81b781b1988793b193a973987352739173817332709740b39887a38793987390737031))).map Grid.toRows)
private def box27686_11_gram184_run0 : Option (Grid 12) := box27686_11_gram184_run0Rows.map Grid.ofRows
private theorem box27686_11_gram184_run0_eq : (box27686_11_gram182_right.bind (run row27686Orientation.signs 29 0x7352327052b6b265709497a3b573b273b3a9a9b8b7a8ba81b781b1988793b193a973987352739173817332709740b39887a38793987390737031)) = box27686_11_gram184_run0 := by decide +kernel

private theorem box27686_11_gram184_run : box27686_11_gram182_right.bind (run row27686Orientation.signs 29 0x7352327052b6b265709497a3b573b273b3a9a9b8b7a8ba81b781b1988793b193a973987352739173817332709740b39887a38793987390737031) = box27686_11_gram184_run0 :=
  box27686_11_gram184_run0_eq

def box27686_11_gram184 : Tree 12 := .close 29 0x7352327052b6b265709497a3b573b273b3a9a9b8b7a8ba81b781b1988793b193a973987352739173817332709740b39887a38793987390737031
private theorem box27686_11_gram184_checked : box27686_11_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram182_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram184_run (by decide +kernel)

def box27686_11_gram182 : Tree 12 := .split 10 0x984087a380a38471a341a04187a375a1a471a341 3 7 (-22143845714880) box27686_11_gram183 box27686_11_gram184
private theorem box27686_11_gram182_checked : box27686_11_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram181_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram182_run box27686_11_gram182_left_eq box27686_11_gram182_right_eq box27686_11_gram183_checked box27686_11_gram184_checked

private def box27686_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram181_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_11_gram185_run0 : Option (Grid 12) := box27686_11_gram185_run0Rows.map Grid.ofRows
private theorem box27686_11_gram185_run0_eq : (box27686_11_gram181_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_11_gram185_run0 := by decide +kernel

private theorem box27686_11_gram185_run : box27686_11_gram181_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_11_gram185_run0 :=
  box27686_11_gram185_run0_eq

def box27686_11_gram185 : Tree 12 := .close 1 0xa031
private theorem box27686_11_gram185_checked : box27686_11_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram181_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram185_run (by decide +kernel)

def box27686_11_gram181 : Tree 12 := .split 13 0x87938493987197404031a940a95395439143a471437197417031 1 10 (180815531949499) box27686_11_gram182 box27686_11_gram185
private theorem box27686_11_gram181_checked : box27686_11_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram175_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram181_run box27686_11_gram181_left_eq box27686_11_gram181_right_eq box27686_11_gram182_checked box27686_11_gram185_checked

def box27686_11_gram175 : Tree 12 := .split 7 0xa051954150415471a93187a375a3 1 7 (-136074157382388) box27686_11_gram176 box27686_11_gram181
private theorem box27686_11_gram175_checked : box27686_11_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram174_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram175_run box27686_11_gram175_left_eq box27686_11_gram175_right_eq box27686_11_gram176_checked box27686_11_gram181_checked

private def box27686_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram174_right.bind (run row27686Orientation.signs 2 0x87a375a3))).map Grid.toRows)
private def box27686_11_gram186_run0 : Option (Grid 12) := box27686_11_gram186_run0Rows.map Grid.ofRows
private theorem box27686_11_gram186_run0_eq : (box27686_11_gram174_right.bind (run row27686Orientation.signs 2 0x87a375a3)) = box27686_11_gram186_run0 := by decide +kernel

private theorem box27686_11_gram186_run : box27686_11_gram174_right.bind (run row27686Orientation.signs 2 0x87a375a3) = box27686_11_gram186_run0 :=
  box27686_11_gram186_run0_eq

private def box27686_11_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram186_run0 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram186_left : Option (Grid 12) := box27686_11_gram186_leftRows.map Grid.ofRows
private theorem box27686_11_gram186_left_eq : splitChild? row27686Orientation.signs box27686_11_gram186_run0 0 0 1 7 (-136074157382388) false = box27686_11_gram186_left := by decide +kernel

private def box27686_11_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram186_run0 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram186_right : Option (Grid 12) := box27686_11_gram186_rightRows.map Grid.ofRows
private theorem box27686_11_gram186_right_eq : splitChild? row27686Orientation.signs box27686_11_gram186_run0 0 0 1 7 (-136074157382388) true = box27686_11_gram186_right := by decide +kernel

private def box27686_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram186_left.bind (run row27686Orientation.signs 32 0x985385b995b898738573875385b995b8b59885a787a387939873b573957385737351974095b8b7a8b39885a787a375a38793b7839873b5738573a351703140319740b7a8b3984375705487a38793b783987390735471537173519740705487a375a38793a351507354715371984084a787a375a380a387938493a0739073a351403198709740a4754375807354715371974175317031))).map Grid.toRows)
private def box27686_11_gram187_run0 : Option (Grid 12) := box27686_11_gram187_run0Rows.map Grid.ofRows
private theorem box27686_11_gram187_run0_eq : (box27686_11_gram186_left.bind (run row27686Orientation.signs 32 0x985385b995b898738573875385b995b8b59885a787a387939873b573957385737351974095b8b7a8b39885a787a375a38793b7839873b5738573a351703140319740b7a8b3984375705487a38793b783987390735471537173519740705487a375a38793a351507354715371984084a787a375a380a387938493a0739073a351403198709740a4754375807354715371974175317031)) = box27686_11_gram187_run0 := by decide +kernel

private def box27686_11_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram187_run0.bind (run row27686Orientation.signs 32 0x985385b995b898738573875385b995b8b59885a787a387939873b573957385737351974095b8b7a8b39885a787a375a38793b7839873b5738573a351703140319740b7a8b3984375705487a38793b783987390735471))).map Grid.toRows)
private def box27686_11_gram187_run32 : Option (Grid 12) := box27686_11_gram187_run32Rows.map Grid.ofRows
private theorem box27686_11_gram187_run32_eq : (box27686_11_gram187_run0.bind (run row27686Orientation.signs 32 0x985385b995b898738573875385b995b8b59885a787a387939873b573957385737351974095b8b7a8b39885a787a375a38793b7839873b5738573a351703140319740b7a8b3984375705487a38793b783987390735471)) = box27686_11_gram187_run32 := by decide +kernel

private def box27686_11_gram187_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram187_run32.bind (run row27686Orientation.signs 11 0x985385b995b898738573875385b995b8b59885a787a3))).map Grid.toRows)
private def box27686_11_gram187_run64 : Option (Grid 12) := box27686_11_gram187_run64Rows.map Grid.ofRows
private theorem box27686_11_gram187_run64_eq : (box27686_11_gram187_run32.bind (run row27686Orientation.signs 11 0x985385b995b898738573875385b995b8b59885a787a3)) = box27686_11_gram187_run64 := by decide +kernel

private theorem box27686_11_gram187_run : box27686_11_gram186_left.bind (run row27686Orientation.signs 75 0x985385b995b898738573875385b995b8b59885a787a387939873b573957385737351974095b8b7a8b39885a787a375a38793b7839873b5738573a351703140319740b7a8b3984375705487a38793b783987390735471537173519740705487a375a38793a351507354715371984084a787a375a380a387938493a0739073a351403198709740a4754375807354715371974175317031) = box27686_11_gram187_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x985385b995b898738573875385b995b8b59885a787a387939873b573957385737351974095b8b7a8b39885a787a375a38793b7839873b5738573a351703140319740b7a8b3984375705487a38793b783987390735471537173519740705487a375a38793a351507354715371984084a787a375a380a387938493a0739073a351403198709740a4754375807354715371974175317031 box27686_11_gram187_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x985385b995b898738573875385b995b8b59885a787a387939873b573957385737351974095b8b7a8b39885a787a375a38793b7839873b5738573a351703140319740b7a8b3984375705487a38793b783987390735471 box27686_11_gram187_run32_eq (box27686_11_gram187_run64_eq))

def box27686_11_gram187 : Tree 12 := .close 75 0x985385b995b898738573875385b995b8b59885a787a387939873b573957385737351974095b8b7a8b39885a787a375a38793b7839873b5738573a351703140319740b7a8b3984375705487a38793b783987390735471537173519740705487a375a38793a351507354715371984084a787a375a380a387938493a0739073a351403198709740a4754375807354715371974175317031
private theorem box27686_11_gram187_checked : box27686_11_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram186_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram187_run (by decide +kernel)

private def box27686_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram186_right.bind (run row27686Orientation.signs 8 0x97409741a93140315073914343717031))).map Grid.toRows)
private def box27686_11_gram188_run0 : Option (Grid 12) := box27686_11_gram188_run0Rows.map Grid.ofRows
private theorem box27686_11_gram188_run0_eq : (box27686_11_gram186_right.bind (run row27686Orientation.signs 8 0x97409741a93140315073914343717031)) = box27686_11_gram188_run0 := by decide +kernel

private theorem box27686_11_gram188_run : box27686_11_gram186_right.bind (run row27686Orientation.signs 8 0x97409741a93140315073914343717031) = box27686_11_gram188_run0 :=
  box27686_11_gram188_run0_eq

private def box27686_11_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram188_run0 0 0 1 10 (181709109584308) false).map Grid.toRows)
private def box27686_11_gram188_left : Option (Grid 12) := box27686_11_gram188_leftRows.map Grid.ofRows
private theorem box27686_11_gram188_left_eq : splitChild? row27686Orientation.signs box27686_11_gram188_run0 0 0 1 10 (181709109584308) false = box27686_11_gram188_left := by decide +kernel

private def box27686_11_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram188_run0 0 0 1 10 (181709109584308) true).map Grid.toRows)
private def box27686_11_gram188_right : Option (Grid 12) := box27686_11_gram188_rightRows.map Grid.ofRows
private theorem box27686_11_gram188_right_eq : splitChild? row27686Orientation.signs box27686_11_gram188_run0 0 0 1 10 (181709109584308) true = box27686_11_gram188_right := by decide +kernel

private def box27686_11_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram188_left.bind (run row27686Orientation.signs 32 0x847184a78793984084a7879384938073984084a787938493984084a7879384938073984084a787938493984084a7879384938073984084a7879384939840849398a3a94084a787a380a3a341a04187a1a471a051))).map Grid.toRows)
private def box27686_11_gram189_run0 : Option (Grid 12) := box27686_11_gram189_run0Rows.map Grid.ofRows
private theorem box27686_11_gram189_run0_eq : (box27686_11_gram188_left.bind (run row27686Orientation.signs 32 0x847184a78793984084a7879384938073984084a787938493984084a7879384938073984084a787938493984084a7879384938073984084a7879384939840849398a3a94084a787a380a3a341a04187a1a471a051)) = box27686_11_gram189_run0 := by decide +kernel

private def box27686_11_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram189_run0.bind (run row27686Orientation.signs 10 0x847184a78793984084a7879384938073984084a7))).map Grid.toRows)
private def box27686_11_gram189_run32 : Option (Grid 12) := box27686_11_gram189_run32Rows.map Grid.ofRows
private theorem box27686_11_gram189_run32_eq : (box27686_11_gram189_run0.bind (run row27686Orientation.signs 10 0x847184a78793984084a7879384938073984084a7)) = box27686_11_gram189_run32 := by decide +kernel

private theorem box27686_11_gram189_run : box27686_11_gram188_left.bind (run row27686Orientation.signs 42 0x847184a78793984084a7879384938073984084a787938493984084a7879384938073984084a787938493984084a7879384938073984084a7879384939840849398a3a94084a787a380a3a341a04187a1a471a051) = box27686_11_gram189_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x847184a78793984084a7879384938073984084a787938493984084a7879384938073984084a787938493984084a7879384938073984084a7879384939840849398a3a94084a787a380a3a341a04187a1a471a051 box27686_11_gram189_run0_eq (box27686_11_gram189_run32_eq)

private def box27686_11_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram189_run32 0 0 3 7 (1871769474066) false).map Grid.toRows)
private def box27686_11_gram189_left : Option (Grid 12) := box27686_11_gram189_leftRows.map Grid.ofRows
private theorem box27686_11_gram189_left_eq : splitChild? row27686Orientation.signs box27686_11_gram189_run32 0 0 3 7 (1871769474066) false = box27686_11_gram189_left := by decide +kernel

private def box27686_11_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram189_run32 0 0 3 7 (1871769474066) true).map Grid.toRows)
private def box27686_11_gram189_right : Option (Grid 12) := box27686_11_gram189_rightRows.map Grid.ofRows
private theorem box27686_11_gram189_right_eq : splitChild? row27686Orientation.signs box27686_11_gram189_run32 0 0 3 7 (1871769474066) true = box27686_11_gram189_right := by decide +kernel

private def box27686_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram189_left.bind (run row27686Orientation.signs 11 0x8793b193b398987391739840974087a3849343717031))).map Grid.toRows)
private def box27686_11_gram190_run0 : Option (Grid 12) := box27686_11_gram190_run0Rows.map Grid.ofRows
private theorem box27686_11_gram190_run0_eq : (box27686_11_gram189_left.bind (run row27686Orientation.signs 11 0x8793b193b398987391739840974087a3849343717031)) = box27686_11_gram190_run0 := by decide +kernel

private theorem box27686_11_gram190_run : box27686_11_gram189_left.bind (run row27686Orientation.signs 11 0x8793b193b398987391739840974087a3849343717031) = box27686_11_gram190_run0 :=
  box27686_11_gram190_run0_eq

private def box27686_11_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram190_run0 0 0 1 7 (-124419100516101) false).map Grid.toRows)
private def box27686_11_gram190_left : Option (Grid 12) := box27686_11_gram190_leftRows.map Grid.ofRows
private theorem box27686_11_gram190_left_eq : splitChild? row27686Orientation.signs box27686_11_gram190_run0 0 0 1 7 (-124419100516101) false = box27686_11_gram190_left := by decide +kernel

private def box27686_11_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram190_run0 0 0 1 7 (-124419100516101) true).map Grid.toRows)
private def box27686_11_gram190_right : Option (Grid 12) := box27686_11_gram190_rightRows.map Grid.ofRows
private theorem box27686_11_gram190_right_eq : splitChild? row27686Orientation.signs box27686_11_gram190_run0 0 0 1 7 (-124419100516101) true = box27686_11_gram190_right := by decide +kernel

private def box27686_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram190_left.bind (run row27686Orientation.signs 23 0x52b6b265b2a3b5735273ba81b781b7a8b398b19875a387939873a2739173ba813270974087a381739073a3717031))).map Grid.toRows)
private def box27686_11_gram191_run0 : Option (Grid 12) := box27686_11_gram191_run0Rows.map Grid.ofRows
private theorem box27686_11_gram191_run0_eq : (box27686_11_gram190_left.bind (run row27686Orientation.signs 23 0x52b6b265b2a3b5735273ba81b781b7a8b398b19875a387939873a2739173ba813270974087a381739073a3717031)) = box27686_11_gram191_run0 := by decide +kernel

private theorem box27686_11_gram191_run : box27686_11_gram190_left.bind (run row27686Orientation.signs 23 0x52b6b265b2a3b5735273ba81b781b7a8b398b19875a387939873a2739173ba813270974087a381739073a3717031) = box27686_11_gram191_run0 :=
  box27686_11_gram191_run0_eq

def box27686_11_gram191 : Tree 12 := .close 23 0x52b6b265b2a3b5735273ba81b781b7a8b398b19875a387939873a2739173ba813270974087a381739073a3717031
private theorem box27686_11_gram191_checked : box27686_11_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram190_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram191_run (by decide +kernel)

private def box27686_11_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram190_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b5735273ba81b781b7a8b398b1989873a273ba813270974087a375a3b1939173a3717031))).map Grid.toRows)
private def box27686_11_gram192_run0 : Option (Grid 12) := box27686_11_gram192_run0Rows.map Grid.ofRows
private theorem box27686_11_gram192_run0_eq : (box27686_11_gram190_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b5735273ba81b781b7a8b398b1989873a273ba813270974087a375a3b1939173a3717031)) = box27686_11_gram192_run0 := by decide +kernel

private theorem box27686_11_gram192_run : box27686_11_gram190_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b5735273ba81b781b7a8b398b1989873a273ba813270974087a375a3b1939173a3717031) = box27686_11_gram192_run0 :=
  box27686_11_gram192_run0_eq

def box27686_11_gram192 : Tree 12 := .close 20 0x52b6b2a3b5735273ba81b781b7a8b398b1989873a273ba813270974087a375a3b1939173a3717031
private theorem box27686_11_gram192_checked : box27686_11_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram190_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram192_run (by decide +kernel)

def box27686_11_gram190 : Tree 12 := .split 11 0x8793b193b398987391739840974087a3849343717031 1 7 (-124419100516101) box27686_11_gram191 box27686_11_gram192
private theorem box27686_11_gram190_checked : box27686_11_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram189_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram190_run box27686_11_gram190_left_eq box27686_11_gram190_right_eq box27686_11_gram191_checked box27686_11_gram192_checked

private def box27686_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram189_right.bind (run row27686Orientation.signs 4 0x9840849370319840))).map Grid.toRows)
private def box27686_11_gram193_run0 : Option (Grid 12) := box27686_11_gram193_run0Rows.map Grid.ofRows
private theorem box27686_11_gram193_run0_eq : (box27686_11_gram189_right.bind (run row27686Orientation.signs 4 0x9840849370319840)) = box27686_11_gram193_run0 := by decide +kernel

private theorem box27686_11_gram193_run : box27686_11_gram189_right.bind (run row27686Orientation.signs 4 0x9840849370319840) = box27686_11_gram193_run0 :=
  box27686_11_gram193_run0_eq

private def box27686_11_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram193_run0 0 0 1 7 (-124419100516101) false).map Grid.toRows)
private def box27686_11_gram193_left : Option (Grid 12) := box27686_11_gram193_leftRows.map Grid.ofRows
private theorem box27686_11_gram193_left_eq : splitChild? row27686Orientation.signs box27686_11_gram193_run0 0 0 1 7 (-124419100516101) false = box27686_11_gram193_left := by decide +kernel

private def box27686_11_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram193_run0 0 0 1 7 (-124419100516101) true).map Grid.toRows)
private def box27686_11_gram193_right : Option (Grid 12) := box27686_11_gram193_rightRows.map Grid.ofRows
private theorem box27686_11_gram193_right_eq : splitChild? row27686Orientation.signs box27686_11_gram193_run0 0 0 1 7 (-124419100516101) true = box27686_11_gram193_right := by decide +kernel

private def box27686_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram193_left.bind (run row27686Orientation.signs 32 0x85b995b89873b57395735371974095b8b39885a775a3879397839873b57385739073a35140319740b7a8b39887a375a38793b7839873a37153714371753170319740))).map Grid.toRows)
private def box27686_11_gram194_run0 : Option (Grid 12) := box27686_11_gram194_run0Rows.map Grid.ofRows
private theorem box27686_11_gram194_run0_eq : (box27686_11_gram193_left.bind (run row27686Orientation.signs 32 0x85b995b89873b57395735371974095b8b39885a775a3879397839873b57385739073a35140319740b7a8b39887a375a38793b7839873a37153714371753170319740)) = box27686_11_gram194_run0 := by decide +kernel

private def box27686_11_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram194_run0.bind (run row27686Orientation.signs 1 0x85b9))).map Grid.toRows)
private def box27686_11_gram194_run32 : Option (Grid 12) := box27686_11_gram194_run32Rows.map Grid.ofRows
private theorem box27686_11_gram194_run32_eq : (box27686_11_gram194_run0.bind (run row27686Orientation.signs 1 0x85b9)) = box27686_11_gram194_run32 := by decide +kernel

private theorem box27686_11_gram194_run : box27686_11_gram193_left.bind (run row27686Orientation.signs 33 0x85b995b89873b57395735371974095b8b39885a775a3879397839873b57385739073a35140319740b7a8b39887a375a38793b7839873a37153714371753170319740) = box27686_11_gram194_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x85b995b89873b57395735371974095b8b39885a775a3879397839873b57385739073a35140319740b7a8b39887a375a38793b7839873a37153714371753170319740 box27686_11_gram194_run0_eq (box27686_11_gram194_run32_eq)

def box27686_11_gram194 : Tree 12 := .close 33 0x85b995b89873b57395735371974095b8b39885a775a3879397839873b57385739073a35140319740b7a8b39887a375a38793b7839873a37153714371753170319740
private theorem box27686_11_gram194_checked : box27686_11_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram194_run (by decide +kernel)

private def box27686_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram193_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273ba81b781b7a8b398b1988793b193ba83987397409140b3989873a273917381739073a34140313270974087a375a38793a471a371437170319740))).map Grid.toRows)
private def box27686_11_gram195_run0 : Option (Grid 12) := box27686_11_gram195_run0Rows.map Grid.ofRows
private theorem box27686_11_gram195_run0_eq : (box27686_11_gram193_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273ba81b781b7a8b398b1988793b193ba83987397409140b3989873a273917381739073a34140313270974087a375a38793a471a371437170319740)) = box27686_11_gram195_run0 := by decide +kernel

private def box27686_11_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram195_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_11_gram195_run32 : Option (Grid 12) := box27686_11_gram195_run32Rows.map Grid.ofRows
private theorem box27686_11_gram195_run32_eq : (box27686_11_gram195_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_11_gram195_run32 := by decide +kernel

private theorem box27686_11_gram195_run : box27686_11_gram193_right.bind (run row27686Orientation.signs 33 0x52b6b2a3b5735273ba81b781b7a8b398b1988793b193ba83987397409140b3989873a273917381739073a34140313270974087a375a38793a471a371437170319740) = box27686_11_gram195_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3b5735273ba81b781b7a8b398b1988793b193ba83987397409140b3989873a273917381739073a34140313270974087a375a38793a471a371437170319740 box27686_11_gram195_run0_eq (box27686_11_gram195_run32_eq)

def box27686_11_gram195 : Tree 12 := .close 33 0x52b6b2a3b5735273ba81b781b7a8b398b1988793b193ba83987397409140b3989873a273917381739073a34140313270974087a375a38793a471a371437170319740
private theorem box27686_11_gram195_checked : box27686_11_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram193_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram195_run (by decide +kernel)

def box27686_11_gram193 : Tree 12 := .split 4 0x9840849370319840 1 7 (-124419100516101) box27686_11_gram194 box27686_11_gram195
private theorem box27686_11_gram193_checked : box27686_11_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram189_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram193_run box27686_11_gram193_left_eq box27686_11_gram193_right_eq box27686_11_gram194_checked box27686_11_gram195_checked

def box27686_11_gram189 : Tree 12 := .split 42 0x847184a78793984084a7879384938073984084a787938493984084a7879384938073984084a787938493984084a7879384938073984084a7879384939840849398a3a94084a787a380a3a341a04187a1a471a051 3 7 (1871769474066) box27686_11_gram190 box27686_11_gram193
private theorem box27686_11_gram189_checked : box27686_11_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram188_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram189_run box27686_11_gram189_left_eq box27686_11_gram189_right_eq box27686_11_gram190_checked box27686_11_gram193_checked

private def box27686_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram188_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_11_gram196_run0 : Option (Grid 12) := box27686_11_gram196_run0Rows.map Grid.ofRows
private theorem box27686_11_gram196_run0_eq : (box27686_11_gram188_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_11_gram196_run0 := by decide +kernel

private theorem box27686_11_gram196_run : box27686_11_gram188_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_11_gram196_run0 :=
  box27686_11_gram196_run0_eq

def box27686_11_gram196 : Tree 12 := .close 1 0xa031
private theorem box27686_11_gram196_checked : box27686_11_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram188_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram196_run (by decide +kernel)

def box27686_11_gram188 : Tree 12 := .split 8 0x97409741a93140315073914343717031 1 10 (181709109584308) box27686_11_gram189 box27686_11_gram196
private theorem box27686_11_gram188_checked : box27686_11_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram186_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram188_run box27686_11_gram188_left_eq box27686_11_gram188_right_eq box27686_11_gram189_checked box27686_11_gram196_checked

def box27686_11_gram186 : Tree 12 := .split 2 0x87a375a3 1 7 (-136074157382388) box27686_11_gram187 box27686_11_gram188
private theorem box27686_11_gram186_checked : box27686_11_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram174_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram186_run box27686_11_gram186_left_eq box27686_11_gram186_right_eq box27686_11_gram187_checked box27686_11_gram188_checked

def box27686_11_gram174 : Tree 12 := .split 5 0x437575a154a1a451a351 3 7 (-10136038120407) box27686_11_gram175 box27686_11_gram186
theorem box27686_11_gram174_checked : box27686_11_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram128_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram174_run box27686_11_gram174_left_eq box27686_11_gram174_right_eq box27686_11_gram175_checked box27686_11_gram186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
